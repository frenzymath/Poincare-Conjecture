from pathlib import Path
import sys
import tempfile
import unittest


SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
from lean_stats import count_source, scan_tree
from detect_provenance import lean_tokens
from build_site import preserve_legacy_routes, stage_workspace


class StatisticsTests(unittest.TestCase):
    def test_provenance_tokenizer_ignores_nested_comments_and_whitespace(self):
        left = '/- ignored -/\n/- nested /- comment -/ -/ def x := 1'
        right = 'def x := 1'
        self.assertEqual(lean_tokens(left), lean_tokens(right))

    def test_explicit_exclusions_keep_solution_and_nested_production_sources(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name in ('comparator', 'references', 'Library/references'):
                (root / name).mkdir(parents=True)
            for name in ('comparator/Challenge.lean', 'comparator/Solution.lean',
                         'references/Audit.lean', 'Library/references/Proof.lean'):
                (root / name).write_text('theorem gap : True := by sorry\n')
            total, _, files, findings = scan_tree(
                root, ['references', 'comparator/Challenge.lean'])
            self.assertEqual((total.files, total.sorry), (2, 2))
            self.assertEqual({entry['path'] for entry in files},
                             {'comparator/Solution.lean', 'Library/references/Proof.lean'})
            self.assertEqual(len(findings), 2)

    def test_nested_docs_and_literals(self):
        counts = count_source('''/-- Documentation
with /- nested -/ sorry -/
-- Ordinary comment: axiom
def text := "sorry -- axiom"
theorem gap : True := by admit
public axiom assumption : Prop

''')
        self.assertEqual(counts.physical_lines, 7)
        self.assertEqual(counts.nonblank_lines, 6)
        self.assertEqual(counts.lines_without_docstrings, 4)
        self.assertEqual(counts.code_lines, 3)
        self.assertEqual((counts.sorry, counts.admit, counts.axioms), (0, 1, 1))

    def test_tree_excludes_dependencies_and_reports_locations(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / '.lake').mkdir()
            (root / '.lake/Dependency.lean').write_text('axiom hidden : False')
            (root / 'Proof.lean').write_text('-- sorry\ntheorem t : True := by sorry\n')
            total, groups, files, findings = scan_tree(root)
            self.assertEqual((total.files, total.sorry), (1, 1))
            self.assertEqual(findings, [{'path': 'Proof.lean', 'line': 2, 'kind': 'sorry'}])

    def test_explicit_sorry_axiom_and_quoted_names(self):
        counts = count_source('def «sorry» := "axiom"\ntheorem t : True := sorryAx True false')
        self.assertEqual((counts.sorry, counts.axioms), (1, 0))


class SiteStagingTests(unittest.TestCase):
    def test_only_docarmo_reference_discovers_its_restored_lean_package(self):
        import yaml
        repo = SCRIPTS.parent
        for config in (repo / 'site/projects/references').glob('*/config.yaml'):
            settings = yaml.safe_load(config.read_text())
            docarmo = config.parent.name == 'DoCarmo'
            self.assertEqual(settings['lean'], ['DoCarmoLib'] if docarmo else [], str(config))
            self.assertEqual(settings['site']['progress'], docarmo, str(config))
        self.assertTrue((repo / 'references/DoCarmo/DoCarmoLib.lean').is_file())
        self.assertTrue((repo / 'references/DoCarmo/DoCarmoLib/Riemannian').is_dir())
        self.assertTrue((repo / 'references/shared/Shared.lean').is_file())
        for source in (repo / 'references').rglob('*.lean'):
            self.assertIn(source.relative_to(repo / 'references').parts[0], {'DoCarmo', 'shared'})
        for filename in ('lean-toolchain', 'lake-manifest.json'):
            packages = {path.parent.name for path in (repo / 'references').rglob(filename)}
            self.assertEqual(packages, {'DoCarmo', 'shared'})

    def test_legacy_routes_are_injected_before_the_page_loads(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'site').mkdir()
            (root / 'site/legacy-routes.js').write_text('/* route migration */')
            (root / 'index.html').write_text('<html><head></head><body>Site</body></html>')
            preserve_legacy_routes(root, root)
            self.assertIn('<script>/* route migration */</script>\n</head>',
                          (root / 'index.html').read_text())

    def test_generated_graphs_are_outside_source_and_feedback_is_preserved(self):
        with tempfile.TemporaryDirectory() as directory:
            repo, stage = Path(directory) / 'repo', Path(directory) / 'stage'
            repo.mkdir()
            stage.mkdir()
            (repo / 'config.yaml').write_text('projects:\n  - root: Proof\n')
            (repo / 'Proof').mkdir()
            (repo / 'Proof/Basic.lean').write_text('theorem t : True := by trivial')
            config = repo / 'site/projects/Proof'
            config.mkdir(parents=True)
            (config / 'config.yaml').write_text('lean: [Basic.lean]\n')
            reviews = repo / 'site/reviews/Proof/node'
            reviews.mkdir(parents=True)
            (reviews / 'comment-1.md').write_text('An authored review')
            stage_workspace(repo, stage)
            self.assertFalse((repo / 'Proof/hgraph').exists())
            self.assertEqual((stage / 'Proof/Basic.lean').read_text(),
                             (repo / 'Proof/Basic.lean').read_text())
            copied = stage / 'Proof/hgraph/nodes/node/comment-1.md'
            self.assertEqual(copied.read_text(), 'An authored review')
            copied.write_text('Temporary change')
            self.assertEqual((reviews / 'comment-1.md').read_text(), 'An authored review')

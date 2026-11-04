# do Carmo - Riemannian Geometry

A source-based Lean 4 formalization and blueprint following Manfredo P. do
Carmo, *Riemannian Geometry*.

The partial formalization's Lean sources, Lake pins and shared dependency
were restored unchanged from commit `5a9e2acd61c33320a2e6232e502d2189385f5157`.
The website discovers `DoCarmoLib/` and displays its linked declarations and
formalization progress. This restoration did not rerun Lean builds.

`DoCarmoLib` develops metrics, connections, curvature, geodesics, Jacobi
fields, the exponential map, Hopf-Rinow, and comparison geometry in the order
needed by the book. General-purpose mathlib gaps and repository linters live in
the sibling `../shared/` package.

## Layout

- `DoCarmoLib/` - Lean source modules.
- `DoCarmoLib.lean` - root library module.
- `blueprint/src/` - source-faithful mathematical blueprint.
- `../../site/projects/references/DoCarmo/config.yaml` - graph synchronization configuration.

## Build

```bash
lake exe cache get
lake build
lake test
```

Workspace-wide website and review instructions are in the root
`CONTRIBUTING.md`.

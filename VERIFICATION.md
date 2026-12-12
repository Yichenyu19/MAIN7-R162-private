# Verification record

## Certified statement

For every finite simple connected 7-critical graph G, the edge count is at least three times the vertex count plus two.

Endpoint: `Main7A2.Lean1R143.main7_verified`.

## Independent replay

- Frozen commit: `8660a31d52ecf92c244337e878777f5004c37004`
- [GitHub Actions run 47845982944](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7/actions/runs/47845982944)
- Runner: Ubuntu, GitHub-hosted.
- Completion: 2026-12-07 17:22 UTC.
- Frozen source integrity: 1,170 files passed.
- Project build cache: empty at start of build.
- Upstream Mathlib cache: reused.
- Lake build: 4,218 jobs completed successfully.
- Strict endpoint command: `lake env lean --trust=0 Verify.lean`.

Selected output from the verification log:

```text
Build completed successfully (4218 jobs).
'main7_release_check' depends on axioms: [propext, Classical.choice, Quot.sound]
MAIN7 R162 endpoint PASS
```

The final theorem and release wrapper depend only on the three listed standard Lean axioms. Neither depends on sorryAx or additional custom axioms.

## Scope and limitations

The source manifest covers 1,167 project Lean modules and three configuration files. The build task count includes dependencies and is not a count of original theorems. The upstream dependency cache was not independently rebuilt from source in this run.

The runner reported low disk space (99 MB remaining) near the end of the build; all verification steps nevertheless completed successfully.

This record documents machine verification, not external peer review or a priority determination. The historical [R92 manuscript](paper/archive/R92/) is not synchronized with the certified endpoint and has been superseded by the [R208 preprint](paper/MAIN7_R208_preprint.pdf).

Documentation changes after the frozen commit are not part of the original verification run. Reproduce the frozen commit using the commands in [README.md](README.md).

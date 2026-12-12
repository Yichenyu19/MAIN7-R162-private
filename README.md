# The Vizing Average Degree Conjecture for Maximum Degree 7

A Lean 4 formalization of an edge-density theorem for finite simple 7-critical graphs.

**Zhen Wang (王震)** · School of Mathematics, China University of Mining and Technology  
Contact: w1957474816@gmail.com

[![Independent verification](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7/actions/workflows/main7-replay.yml/badge.svg)](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7/actions/runs/47845982944)

## Start here

| Resource | Description |
| --- | --- |
| **[Read the paper (PDF)](paper/MAIN7_R208_preprint.pdf)** | Current R208 preprint |
| [Formal theorem](Main7A2/Lean1R143FinalCertified.lean) | Certified Lean endpoint |
| [Verification record](VERIFICATION.md) | Rebuild results and limitations |
| [Independent replay on GitHub Actions](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7/actions/runs/47845982944) | Frozen R162 verification run |
| [Historical drafts](paper/archive/) | Superseded manuscripts, kept for provenance |

## Main theorem

Let $G$ be a finite simple connected graph of maximum degree 7 that is not 7-edge-colourable, but becomes 7-edge-colourable upon deletion of any edge. Then

$$|E(G)|\geq 3|V(G)|+2.$$

Consequently, its average degree satisfies

$$\overline d(G)\geq 6+\frac{4}{|V(G)|}.$$

This establishes the maximum-degree-7 case of the Vizing average degree conjecture. The conjectured inequality $2|E(G)|\geq 6|V(G)|+3$ is equivalent to the displayed edge bound by parity. No claim is made for arbitrary maximum degree.

## Formal proof

The certified theorem is [`Main7A2.Lean1R143.main7_verified`](Main7A2/Lean1R143FinalCertified.lean). The public verification entry point is [`Verify.lean`](Verify.lean).

```lean
import Main7A2.Lean1R143FinalCertified

#check Main7A2.Lean1R143.main7_verified
#print axioms Main7A2.Lean1R143.main7_verified
```

The mathematical hypothesis is `Main7.SevenCritical G`, defined in [Main7/Critical.lean](Main7/Critical.lean).

## Verification

The frozen R162 development was independently rebuilt on a GitHub-hosted Ubuntu runner on 7 December 2026 (UTC).

| Check | Result |
| --- | --- |
| Frozen source integrity | 1,170 files verified |
| Rebuild from empty project cache | Passed |
| Lake build tasks (including dependencies) | 4,218 completed |
| Endpoint check with `--trust=0` | Passed |
| Transitive axioms | `propext`, `Classical.choice`, `Quot.sound` |
| `sorryAx` or additional axioms in endpoint | None |

[Verification run and logs](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7/actions/runs/47845982944) · [Frozen source revision](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7/tree/8660a31d52ecf92c244337e878777f5004c37004)

The rebuild reused upstream Mathlib caches, not project build artifacts. The axiom result applies to the certified endpoint and its transitive dependencies.

## Manuscript (preprint)

The current manuscript corresponding to the certified theorem is available here:

- [Full manuscript (PDF)](paper/MAIN7_R208_preprint.pdf)
- [Standalone LaTeX source](paper/MAIN7_R208_preprint.tex)
- [SHA-256 checksums](paper/SHA256SUMS.txt)

The manuscript has 149 pages: 54 pages of main text and 95 pages of technical appendices and references. The earlier [R92 manuscript](paper/archive/R92/) is retained as a historical draft and is superseded by this R208 manuscript.

**Preprint status:** This manuscript has not been externally refereed. Literature-based priority assessment remains pending. Formal verification checks the stated theorem in the Lean development; it does not by itself establish originality or replace mathematical peer review.

### AI Use Disclosure

ChatGPT (OpenAI) was used in the research and preparation of this manuscript, contributing to mathematical exploration, proof development, computational experiments, Lean formalization, and manuscript drafting and revision. The author takes responsibility for the accuracy and integrity of the final work.

## Reproduction

Install Git and [Elan](https://github.com/leanprover/elan), then run:

```sh
git clone https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7.git
cd Vizing-Average-Degree-Delta7
git checkout 8660a31d52ecf92c244337e878777f5004c37004
lake exe cache get
lake build +Main7A2.Lean1R143FinalCertified:olean
lake env lean --trust=0 Verify.lean
```

- Lean: `leanprover/lean4:v4.34.0-rc1`
- Mathlib: `3a2e014f23f1bd4a36997bfc2362fea92afd1571`
- Other dependency revisions: [lake-manifest.json](lake-manifest.json)

Use the specified build target rather than a bare `lake build`: the snapshot contains the project import closure of the certified endpoint. [SOURCE_SHA256.json](SOURCE_SHA256.json) records 1,167 project Lean modules and three dependency files; [BUILD_ORDER.txt](BUILD_ORDER.txt) records the import traversal order.

## Repository guide

| Path | Purpose |
| --- | --- |
| [paper/](paper/) | Current manuscript, source and checksums |
| [paper/archive/](paper/archive/) | Historical manuscript versions |
| [Main7/](Main7/) | Core Lean definitions and lemmas |
| [Main7A2/](Main7A2/) | Formal proof development and certified endpoint |
| [audit/](audit/) | Historical internal audit and replay records |
| [Verify.lean](Verify.lean) | Public verification entry point |
| [SOURCE_SHA256.json](SOURCE_SHA256.json), [BUILD_ORDER.txt](BUILD_ORDER.txt) | Frozen source integrity and build order |
| [CITATION.cff](CITATION.cff) | Citation metadata for the frozen formal proof |

The Lean module layout, dependency configuration, source manifest and workflow are intentionally retained at their original paths for reproducibility. The R92 manuscript directory was moved to the archive without changing its contents. The original layout remains available at [the pre-reorganization commit](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7/tree/251b3ee26bea2dcf18df6d408b4b0d0764265029).

## Software and manuscript licensing

Original Lean proof source and associated build tooling, to the extent of rights held by the author, are licensed under Apache-2.0. Manuscripts are excluded from this grant. The manuscript files are not covered by the Apache-2.0 license grant; see [NOTICE](NOTICE). Existing third-party licenses remain applicable.

For software citation metadata, see [CITATION.cff](CITATION.cff). For reproducibility, refer to the frozen revision and verification run linked above. Formal verification does not by itself establish originality or replace mathematical peer review.

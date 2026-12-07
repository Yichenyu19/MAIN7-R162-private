# MAIN7 — R162 private verification snapshot

**Status:** verified in the original Lean workspace; independent empty project-cache rebuild pending. Not a public release or peer-reviewed manuscript.

For every finite connected simple 7-edge-critical graph G, the theorem proves |E(G)| >= 3|V(G)| + 2.

## Certified entry

`Main7A2.Lean1R143.main7_verified` in `Main7A2/Lean1R143FinalCertified.lean`.

```lean
import Main7A2.Lean1R143FinalCertified
#check Main7A2.Lean1R143.main7_verified
#print axioms Main7A2.Lean1R143.main7_verified
```

Only mathematical premise: `Main7.SevenCritical G`. Expected transitive axioms: propext, Classical.choice, Quot.sound. No sorryAx.

## Reproduction

Pinned Lean: leanprover/lean4:v4.34.0-rc1.
Pinned mathlib: 3a2e014f23f1bd4a36997bfc2362fea92afd1571.
Other package revisions are in lake-manifest.json.

From a new copy of this directory with Elan, Git and the pinned dependencies available:

```sh
lake exe cache get
lake build +Main7A2.Lean1R143FinalCertified:olean
lake env lean Verify.lean
```

For an independent replay, start with no project .lake/build directory. Upstream mathlib caches may be reused if identified separately. Do not run a bare lake build: this snapshot intentionally contains only the transitive project import closure of the certified endpoint.

SOURCE_SHA256.json records hashes of 1,170 frozen files (1,167 project Lean modules and three dependency files). BUILD_ORDER.txt records the postorder of the import traversal. These are source closure checks, not evidence that a fresh build has finished. Verify.lean is a separate release-facing check.

## Scope and provenance

The original R92 manuscript is a historical baseline; the final formalization has alternative branches and requires manuscript synchronization. Authorship, citations, licensing and priority must be confirmed before public distribution. Preserve original proof source hashes while auditing. Do not add unrelated research, environment credentials, private chat logs or compiled caches to any remote repository.

# Six-vertex degree-monotone path saturation

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology.

[Original54.solution and Sat54.main](Lean/Sat54.lean) prove the two families. See the [list formulation](Lean/Sat54/Original.lean) and [equivalence](Lean/Sat54/Equivalence.lean).

From a fresh checkout with elan, Bash, Git and Python 3, run

```sh
(cd Lean && lake exe cache get)
bash tools/replay.sh
```

Use a clean local project build directory. Prebuilt dependencies are trusted. See Lean/.lake/build/types.log and kernel.log for the declaration audit and module replay. No external enumeration enters the proof.

Code and witness data are licensed under Apache-2.0. The license excludes the article and external dependencies. Bowen Zuo provided the ideas, decisions and methods. AI assisted with coding and related work.

## Article and scope

[Paper](paper/six.pdf) · [LaTeX](paper/six.tex) · [Verification record](evidence/run.json) · [Types and axioms](evidence/types.log)

For finite simple graphs, forbid a path of six distinct vertices with weakly increasing ambient degrees. Inserting any missing edge must produce such a path after both endpoint degrees change. Its edges may all be old. The minimum sizes are 15m + 6 at order 12m + 4 for m ≥ 1 and 15m + 12 at order 12m + 8 for m ≥ 0. The positive-defect argument excludes size 15m + 11 in the second class. See the paper for prior bounds, the bounded formula of He and the scope of the explicit evaluations.

Xiaojuan Luo is the corresponding author. The authors retain rights in the article. To typeset it, run pdfLaTeX three times on six.tex with the ae, AMS, geometry, booktabs, microtype and hyperref packages. The proof uses Lean 4.33.1 with the Mathlib commit and eight transitive packages specified in Lean/lake-manifest.json. Their respective licenses apply. No dependency source or binary is redistributed here.

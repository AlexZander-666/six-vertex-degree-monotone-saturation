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

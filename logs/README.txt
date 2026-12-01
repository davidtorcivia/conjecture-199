Logs cited in Section "The case of connectivity three" and Section "Reformulations and refuted
strengthenings" of the paper. Copied on 30 Nov 2026 from the session scratchpad, where the runs were made.

k3_sat/      SAT search for non-Hamiltonian graphs in the class H (3-connected, 1-tough, tree <= 5)
             with additional constraints (see the paper, Proposition lem:k3-lower).
             Program pbc22.py (CaDiCaL 1.5.3 via PySAT), lazy constraints from checker.c,
             one log per cube c_<bits>.log (bits = adjacency of the last vertex to the fixed
             independent set). Each log ends with "UNSAT n=.. after .. iterations".
             cubes17, cubes18_a5 : alpha = 5 branch, runcubes.sh (ISZ=5, ALPHAEQ=5, WH, WN, W3, C4)
             cubes17_ge6, cubes18_ge6, cubes19_ge6, cubes20_ge6 : alpha >= 6 branch,
                         runcubes2.sh with isz = 6 (WN, W3, C4)
             cubes14     : n = 14, flags not recorded.
             Cubes that end after 0 iterations are excluded by the static clauses (for example the
             symmetry-breaking order forces an isolated vertex). No proof certificates (DRAT) exist.
k3_checks/   degb4_run.log    run of verify_degbound4.c (Lemma lem:k3-deg)
             masks_run.log    run of verify_note62_masks.py (Proposition lem:k3-154)
             refuted_check.log run of refuted_check.py (statements (F1)-(F4), bowtie example)
             slack_exh.log    run of slack_exhaustive.c on all connected graphs, 2..9 vertices
             slack_exh10.log  the same on all connected graphs with 10 vertices

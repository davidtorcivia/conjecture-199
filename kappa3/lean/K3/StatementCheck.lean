import K3.Main

set_option pp.fullNames true in
#print WrittenOnTheWallII.GraphConjecture199.conjecture199_restricted

-- Check the complete type against the library-qualified conjecture statement
-- with precisely the additional connectivity-three hypothesis.
#check ( @WrittenOnTheWallII.GraphConjecture199.conjecture199_restricted :
  ∀ {V : Type _} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V), G.Connected →
    SimpleGraph.vertexConnectivity G = 3 →
    SimpleGraph.largestInducedTreeSize G - 2 ≤ SimpleGraph.vertexConnectivity G →
    ∃ a b : V, ∃ p : G.Walk a b, SimpleGraph.Walk.IsHamiltonian p )

-- Report the defining modules recorded in Lean's compiled environment.
run_cmd do
  let env ← Lean.getEnv
  for name in [``SimpleGraph.vertexConnectivity, ``SimpleGraph.largestInducedTreeSize,
      ``SimpleGraph.Walk.IsHamiltonian] do
    match env.getModuleIdxFor? name with
    | none => throwError "No imported defining module for {name}"
    | some idx => Lean.logInfo m!"{name}: {env.header.moduleNames[idx.toNat]!}"

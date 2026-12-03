/- Cover and separation results from the main paper (../../paper/).
The cover proof uses TutteTwoFactor and CoverCounting. No copied Lean proofs. -/
import K3.CoverCounting
namespace K3.Imported
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

-- paper/sec_cover.tex:132, proof of thm:pc. General kappa >= 3 is needed
-- to retain the full scope of thm:f-factor; the main proof uses the specialization below.
theorem path_cycles_cover (hc : G.Connected) (hk : 3 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ vertexConnectivity G + 2) : Nonempty (Cover G) := by
  exact CoverProof.cover_exists G hc hk ht

theorem path_cycles_cover_three (hc : G.Connected) (hk : vertexConnectivity G = 3)
    (ht : largestInducedTreeSize G ≤ 5) : Nonempty (Cover G) := by
  apply path_cycles_cover G hc <;> omega

-- paper/sec_tools.tex:55, lem:tools-sep. The distance is specified by its minimum property.
theorem separation (hc : G.Connected) (S T : Finset V)
    (hs : TreeOn G S) (ht : TreeOn G T) (ha : Anticomplete G S T)
    (ell : ℕ) (hd : ∃ x ∈ S, ∃ y ∈ T, G.dist x y = ell)
    (hm : ∀ x ∈ S, ∀ y ∈ T, ell ≤ G.dist x y) :
    (S.card + 1) / 2 + (T.card + 1) / 2 + ell - 1 ≤ largestInducedTreeSize G := by
  exact CoverProof.separation_bound G hc S T hs ht ha ell hd hm
end K3.Imported

/- Package axiom audit. -/
#print axioms K3.CoverProof.deltaStar_le_delta
#print axioms K3.CoverProof.factor_iff_gadget_matching
#print axioms K3.CoverProof.gadget_tutte_iff
#print axioms K3.CoverProof.twoFactor_iff
#print axioms K3.CoverProof.delta_even
#print axioms K3.CoverProof.plus_deficiency_nonneg
#print axioms K3.CoverProof.cover_of_plus_factor
#print axioms K3.CoverProof.separation_distance_ge_two
#print axioms K3.CoverProof.bridge_interior_notMem
#print axioms K3.CoverProof.bridge_no_edge_left
#print axioms K3.CoverProof.bridge_no_edge_right
#print axioms K3.CoverProof.distance_add_one_le_tree
#print axioms K3.CoverProof.separation_bound
#print axioms K3.CoverProof.counting_chain_bound
#print axioms K3.CoverProof.counting_bound_lt_twice
#print axioms K3.CoverProof.piece_counting_chain
#print axioms K3.CoverProof.piece_bound
#print axioms K3.CoverProof.minimal_star_barrier_exists
#print axioms K3.CoverProof.barrier_summand_nonneg
#print axioms K3.CoverProof.barrier_piece_lower
#print axioms K3.CoverProof.deltaStar_ge_neg_two
#print axioms K3.CoverProof.independent_neighbors_tree
#print axioms K3.CoverProof.independent_neighbors_bound
#print axioms K3.CoverProof.connectivity_le_degreeOutside
#print axioms K3.CoverProof.cover_local_bounds
#print axioms K3.CoverProof.cover_exists
#print axioms K3.Imported.path_cycles_cover
#print axioms K3.Imported.path_cycles_cover_three
#print axioms K3.Imported.separation
#print axioms K3.CoverProof.matching_of_involution
#print axioms K3.CoverProof.gadget_matching_of_factor
#print axioms K3.CoverProof.slot_partner
#print axioms K3.CoverProof.factor_of_gadget_matching
#print axioms K3.CoverProof.singleton_tree
#print axioms K3.CoverProof.component_cover
#print axioms K3.CoverProof.connected_subset_closed
#print axioms K3.CoverProof.components_partition
#print axioms K3.CoverProof.crossEdges_sum
#print axioms K3.CoverProof.crossEdges_symm
#print axioms K3.CoverProof.crossEdges_components
#print axioms K3.CoverProof.crossEdges_self_even
#print axioms K3.CoverProof.degreeOutside_sum
#print axioms K3.CoverProof.deltaStar_even
#print axioms K3.CoverProof.cycleList_of_walk
#print axioms K3.CoverProof.factor_component_cycle
#print axioms K3.CoverProof.list_eq_map_some
#print axioms K3.CoverProof.pathList_of_map_some
#print axioms K3.CoverProof.cycleList_of_map_some
#print axioms K3.CoverProof.tree_leaf_ne
#print axioms K3.CoverProof.tree_erase_leaf
#print axioms K3.CoverProof.parity_backbone
#print axioms K3.CoverProof.half_backbone

#print axioms K3.CoverProof.component_nonempty
#print axioms K3.CoverProof.components_card_le
#print axioms K3.CoverProof.components_of_connected
#print axioms K3.CoverProof.oddCount_le_residual_card
#print axioms K3.CoverProof.oddCount_le_one
#print axioms K3.CoverProof.delta_nonneg_of_neg_one_le
#print axioms K3.CoverProof.connectedOn_image_iff
#print axioms K3.CoverProof.components_image
#print axioms K3.CoverProof.degreeOutside_plus_insert_none
#print axioms K3.CoverProof.delta_plus_insert_none
#print axioms K3.CoverProof.plus_connectedOn
#print axioms K3.CoverProof.degreeOutside_plus_image
#print axioms K3.CoverProof.degreeOutside_plus_none
#print axioms K3.CoverProof.delta_plus_none_right
#print axioms K3.CoverProof.zero_degree_card_bound
#print axioms K3.CoverProof.delta_plus_none_neither
#print axioms K3.CoverProof.components_pieces
#print axioms K3.CoverProof.component_boundary_subset
#print axioms K3.CoverProof.connectivity_le_boundary
#print axioms K3.CoverProof.deltaStar_empty_right
#print axioms K3.CoverProof.barrier_piece_lower_empty

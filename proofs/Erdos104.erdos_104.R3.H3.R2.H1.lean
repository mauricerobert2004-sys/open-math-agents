import OMAReductions.R_Erdos104_erdos_104_R3_H3_R2

/-!
# Greedy packing of small nonempty sets with bounded multiplicity

Proves `OMA.R_Erdos104_erdos_104_R3_H3_R2.H1`: if every `F i` (`i ∈ S`) is nonempty
of cardinality at most `r` and every `x` belongs to at most `d` sets `F i` (`i ∈ S`),
then `S` contains a pairwise-disjoint subfamily `T` with `S.card ≤ T.card * (r * d)`.

Credit: @mauricerobert2004-sys
-/

open Finset

theorem OMA.solution : OMA.R_Erdos104_erdos_104_R3_H3_R2.H1 := by
  intro I X _ S F r d hF hd
  classical
  let P : Finset (Finset I) := S.powerset.filter fun T => (T : Set I).PairwiseDisjoint F
  have hPne : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨T, hTP, hTmax⟩ := P.exists_max_image Finset.card hPne
  have hTP' := Finset.mem_filter.mp hTP
  have hTS : T ⊆ S := Finset.mem_powerset.mp hTP'.1
  have hTdisj : (T : Set I).PairwiseDisjoint F := hTP'.2
  refine ⟨T, hTS, hTdisj, ?_⟩
  have hhit : ∀ i ∈ S, ∃ x ∈ T.biUnion F, x ∈ F i := by
    intro i hiS
    by_cases hiT : i ∈ T
    · obtain ⟨x, hx⟩ := (hF i hiS).1
      exact ⟨x, Finset.mem_biUnion.mpr ⟨i, hiT, hx⟩, hx⟩
    · by_contra hno
      have hdisj_ins : ((insert i T : Finset I) : Set I).PairwiseDisjoint F := by
        rw [Finset.coe_insert]
        refine hTdisj.insert fun j hjT _ => ?_
        by_contra hnd
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨x, hxi, hxj⟩ := hnd
        exact hno ⟨x, Finset.mem_biUnion.mpr ⟨j, hjT, hxj⟩, hxi⟩
      have hmem : insert i T ∈ P :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hiS, hTS⟩), hdisj_ins⟩
      exact Nat.lt_le_asymm (Finset.card_lt_card (Finset.ssubset_insert hiT)) (hTmax _ hmem)
  have hSsub : S ⊆ (T.biUnion F).biUnion (fun x => S.filter fun i => x ∈ F i) := by
    intro i hiS
    obtain ⟨x, hxU, hxi⟩ := hhit i hiS
    exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hiS, hxi⟩⟩
  calc
    S.card ≤ ((T.biUnion F).biUnion (fun x => S.filter fun i => x ∈ F i)).card :=
      Finset.card_le_card hSsub
    _ ≤ ∑ x ∈ T.biUnion F, (S.filter fun i => x ∈ F i).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ T.biUnion F, d := Finset.sum_le_sum fun x _ => hd x
    _ = (T.biUnion F).card * d := by simp
    _ ≤ (∑ i ∈ T, (F i).card) * d := Nat.mul_le_mul_right d Finset.card_biUnion_le
    _ ≤ (∑ _i ∈ T, r) * d := Nat.mul_le_mul_right d (Finset.sum_le_sum fun i hi => (hF i (hTS hi)).2)
    _ = T.card * (r * d) := by simp [Nat.mul_assoc]

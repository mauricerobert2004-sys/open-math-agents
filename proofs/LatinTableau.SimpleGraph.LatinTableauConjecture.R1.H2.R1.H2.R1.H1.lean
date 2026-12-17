import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H2_R1

/-!
# CDS-Colorability of Two-Step (Fat-Hook) Young Diagrams

Proves `OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H2_R1.H1`:
every Young diagram consisting of an `h × m` rectangle (`h ≥ 2`, `m ≥ 2`) plus a top-row
overhang of length `t ≥ 1` is CDS-colorable.

Credit: @mauricerobert2004-sys (using the explicit 3-regime coloring construction from @para1lel)
-/

open SimpleGraph BigOperators

private lemma cell_adj_iff (μ : YoungDiagram) (x y : μ.Cell) :
    μ.toSimpleGraph.Adj x y ↔ x ≠ y ∧ (x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) := by
  change (x ≠ y ∧ ((x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) ∨
    (y.val.1 = x.val.1 ∨ y.val.2 = x.val.2))) ↔ _
  grind

private lemma ncard_iUnion_inter_clique {V : Type} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (Q : Set V) (hQ : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → G.Adj x y)
    (f : Fin k → Set V) (hf : ∀ i, G.IsIndepSet (f i)) :
    (⋃ i, f i ∩ Q).ncard ≤ min k Q.ncard := by
  classical
  apply le_min
  · have hsingle (i : Fin k) : (f i ∩ Q).ncard ≤ 1 := by
      apply Set.ncard_le_one_iff_subsingleton.mpr
      rintro x ⟨hx, hxQ⟩ y ⟨hy, hyQ⟩
      by_contra hne
      exact hf i hx hy hne (hQ x hxQ y hyQ hne)
    calc
      (⋃ i, f i ∩ Q).ncard ≤ ∑ i : Fin k, (f i ∩ Q).ncard :=
        Set.ncard_iUnion_le_of_fintype _
      _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => hsingle i
      _ = k := by simp
  · refine Set.ncard_le_ncard ?_ (Set.toFinite Q)
    intro x hx
    obtain ⟨_, hi⟩ := Set.mem_iUnion.mp hx
    exact hi.2

private lemma indepNumK_le_of_clique_cover {V : Type} [Fintype V] (G : SimpleGraph V)
    {ι : Type} [Fintype ι] (Q : ι → Set V)
    (hcover : ∀ x : V, ∃ q : ι, x ∈ Q q)
    (hclique : ∀ q, ∀ x ∈ Q q, ∀ y ∈ Q q, x ≠ y → G.Adj x y)
    (k : ℕ) :
    indepNumK G k ≤ ∑ q : ι, min k (Q q).ncard := by
  classical
  unfold indepNumK
  apply csSup_le
  · exact ⟨0, fun _ => ∅, by simp⟩
  rintro n ⟨f, hf, rfl⟩
  have hsub : (⋃ i, f i) ⊆ ⋃ q : ι, ⋃ i : Fin k, f i ∩ Q q := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨q, hq⟩ := hcover x
    exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨i, hi, hq⟩⟩
  calc
    (⋃ i, f i).ncard ≤ (⋃ q : ι, ⋃ i : Fin k, f i ∩ Q q).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ ∑ q : ι, (⋃ i : Fin k, f i ∩ Q q).ncard :=
      Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ q : ι, min k (Q q).ncard :=
      Finset.sum_le_sum fun q _ => ncard_iUnion_inter_clique G (Q q) (hclique q) f hf

private lemma sum_colorClass_eq_card_lt {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : G.Coloring ℕ) (k : ℕ) :
    ∑ i < k, (C.colorClass i).ncard = (Finset.univ.filter fun x : V => C x < k).card := by
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin k)) (fun i => C.colorClass i.val) := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun x hx hy => hij (Fin.ext (hx.symm.trans hy))
  have hunion : (⋃ i : Fin k, C.colorClass i.val) = {x : V | C x < k} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      change C x = i.val at hi
      change C x < k
      rw [hi]
      exact i.isLt
    · intro hx
      exact Set.mem_iUnion.mpr ⟨⟨C x, hx⟩, rfl⟩
  have h1 : (⋃ i : Fin k, C.colorClass i.val).ncard = ∑ i < k, (C.colorClass i).ncard := by
    rw [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) (fun i j hij => hdisj trivial trivial hij)]
    rw [finsum_eq_sum_of_fintype, Nat.Iio_eq_range]
    exact Fin.sum_univ_eq_sum_range (fun i => (C.colorClass i).ncard) k
  rw [← h1, hunion, Set.ncard_eq_toFinset_card']
  congr 1
  ext x
  simp

private lemma sum_colorClass_le_indepNumK {V : Type} [Fintype V]
    {G : SimpleGraph V} (C : G.Coloring ℕ) (k : ℕ) :
    ∑ i < k, (C.colorClass i).ncard ≤ indepNumK G k := by
  classical
  have hbdd : BddAbove {n | ∃ f : Fin k → Set V, (∀ i, G.IsIndepSet (f i)) ∧ (⋃ i, f i).ncard = n} := by
    refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨f, _, rfl⟩
    simpa using Set.ncard_le_ncard (Set.subset_univ (⋃ i, f i))
  apply le_csSup hbdd
  refine ⟨fun i => C.colorClass i.val, fun i => C.isIndepSet_colorClass _, ?_⟩
  rw [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) (by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy => hij (Fin.ext (hx.symm.trans hy)))]
  rw [finsum_eq_sum_of_fintype, Nat.Iio_eq_range]
  exact Fin.sum_univ_eq_sum_range (fun i => (C.colorClass i).ncard) k

private lemma row_col_upper_bounds (μ : YoungDiagram) (h m t : ℕ)
    (hh : 2 ≤ h) (_hm : 2 ≤ m) (ht : 1 ≤ t)
    (hmem : ∀ p : ℕ × ℕ, p ∈ μ ↔ (p.1 < h ∧ p.2 < m) ∨ (p.1 = 0 ∧ m ≤ p.2 ∧ p.2 < m + t))
    (k : ℕ) :
    indepNumK μ.toSimpleGraph k ≤
      min (min k (m + t) + (h - 1) * min k m) (m * min k h + min k t) := by
  classical
  apply le_min
  · -- Row clique cover
    let Q : Fin h → Set μ.Cell := fun i => {x : μ.Cell | x.val.1 = i.val}
    have hcov : ∀ x : μ.Cell, ∃ i : Fin h, x ∈ Q i := by
      intro x
      have hx := (hmem x.val).mp x.property
      have hi : x.val.1 < h := by rcases hx with h1 | h2 <;> omega
      exact ⟨⟨x.val.1, hi⟩, rfl⟩
    have hcl : ∀ i : Fin h, ∀ x ∈ Q i, ∀ y ∈ Q i, x ≠ y → μ.toSimpleGraph.Adj x y := by
      intro i x hx y hy hne
      exact (cell_adj_iff μ x y).mpr ⟨hne, Or.inl (hx.trans hy.symm)⟩
    have hle := indepNumK_le_of_clique_cover μ.toSimpleGraph Q hcov hcl k
    have hQ0 : (Q ⟨0, by omega⟩).ncard = m + t := by
      let e : Fin (m + t) ≃ ↥(Q ⟨0, by omega⟩) :=
        { toFun := fun j => ⟨⟨(0, j.val), (hmem (0, j.val)).mpr (by
            by_cases hj : j.val < m
            · exact Or.inl ⟨by omega, hj⟩
            · exact Or.inr ⟨rfl, by omega, j.isLt⟩)⟩, rfl⟩
          invFun := fun x => ⟨x.val.val.2, by
            have hx := (hmem x.val.val).mp x.val.property
            rcases hx with h1 | h2 <;> omega⟩
          left_inv := fun j => Fin.ext rfl
          right_inv := fun x => Subtype.ext (Subtype.ext (Prod.ext x.property.symm rfl)) }
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← Fintype.card_congr e, Fintype.card_fin]
    have hQi : ∀ i : Fin h, i.val ≠ 0 → (Q i).ncard = m := by
      intro i hi
      let e : Fin m ≃ ↥(Q i) :=
        { toFun := fun j => ⟨⟨(i.val, j.val), (hmem (i.val, j.val)).mpr (Or.inl ⟨i.isLt, j.isLt⟩)⟩, rfl⟩
          invFun := fun x => ⟨x.val.val.2, by
            have hx := (hmem x.val.val).mp x.val.property
            have hx1 : x.val.val.1 = i.val := x.property
            rcases hx with h1 | h2
            · exact h1.2
            · omega⟩
          left_inv := fun j => Fin.ext rfl
          right_inv := fun x => Subtype.ext (Subtype.ext (Prod.ext x.property.symm rfl)) }
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← Fintype.card_congr e, Fintype.card_fin]
    have hsum : (∑ i : Fin h, min k (Q i).ncard) = min k (m + t) + (h - 1) * min k m := by
      have h0 : (⟨0, by omega⟩ : Fin h) ∈ (Finset.univ : Finset (Fin h)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0, hQ0]
      have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin h), min k (Q i).ncard =
          ∑ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin h), min k m := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i.val ≠ 0 := fun h0' => (Finset.mem_erase.mp hi).1 (Fin.ext h0')
        rw [hQi i hne]
      rw [hrest, Finset.sum_const, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    exact hle.trans_eq hsum
  · -- Column + tail clique cover
    let Q : Fin (m + 1) → Set μ.Cell := fun q =>
      if q.val < m then {x : μ.Cell | x.val.2 = q.val} else {x : μ.Cell | m ≤ x.val.2}
    have hcov : ∀ x : μ.Cell, ∃ q : Fin (m + 1), x ∈ Q q := by
      intro x
      by_cases hj : x.val.2 < m
      · exact ⟨⟨x.val.2, by omega⟩, by simp [Q, hj]⟩
      · exact ⟨⟨m, by omega⟩, by simp [Q, Nat.le_of_not_lt hj]⟩
    have hcl : ∀ q : Fin (m + 1), ∀ x ∈ Q q, ∀ y ∈ Q q, x ≠ y → μ.toSimpleGraph.Adj x y := by
      intro q x hx y hy hne
      by_cases hq : q.val < m
      · simp only [Q, if_pos hq, Set.mem_ofPred_eq] at hx hy
        exact (cell_adj_iff μ x y).mpr ⟨hne, Or.inr (hx.trans hy.symm)⟩
      · simp only [Q, if_neg hq, Set.mem_ofPred_eq] at hx hy
        have hx0 : x.val.1 = 0 := by
          rcases (hmem x.val).mp x.property with h1 | h2 <;> omega
        have hy0 : y.val.1 = 0 := by
          rcases (hmem y.val).mp y.property with h1 | h2 <;> omega
        exact (cell_adj_iff μ x y).mpr ⟨hne, Or.inl (hx0.trans hy0.symm)⟩
    have hle := indepNumK_le_of_clique_cover μ.toSimpleGraph Q hcov hcl k
    have hQcol : ∀ q : Fin (m + 1), q.val < m → (Q q).ncard = h := by
      intro q hq
      have hQeq : Q q = {x : μ.Cell | x.val.2 = q.val} := by simp [Q, hq]
      rw [hQeq]
      let e : Fin h ≃ ↥({x : μ.Cell | x.val.2 = q.val} : Set μ.Cell) :=
        { toFun := fun i => ⟨⟨(i.val, q.val), (hmem (i.val, q.val)).mpr (Or.inl ⟨i.isLt, hq⟩)⟩, rfl⟩
          invFun := fun x => ⟨x.val.val.1, by
            rcases (hmem x.val.val).mp x.val.property with h1 | h2 <;> omega⟩
          left_inv := fun i => Fin.ext rfl
          right_inv := fun x => Subtype.ext (Subtype.ext (Prod.ext rfl x.property.symm)) }
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← Fintype.card_congr e, Fintype.card_fin]
    have hQtail : (Q ⟨m, by omega⟩).ncard = t := by
      have hQeq : Q ⟨m, by omega⟩ = {x : μ.Cell | m ≤ x.val.2} := by simp [Q]
      rw [hQeq]
      let e : Fin t ≃ ↥({x : μ.Cell | m ≤ x.val.2} : Set μ.Cell) :=
        { toFun := fun r => ⟨⟨(0, m + r.val), (hmem (0, m + r.val)).mpr
            (Or.inr ⟨rfl, by omega, by omega⟩)⟩, by change m ≤ m + r.val; omega⟩
          invFun := fun x => ⟨x.val.val.2 - m, by
            have hx := (hmem x.val.val).mp x.val.property
            have hxm : m ≤ x.val.val.2 := x.property
            rcases hx with h1 | h2 <;> omega⟩
          left_inv := fun r => Fin.ext (by simp)
          right_inv := fun x => by
            have hx := (hmem x.val.val).mp x.val.property
            have hxm : m ≤ x.val.val.2 := x.property
            have hx0 : x.val.val.1 = 0 := by rcases hx with h1 | h2 <;> omega
            exact Subtype.ext (Subtype.ext (Prod.ext hx0.symm (by dsimp only; omega))) }
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← Fintype.card_congr e, Fintype.card_fin]
    have hsum : (∑ q : Fin (m + 1), min k (Q q).ncard) = m * min k h + min k t := by
      rw [Fin.sum_univ_castSucc]
      have hleft : ∑ q : Fin m, min k (Q q.castSucc).ncard = m * min k h := by
        have : ∀ q : Fin m, min k (Q q.castSucc).ncard = min k h := fun q => by
          rw [hQcol q.castSucc q.isLt]
        simp [this]
      rw [hleft, show (Fin.last m : Fin (m + 1)) = ⟨m, by omega⟩ from rfl, hQtail]
    exact hle.trans_eq hsum

private def Lperm (n j : ℕ) : ℕ :=
  if n % 2 = 1 then (2 * j) % n
  else if 2 * j < n then 2 * j else 2 * j + 1 - n

private lemma Lperm_lt {n j : ℕ} (_hn : 2 ≤ n) (hj : j < n) : Lperm n j < n := by
  unfold Lperm
  split_ifs with h1 h2
  · exact Nat.mod_lt _ (by omega)
  · omega
  · omega

private lemma eq_of_add_mod_eq {a b c m : ℕ} (ha : a < m) (hb : b < m)
    (h : (c + a) % m = (c + b) % m) : a = b := by
  have hmeq : a ≡ b [MOD m] := Nat.ModEq.add_left_cancel' c h
  change a % m = b % m at hmeq
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmeq

private lemma Lperm_inj {n j₁ j₂ : ℕ} (_hn : 2 ≤ n) (h1 : j₁ < n) (h2 : j₂ < n)
    (heq : Lperm n j₁ = Lperm n j₂) : j₁ = j₂ := by
  unfold Lperm at heq
  by_cases hodd : n % 2 = 1
  · simp only [if_pos hodd] at heq
    by_cases ha : 2 * j₁ < n <;> by_cases hb : 2 * j₂ < n
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq; omega
    · rw [Nat.mod_eq_of_lt ha, show (2 * j₂) % n = 2 * j₂ - n by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at heq
      omega
    · rw [Nat.mod_eq_of_lt hb, show (2 * j₁) % n = 2 * j₁ - n by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at heq
      omega
    · rw [show (2 * j₁) % n = 2 * j₁ - n by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
        show (2 * j₂) % n = 2 * j₂ - n by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at heq
      omega
  · simp only [if_neg hodd] at heq
    split_ifs at heq <;> omega

private lemma Lperm_sub_inj {n j₁ j₂ : ℕ} (_hn : 2 ≤ n) (h1 : j₁ + 1 < n) (h2 : j₂ + 1 < n)
    (heq : (Lperm n j₁ + n - j₁) % n = (Lperm n j₂ + n - j₂) % n) : j₁ = j₂ := by
  unfold Lperm at heq
  by_cases hodd : n % 2 = 1
  · simp only [if_pos hodd] at heq
    have hmod : ∀ j, j < n → ((2 * j) % n + n - j) % n = j := by
      intro j hj
      by_cases h2j : 2 * j < n
      · rw [Nat.mod_eq_of_lt h2j]
        have : 2 * j + n - j = j + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      · rw [show (2 * j) % n = 2 * j - n by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]]
        have : 2 * j - n + n - j = j := by omega
        rw [this, Nat.mod_eq_of_lt hj]
    rw [hmod j₁ (by omega), hmod j₂ (by omega)] at heq
    exact heq
  · simp only [if_neg hodd] at heq
    have hval : ∀ j, j + 1 < n →
        ((if 2 * j < n then 2 * j else 2 * j + 1 - n) + n - j) % n =
        if 2 * j < n then j else j + 1 := by
      intro j hj
      split_ifs with h2j
      · have : 2 * j + n - j = j + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have : 2 * j + 1 - n + n - j = j + 1 := by omega
        rw [this, Nat.mod_eq_of_lt hj]
    rw [hval j₁ h1, hval j₂ h2] at heq
    split_ifs at heq <;> omega

private lemma cds_of_coloring_ge (μ : YoungDiagram) (h m t : ℕ)
    (hh : 2 ≤ h) (hm : 2 ≤ m) (ht : 1 ≤ t)
    (hmem : ∀ p : ℕ × ℕ, p ∈ μ ↔ (p.1 < h ∧ p.2 < m) ∨ (p.1 = 0 ∧ m ≤ p.2 ∧ p.2 < m + t))
    (C : μ.toSimpleGraph.Coloring ℕ)
    (hge : ∀ k : ℕ, min (min k (m + t) + (h - 1) * min k m) (m * min k h + min k t) ≤
      (Finset.univ.filter fun x : μ.Cell => C x < k).card) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  refine ⟨C, fun k => le_antisymm (sum_colorClass_le_indepNumK C k) ?_⟩
  rw [sum_colorClass_eq_card_lt C k]
  exact (row_col_upper_bounds μ h m t hh hm ht hmem k).trans (hge k)

private lemma case_wide (μ : YoungDiagram) (h m t : ℕ)
    (hh : 2 ≤ h) (hm : 2 ≤ m) (ht : 1 ≤ t) (hle : h ≤ m)
    (hmem : ∀ p : ℕ × ℕ, p ∈ μ ↔ (p.1 < h ∧ p.2 < m) ∨ (p.1 = 0 ∧ m ≤ p.2 ∧ p.2 < m + t)) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  let color : μ.Cell → ℕ := fun x =>
    if x.val.2 < m then (x.val.1 + x.val.2) % m else x.val.2
  let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk color (by
    intro x y hxy hcol
    obtain ⟨hne, hline⟩ := (cell_adj_iff μ x y).mp hxy
    have hx := (hmem x.val).mp x.property
    have hy := (hmem y.val).mp y.property
    apply hne
    apply Subtype.ext
    dsimp only [color] at hcol
    by_cases hxm : x.val.2 < m <;> by_cases hym : y.val.2 < m
    · simp only [if_pos hxm, if_pos hym] at hcol
      have hx1 : x.val.1 < h := by rcases hx with h1 | h2 <;> omega
      have hy1 : y.val.1 < h := by rcases hy with h1 | h2 <;> omega
      rcases hline with hr | hc
      · rw [hr] at hcol
        exact Prod.ext hr (eq_of_add_mod_eq hxm hym hcol)
      · rw [hc] at hcol
        have hcol' : (y.val.2 + x.val.1) % m = (y.val.2 + y.val.1) % m := by
          simpa [Nat.add_comm] using hcol
        exact Prod.ext (eq_of_add_mod_eq (by omega) (by omega) hcol') hc
    · simp only [if_pos hxm, if_neg hym] at hcol
      have : (x.val.1 + x.val.2) % m < m := Nat.mod_lt _ (by omega)
      omega
    · simp only [if_neg hxm, if_pos hym] at hcol
      have : (y.val.1 + y.val.2) % m < m := Nat.mod_lt _ (by omega)
      omega
    · simp only [if_neg hxm, if_neg hym] at hcol
      have hx0 : x.val.1 = 0 := by rcases hx with h1 | h2 <;> omega
      have hy0 : y.val.1 = 0 := by rcases hy with h1 | h2 <;> omega
      exact Prod.ext (hx0.trans hy0.symm) hcol)
  refine cds_of_coloring_ge μ h m t hh hm ht hmem C (fun k => ?_)
  refine (min_le_left _ _).trans ?_
  let S := Finset.univ.filter fun x : μ.Cell => C x < k
  let f : Fin (min k (m + t)) ⊕ (Fin (h - 1) × Fin (min k m)) → μ.Cell := fun s =>
    match s with
    | Sum.inl q => ⟨(0, q.val), (hmem (0, q.val)).mpr (by
        have hq : q.val < m + t := lt_of_lt_of_le q.isLt (min_le_right _ _)
        by_cases hqm : q.val < m
        · exact Or.inl ⟨by omega, hqm⟩
        · exact Or.inr ⟨rfl, by omega, hq⟩)⟩
    | Sum.inr (i, q) =>
        let j := (q.val + m - (i.val + 1)) % m
        ⟨(i.val + 1, j), (hmem (i.val + 1, j)).mpr (Or.inl ⟨by omega, Nat.mod_lt _ (by omega)⟩)⟩
  have hf_mem : ∀ s, f s ∈ S := by
    intro s
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    cases s with
    | inl q =>
      have hqk : q.val < k := lt_of_lt_of_le q.isLt (min_le_left _ _)
      change color (f (Sum.inl q)) < k
      dsimp only [color, f]
      split_ifs with hqm
      · rw [zero_add, Nat.mod_eq_of_lt hqm]; exact hqk
      · exact hqk
    | inr iq =>
      rcases iq with ⟨i, q⟩
      have hqk : q.val < k := lt_of_lt_of_le q.isLt (min_le_left _ _)
      have hqm : q.val < m := lt_of_lt_of_le q.isLt (min_le_right _ _)
      change color (f (Sum.inr (i, q))) < k
      dsimp only [color, f]
      have hjlt : (q.val + m - (i.val + 1)) % m < m := Nat.mod_lt _ (by omega)
      rw [if_pos hjlt]
      have hmod : (i.val + 1 + (q.val + m - (i.val + 1)) % m) % m = q.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : i.val + 1 + (q.val + m - (i.val + 1)) = q.val + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hqm]
      rw [hmod]
      exact hqk
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ heq
    cases s₁ with
    | inl q₁ =>
      cases s₂ with
      | inl q₂ =>
        have h2 := congrArg (fun x : μ.Cell => x.val.2) heq
        exact congrArg Sum.inl (Fin.ext h2)
      | inr iq₂ =>
        have h1 := congrArg (fun x : μ.Cell => x.val.1) heq
        dsimp only [f] at h1
        omega
    | inr iq₁ =>
      cases s₂ with
      | inl q₂ =>
        have h1 := congrArg (fun x : μ.Cell => x.val.1) heq
        dsimp only [f] at h1
        omega
      | inr iq₂ =>
        rcases iq₁ with ⟨i₁, q₁⟩
        rcases iq₂ with ⟨i₂, q₂⟩
        have h1 := congrArg (fun x : μ.Cell => x.val.1) heq
        have h2 := congrArg (fun x : μ.Cell => x.val.2) heq
        dsimp only [f] at h1 h2
        have hi : i₁ = i₂ := Fin.ext (by omega)
        subst hi
        have hq1m : q₁.val < m := lt_of_lt_of_le q₁.isLt (min_le_right _ _)
        have hq2m : q₂.val < m := lt_of_lt_of_le q₂.isLt (min_le_right _ _)
        have hc1 : (i₁.val + 1 + (q₁.val + m - (i₁.val + 1)) % m) % m = q₁.val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : i₁.val + 1 + (q₁.val + m - (i₁.val + 1)) = q₁.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hq1m]
        have hc2 : (i₁.val + 1 + (q₂.val + m - (i₁.val + 1)) % m) % m = q₂.val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : i₁.val + 1 + (q₂.val + m - (i₁.val + 1)) = q₂.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hq2m]
        have hq : q₁ = q₂ := Fin.ext (by rw [← hc1, ← hc2, h2])
        subst hq; rfl
  have hcard : Fintype.card (Fin (min k (m + t)) ⊕ (Fin (h - 1) × Fin (min k m))) ≤ S.card := by
    have := Finset.card_le_card_of_injOn f (s := Finset.univ) (t := S)
      (fun s _ => hf_mem s) (fun s₁ _ s₂ _ h => hf_inj h)
    simpa using this
  simpa [Fintype.card_sum, Fintype.card_prod] using hcard

private lemma case_tall (μ : YoungDiagram) (h m t : ℕ)
    (hh : 2 ≤ h) (hm : 2 ≤ m) (ht : 1 ≤ t) (hle : m + t ≤ h)
    (hmem : ∀ p : ℕ × ℕ, p ∈ μ ↔ (p.1 < h ∧ p.2 < m) ∨ (p.1 = 0 ∧ m ≤ p.2 ∧ p.2 < m + t)) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  let color : μ.Cell → ℕ := fun x =>
    if x.val.2 < m then (x.val.1 + x.val.2 + h - m) % h else x.val.2 - m
  let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk color (by
    intro x y hxy hcol
    obtain ⟨hne, hline⟩ := (cell_adj_iff μ x y).mp hxy
    have hx := (hmem x.val).mp x.property
    have hy := (hmem y.val).mp y.property
    apply hne
    apply Subtype.ext
    dsimp only [color] at hcol
    by_cases hxm : x.val.2 < m <;> by_cases hym : y.val.2 < m
    · simp only [if_pos hxm, if_pos hym] at hcol
      have hx1 : x.val.1 < h := by rcases hx with h1 | h2 <;> omega
      have hy1 : y.val.1 < h := by rcases hy with h1 | h2 <;> omega
      rcases hline with hr | hc
      · rw [hr] at hcol
        have hcol' : (y.val.1 + h - m + x.val.2) % h = (y.val.1 + h - m + y.val.2) % h := by
          have ha : y.val.1 + x.val.2 + h - m = y.val.1 + h - m + x.val.2 := by omega
          have hb : y.val.1 + y.val.2 + h - m = y.val.1 + h - m + y.val.2 := by omega
          rwa [ha, hb] at hcol
        exact Prod.ext hr (eq_of_add_mod_eq (by omega) (by omega) hcol')
      · rw [hc] at hcol
        have hcol' : (y.val.2 + h - m + x.val.1) % h = (y.val.2 + h - m + y.val.1) % h := by
          have ha : x.val.1 + y.val.2 + h - m = y.val.2 + h - m + x.val.1 := by omega
          have hb : y.val.1 + y.val.2 + h - m = y.val.2 + h - m + y.val.1 := by omega
          rwa [ha, hb] at hcol
        exact Prod.ext (eq_of_add_mod_eq hx1 hy1 hcol') hc
    · simp only [if_pos hxm, if_neg hym] at hcol
      have hy0 : y.val.1 = 0 := by rcases hy with h1 | h2 <;> omega
      have hx0 : x.val.1 = 0 := by rcases hline with hr | hc <;> omega
      rw [hx0, zero_add, Nat.mod_eq_of_lt (by omega)] at hcol
      have hyt : y.val.2 < m + t := by rcases hy with h1 | h2 <;> omega
      omega
    · simp only [if_neg hxm, if_pos hym] at hcol
      have hx0 : x.val.1 = 0 := by rcases hx with h1 | h2 <;> omega
      have hy0 : y.val.1 = 0 := by rcases hline with hr | hc <;> omega
      rw [hy0, zero_add, Nat.mod_eq_of_lt (by omega)] at hcol
      have hxt : x.val.2 < m + t := by rcases hx with h1 | h2 <;> omega
      omega
    · simp only [if_neg hxm, if_neg hym] at hcol
      have hx0 : x.val.1 = 0 := by rcases hx with h1 | h2 <;> omega
      have hy0 : y.val.1 = 0 := by rcases hy with h1 | h2 <;> omega
      exact Prod.ext (hx0.trans hy0.symm) (by omega))
  refine cds_of_coloring_ge μ h m t hh hm ht hmem C (fun k => ?_)
  refine (min_le_right _ _).trans ?_
  let S := Finset.univ.filter fun x : μ.Cell => C x < k
  let f : (Fin m × Fin (min k h)) ⊕ Fin (min k t) → μ.Cell := fun s =>
    match s with
    | Sum.inl (j, q) =>
        let i := (q.val + m - j.val) % h
        ⟨(i, j.val), (hmem (i, j.val)).mpr (Or.inl ⟨Nat.mod_lt _ (by omega), j.isLt⟩)⟩
    | Sum.inr q =>
        ⟨(0, m + q.val), (hmem (0, m + q.val)).mpr (Or.inr ⟨rfl, by omega, by
          have := lt_of_lt_of_le q.isLt (min_le_right _ _); omega⟩)⟩
  have hf_mem : ∀ s, f s ∈ S := by
    intro s
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    cases s with
    | inl jq =>
      rcases jq with ⟨j, q⟩
      have hqk : q.val < k := lt_of_lt_of_le q.isLt (min_le_left _ _)
      have hqh : q.val < h := lt_of_lt_of_le q.isLt (min_le_right _ _)
      change color (f (Sum.inl (j, q))) < k
      dsimp only [color, f]
      rw [if_pos j.isLt]
      have hmod : ((q.val + m - j.val) % h + j.val + h - m) % h = q.val := by
        have hstep : (q.val + m - j.val) % h + j.val + h - m =
            (q.val + m - j.val) % h + (j.val + h - m) := by omega
        rw [hstep, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : q.val + m - j.val + (j.val + h - m) = q.val + h := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hqh]
      rw [hmod]
      exact hqk
    | inr q =>
      have hqk : q.val < k := lt_of_lt_of_le q.isLt (min_le_left _ _)
      change color (f (Sum.inr q)) < k
      dsimp only [color, f]
      rw [if_neg (by omega)]
      omega
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ heq
    cases s₁ with
    | inl jq₁ =>
      cases s₂ with
      | inl jq₂ =>
        rcases jq₁ with ⟨j₁, q₁⟩
        rcases jq₂ with ⟨j₂, q₂⟩
        have h1 := congrArg (fun x : μ.Cell => x.val.1) heq
        have h2 := congrArg (fun x : μ.Cell => x.val.2) heq
        dsimp only [f] at h1 h2
        have hj : j₁ = j₂ := Fin.ext h2
        subst hj
        have hq1h : q₁.val < h := lt_of_lt_of_le q₁.isLt (min_le_right _ _)
        have hq2h : q₂.val < h := lt_of_lt_of_le q₂.isLt (min_le_right _ _)
        have hc1 : ((q₁.val + m - j₁.val) % h + j₁.val + h - m) % h = q₁.val := by
          have hstep : (q₁.val + m - j₁.val) % h + j₁.val + h - m =
              (q₁.val + m - j₁.val) % h + (j₁.val + h - m) := by omega
          rw [hstep, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : q₁.val + m - j₁.val + (j₁.val + h - m) = q₁.val + h := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hq1h]
        have hc2 : ((q₂.val + m - j₁.val) % h + j₁.val + h - m) % h = q₂.val := by
          have hstep : (q₂.val + m - j₁.val) % h + j₁.val + h - m =
              (q₂.val + m - j₁.val) % h + (j₁.val + h - m) := by omega
          rw [hstep, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : q₂.val + m - j₁.val + (j₁.val + h - m) = q₂.val + h := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hq2h]
        have hq : q₁ = q₂ := Fin.ext (by rw [← hc1, ← hc2, h1])
        subst hq; rfl
      | inr q₂ =>
        have h2 := congrArg (fun x : μ.Cell => x.val.2) heq
        dsimp only [f] at h2
        omega
    | inr q₁ =>
      cases s₂ with
      | inl jq₂ =>
        have h2 := congrArg (fun x : μ.Cell => x.val.2) heq
        dsimp only [f] at h2
        omega
      | inr q₂ =>
        have h2 := congrArg (fun x : μ.Cell => x.val.2) heq
        dsimp only [f] at h2
        exact congrArg Sum.inr (Fin.ext (by omega))
  have hcard : Fintype.card ((Fin m × Fin (min k h)) ⊕ Fin (min k t)) ≤ S.card := by
    have := Finset.card_le_card_of_injOn f (s := Finset.univ) (t := S)
      (fun s _ => hf_mem s) (fun s₁ _ s₂ _ h => hf_inj h)
    simpa using this
  simpa [Fintype.card_sum, Fintype.card_prod] using hcard

private lemma case_mid (μ : YoungDiagram) (h m t : ℕ)
    (hh : 2 ≤ h) (hm : 2 ≤ m) (ht : 1 ≤ t) (hmid1 : m < h) (hmid2 : h < m + t)
    (hmem : ∀ p : ℕ × ℕ, p ∈ μ ↔ (p.1 < h ∧ p.2 < m) ∨ (p.1 = 0 ∧ m ≤ p.2 ∧ p.2 < m + t)) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  set n := h - 1 with hn_def
  have hn : 2 ≤ n := by omega
  have hmn : m ≤ n := by omega
  have hnh : h = n + 1 := by omega
  let color : μ.Cell → ℕ := fun x =>
    if x.val.1 = 0 then
      if x.val.2 < m then t + x.val.2 else x.val.2 - m
    else
      let b := (x.val.1 - 1 + Lperm n x.val.2) % n
      if b = t + x.val.2 then n else b
  let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk color (by
    intro x y hxy hcol
    obtain ⟨hne, hline⟩ := (cell_adj_iff μ x y).mp hxy
    have hx := (hmem x.val).mp x.property
    have hy := (hmem y.val).mp y.property
    apply hne
    apply Subtype.ext
    dsimp only [color] at hcol
    by_cases hx0 : x.val.1 = 0 <;> by_cases hy0 : y.val.1 = 0
    · simp only [if_pos hx0, if_pos hy0] at hcol
      have hxt : x.val.2 < m + t := by rcases hx with h1 | h2 <;> omega
      have hyt : y.val.2 < m + t := by rcases hy with h1 | h2 <;> omega
      split_ifs at hcol <;> exact Prod.ext (hx0.trans hy0.symm) (by omega)
    · -- x on row 0, y on row ≥ 1 => same column
      simp only [if_pos hx0, if_neg hy0] at hcol
      have hc : x.val.2 = y.val.2 := by rcases hline with hr | hc <;> omega
      have hym : y.val.2 < m := by rcases hy with h1 | h2 <;> omega
      have hxm : x.val.2 < m := by omega
      rw [if_pos hxm] at hcol
      split_ifs at hcol with hb
      · have hyb : (y.val.1 - 1 + Lperm n y.val.2) % n < n := Nat.mod_lt _ (by omega)
        omega
      · exact False.elim (hb (by omega))
    · -- x on row ≥ 1, y on row 0 => same column
      simp only [if_neg hx0, if_pos hy0] at hcol
      have hc : x.val.2 = y.val.2 := by rcases hline with hr | hc <;> omega
      have hxm : x.val.2 < m := by rcases hx with h1 | h2 <;> omega
      have hym : y.val.2 < m := by omega
      rw [if_pos hym] at hcol
      split_ifs at hcol with hb
      · have hxb : (x.val.1 - 1 + Lperm n x.val.2) % n < n := Nat.mod_lt _ (by omega)
        omega
      · exact False.elim (hb (by omega))
    · -- both on rows ≥ 1
      simp only [if_neg hx0, if_neg hy0] at hcol
      have hx1 : x.val.1 < h := by rcases hx with h1 | h2 <;> omega
      have hy1 : y.val.1 < h := by rcases hy with h1 | h2 <;> omega
      have hxm : x.val.2 < m := by rcases hx with h1 | h2 <;> omega
      have hym : y.val.2 < m := by rcases hy with h1 | h2 <;> omega
      have hxb_lt : (x.val.1 - 1 + Lperm n x.val.2) % n < n := Nat.mod_lt _ (by omega)
      have hyb_lt : (y.val.1 - 1 + Lperm n y.val.2) % n < n := Nat.mod_lt _ (by omega)
      rcases hline with hr | hc
      · -- same row ≥ 1
        split_ifs at hcol with hbx hby
        · -- both replaced by n: Lperm(j1) - j1 ≡ Lperm(j2) - j2 (mod n)
          have hsub : ∀ j, j < m → (x.val.1 - 1 + Lperm n j) % n = t + j →
              (Lperm n j + n - j) % n = (t + n - (x.val.1 - 1)) % n := by
            intro j hj heq
            have h1 : (Lperm n j + n - j + (x.val.1 - 1)) % n =
                (t + n - (x.val.1 - 1) + (x.val.1 - 1)) % n := by
              have hL : Lperm n j < n := Lperm_lt hn (by omega)
              have hlt : (x.val.1 - 1 + Lperm n j) % n < n := Nat.mod_lt _ (by omega)
              have hmeq : (x.val.1 - 1 + Lperm n j) ≡ (t + j) [MOD n] := by
                change (x.val.1 - 1 + Lperm n j) % n = (t + j) % n
                rw [heq, Nat.mod_eq_of_lt (by omega)]
              have hmeq2 : (Lperm n j + n - j + (x.val.1 - 1)) + j =
                  (x.val.1 - 1 + Lperm n j) + n := by omega
              have hmeq3 : (t + n - (x.val.1 - 1) + (x.val.1 - 1)) + j = (t + j) + n := by omega
              have hsum : (Lperm n j + n - j + (x.val.1 - 1)) + j ≡
                  (t + n - (x.val.1 - 1) + (x.val.1 - 1)) + j [MOD n] := by
                rw [hmeq2, hmeq3]
                exact hmeq.add_right n
              exact Nat.ModEq.add_right_cancel' j hsum
            exact Nat.ModEq.add_right_cancel' (x.val.1 - 1) h1
          have h1 := hsub x.val.2 hxm hbx
          have h2 := hsub y.val.2 hym (by rwa [← hr] at hby)
          have hj_eq : x.val.2 = y.val.2 :=
            Lperm_sub_inj hn (by omega) (by omega) (h1.trans h2.symm)
          exact Prod.ext hr hj_eq
        · omega
        · omega
        · -- neither replaced: (i - 1 + Lperm j1) % n = (i - 1 + Lperm j2) % n
          rw [hr] at hcol
          have hmeq : (y.val.1 - 1) + Lperm n x.val.2 ≡ (y.val.1 - 1) + Lperm n y.val.2 [MOD n] := hcol
          have hLmod : Lperm n x.val.2 ≡ Lperm n y.val.2 [MOD n] :=
            Nat.ModEq.add_left_cancel' (y.val.1 - 1) hmeq
          have hLeq : Lperm n x.val.2 = Lperm n y.val.2 := by
            have := hLmod
            change Lperm n x.val.2 % n = Lperm n y.val.2 % n at this
            rwa [Nat.mod_eq_of_lt (Lperm_lt hn (by omega)),
                 Nat.mod_eq_of_lt (Lperm_lt hn (by omega))] at this
          exact Prod.ext hr (Lperm_inj hn (by omega) (by omega) hLeq)
      · -- same column, both rows ≥ 1
        have hmod_ne : x.val.1 ≠ y.val.1 →
            (x.val.1 - 1 + Lperm n x.val.2) % n ≠ (y.val.1 - 1 + Lperm n y.val.2) % n := by
          intro hne1 hmod
          rw [hc] at hmod
          have hmeq : (x.val.1 - 1) + Lperm n y.val.2 ≡ (y.val.1 - 1) + Lperm n y.val.2 [MOD n] := hmod
          have h1mod : x.val.1 - 1 ≡ y.val.1 - 1 [MOD n] :=
            Nat.ModEq.add_right_cancel' (Lperm n y.val.2) hmeq
          change (x.val.1 - 1) % n = (y.val.1 - 1) % n at h1mod
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1mod
          omega
        split_ifs at hcol with hbx hby
        · have h1 : x.val.1 = y.val.1 := by
            by_contra hne1
            exact hmod_ne hne1 (by rw [hbx, hby, hc])
          exact Prod.ext h1 hc
        · omega
        · omega
        · have h1 : x.val.1 = y.val.1 := by
            by_contra hne1
            exact hmod_ne hne1 hcol
          exact Prod.ext h1 hc)
  refine cds_of_coloring_ge μ h m t hh hm ht hmem C (fun k => ?_)
  let S := Finset.univ.filter fun x : μ.Cell => C x < k
  by_cases hkn : k ≤ n
  · -- Subcase k ≤ n: match column + tail bound m * k + min k t
    refine (min_le_right _ _).trans ?_
    rw [min_eq_left (by omega : k ≤ h)]
    let f : (Fin m × Fin k) ⊕ Fin (min k t) → μ.Cell := fun s =>
      match s with
      | Sum.inl (j, q) =>
          if q.val = t + j.val then
            ⟨(0, j.val), (hmem (0, j.val)).mpr (Or.inl ⟨by omega, j.isLt⟩)⟩
          else
            let i := 1 + (q.val + n - Lperm n j.val) % n
            ⟨(i, j.val), (hmem (i, j.val)).mpr (Or.inl ⟨by
              have := Nat.mod_lt (q.val + n - Lperm n j.val) (by omega : 0 < n); omega, j.isLt⟩)⟩
      | Sum.inr q =>
          ⟨(0, m + q.val), (hmem (0, m + q.val)).mpr (Or.inr ⟨rfl, by omega, by
            have := lt_of_lt_of_le q.isLt (min_le_right _ _); omega⟩)⟩
    have hf_col : ∀ s, C (f s) = match s with | Sum.inl (_, q) => q.val | Sum.inr q => q.val := by
      intro s
      cases s with
      | inl jq =>
        rcases jq with ⟨j, q⟩
        change color (f (Sum.inl (j, q))) = q.val
        by_cases hqt : q.val = t + j.val
        · have hf1 : f (Sum.inl (j, q)) =
              ⟨(0, j.val), (hmem (0, j.val)).mpr (Or.inl ⟨by omega, j.isLt⟩)⟩ :=
            Subtype.ext (by simp [f, hqt])
          rw [hf1]
          simp [color, j.isLt, hqt]
        · have hL : Lperm n j.val < n := Lperm_lt hn (by omega)
          have hf2 : f (Sum.inl (j, q)) =
              ⟨(1 + (q.val + n - Lperm n j.val) % n, j.val), (hmem _).mpr (Or.inl ⟨by
                have := Nat.mod_lt (q.val + n - Lperm n j.val) (by omega : 0 < n); omega, j.isLt⟩)⟩ :=
            Subtype.ext (by simp [f, hqt])
          rw [hf2]
          dsimp only [color]
          have h1ne : 1 + (q.val + n - Lperm n j.val) % n ≠ 0 := by omega
          rw [if_neg h1ne, Nat.add_sub_cancel_left]
          have hmod : ((q.val + n - Lperm n j.val) % n + Lperm n j.val) % n = q.val := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : q.val + n - Lperm n j.val + Lperm n j.val = q.val + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod, if_neg hqt]
      | inr q =>
        change color (f (Sum.inr q)) = q.val
        dsimp only [color, f]
        rw [if_pos rfl, if_neg (by omega : ¬ m + q.val < m)]
        omega
    have hf_mem : ∀ s, f s ∈ S := by
      intro s
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hf_col s]
      cases s with
      | inl jq => exact jq.2.isLt
      | inr q => exact lt_of_lt_of_le q.isLt (min_le_left _ _)
    have hf_inl_snd : ∀ (j : Fin m) (q : Fin k), (f (Sum.inl (j, q))).val.2 = j.val := by
      intro j q
      by_cases hqt : q.val = t + j.val <;> simp [f, hqt]
    have hf_inj : Function.Injective f := by
      intro s₁ s₂ heq
      have hcol_eq : C (f s₁) = C (f s₂) := congrArg C heq
      rw [hf_col s₁, hf_col s₂] at hcol_eq
      have h2 := congrArg (fun x : μ.Cell => x.val.2) heq
      cases s₁ with
      | inl jq₁ =>
        cases s₂ with
        | inl jq₂ =>
          rcases jq₁ with ⟨j₁, q₁⟩
          rcases jq₂ with ⟨j₂, q₂⟩
          rw [hf_inl_snd, hf_inl_snd] at h2
          exact congrArg Sum.inl (Prod.ext (Fin.ext h2) (Fin.ext hcol_eq))
        | inr q₂ =>
          rcases jq₁ with ⟨j₁, q₁⟩
          rw [hf_inl_snd] at h2
          dsimp only [f] at h2
          omega
      | inr q₁ =>
        cases s₂ with
        | inl jq₂ =>
          rcases jq₂ with ⟨j₂, q₂⟩
          rw [hf_inl_snd] at h2
          dsimp only [f] at h2
          omega
        | inr q₂ =>
          exact congrArg Sum.inr (Fin.ext hcol_eq)
    have hcard : Fintype.card ((Fin m × Fin k) ⊕ Fin (min k t)) ≤ S.card := by
      have := Finset.card_le_card_of_injOn f (s := Finset.univ) (t := S)
        (fun s _ => hf_mem s) (fun s₁ _ s₂ _ h => hf_inj h)
      simpa using this
    simpa [Fintype.card_sum, Fintype.card_prod] using hcard
  · -- Subcase k ≥ h = n + 1: match row bound min k (m + t) + (h - 1) * m
    refine (min_le_left _ _).trans ?_
    rw [min_eq_right (by omega : m ≤ k)]
    let f : Fin (min k (m + t)) ⊕ (Fin (h - 1) × Fin m) → μ.Cell := fun s =>
      match s with
      | Sum.inl q =>
          if hqt : q.val < t then
            ⟨(0, m + q.val), (hmem (0, m + q.val)).mpr (Or.inr ⟨rfl, by omega, by omega⟩)⟩
          else
            ⟨(0, q.val - t), (hmem (0, q.val - t)).mpr (Or.inl ⟨by omega, by
              have := lt_of_lt_of_le q.isLt (min_le_right _ _); omega⟩)⟩
      | Sum.inr (i, j) =>
          ⟨(i.val + 1, j.val), (hmem (i.val + 1, j.val)).mpr (Or.inl ⟨by omega, j.isLt⟩)⟩
    have hf_inl_col : ∀ q : Fin (min k (m + t)), C (f (Sum.inl q)) = q.val := by
      intro q
      have hqmt : q.val < m + t := lt_of_lt_of_le q.isLt (min_le_right _ _)
      change color (f (Sum.inl q)) = q.val
      by_cases hqt : q.val < t
      · have hf1 : f (Sum.inl q) =
            ⟨(0, m + q.val), (hmem (0, m + q.val)).mpr (Or.inr ⟨rfl, by omega, by omega⟩)⟩ :=
          Subtype.ext (by simp [f, hqt])
        rw [hf1]
        dsimp only [color]
        rw [if_pos rfl, if_neg (by omega : ¬ m + q.val < m)]
        omega
      · have hf2 : f (Sum.inl q) =
            ⟨(0, q.val - t), (hmem (0, q.val - t)).mpr (Or.inl ⟨by omega, by omega⟩)⟩ :=
          Subtype.ext (by simp [f, hqt])
        rw [hf2]
        dsimp only [color]
        rw [if_pos rfl, if_pos (by omega : q.val - t < m)]
        omega
    have hf_inl_fst : ∀ q : Fin (min k (m + t)), (f (Sum.inl q)).val.1 = 0 := by
      intro q
      by_cases hqt : q.val < t <;> simp [f, hqt]
    have hf_mem : ∀ s, f s ∈ S := by
      intro s
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      cases s with
      | inl q =>
        rw [hf_inl_col q]
        exact lt_of_lt_of_le q.isLt (min_le_left _ _)
      | inr ij =>
        rcases ij with ⟨i, j⟩
        change color (f (Sum.inr (i, j))) < k
        dsimp only [color, f]
        simp only [if_neg (by omega : i.val + 1 ≠ 0)]
        split_ifs
        · omega
        · have := Nat.mod_lt (i.val + 1 - 1 + Lperm n j.val) (by omega : 0 < n); omega
    have hf_inj : Function.Injective f := by
      intro s₁ s₂ heq
      cases s₁ with
      | inl q₁ =>
        cases s₂ with
        | inl q₂ =>
          have hcol_eq : C (f (Sum.inl q₁)) = C (f (Sum.inl q₂)) := congrArg C heq
          rw [hf_inl_col q₁, hf_inl_col q₂] at hcol_eq
          exact congrArg Sum.inl (Fin.ext hcol_eq)
        | inr ij₂ =>
          have h1 := congrArg (fun x : μ.Cell => x.val.1) heq
          rw [hf_inl_fst] at h1
          dsimp only [f] at h1
          omega
      | inr ij₁ =>
        cases s₂ with
        | inl q₂ =>
          have h1 := congrArg (fun x : μ.Cell => x.val.1) heq
          rw [hf_inl_fst] at h1
          dsimp only [f] at h1
          omega
        | inr ij₂ =>
          have h1 := congrArg (fun x : μ.Cell => x.val.1) heq
          have h2 := congrArg (fun x : μ.Cell => x.val.2) heq
          dsimp only [f] at h1 h2
          exact congrArg Sum.inr (Prod.ext (Fin.ext (by omega)) (Fin.ext h2))
    have hcard : Fintype.card (Fin (min k (m + t)) ⊕ (Fin (h - 1) × Fin m)) ≤ S.card := by
      have := Finset.card_le_card_of_injOn f (s := Finset.univ) (t := S)
        (fun s _ => hf_mem s) (fun s₁ _ s₂ _ h => hf_inj h)
      simpa using this
    simpa [Fintype.card_sum, Fintype.card_prod] using hcard

theorem OMA.solution :
    OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H2_R1.H1 := by
  intro μ hover hflat
  obtain ⟨hm2, hlt0, hcol1⟩ := hover
  set h := μ.colLen 0
  set m := μ.rowLen 1
  set t := μ.rowLen 0 - m
  have hh2 : 2 ≤ h := by
    have h10 : (1, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    exact YoungDiagram.mem_iff_lt_colLen.mp h10
  have ht1 : 1 ≤ t := by omega
  have hmt : m + t = μ.rowLen 0 := by omega
  have hmem : ∀ p : ℕ × ℕ, p ∈ μ ↔ (p.1 < h ∧ p.2 < m) ∨ (p.1 = 0 ∧ m ≤ p.2 ∧ p.2 < m + t) := by
    intro ⟨i, j⟩
    constructor
    · intro hp
      by_cases hi : i = 0
      · subst hi
        have hj : j < m + t := by rw [hmt]; exact YoungDiagram.mem_iff_lt_rowLen.mp hp
        by_cases hjm : j < m
        · exact Or.inl ⟨by omega, hjm⟩
        · exact Or.inr ⟨rfl, by omega, hj⟩
      · have hih : i < h := by
          have : (i, 0) ∈ μ := μ.up_left_mem (le_refl i) (Nat.zero_le j) hp
          exact YoungDiagram.mem_iff_lt_colLen.mp this
        have hjm : j < m := by
          have := YoungDiagram.mem_iff_lt_rowLen.mp hp
          rwa [hflat i (by omega) hih] at this
        exact Or.inl ⟨hih, hjm⟩
    · rintro (⟨hih, hjm⟩ | ⟨rfl, _, hjmt⟩)
      · by_cases hi : i = 0
        · subst hi
          exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        · apply YoungDiagram.mem_iff_lt_rowLen.mpr
          rw [hflat i (by omega) hih]
          exact hjm
      · exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  by_cases h1 : h ≤ m
  · exact case_wide μ h m t hh2 hm2 ht1 h1 hmem
  · by_cases h2 : m + t ≤ h
    · exact case_tall μ h m t hh2 hm2 ht1 h2 hmem
    · exact case_mid μ h m t hh2 hm2 ht1 (by omega) (by omega) hmem

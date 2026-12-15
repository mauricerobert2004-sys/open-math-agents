import OMAReductions.R_Erdos159_erdos_159_R4_H1_R1

/-!
# Monotonicity of R(C_4, K_n)

Proves `OMA.R_Erdos159_erdos_159_R4_H1_R1.H1`: for all `m ≤ n`,
`graphRamsey (cycleGraph 4) (completeGraph (Fin m)) ≤ graphRamsey (cycleGraph 4) (completeGraph (Fin n))`.

Credit: @mauricerobert2004-sys
-/

open SimpleGraph

private lemma copy_completeGraph_of_le {m n : ℕ} (hmn : m ≤ n) :
    (completeGraph (Fin m)).IsContained (completeGraph (Fin n)) := by
  refine ⟨⟨⟨Fin.castLE hmn, ?_⟩, Fin.castLE_injective hmn⟩⟩
  intro a b hab
  exact (Fin.castLE_injective hmn).ne hab

private lemma cycleGraph_four_isContained_completeGraph :
    (cycleGraph 4).IsContained (completeGraph (Fin 4)) := by
  refine ⟨⟨⟨id, ?_⟩, Function.injective_id⟩⟩
  intro a b hab
  exact hab.ne

private lemma isContained_induce_to_graph {U V : Type*} {G : SimpleGraph U} {C : SimpleGraph V}
    {S : Set V} (h : G.IsContained (C.induce S)) : G.IsContained C := by
  obtain ⟨f⟩ := h
  refine ⟨⟨⟨fun u => (f u).val, ?_⟩, fun a b hab => f.injective (Subtype.ext hab)⟩⟩
  intro a b hab
  exact f.toHom.map_rel hab

private lemma isContained_induce_compl_to_compl {U V : Type*} {G : SimpleGraph U}
    {C : SimpleGraph V} {S : Set V} (h : G.IsContained (C.induce S)ᶜ) :
    G.IsContained Cᶜ := by
  obtain ⟨f⟩ := h
  refine ⟨⟨⟨fun u => (f u).val, ?_⟩, fun a b hab => f.injective (Subtype.ext hab)⟩⟩
  intro a b hab
  have hrel := f.toHom.map_rel hab
  exact ⟨fun heq => hrel.1 (Subtype.ext heq), hrel.2⟩

private lemma extend_completeGraph_copy {r : ℕ} {V : Type*} {C : SimpleGraph V}
    (v : V) (h : (completeGraph (Fin r)).IsContained (C.induce {w : V | C.Adj v w})) :
    (completeGraph (Fin (r + 1))).IsContained C := by
  obtain ⟨f⟩ := h
  let g : Fin (r + 1) → V := Fin.cons v (fun i => (f i).val)
  have hg_inj : Function.Injective g := by
    intro a b
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;> intro hab
    · rfl
    · simp only [g, Fin.cons_zero, Fin.cons_succ] at hab
      exact absurd hab (C.ne_of_adj (f j).property)
    · simp only [g, Fin.cons_zero, Fin.cons_succ] at hab
      exact absurd hab.symm (C.ne_of_adj (f i).property)
    · simp only [g, Fin.cons_succ] at hab
      exact congrArg Fin.succ (f.injective (Subtype.ext hab))
  refine ⟨⟨⟨g, ?_⟩, hg_inj⟩⟩
  intro a b
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;> intro hab
  · exact absurd rfl hab
  · simp only [g, Fin.cons_zero, Fin.cons_succ]
    exact (f j).property
  · simp only [g, Fin.cons_zero, Fin.cons_succ]
    exact (C.adj_comm _ _).mp (f i).property
  · simp only [g, Fin.cons_succ]
    have hij : i ≠ j := fun h => hab (congrArg Fin.succ h)
    exact f.toHom.map_rel hij

private lemma extend_completeGraph_copy_compl {s : ℕ} {V : Type*} {C : SimpleGraph V}
    (v : V) (h : (completeGraph (Fin s)).IsContained (C.induce {w : V | Cᶜ.Adj v w})ᶜ) :
    (completeGraph (Fin (s + 1))).IsContained Cᶜ := by
  have h' : (completeGraph (Fin s)).IsContained (Cᶜ.induce {w : V | Cᶜ.Adj v w}) := by
    obtain ⟨f⟩ := h
    refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
    intro a b hab
    have hrel := f.toHom.map_rel hab
    exact ⟨fun heq => hrel.1 (Subtype.ext heq), hrel.2⟩
  exact extend_completeGraph_copy (C := Cᶜ) v h'

private lemma completeGraph_zero_isContained {V : Type*} (G : SimpleGraph V) :
    (completeGraph (Fin 0)).IsContained G :=
  ⟨⟨⟨Fin.elim0, fun {a} _ _ => a.elim0⟩, fun a => a.elim0⟩⟩

private lemma ramsey_exists : ∀ (k r s : ℕ), r + s = k →
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
      ∀ (C : SimpleGraph V),
        (completeGraph (Fin r)).IsContained C ∨ (completeGraph (Fin s)).IsContained Cᶜ := by
  intro k
  induction k with
  | zero =>
    intro r s hrs
    have hr : r = 0 := by omega
    subst hr
    exact ⟨0, fun V _ _ C => Or.inl (completeGraph_zero_isContained C)⟩
  | succ k ih =>
    intro r s hrs
    cases r with
    | zero =>
      exact ⟨0, fun V _ _ C => Or.inl (completeGraph_zero_isContained C)⟩
    | succ r =>
      cases s with
      | zero =>
        exact ⟨0, fun V _ _ C => Or.inr (completeGraph_zero_isContained Cᶜ)⟩
      | succ s =>
        obtain ⟨N₁, hN₁⟩ := ih r (s + 1) (by omega)
        obtain ⟨N₂, hN₂⟩ := ih (r + 1) s (by omega)
        refine ⟨N₁ + N₂ + 1, fun V _ hcard C => ?_⟩
        classical
        have hpos : 0 < Fintype.card V := by omega
        obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
        let A : Finset V := Finset.univ.filter (fun w => C.Adj v w)
        let B : Finset V := Finset.univ.filter (fun w => Cᶜ.Adj v w)
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro w hwA hwB
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, compl_adj] at hwA hwB
          exact hwB.2 hwA
        have hunion : A ∪ B = Finset.univ.erase v := by
          ext w
          simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, compl_adj]
          constructor
          · rintro (h | ⟨hne, _⟩)
            · exact ⟨(C.ne_of_adj h).symm, trivial⟩
            · exact ⟨hne.symm, trivial⟩
          · rintro ⟨hne, _⟩
            by_cases hadj : C.Adj v w
            · exact Or.inl hadj
            · exact Or.inr ⟨hne.symm, hadj⟩
        have hsum : A.card + B.card = Fintype.card V - 1 := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion,
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
        have hcardA : Fintype.card {w : V | C.Adj v w} = A.card := by
          rw [Fintype.card_ofFinset A (by intro w; simp [A])]
        have hcardB : Fintype.card {w : V | Cᶜ.Adj v w} = B.card := by
          rw [Fintype.card_ofFinset B (by intro w; simp [B])]
        by_cases hA : N₁ ≤ A.card
        · rcases hN₁ {w : V | C.Adj v w} (hcardA.symm ▸ hA) (C.induce {w : V | C.Adj v w}) with h1 | h2
          · exact Or.inl (extend_completeGraph_copy v h1)
          · exact Or.inr (isContained_induce_compl_to_compl h2)
        · have hB : N₂ ≤ B.card := by omega
          rcases hN₂ {w : V | Cᶜ.Adj v w} (hcardB.symm ▸ hB) (C.induce {w : V | Cᶜ.Adj v w}) with h1 | h2
          · exact Or.inl (isContained_induce_to_graph h1)
          · exact Or.inr (extend_completeGraph_copy_compl v h2)

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R4_H1_R1.H1 := by
  intro m n hmn
  unfold SimpleGraph.graphRamsey
  have hne : {N : ℕ | ∀ (C : SimpleGraph (Fin N)),
      (cycleGraph 4).IsContained C ∨ (completeGraph (Fin n)).IsContained Cᶜ}.Nonempty := by
    obtain ⟨N, hN⟩ := ramsey_exists (4 + n) 4 n rfl
    refine ⟨N, fun C => ?_⟩
    rcases hN (Fin N) (by simp) C with h4 | hn
    · exact Or.inl (cycleGraph_four_isContained_completeGraph.trans h4)
    · exact Or.inr hn
  have hsub : {N : ℕ | ∀ (C : SimpleGraph (Fin N)),
        (cycleGraph 4).IsContained C ∨ (completeGraph (Fin n)).IsContained Cᶜ} ⊆
      {N : ℕ | ∀ (C : SimpleGraph (Fin N)),
        (cycleGraph 4).IsContained C ∨ (completeGraph (Fin m)).IsContained Cᶜ} := by
    intro N hN C
    rcases hN C with h4 | hn
    · exact Or.inl h4
    · exact Or.inr ((copy_completeGraph_of_le hmn).trans hn)
  exact csInf_le_csInf (OrderBot.bddBelow _) hne hsub

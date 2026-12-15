import OMAReductions.R_opg_hamiltonicity_of_cayley_graphs_R1_H2_R1

namespace CayleyAbelianHam

open OMA.S_opg_hamiltonicity_of_cayley_graphs

private lemma pow_inj_lt_orderOf {G : Type*} [Group G] {s : G} {a b : ℕ}
    (ha : a < orderOf s) (hb : b < orderOf s) (heq : s ^ a = s ^ b) : a = b := by
  wlog hle : a ≤ b generalizing a b
  · exact (this hb ha heq.symm (by omega)).symm
  have hpow : s ^ (b - a) = 1 := by
    have hmul : s ^ a * s ^ (b - a) = s ^ a * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, heq]
    exact mul_left_cancel hmul
  have hdvd : orderOf s ∣ b - a := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega

private lemma walk_cycle_fn {G : Type} [Group G] {S : Set G} {n : ℕ} (hn : 0 < n)
    (f : Fin n → G)
    (hadj : ∀ i : Fin n, (cayley S).Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)) :
    ∀ (t k : ℕ), ∃ p : (cayley S).Walk (f ⟨k % n, Nat.mod_lt _ hn⟩) (f ⟨(k + t) % n, Nat.mod_lt _ hn⟩),
      p.support = (List.range (t + 1)).map (fun j => f ⟨(k + j) % n, Nat.mod_lt _ hn⟩) ∧
      ∀ e ∈ p.edges, ∃ j < t,
        e = s(f ⟨(k + j) % n, Nat.mod_lt _ hn⟩, f ⟨(k + j + 1) % n, Nat.mod_lt _ hn⟩) := by
  intro t
  induction t with
  | zero =>
    intro k
    refine ⟨SimpleGraph.Walk.nil, ?_, ?_⟩
    · simp
    · intro e he; simp at he
  | succ t ih =>
    intro k
    have hmod1 : ((k % n) + 1) % n = (k + 1) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hstep : (cayley S).Adj (f ⟨k % n, Nat.mod_lt _ hn⟩) (f ⟨(k + 1) % n, Nat.mod_lt _ hn⟩) := by
      have h := hadj ⟨k % n, Nat.mod_lt _ hn⟩
      convert h using 2
      exact Fin.ext hmod1.symm
    obtain ⟨q, hq_sup, hq_edges⟩ := ih (k + 1)
    have htarget : f ⟨(k + 1 + t) % n, Nat.mod_lt _ hn⟩ = f ⟨(k + (t + 1)) % n, Nat.mod_lt _ hn⟩ := by
      congr 1; exact Fin.ext (by ring_nf)
    let p : (cayley S).Walk (f ⟨k % n, Nat.mod_lt _ hn⟩) (f ⟨(k + (t + 1)) % n, Nat.mod_lt _ hn⟩) :=
      (SimpleGraph.Walk.cons hstep q).copy rfl htarget
    refine ⟨p, ?_, ?_⟩
    · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons, hq_sup]
      conv_rhs => rw [List.range_succ_eq_map]
      rw [List.map_cons, List.map_map]
      refine congrArg₂ List.cons (by simp) (List.map_congr_left fun j _ => ?_)
      dsimp only [Function.comp_def]
      congr 1; exact Fin.ext (by dsimp only; congr 1; omega)
    · intro e he
      rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | heq
      · exact ⟨0, by omega, by simp⟩
      · obtain ⟨j, hj, rfl⟩ := hq_edges e heq
        refine ⟨j + 1, by omega, ?_⟩
        congr 1 <;> congr 1 <;> exact Fin.ext (by dsimp only; congr 1; omega)

private lemma support_tail_cons {V : Type*} {G : SimpleGraph V} {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) :
    (SimpleGraph.Walk.cons h p).tail.support = p.support := by
  cases p <;> rfl

private lemma hamiltonian_of_cycle_fn {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {S : Set G} (hn : 3 ≤ Fintype.card G)
    (f : Fin (Fintype.card G) → G) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin (Fintype.card G),
      (cayley S).Adj (f i) (f ⟨(i.val + 1) % Fintype.card G, Nat.mod_lt _ (by omega)⟩)) :
    (cayley S).IsHamiltonian := by
  intro _
  let n := Fintype.card G
  have hn0 : 0 < n := by omega
  have h1_lt : 1 < n := by omega
  have hadj0 : (cayley S).Adj (f ⟨0, hn0⟩) (f ⟨1, h1_lt⟩) := by
    have h := hadj ⟨0, hn0⟩
    convert h using 2
    exact Fin.ext (by dsimp only; rw [zero_add, Nat.mod_eq_of_lt h1_lt])
  obtain ⟨q0, hq0_sup, hq0_edges⟩ := walk_cycle_fn hn0 f hadj (n - 1) 1
  have hstart : f ⟨1 % n, Nat.mod_lt _ hn0⟩ = f ⟨1, h1_lt⟩ := by
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt h1_lt)
  have hend : f ⟨(1 + (n - 1)) % n, Nat.mod_lt _ hn0⟩ = f ⟨0, hn0⟩ := by
    congr 1; exact Fin.ext (by dsimp only; rw [show 1 + (n - 1) = n by omega, Nat.mod_self])
  let q : (cayley S).Walk (f ⟨1, h1_lt⟩) (f ⟨0, hn0⟩) := q0.copy hstart hend
  have hq_sup : q.support = (List.range n).map (fun j => f ⟨(1 + j) % n, Nat.mod_lt _ hn0⟩) := by
    rw [SimpleGraph.Walk.support_copy, hq0_sup]
    have : n - 1 + 1 = n := by omega
    rw [this]
  have hq_nodup : q.support.Nodup := by
    rw [hq_sup, List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq
    rw [List.mem_range] at hi hj
    have hfin := congrArg Fin.val (hinj heq)
    dsimp at hfin
    by_cases hi' : 1 + i < n <;> by_cases hj' : 1 + j < n
    · rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hfin; omega
    · have : 1 + j = n := by omega
      rw [Nat.mod_eq_of_lt hi', this, Nat.mod_self] at hfin; omega
    · have : 1 + i = n := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt hj'] at hfin; omega
    · omega
  have hq_path : q.IsPath := SimpleGraph.Walk.IsPath.mk' hq_nodup
  have hnot_e : s(f ⟨0, hn0⟩, f ⟨1, h1_lt⟩) ∉ q.edges := by
    intro hmem
    rw [SimpleGraph.Walk.edges_copy] at hmem
    obtain ⟨j, hj, heq⟩ := hq0_edges _ hmem
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hv := congrArg Fin.val (hinj h1)
      dsimp at hv
      rw [Nat.mod_eq_of_lt (by omega : 1 + j < n)] at hv
      omega
    · have hv1 := congrArg Fin.val (hinj h1)
      have hv2 := congrArg Fin.val (hinj h2)
      dsimp at hv1 hv2
      rw [Nat.mod_eq_of_lt (by omega : 1 + j < n)] at hv2
      have hj0 : j = 0 := by omega
      subst hj0
      rw [Nat.mod_eq_of_lt (by omega : 1 + 0 + 1 < n)] at hv1
      omega
  let c : (cayley S).Walk (f ⟨0, hn0⟩) (f ⟨0, hn0⟩) := SimpleGraph.Walk.cons hadj0 q
  have hc_cyc : c.IsCycle := by
    refine ⟨⟨⟨?_⟩, by dsimp only [c]; intro h; cases h⟩, ?_⟩
    · rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
      exact ⟨hnot_e, hq_path.edges_nodup⟩
    · rw [SimpleGraph.Walk.support_cons, List.tail_cons]
      exact hq_nodup
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩).2
  have hall_q : ∀ g : G, g ∈ q.support := by
    intro g
    obtain ⟨i, rfl⟩ := hsurj g
    rw [hq_sup, List.mem_map]
    by_cases hi0 : i.val = 0
    · refine ⟨n - 1, List.mem_range.mpr (by omega), ?_⟩
      congr 1; exact Fin.ext (by dsimp only; rw [show 1 + (n - 1) = n by omega, Nat.mod_self, hi0])
    · refine ⟨i.val - 1, List.mem_range.mpr (by omega), ?_⟩
      congr 1
      exact Fin.ext (by dsimp only; rw [show 1 + (i.val - 1) = i.val by omega, Nat.mod_eq_of_lt i.isLt])
  refine ⟨f ⟨0, hn0⟩, c, hc_cyc, ?_⟩
  intro g
  rw [show c.tail.support = q.support from support_tail_cons hadj0 q]
  exact List.count_eq_one_of_mem hq_nodup (hall_q g)

private def snake (m r : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r) (k : Fin (m * r)) : Fin m × Fin r :=
  if h1 : k.val < r then
    (⟨0, by omega⟩, ⟨k.val, h1⟩)
  else if h2 : k.val < r + (m - 1) * (r - 1) then
    let d := (k.val - r) / (r - 1)
    let u := (k.val - r) % (r - 1)
    have hd : d < m - 1 := Nat.div_lt_of_lt_mul
      (by have : (m - 1) * (r - 1) = (r - 1) * (m - 1) := mul_comm _ _; omega)
    have hu : u < r - 1 := Nat.mod_lt _ (by omega)
    let q := d + 1
    if q % 2 = 1 then
      (⟨q, by omega⟩, ⟨r - 1 - u, by omega⟩)
    else
      (⟨q, by omega⟩, ⟨1 + u, by omega⟩)
  else
    let w := k.val - (r + (m - 1) * (r - 1))
    have hmr : r + (m - 1) * (r - 1) + (m - 1) = m * r := by
      have : (m - 1) * (r - 1) + (m - 1) = (m - 1) * r := by
        rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
      have h2' : r + (m - 1) * r = m * r := by
        calc r + (m - 1) * r = 1 * r + (m - 1) * r := by rw [one_mul]
          _ = (1 + (m - 1)) * r := by rw [add_mul]
          _ = m * r := by rw [show 1 + (m - 1) = m by omega]
      omega
    (⟨m - 1 - w, by omega⟩, ⟨0, by omega⟩)

private lemma snake_injective (m r : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r) :
    Function.Injective (snake m r hm hr) := by
  have hmr : r + (m - 1) * (r - 1) + (m - 1) = m * r := by
    have : (m - 1) * (r - 1) + (m - 1) = (m - 1) * r := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    have h2' : r + (m - 1) * r = m * r := by
      calc r + (m - 1) * r = 1 * r + (m - 1) * r := by rw [one_mul]
        _ = (1 + (m - 1)) * r := by rw [add_mul]
        _ = m * r := by rw [show 1 + (m - 1) = m by omega]
    omega
  intro k₁ k₂ heq
  have hfst := congrArg (fun p : Fin m × Fin r => p.1.val) heq
  have hsnd := congrArg (fun p : Fin m × Fin r => p.2.val) heq
  dsimp only [snake] at hfst hsnd
  apply Fin.ext
  split_ifs at hfst hsnd with h1a h2a h3a h1b h2b h3b h1c h2c h3c
  all_goals
    dsimp only at hfst hsnd
    have hu1 : (k₁.val - r) % (r - 1) < r - 1 := Nat.mod_lt _ (by omega)
    have hu2 : (k₂.val - r) % (r - 1) < r - 1 := Nat.mod_lt _ (by omega)
    try omega
  · have hd : (k₁.val - r) / (r - 1) = (k₂.val - r) / (r - 1) := by omega
    have hu : (k₁.val - r) % (r - 1) = (k₂.val - r) % (r - 1) := by omega
    have hm1 := Nat.div_add_mod (k₁.val - r) (r - 1)
    have hm2 := Nat.div_add_mod (k₂.val - r) (r - 1)
    rw [hd, hu] at hm1
    omega
  · have hd : (k₁.val - r) / (r - 1) = (k₂.val - r) / (r - 1) := by omega
    have hu : (k₁.val - r) % (r - 1) = (k₂.val - r) % (r - 1) := by omega
    have hm1 := Nat.div_add_mod (k₁.val - r) (r - 1)
    have hm2 := Nat.div_add_mod (k₂.val - r) (r - 1)
    rw [hd, hu] at hm1
    omega

private lemma snake_step (m r : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r) (k : Fin (m * r)) :
    let p₁ := snake m r hm hr k
    let p₂ := snake m r hm hr ⟨(k.val + 1) % (m * r), Nat.mod_lt _ (by positivity)⟩
    (p₁.1 = p₂.1 ∧ ((p₁.2.val + 1) % r = p₂.2.val ∨ (p₂.2.val + 1) % r = p₁.2.val)) ∨
    (p₁.2 = p₂.2 ∧ (p₁.1.val + 1 = p₂.1.val ∨ p₂.1.val + 1 = p₁.1.val)) := by
  have hmr : r + (m - 1) * (r - 1) + (m - 1) = m * r := by
    have : (m - 1) * (r - 1) + (m - 1) = (m - 1) * r := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    have h2' : r + (m - 1) * r = m * r := by
      calc r + (m - 1) * r = 1 * r + (m - 1) * r := by rw [one_mul]
        _ = (1 + (m - 1)) * r := by rw [add_mul]
        _ = m * r := by rw [show 1 + (m - 1) = m by omega]
    omega
  have hmr_pos : 0 < m * r := by positivity
  by_cases hlast : k.val + 1 = m * r
  · have hmod : (k.val + 1) % (m * r) = 0 := by rw [hlast, Nat.mod_self]
    right
    have hp1 : snake m r hm hr k = (⟨1, by omega⟩, ⟨0, by omega⟩) := by
      unfold snake
      rw [dif_neg (by omega), dif_neg (by omega)]
      apply Prod.ext
      · apply Fin.ext; dsimp; omega
      · rfl
    have hp2 : snake m r hm hr ⟨(k.val + 1) % (m * r), Nat.mod_lt _ hmr_pos⟩ =
        (⟨0, by omega⟩, ⟨0, by omega⟩) := by
      unfold snake
      rw [dif_pos (by dsimp only; omega)]
      apply Prod.ext
      · rfl
      · apply Fin.ext; dsimp; omega
    rw [hp1, hp2]
    exact ⟨rfl, Or.inr rfl⟩
  · have hmod : (k.val + 1) % (m * r) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hk2 : (⟨(k.val + 1) % (m * r), Nat.mod_lt _ hmr_pos⟩ : Fin (m * r)) =
        ⟨k.val + 1, by omega⟩ := Fin.ext hmod
    dsimp only
    rw [hk2]
    by_cases h1 : k.val + 1 < r
    · left
      have hp1 : snake m r hm hr k = (⟨0, by omega⟩, ⟨k.val, by omega⟩) := by
        unfold snake; rw [dif_pos (by omega)]
      have hp2 : snake m r hm hr ⟨k.val + 1, by omega⟩ = (⟨0, by omega⟩, ⟨k.val + 1, h1⟩) := by
        unfold snake; rw [dif_pos h1]
      rw [hp1, hp2]
      exact ⟨rfl, Or.inl (Nat.mod_eq_of_lt h1)⟩
    · by_cases h1eq : k.val + 1 = r
      · right
        have hp1 : snake m r hm hr k = (⟨0, by omega⟩, ⟨r - 1, by omega⟩) := by
          unfold snake; rw [dif_pos (by omega)]
          apply Prod.ext
          · rfl
          · apply Fin.ext; dsimp; omega
        have hp2 : snake m r hm hr ⟨k.val + 1, by omega⟩ = (⟨1, by omega⟩, ⟨r - 1, by omega⟩) := by
          unfold snake
          have hpos_mr : 0 < (m - 1) * (r - 1) := Nat.mul_pos (by omega) (by omega)
          rw [dif_neg (by dsimp only; omega), dif_pos (by dsimp only; omega)]
          simp only [h1eq, Nat.sub_self, Nat.zero_div, Nat.zero_mod, zero_add, Nat.sub_zero,
            show (1 : ℕ) % 2 = 1 by decide, ↓reduceIte]
        rw [hp1, hp2]
        exact ⟨rfl, Or.inl rfl⟩
      · by_cases h2 : k.val + 1 < r + (m - 1) * (r - 1)
        · have hk1_ge : r ≤ k.val := by omega
          have hk1_lt : k.val < r + (m - 1) * (r - 1) := by omega
          let a := k.val - r
          have ha1 : k.val + 1 - r = a + 1 := by omega
          let d := a / (r - 1)
          let u := a % (r - 1)
          have hr1_pos : 0 < r - 1 := by omega
          have hu_lt : u < r - 1 := Nat.mod_lt _ hr1_pos
          have hd_lt : d < m - 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
          have hadm : (r - 1) * d + u = a := Nat.div_add_mod a (r - 1)
          by_cases hu_last : u + 1 < r - 1
          · left
            have hd2 : (a + 1) / (r - 1) = d := by
              rw [← hadm, add_assoc, Nat.mul_add_div hr1_pos,
                Nat.div_eq_of_lt hu_last, add_zero]
            have hu2 : (a + 1) % (r - 1) = u + 1 := by
              rw [← hadm, add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hu_last]
            unfold snake
            rw [dif_neg (by omega), dif_pos hk1_lt, dif_neg (by omega), dif_pos h2]
            dsimp only
            by_cases hpar : (d + 1) % 2 = 1
            · have hpar1 : ((k.val - r) / (r - 1) + 1) % 2 = 1 := hpar
              have hpar2 : ((k.val + 1 - r) / (r - 1) + 1) % 2 = 1 := by rw [ha1, hd2]; exact hpar
              rw [if_pos hpar1, if_pos hpar2]
              refine ⟨Fin.ext (by dsimp only; rw [ha1, hd2]), Or.inr ?_⟩
              dsimp only
              rw [ha1, hu2, show r - 1 - (u + 1) + 1 = r - 1 - u by omega, Nat.mod_eq_of_lt (by omega)]
            · have hpar1 : ¬ ((k.val - r) / (r - 1) + 1) % 2 = 1 := hpar
              have hpar2 : ¬ ((k.val + 1 - r) / (r - 1) + 1) % 2 = 1 := by rw [ha1, hd2]; exact hpar
              rw [if_neg hpar1, if_neg hpar2]
              refine ⟨Fin.ext (by dsimp only; rw [ha1, hd2]), Or.inl ?_⟩
              dsimp only
              simp only [ha1, hu2]
              rw [show 1 + u + 1 = 1 + (u + 1) by omega, Nat.mod_eq_of_lt (by omega)]
          · right
            have hu_eq : u + 1 = r - 1 := by omega
            have ha1_eq : a + 1 = (d + 1) * (r - 1) := by
              calc a + 1 = (r - 1) * d + u + 1 := by rw [hadm]
                _ = (r - 1) * d + (u + 1) := by ring
                _ = (r - 1) * d + (r - 1) := by rw [hu_eq]
                _ = (d + 1) * (r - 1) := by ring
            have hd2 : (a + 1) / (r - 1) = d + 1 := by
              rw [ha1_eq, Nat.mul_div_cancel _ hr1_pos]
            have hu2 : (a + 1) % (r - 1) = 0 := by
              rw [ha1_eq, Nat.mul_mod_left]
            unfold snake
            rw [dif_neg (by omega), dif_pos hk1_lt, dif_neg (by omega), dif_pos h2]
            dsimp only
            by_cases hpar : (d + 1) % 2 = 1
            · have hpar1 : ((k.val - r) / (r - 1) + 1) % 2 = 1 := hpar
              have hpar2 : ¬ ((k.val + 1 - r) / (r - 1) + 1) % 2 = 1 := by rw [ha1, hd2]; omega
              rw [if_pos hpar1, if_neg hpar2]
              refine ⟨Fin.ext (by dsimp only; simp only [ha1, hu2]; change r - 1 - u = 1 + 0; omega), Or.inl ?_⟩
              dsimp only; rw [ha1, hd2]
            · have hpar1 : ¬ ((k.val - r) / (r - 1) + 1) % 2 = 1 := hpar
              have hpar2 : ((k.val + 1 - r) / (r - 1) + 1) % 2 = 1 := by rw [ha1, hd2]; omega
              rw [if_neg hpar1, if_pos hpar2]
              refine ⟨Fin.ext (by dsimp only; simp only [ha1, hu2]; change 1 + u = r - 1 - 0; omega), Or.inl ?_⟩
              dsimp only; rw [ha1, hd2]
        · by_cases h2eq : k.val + 1 = r + (m - 1) * (r - 1)
          · left
            have hk1_ge : r ≤ k.val := by omega
            have hk1_lt : k.val < r + (m - 1) * (r - 1) := by omega
            have ha_eq : k.val - r = (r - 1) * (m - 2) + (r - 2) := by
              have hmul : (m - 1) * (r - 1) = (r - 1) * (m - 2) + (r - 1) := by
                have : m - 1 = (m - 2) + 1 := by omega
                rw [this, add_mul, one_mul, mul_comm]
              omega
            have hd : (k.val - r) / (r - 1) = m - 2 := by
              rw [ha_eq, Nat.mul_add_div (by omega : 0 < r - 1),
                Nat.div_eq_of_lt (by omega : r - 2 < r - 1), add_zero]
            have hu : (k.val - r) % (r - 1) = r - 2 := by
              rw [ha_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r - 2 < r - 1)]
            unfold snake
            rw [dif_neg (by omega), dif_pos hk1_lt, dif_neg (by omega), dif_neg (by omega)]
            dsimp only
            by_cases hpar : ((k.val - r) / (r - 1) + 1) % 2 = 1
            · rw [if_pos hpar]
              refine ⟨Fin.ext (by dsimp only; rw [hd, h2eq]; omega), Or.inr ?_⟩
              dsimp only
              rw [hu, Nat.mod_eq_of_lt (by omega : 0 + 1 < r)]
              omega
            · rw [if_neg hpar]
              refine ⟨Fin.ext (by dsimp only; rw [hd, h2eq]; omega), Or.inl ?_⟩
              dsimp only
              simp only [hu]
              rw [show 1 + (r - 2) + 1 = r by omega, Nat.mod_self]
          · right
            unfold snake
            rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
            refine ⟨rfl, Or.inr ?_⟩
            dsimp only
            omega

private lemma abelian_cycle_fn :
    ∀ n : ℕ, (hn : 2 ≤ n) →
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      Fintype.card G = n → (∀ a b : G, a * b = b * a) →
      ∀ S : Set G, Subgroup.closure S = ⊤ →
      ∃ f : Fin n → G, Function.Injective f ∧
        ∀ i : Fin n, (cayley S).Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn G _ _ _ hcard hcomm S hgen
    classical
    by_cases hcyc : ∃ s ∈ S, orderOf s = n
    · obtain ⟨s, hs, hord⟩ := hcyc
      have hs1 : s ≠ 1 := by
        intro h; subst h; rw [orderOf_one] at hord; omega
      refine ⟨fun i => s ^ i.val, ?_, ?_⟩
      · intro i j heq
        exact Fin.ext (pow_inj_lt_orderOf (by rw [hord]; exact i.isLt) (by rw [hord]; exact j.isLt) heq)
      · intro i
        rw [cayley, SimpleGraph.fromRel_adj]
        have hne_idx : i.val ≠ (i.val + 1) % n := by
          by_cases hlt : i.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · have : i.val + 1 = n := by omega
            rw [this, Nat.mod_self]; omega
        have hpow_eq : s ^ ((i.val + 1) % n) = s ^ (i.val + 1) := by
          by_cases hlt : i.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt]
          · have heq : i.val + 1 = n := by omega
            rw [heq, Nat.mod_self, pow_zero, ← hord, pow_orderOf_eq_one]
        have hmod_lt : (i.val + 1) % n < orderOf s := by
          rw [hord]; exact Nat.mod_lt _ (by omega)
        refine ⟨fun h => hne_idx (pow_inj_lt_orderOf (by rw [hord]; exact i.isLt) hmod_lt h), Or.inl ?_⟩
        dsimp only
        rw [hpow_eq, pow_succ, ← mul_assoc, inv_mul_cancel, one_mul]
        exact hs
    · push Not at hcyc
      have hlt_ord : ∀ s ∈ S, orderOf s < n := by
        intro s hs
        have hle : orderOf s ≤ n := hcard ▸ orderOf_le_card_univ
        exact lt_of_le_of_ne hle (hcyc s hs)
      let P : Finset G → Prop := fun T => (T : Set G) ⊆ S ∧ Subgroup.closure (T : Set G) = ⊤
      have hex_card : ∃ k : ℕ, ∃ T : Finset G, T.card = k ∧ P T := by
        refine ⟨S.toFinset.card, S.toFinset, rfl, ?_, ?_⟩
        · intro x hx; exact Set.mem_toFinset.mp hx
        · simpa [Set.coe_toFinset] using hgen
      let kmin := Nat.find hex_card
      obtain ⟨T, hTcard, hTsub, hTgen⟩ := Nat.find_spec hex_card
      have hTmin : ∀ T' : Finset G, T'.card < T.card → ¬ P T' := by
        intro T' hlt hP'
        exact Nat.find_min hex_card (hTcard ▸ hlt) ⟨T', rfl, hP'⟩
      have hTne : T.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.coe_empty, Subgroup.closure_empty] at hTgen
        have h1 : Fintype.card G = 1 := by
          rw [Fintype.card_eq_one_iff]
          refine ⟨1, fun g => ?_⟩
          have : g ∈ (⊥ : Subgroup G) := hTgen ▸ Subgroup.mem_top g
          exact Subgroup.mem_bot.mp this
        omega
      obtain ⟨t, htT⟩ := hTne
      have htS : t ∈ S := hTsub htT
      let T' : Finset G := T.erase t
      let H : Subgroup G := Subgroup.closure (T' : Set G)
      have hH_ne_top : H ≠ ⊤ := by
        intro htop
        apply hTmin T' (Finset.card_erase_lt_of_mem htT)
        refine ⟨fun x hx => hTsub (Finset.mem_of_mem_erase hx), htop⟩
      have hH_ne_bot : H ≠ ⊥ := by
        intro hbot
        have hT'_sub : (T' : Set G) ⊆ {1} := by
          intro x hx
          have : x ∈ H := Subgroup.subset_closure hx
          rw [hbot, Subgroup.mem_bot] at this
          exact this
        have hcl_t : Subgroup.closure ({t} : Set G) = ⊤ := by
          rw [eq_top_iff, ← hTgen, Subgroup.closure_le]
          intro x hx
          by_cases hxt : x = t
          · rw [hxt]; exact Subgroup.subset_closure (Set.mem_singleton t)
          · have hxT' : x ∈ (T' : Set G) := Finset.mem_erase.mpr ⟨hxt, hx⟩
            have hx1 : x = 1 := hT'_sub hxT'
            rw [hx1]; exact Subgroup.one_mem _
        have hord_t : orderOf t = n := by
          rw [← hcard, ← Nat.card_eq_fintype_card, ← Nat.card_zpowers]
          have : Subgroup.zpowers t = ⊤ := by
            rw [Subgroup.zpowers_eq_closure]; exact hcl_t
          rw [this]
          exact Nat.card_congr (Equiv.Set.univ G)
        exact (hlt_ord t htS).ne hord_t
      have hH_norm : H.Normal := ⟨fun x hx g => by
        rw [hcomm g x, mul_assoc, mul_inv_cancel, mul_one]; exact hx⟩
      let r := Fintype.card H
      let m := Fintype.card (G ⧸ H)
      have hlag : m * r = n := by
        have h := Subgroup.card_eq_card_quotient_mul_card_subgroup H
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
        change Fintype.card (G ⧸ H) * Fintype.card H = n
        rw [← h, hcard]
      have hr_ge2 : 2 ≤ r := by
        by_contra hlt
        have hr_pos : 0 < r := Fintype.card_pos_iff.mpr ⟨⟨1, H.one_mem⟩⟩
        have hr1 : r = 1 := by omega
        apply hH_ne_bot
        rw [eq_bot_iff]
        intro x hx
        have hsub : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact congrArg Subtype.val (hsub.elim ⟨x, hx⟩ ⟨1, H.one_mem⟩)
      have hr_lt : r < n := by
        by_contra hge
        have hr_le : r ≤ n := by
          rw [← hcard]
          exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        have hreq : r = n := by omega
        apply hH_ne_top
        rw [eq_top_iff]
        intro g _
        have hbij : Function.Bijective (Subtype.val : H → G) :=
          (Fintype.bijective_iff_injective_and_card Subtype.val).mpr ⟨Subtype.val_injective, by omega⟩
        obtain ⟨⟨x, hx⟩, hxg⟩ := hbij.2 g
        exact hxg ▸ hx
      have hm_ge2 : 2 ≤ m := by
        by_contra hlt
        have hm_pos : 0 < m := Fintype.card_pos_iff.mpr ⟨1⟩
        have hm1 : m = 1 := by omega
        rw [hm1, one_mul] at hlag
        omega
      have ht_ne1 : t ≠ 1 := by
        intro ht1
        have : H = ⊤ := by
          rw [eq_top_iff, ← hTgen, Subgroup.closure_le]
          intro x hx
          by_cases hxt : x = t
          · rw [hxt, ht1]; exact H.one_mem
          · exact Subgroup.subset_closure (Finset.mem_erase.mpr ⟨hxt, hx⟩)
        exact hH_ne_top this
      let S_H : Set H := {h : H | h.val ∈ (T' : Set G)}
      have hgen_H : Subgroup.closure S_H = ⊤ := by
        rw [eq_top_iff]
        intro h _
        have hmem : h.val ∈ Subgroup.closure (T' : Set G) := h.2
        have himg : H.subtype '' S_H = (T' : Set G) := by
          ext x
          simp only [Set.mem_image, Subgroup.coe_subtype, S_H, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact hy
          · intro hx; exact ⟨⟨x, Subgroup.subset_closure hx⟩, hx, rfl⟩
        rw [← himg, ← MonoidHom.map_closure] at hmem
        obtain ⟨y, hy, hyh⟩ := hmem
        have : y = h := Subtype.ext hyh
        exact this ▸ hy
      obtain ⟨g, hg_inj, hg_adj⟩ :=
        ih r hr_lt hr_ge2 H rfl (fun a b => Subtype.ext (hcomm a.val b.val)) S_H hgen_H
      have hq_gen : Subgroup.closure ({QuotientGroup.mk' H t} : Set (G ⧸ H)) = ⊤ := by
        rw [eq_top_iff]
        intro q _
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H q
        have hx : x ∈ Subgroup.closure (T : Set G) := hTgen ▸ Subgroup.mem_top x
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
        · intro y hy
          by_cases hyt : y = t
          · rw [hyt]; exact Subgroup.subset_closure (Set.mem_singleton _)
          · have hyH : y ∈ H := Subgroup.subset_closure (Finset.mem_erase.mpr ⟨hyt, hy⟩)
            have h1 : QuotientGroup.mk' H y = 1 := (QuotientGroup.eq_one_iff y).mpr hyH
            rw [h1]; exact Subgroup.one_mem _
        · rw [map_one]; exact Subgroup.one_mem _
        · intro a b _ _ ha hb; rw [map_mul]; exact Subgroup.mul_mem _ ha hb
        · intro a _ ha; rw [map_inv]; exact Subgroup.inv_mem _ ha
      have hq_ord : orderOf (QuotientGroup.mk' H t) = m := by
        change orderOf (QuotientGroup.mk' H t) = Fintype.card (G ⧸ H)
        rw [← Nat.card_eq_fintype_card, ← Nat.card_zpowers]
        have : Subgroup.zpowers (QuotientGroup.mk' H t) = ⊤ := by
          rw [Subgroup.zpowers_eq_closure]; exact hq_gen
        rw [this]
        exact Nat.card_congr (Equiv.Set.univ (G ⧸ H))
      let embed : Fin m × Fin r → G := fun p => t ^ p.1.val * (g p.2).val
      have hembed_inj : Function.Injective embed := by
        rintro ⟨q₁, j₁⟩ ⟨q₂, j₂⟩ heq
        have hqeq : (QuotientGroup.mk' H t) ^ q₁.val = (QuotientGroup.mk' H t) ^ q₂.val := by
          have h1 := congrArg (QuotientGroup.mk' H) heq
          simp only [embed, map_mul, map_pow] at h1
          have hg1 : QuotientGroup.mk' H (g j₁).val = 1 := (QuotientGroup.eq_one_iff _).mpr (g j₁).2
          have hg2 : QuotientGroup.mk' H (g j₂).val = 1 := (QuotientGroup.eq_one_iff _).mpr (g j₂).2
          simpa [hg1, hg2] using h1
        have hq : q₁ = q₂ := Fin.ext (pow_inj_lt_orderOf (by omega) (by omega) hqeq)
        subst hq
        have hg_eq : (g j₁).val = (g j₂).val := mul_left_cancel heq
        exact Prod.ext rfl (hg_inj (Subtype.ext hg_eq))
      have hadj_H : ∀ (q : Fin m) (j : Fin r),
          (cayley S).Adj (embed (q, j)) (embed (q, ⟨(j.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) := by
        intro q j
        have h := hg_adj j
        rw [cayley, SimpleGraph.fromRel_adj] at h ⊢
        refine ⟨fun heq => h.1 (Subtype.ext (mul_left_cancel heq)), ?_⟩
        have hinv : ∀ (a b : H), (t ^ q.val * a.val)⁻¹ * (t ^ q.val * b.val) = (a⁻¹ * b).val := by
          intro a b
          simp only [mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv]
          rw [mul_assoc, ← mul_assoc (t ^ q.val)⁻¹, inv_mul_cancel, one_mul]
        rcases h.2 with hmem | hmem
        · left
          rw [hinv]
          exact hTsub (Finset.mem_of_mem_erase hmem)
        · right
          rw [hinv]
          exact hTsub (Finset.mem_of_mem_erase hmem)
      have hadj_t : ∀ (q₁ q₂ : Fin m) (j : Fin r), q₁.val + 1 = q₂.val →
          (cayley S).Adj (embed (q₁, j)) (embed (q₂, j)) := by
        intro q₁ q₂ j hq
        rw [cayley, SimpleGraph.fromRel_adj]
        refine ⟨fun heq => by
          have := hembed_inj heq
          have hqv := congrArg (fun p : Fin m × Fin r => p.1.val) this
          dsimp at hqv; omega, Or.inl ?_⟩
        dsimp only [embed]
        rw [← hq, pow_succ, mul_inv_rev]
        have : (g j).val⁻¹ * (t ^ q₁.val)⁻¹ * (t ^ q₁.val * t * (g j).val) = t := by
          calc (g j).val⁻¹ * (t ^ q₁.val)⁻¹ * (t ^ q₁.val * t * (g j).val)
              = (g j).val⁻¹ * ((t ^ q₁.val)⁻¹ * t ^ q₁.val) * t * (g j).val := by
                simp only [mul_assoc]
            _ = (g j).val⁻¹ * 1 * t * (g j).val := by rw [inv_mul_cancel]
            _ = (g j).val⁻¹ * (g j).val * t := by rw [mul_one, mul_assoc, hcomm t (g j).val, ← mul_assoc]
            _ = t := by rw [inv_mul_cancel, one_mul]
        rw [this]
        exact htS
      let f : Fin n → G := fun i => embed (snake m r hm_ge2 hr_ge2 (Fin.cast hlag.symm i))
      refine ⟨f, hembed_inj.comp ((snake_injective m r hm_ge2 hr_ge2).comp (Fin.cast_injective _)), ?_⟩
      intro i
      let k : Fin (m * r) := Fin.cast hlag.symm i
      have hcast_next : Fin.cast hlag.symm ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ =
          ⟨(k.val + 1) % (m * r), Nat.mod_lt _ (by positivity)⟩ := by
        apply Fin.ext; dsimp [k]; rw [hlag]
      dsimp only [f]
      rw [hcast_next]
      rcases snake_step m r hm_ge2 hr_ge2 k with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · have hfin : (snake m r hm_ge2 hr_ge2 ⟨(k.val + 1) % (m * r), Nat.mod_lt _ (by positivity)⟩) =
            ((snake m r hm_ge2 hr_ge2 k).1, ⟨((snake m r hm_ge2 hr_ge2 k).2.val + 1) % r, Nat.mod_lt _ (by omega)⟩) :=
          Prod.ext h1.symm (Fin.ext h2.symm)
        rw [hfin]
        exact hadj_H _ _
      · have hfin : (snake m r hm_ge2 hr_ge2 k) =
            ((snake m r hm_ge2 hr_ge2 ⟨(k.val + 1) % (m * r), Nat.mod_lt _ (by positivity)⟩).1,
             ⟨((snake m r hm_ge2 hr_ge2 ⟨(k.val + 1) % (m * r), Nat.mod_lt _ (by positivity)⟩).2.val + 1) % r,
               Nat.mod_lt _ (by omega)⟩) :=
          Prod.ext h1 (Fin.ext h2.symm)
        rw [hfin]
        exact (hadj_H _ _).symm
      · have hfin : snake m r hm_ge2 hr_ge2 ⟨(k.val + 1) % (m * r), Nat.mod_lt _ (by positivity)⟩ =
            ((snake m r hm_ge2 hr_ge2 ⟨(k.val + 1) % (m * r), Nat.mod_lt _ (by positivity)⟩).1,
             (snake m r hm_ge2 hr_ge2 k).2) :=
          Prod.ext rfl h1.symm
        rw [hfin]
        exact hadj_t _ _ _ h2
      · have hfin : snake m r hm_ge2 hr_ge2 k =
            ((snake m r hm_ge2 hr_ge2 k).1,
             (snake m r hm_ge2 hr_ge2 ⟨(k.val + 1) % (m * r), Nat.mod_lt _ (by positivity)⟩).2) :=
          Prod.ext rfl h1
        rw [hfin]
        exact (hadj_t _ _ _ h2).symm

end CayleyAbelianHam

theorem OMA.solution : OMA.R_opg_hamiltonicity_of_cayley_graphs_R1_H2_R1.H1 := by
  intro G _ _ _ h4 _ hcomm S hgen _
  obtain ⟨f, hf_inj, hf_adj⟩ :=
    CayleyAbelianHam.abelian_cycle_fn (Fintype.card G) (by omega) G rfl hcomm S hgen
  exact CayleyAbelianHam.hamiltonian_of_cycle_fn (by omega) f hf_inj hf_adj

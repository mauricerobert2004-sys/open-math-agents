import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2

/-!
# Generic tensor rank for 3 x (2k) x (2k + 1) tensors via Terracini's lemma

Proves `OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2.H1`:
for every `k ≥ 2`, the Terracini tangent map at `r = 3k` explicit rank-1 points
with integer coordinates in `{0, ..., k}` is surjective onto `ℂ^(3 × 2k × (2k+1))`.

Credit: @mauricerobert2004-sys
-/

open Finset

private lemma ceilDiv_three_2k_2k1 (k : ℕ) :
    3 * (2 * k) * (2 * k + 1) ⌈/⌉ (3 + 2 * k + (2 * k + 1) - 2) = 3 * k := by
  have hd : 3 + 2 * k + (2 * k + 1) - 2 = 4 * k + 2 := by omega
  rw [hd, Nat.ceilDiv_eq_add_pred_div]
  have hmul : 3 * (2 * k) * (2 * k + 1) = (4 * k + 2) * (3 * k) := by ring
  have h1 : 3 * (2 * k) * (2 * k + 1) + (4 * k + 2) - 1 = (4 * k + 2) * (3 * k) + (4 * k + 1) := by
    omega
  rw [h1, Nat.mul_add_div (by omega)]
  have h2 : (4 * k + 1) / (4 * k + 2) = 0 := Nat.div_eq_of_lt (by omega)
  omega

private lemma block_18_zero (a : ℂ) (ha : a ≠ 0) (ha1 : a + 1 ≠ 0)
    (H : Fin 3 → Fin 2 → Fin 3 → ℂ)
    (u0 : ∀ i, H i 0 0 + H i 0 2 = 0)
    (v0 : H 0 1 0 + H 0 1 2 + a * (H 2 1 0 + H 2 1 2) = 0)
    (w0 : ∀ c, H 0 0 c + a * H 2 0 c = 0)
    (u1 : ∀ i, H i 1 1 + H i 1 2 = 0)
    (v1 : H 1 0 1 + H 1 0 2 + a * (H 2 0 1 + H 2 0 2) = 0)
    (w1 : ∀ c, H 1 1 c + a * H 2 1 c = 0)
    (u2 : ∀ i, H i 0 0 + H i 0 1 + H i 1 0 + H i 1 1 = 0)
    (v2 : H 0 0 0 + H 0 0 1 + a * (H 1 0 0 + H 1 0 1) = 0)
    (w2 : ∀ c, H 0 0 c + H 0 1 c + a * (H 1 0 c + H 1 1 c) = 0) :
    ∀ i r c, H i r c = 0 := by
  have h20sum : H 2 0 0 + H 2 0 1 = 0 := by
    have hprod : (a + 1) * (H 2 0 0 + H 2 0 1) = 0 := by
      have h1 : a * (a + 1) * (H 2 0 0 + H 2 0 1) = 0 := by
        linear_combination w0 0 + w0 1 - v2 + a * u2 1 - a * w1 0 - a * w1 1 + a ^ 2 * u2 2
      have h2 : a * ((a + 1) * (H 2 0 0 + H 2 0 1)) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left ha
    exact (mul_eq_zero.mp hprod).resolve_left ha1
  have h21sum : H 2 1 0 + H 2 1 1 = 0 := by
    linear_combination u2 2 - h20sum
  have h01sum : H 0 1 0 + H 0 1 1 = 0 := by
    linear_combination u2 0 - w0 0 - w0 1 + a * h20sum
  have h10sum : H 1 0 0 + H 1 0 1 = 0 := by
    linear_combination u2 1 - w1 0 - w1 1 + a * h21sum
  have h011 : H 0 1 1 = -a * H 2 1 1 := by
    have h2 : 2 * (H 0 1 1 + a * H 2 1 1) = 0 := by
      linear_combination -v0 + h01sum + u1 0 + a * h21sum + a * u1 2
    have h0 : H 0 1 1 + a * H 2 1 1 = 0 :=
      (mul_eq_zero.mp h2).resolve_left (by norm_num)
    linear_combination h0
  have h100 : H 1 0 0 = -a * H 2 0 0 := by
    have h2 : 2 * (H 1 0 0 + a * H 2 0 0) = 0 := by
      linear_combination -v1 + h10sum + u0 1 + a * h20sum + a * u0 2
    have h0 : H 1 0 0 + a * H 2 0 0 = 0 :=
      (mul_eq_zero.mp h2).resolve_left (by norm_num)
    linear_combination h0
  have hpq : H 2 0 0 + H 2 1 1 = 0 := by
    have hprod : a * (a + 1) * (H 2 0 0 + H 2 1 1) = 0 := by
      linear_combination w2 2 - u0 0 - u1 0 - a * u0 1 - a * u1 1 + w0 0 + h011 + a * h100 + a * w1 1
    have h1 : (a + 1) * (H 2 0 0 + H 2 1 1) = 0 :=
      (mul_eq_zero.mp (by linear_combination hprod : a * ((a + 1) * (H 2 0 0 + H 2 1 1)) = 0)).resolve_left ha
    exact (mul_eq_zero.mp h1).resolve_left ha1
  have h200 : H 2 0 0 = 0 := by
    have hprod : 2 * a * (a + 1) * H 2 0 0 = 0 := by
      linear_combination -w2 0 + w0 0 + h01sum - h011 + a * h100 + a * w1 0 - a ^ 2 * h21sum +
        a * (a + 1) * hpq
    have h1 : a * ((a + 1) * H 2 0 0) = 0 :=
      (mul_eq_zero.mp (by linear_combination hprod : 2 * (a * ((a + 1) * H 2 0 0)) = 0)).resolve_left (by norm_num)
    have h2 : (a + 1) * H 2 0 0 = 0 := (mul_eq_zero.mp h1).resolve_left ha
    exact (mul_eq_zero.mp h2).resolve_left ha1
  have h211 : H 2 1 1 = 0 := by linear_combination hpq - h200
  have h201 : H 2 0 1 = 0 := by linear_combination h20sum - h200
  have h210 : H 2 1 0 = 0 := by linear_combination h21sum - h211
  have h011' : H 0 1 1 = 0 := by linear_combination h011 - a * h211
  have h010 : H 0 1 0 = 0 := by linear_combination h01sum - h011'
  have h100' : H 1 0 0 = 0 := by linear_combination h100 - a * h200
  have h101 : H 1 0 1 = 0 := by linear_combination h10sum - h100'
  have h000 : H 0 0 0 = 0 := by linear_combination w0 0 - a * h200
  have h001 : H 0 0 1 = 0 := by linear_combination w0 1 - a * h201
  have h110 : H 1 1 0 = 0 := by linear_combination w1 0 - a * h210
  have h111 : H 1 1 1 = 0 := by linear_combination w1 1 - a * h211
  have h002 : H 0 0 2 = 0 := by linear_combination u0 0 - h000
  have h012 : H 0 1 2 = 0 := by linear_combination u1 0 - h011'
  have h102 : H 1 0 2 = 0 := by linear_combination u0 1 - h100'
  have h112 : H 1 1 2 = 0 := by linear_combination u1 1 - h111
  have h202 : H 2 0 2 = 0 := by linear_combination u0 2 - h200
  have h212 : H 2 1 2 = 0 := by linear_combination u1 2 - h211
  intro i r c
  fin_cases i <;> fin_cases r <;> fin_cases c
  · exact h000
  · exact h001
  · exact h002
  · exact h010
  · exact h011'
  · exact h012
  · exact h100'
  · exact h101
  · exact h102
  · exact h110
  · exact h111
  · exact h112
  · exact h200
  · exact h201
  · exact h202
  · exact h210
  · exact h211
  · exact h212

private lemma block_12_zero (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ≠ 0)
    (hab1 : 1 - a * b ≠ 0)
    (K : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (w0 : ∀ c, K 0 0 c + a * K 2 0 c = 0)
    (w1 : ∀ c, K 1 1 c + a * K 2 1 c = 0)
    (w2 : ∀ c, K 0 0 c + K 0 1 c + a * (K 1 0 c + K 1 1 c) = 0)
    (v0 : ∀ r, K 0 r 0 + b * K 2 r 0 = 0)
    (v1 : ∀ r, K 1 r 1 + b * K 2 r 1 = 0)
    (v2 : ∀ r, K 0 r 0 + K 0 r 1 + b * (K 1 r 0 + K 1 r 1) = 0) :
    ∀ i r c, K i r c = 0 := by
  have h200 : K 2 0 0 = 0 :=
    (mul_eq_zero.mp (by linear_combination w0 0 - v0 0 : (a - b) * K 2 0 0 = 0)).resolve_left hab
  have h000 : K 0 0 0 = 0 := by linear_combination w0 0 - a * h200
  have h211 : K 2 1 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination w1 1 - v1 1 : (a - b) * K 2 1 1 = 0)).resolve_left hab
  have h111 : K 1 1 1 = 0 := by linear_combination w1 1 - a * h211
  have eq1 : b * K 1 0 0 = (a + b ^ 2) * K 2 0 1 := by
    linear_combination v2 0 - h000 - w0 1 - b * v1 0
  have eq2 : a * K 1 0 0 = (b + a ^ 2) * K 2 1 0 := by
    linear_combination w2 0 - h000 - v0 1 - a * w1 0
  have eq3 : K 0 1 1 = a * (1 + b) * K 2 0 1 := by
    linear_combination w2 1 - w0 1 - a * v1 0 - a * h111
  have eq4 : K 0 1 1 = b * (1 + a) * K 2 1 0 := by
    linear_combination v2 1 - v0 1 - b * w1 0 - b * h111
  have h201 : K 2 0 1 = 0 := by
    have hprod : a * b * (a - b) * (1 - a * b) * K 2 0 1 = 0 := by
      linear_combination -b * (1 + a) * (a * eq1 - b * eq2) + b * (b + a ^ 2) * (eq3 - eq4)
    have h1 : b * ((a - b) * ((1 - a * b) * K 2 0 1)) = 0 :=
      (mul_eq_zero.mp (by linear_combination hprod : a * (b * ((a - b) * ((1 - a * b) * K 2 0 1))) = 0)).resolve_left ha
    have h2 : (a - b) * ((1 - a * b) * K 2 0 1) = 0 := (mul_eq_zero.mp h1).resolve_left hb
    have h3 : (1 - a * b) * K 2 0 1 = 0 := (mul_eq_zero.mp h2).resolve_left hab
    exact (mul_eq_zero.mp h3).resolve_left hab1
  have h011 : K 0 1 1 = 0 := by linear_combination eq3 + a * (1 + b) * h201
  have h100 : K 1 0 0 = 0 :=
    (mul_eq_zero.mp (by linear_combination eq1 + (a + b ^ 2) * h201 : b * K 1 0 0 = 0)).resolve_left hb
  have h210 : K 2 1 0 = 0 := by
    have h : (b + a ^ 2) * K 2 1 0 = 0 := by linear_combination -eq2 + a * h100
    have h' : b * (1 + a) * K 2 1 0 = 0 := by linear_combination -eq4 + h011
    have hsub : a * (a - b) * K 2 1 0 = 0 := by linear_combination h - h'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hsub : a * ((a - b) * K 2 1 0) = 0)).resolve_left ha)).resolve_left hab
  have h001 : K 0 0 1 = 0 := by linear_combination w0 1 - a * h201
  have h101 : K 1 0 1 = 0 := by linear_combination v1 0 - b * h201
  have h010 : K 0 1 0 = 0 := by linear_combination v0 1 - b * h210
  have h110 : K 1 1 0 = 0 := by linear_combination w1 0 - a * h210
  intro i r c
  fin_cases i <;> fin_cases r <;> fin_cases c
  · exact h000
  · exact h001
  · exact h010
  · exact h011
  · exact h100
  · exact h101
  · exact h110
  · exact h111
  · exact h200
  · exact h201
  · exact h210
  · exact h211

theorem OMA.solution :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2.H1 := by
  intro k hk
  dsimp only
  set b := 2 * k
  set c := 2 * k + 1
  set r := 3 * b * c ⌈/⌉ (3 + b + c - 2)
  set D := 2 * (3 * b * c) + 1
  have hr : r = 3 * k := ceilDiv_three_2k_2k1 k
  have hD_lt : ∀ s : Fin k, s.val + 1 < D := by
    intro s
    have hs := s.isLt
    dsimp only [D, b, c]
    nlinarith
  have h1_lt : 1 < D := by
    dsimp only [D, b, c]
    nlinarith
  have h0_lt : 0 < D := by omega
  let e : Fin 3 × Fin k ≃ Fin r :=
    (finProdFinEquiv.trans (Equiv.cast (congrArg Fin hr.symm)))
  let e0 (s : Fin k) : Fin b := ⟨2 * s.val, by omega⟩
  let e1 (s : Fin k) : Fin b := ⟨2 * s.val + 1, by omega⟩
  let f0 (s : Fin k) : Fin c := ⟨2 * s.val, by omega⟩
  let f1 (s : Fin k) : Fin c := ⟨2 * s.val + 1, by omega⟩
  let fLast : Fin c := ⟨2 * k, by omega⟩
  let xP : Fin 3 × Fin k → Fin 3 → Fin D := fun ⟨g, s⟩ i =>
    match g, i with
    | ⟨0, _⟩, ⟨0, _⟩ => ⟨1, h1_lt⟩
    | ⟨0, _⟩, ⟨1, _⟩ => ⟨0, h0_lt⟩
    | ⟨0, _⟩, ⟨2, _⟩ => ⟨s.val + 1, hD_lt s⟩
    | ⟨1, _⟩, ⟨0, _⟩ => ⟨0, h0_lt⟩
    | ⟨1, _⟩, ⟨1, _⟩ => ⟨1, h1_lt⟩
    | ⟨1, _⟩, ⟨2, _⟩ => ⟨s.val + 1, hD_lt s⟩
    | ⟨2, _⟩, ⟨0, _⟩ => ⟨1, h1_lt⟩
    | ⟨2, _⟩, ⟨1, _⟩ => ⟨s.val + 1, hD_lt s⟩
    | ⟨2, _⟩, ⟨2, _⟩ => ⟨0, h0_lt⟩
  let yP : Fin 3 × Fin k → Fin b → Fin D := fun ⟨g, s⟩ j =>
    match g with
    | ⟨0, _⟩ => if j = e0 s then ⟨1, h1_lt⟩ else ⟨0, h0_lt⟩
    | ⟨1, _⟩ => if j = e1 s then ⟨1, h1_lt⟩ else ⟨0, h0_lt⟩
    | ⟨2, _⟩ => if j = e0 s ∨ j = e1 s then ⟨1, h1_lt⟩ else ⟨0, h0_lt⟩
  let zP : Fin 3 × Fin k → Fin c → Fin D := fun ⟨g, s⟩ m =>
    match g with
    | ⟨0, _⟩ => if m = f0 s ∨ m = fLast then ⟨1, h1_lt⟩ else ⟨0, h0_lt⟩
    | ⟨1, _⟩ => if m = f1 s ∨ m = fLast then ⟨1, h1_lt⟩ else ⟨0, h0_lt⟩
    | ⟨2, _⟩ => if m = f0 s ∨ m = f1 s then ⟨1, h1_lt⟩ else ⟨0, h0_lt⟩
  refine ⟨fun t => xP (e.symm t), fun t => yP (e.symm t), fun t => zP (e.symm t), ?_⟩
  have hspan :=
    RectangularPencilEngine.augmented_span_of_annihilator
      (𝕜 := ℂ) (I := Fin 3) (J := Fin b) (K := Fin c) (P := Fin 3 × Fin k) (Q := Empty)
      (fun p i => ((xP p i).val : ℂ))
      (fun p j => ((yP p j).val : ℂ))
      (fun p m => ((zP p m).val : ℂ))
      Empty.elim Empty.elim
      (by
        intro H hu hv hw _
        have h_u0 : ∀ (s : Fin k) (i : Fin 3), H i (e0 s) (f0 s) + H i (e0 s) fLast = 0 := by
          intro s i
          have h := hu (0, s) i
          have hne : f0 s ≠ fLast := by
            intro heq; have := congrArg Fin.val heq; dsimp only [f0, fLast] at this; omega
          have hy : ∀ j : Fin b, ((yP (0, s) j).val : ℂ) = if j = e0 s then 1 else 0 := by
            intro j; dsimp only [yP]; split_ifs <;> simp
          have hz : ∀ m : Fin c, ((zP (0, s) m).val : ℂ) = if m = f0 s ∨ m = fLast then 1 else 0 := by
            intro m; dsimp only [zP]; split_ifs <;> simp
          simp_rw [hy, hz] at h
          have hpair : ∀ g : Fin c → ℂ,
              (∑ m : Fin c, if m = f0 s ∨ m = fLast then g m else 0) = g (f0 s) + g fLast := by
            intro g
            rw [← Finset.sum_filter, show (Finset.univ.filter fun m : Fin c => m = f0 s ∨ m = fLast) =
              {f0 s, fLast} by ext m; simp, Finset.sum_pair hne]
          have h' : (∑ m : Fin c, if m = f0 s ∨ m = fLast then H i (e0 s) m else 0) = 0 := by
            have h1 : (∑ j : Fin b, if j = e0 s then
                (∑ m : Fin c, if m = f0 s ∨ m = fLast then H i j m else 0) else 0) = 0 := by
              refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
              split_ifs with hj
              · refine Finset.sum_congr rfl fun m _ => ?_
                split_ifs <;> simp
              · simp
            simpa [Finset.sum_ite_eq', Finset.mem_univ] using h1
          rw [hpair] at h'
          exact h'
        have h_u1 : ∀ (s : Fin k) (i : Fin 3), H i (e1 s) (f1 s) + H i (e1 s) fLast = 0 := by
          intro s i
          have h := hu (1, s) i
          have hne : f1 s ≠ fLast := by
            intro heq; have := congrArg Fin.val heq; dsimp only [f1, fLast] at this; omega
          have hy : ∀ j : Fin b, ((yP (1, s) j).val : ℂ) = if j = e1 s then 1 else 0 := by
            intro j; dsimp only [yP]; split_ifs <;> simp
          have hz : ∀ m : Fin c, ((zP (1, s) m).val : ℂ) = if m = f1 s ∨ m = fLast then 1 else 0 := by
            intro m; dsimp only [zP]; split_ifs <;> simp
          simp_rw [hy, hz] at h
          have hpair : ∀ g : Fin c → ℂ,
              (∑ m : Fin c, if m = f1 s ∨ m = fLast then g m else 0) = g (f1 s) + g fLast := by
            intro g
            rw [← Finset.sum_filter, show (Finset.univ.filter fun m : Fin c => m = f1 s ∨ m = fLast) =
              {f1 s, fLast} by ext m; simp, Finset.sum_pair hne]
          have h' : (∑ m : Fin c, if m = f1 s ∨ m = fLast then H i (e1 s) m else 0) = 0 := by
            have h1 : (∑ j : Fin b, if j = e1 s then
                (∑ m : Fin c, if m = f1 s ∨ m = fLast then H i j m else 0) else 0) = 0 := by
              refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
              split_ifs with hj
              · refine Finset.sum_congr rfl fun m _ => ?_
                split_ifs <;> simp
              · simp
            simpa [Finset.sum_ite_eq', Finset.mem_univ] using h1
          rw [hpair] at h'
          exact h'
        have h_u2 : ∀ (s : Fin k) (i : Fin 3),
            H i (e0 s) (f0 s) + H i (e0 s) (f1 s) + H i (e1 s) (f0 s) + H i (e1 s) (f1 s) = 0 := by
          intro s i
          have h := hu (2, s) i
          have hne_e : e0 s ≠ e1 s := by
            intro heq; have := congrArg Fin.val heq; dsimp only [e0, e1] at this; omega
          have hne_f : f0 s ≠ f1 s := by
            intro heq; have := congrArg Fin.val heq; dsimp only [f0, f1] at this; omega
          have hy : ∀ j : Fin b, ((yP (2, s) j).val : ℂ) = if j = e0 s ∨ j = e1 s then 1 else 0 := by
            intro j; dsimp only [yP]; split_ifs <;> simp
          have hz : ∀ m : Fin c, ((zP (2, s) m).val : ℂ) = if m = f0 s ∨ m = f1 s then 1 else 0 := by
            intro m; dsimp only [zP]; split_ifs <;> simp
          simp_rw [hy, hz] at h
          have hpair_e : ∀ g : Fin b → ℂ,
              (∑ j : Fin b, if j = e0 s ∨ j = e1 s then g j else 0) = g (e0 s) + g (e1 s) := by
            intro g
            rw [← Finset.sum_filter, show (Finset.univ.filter fun j : Fin b => j = e0 s ∨ j = e1 s) =
              {e0 s, e1 s} by ext j; simp, Finset.sum_pair hne_e]
          have hpair_f : ∀ g : Fin c → ℂ,
              (∑ m : Fin c, if m = f0 s ∨ m = f1 s then g m else 0) = g (f0 s) + g (f1 s) := by
            intro g
            rw [← Finset.sum_filter, show (Finset.univ.filter fun m : Fin c => m = f0 s ∨ m = f1 s) =
              {f0 s, f1 s} by ext m; simp, Finset.sum_pair hne_f]
          have h' : (∑ j : Fin b, if j = e0 s ∨ j = e1 s then
              (∑ m : Fin c, if m = f0 s ∨ m = f1 s then H i j m else 0) else 0) = 0 := by
            refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
            split_ifs with hj
            · refine Finset.sum_congr rfl fun m _ => ?_
              split_ifs <;> simp
            · simp
          rw [hpair_e, hpair_f, hpair_f] at h'
          linear_combination h'
        have h_v0 : ∀ (s : Fin k) (j : Fin b),
            H 0 j (f0 s) + H 0 j fLast + ((s.val + 1 : ℕ) : ℂ) * (H 2 j (f0 s) + H 2 j fLast) = 0 := by
          intro s j
          have h := hv (0, s) j
          have hne : f0 s ≠ fLast := by
            intro heq; have := congrArg Fin.val heq; dsimp only [f0, fLast] at this; omega
          have hz : ∀ m : Fin c, ((zP (0, s) m).val : ℂ) = if m = f0 s ∨ m = fLast then 1 else 0 := by
            intro m; dsimp only [zP]; split_ifs <;> simp
          have hpair : ∀ g : Fin c → ℂ,
              (∑ m : Fin c, if m = f0 s ∨ m = fLast then g m else 0) = g (f0 s) + g fLast := by
            intro g
            rw [← Finset.sum_filter, show (Finset.univ.filter fun m : Fin c => m = f0 s ∨ m = fLast) =
              {f0 s, fLast} by ext m; simp, Finset.sum_pair hne]
          simp only [Fin.sum_univ_three, xP, hz, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul] at h
          have h' : (∑ m : Fin c, if m = f0 s ∨ m = fLast then H 0 j m else 0) +
              ((s.val + 1 : ℕ) : ℂ) * (∑ m : Fin c, if m = f0 s ∨ m = fLast then H 2 j m else 0) = 0 := by
            simpa [Finset.mul_sum, mul_ite, ite_mul, mul_assoc] using h
          rw [hpair, hpair] at h'
          exact h'
        have h_v1 : ∀ (s : Fin k) (j : Fin b),
            H 1 j (f1 s) + H 1 j fLast + ((s.val + 1 : ℕ) : ℂ) * (H 2 j (f1 s) + H 2 j fLast) = 0 := by
          intro s j
          have h := hv (1, s) j
          have hne : f1 s ≠ fLast := by
            intro heq; have := congrArg Fin.val heq; dsimp only [f1, fLast] at this; omega
          have hz : ∀ m : Fin c, ((zP (1, s) m).val : ℂ) = if m = f1 s ∨ m = fLast then 1 else 0 := by
            intro m; dsimp only [zP]; split_ifs <;> simp
          have hpair : ∀ g : Fin c → ℂ,
              (∑ m : Fin c, if m = f1 s ∨ m = fLast then g m else 0) = g (f1 s) + g fLast := by
            intro g
            rw [← Finset.sum_filter, show (Finset.univ.filter fun m : Fin c => m = f1 s ∨ m = fLast) =
              {f1 s, fLast} by ext m; simp, Finset.sum_pair hne]
          simp only [Fin.sum_univ_three, xP, hz, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul] at h
          have h' : (∑ m : Fin c, if m = f1 s ∨ m = fLast then H 1 j m else 0) +
              ((s.val + 1 : ℕ) : ℂ) * (∑ m : Fin c, if m = f1 s ∨ m = fLast then H 2 j m else 0) = 0 := by
            simpa [Finset.mul_sum, mul_ite, ite_mul, mul_assoc] using h
          rw [hpair, hpair] at h'
          exact h'
        have h_v2 : ∀ (s : Fin k) (j : Fin b),
            H 0 j (f0 s) + H 0 j (f1 s) + ((s.val + 1 : ℕ) : ℂ) * (H 1 j (f0 s) + H 1 j (f1 s)) = 0 := by
          intro s j
          have h := hv (2, s) j
          have hne : f0 s ≠ f1 s := by
            intro heq; have := congrArg Fin.val heq; dsimp only [f0, f1] at this; omega
          have hz : ∀ m : Fin c, ((zP (2, s) m).val : ℂ) = if m = f0 s ∨ m = f1 s then 1 else 0 := by
            intro m; dsimp only [zP]; split_ifs <;> simp
          have hpair : ∀ g : Fin c → ℂ,
              (∑ m : Fin c, if m = f0 s ∨ m = f1 s then g m else 0) = g (f0 s) + g (f1 s) := by
            intro g
            rw [← Finset.sum_filter, show (Finset.univ.filter fun m : Fin c => m = f0 s ∨ m = f1 s) =
              {f0 s, f1 s} by ext m; simp, Finset.sum_pair hne]
          simp only [Fin.sum_univ_three, xP, hz, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul] at h
          have h' : (∑ m : Fin c, if m = f0 s ∨ m = f1 s then H 0 j m else 0) +
              ((s.val + 1 : ℕ) : ℂ) * (∑ m : Fin c, if m = f0 s ∨ m = f1 s then H 1 j m else 0) = 0 := by
            simpa [Finset.mul_sum, mul_ite, ite_mul, mul_assoc] using h
          rw [hpair, hpair] at h'
          exact h'
        have h_w0 : ∀ (s : Fin k) (m : Fin c),
            H 0 (e0 s) m + ((s.val + 1 : ℕ) : ℂ) * H 2 (e0 s) m = 0 := by
          intro s m
          have h := hw (0, s) m
          have hy : ∀ j : Fin b, ((yP (0, s) j).val : ℂ) = if j = e0 s then 1 else 0 := by
            intro j; dsimp only [yP]; split_ifs <;> simp
          simp only [Fin.sum_univ_three, xP, hy, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul,
            ite_mul, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
          simpa using h
        have h_w1 : ∀ (s : Fin k) (m : Fin c),
            H 1 (e1 s) m + ((s.val + 1 : ℕ) : ℂ) * H 2 (e1 s) m = 0 := by
          intro s m
          have h := hw (1, s) m
          have hy : ∀ j : Fin b, ((yP (1, s) j).val : ℂ) = if j = e1 s then 1 else 0 := by
            intro j; dsimp only [yP]; split_ifs <;> simp
          simp only [Fin.sum_univ_three, xP, hy, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul,
            zero_add, ite_mul, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
          simpa using h
        have h_w2 : ∀ (s : Fin k) (m : Fin c),
            H 0 (e0 s) m + H 0 (e1 s) m + ((s.val + 1 : ℕ) : ℂ) * (H 1 (e0 s) m + H 1 (e1 s) m) = 0 := by
          intro s m
          have h := hw (2, s) m
          have hne : e0 s ≠ e1 s := by
            intro heq; have := congrArg Fin.val heq; dsimp only [e0, e1] at this; omega
          have hy : ∀ j : Fin b, ((yP (2, s) j).val : ℂ) = if j = e0 s ∨ j = e1 s then 1 else 0 := by
            intro j; dsimp only [yP]; split_ifs <;> simp
          have hpair : ∀ g : Fin b → ℂ,
              (∑ j : Fin b, if j = e0 s ∨ j = e1 s then g j else 0) = g (e0 s) + g (e1 s) := by
            intro g
            rw [← Finset.sum_filter, show (Finset.univ.filter fun j : Fin b => j = e0 s ∨ j = e1 s) =
              {e0 s, e1 s} by ext j; simp, Finset.sum_pair hne]
          simp only [Fin.sum_univ_three, xP, hy, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul] at h
          have h' : (∑ j : Fin b, if j = e0 s ∨ j = e1 s then H 0 j m else 0) +
              ((s.val + 1 : ℕ) : ℂ) * (∑ j : Fin b, if j = e0 s ∨ j = e1 s then H 1 j m else 0) = 0 := by
            simpa [Finset.mul_sum, mul_ite, ite_mul, mul_assoc] using h
          rw [hpair, hpair] at h'
          exact h'
        have hdiag : ∀ (t : Fin k) (i : Fin 3) (r : Fin 2) (q : Fin 3),
            H i (if r = 0 then e0 t else e1 t) (match q with | ⟨0, _⟩ => f0 t | ⟨1, _⟩ => f1 t | ⟨2, _⟩ => fLast) = 0 := by
          intro t
          let H18 : Fin 3 → Fin 2 → Fin 3 → ℂ := fun i r q =>
            H i (if r = 0 then e0 t else e1 t) (match q with | ⟨0, _⟩ => f0 t | ⟨1, _⟩ => f1 t | ⟨2, _⟩ => fLast)
          have ha : ((t.val + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have ha1 : ((t.val + 1 : ℕ) : ℂ) + 1 ≠ 0 := by
            exact_mod_cast (by omega : t.val + 1 + 1 ≠ 0)
          exact block_18_zero ((t.val + 1 : ℕ) : ℂ) ha ha1 H18
            (fun i => h_u0 t i)
            (h_v0 t (e1 t))
            (fun q => by fin_cases q <;> exact h_w0 t _)
            (fun i => h_u1 t i)
            (h_v1 t (e0 t))
            (fun q => by fin_cases q <;> exact h_w1 t _)
            (fun i => h_u2 t i)
            (h_v2 t (e0 t))
            (fun q => by fin_cases q <;> exact h_w2 t _)
        have hlast : ∀ (i : Fin 3) (j : Fin b), H i j fLast = 0 := by
          intro i j
          let t : Fin k := ⟨j.val / 2, by omega⟩
          by_cases heven : j.val % 2 = 0
          · have hj : j = e0 t := Fin.ext (by dsimp only [e0, t]; omega)
            rw [hj]
            exact hdiag t i 0 2
          · have hj : j = e1 t := Fin.ext (by dsimp only [e1, t]; omega)
            rw [hj]
            exact hdiag t i 1 2
        have hoff : ∀ (t s : Fin k), t ≠ s → ∀ (i : Fin 3) (r q : Fin 2),
            H i (if r = 0 then e0 t else e1 t) (if q = 0 then f0 s else f1 s) = 0 := by
          intro t s hts
          let K12 : Fin 3 → Fin 2 → Fin 2 → ℂ := fun i r q =>
            H i (if r = 0 then e0 t else e1 t) (if q = 0 then f0 s else f1 s)
          have ha : ((t.val + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hb : ((s.val + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hne_ts : t.val ≠ s.val := fun h => hts (Fin.ext h)
          have hab : ((t.val + 1 : ℕ) : ℂ) - ((s.val + 1 : ℕ) : ℂ) ≠ 0 := by
            intro h
            have heq : ((t.val + 1 : ℕ) : ℂ) = ((s.val + 1 : ℕ) : ℂ) := sub_eq_zero.mp h
            have hnat : t.val + 1 = s.val + 1 := Nat.cast_injective heq
            omega
          have hab1 : 1 - ((t.val + 1 : ℕ) : ℂ) * ((s.val + 1 : ℕ) : ℂ) ≠ 0 := by
            intro h
            have heq : (1 : ℂ) = (((t.val + 1) * (s.val + 1) : ℕ) : ℂ) := by
              rw [Nat.cast_mul]; exact sub_eq_zero.mp h
            have hnat : 1 = (t.val + 1) * (s.val + 1) := by
              exact_mod_cast heq
            have hge : 1 ≤ t.val ∨ 1 ≤ s.val := by omega
            rcases hge with ht | hs <;> nlinarith
          exact block_12_zero ((t.val + 1 : ℕ) : ℂ) ((s.val + 1 : ℕ) : ℂ) ha hb hab hab1 K12
            (fun q => by fin_cases q <;> exact h_w0 t _)
            (fun q => by fin_cases q <;> exact h_w1 t _)
            (fun q => by fin_cases q <;> exact h_w2 t _)
            (fun r => by
              fin_cases r
              · simpa [K12, hlast] using h_v0 s (e0 t)
              · simpa [K12, hlast] using h_v0 s (e1 t))
            (fun r => by
              fin_cases r
              · simpa [K12, hlast] using h_v1 s (e0 t)
              · simpa [K12, hlast] using h_v1 s (e1 t))
            (fun r => by
              fin_cases r
              · exact h_v2 s (e0 t)
              · exact h_v2 s (e1 t))
        funext i j m
        by_cases hm : m = fLast
        · rw [hm]; exact hlast i j
        · have hmlt : m.val < 2 * k := by
            have := m.isLt
            have hne : m.val ≠ 2 * k := fun h => hm (Fin.ext h)
            omega
          let t : Fin k := ⟨j.val / 2, by omega⟩
          let s : Fin k := ⟨m.val / 2, by omega⟩
          have hj_eq : j = if j.val % 2 = 0 then e0 t else e1 t := by
            split_ifs with h <;> exact Fin.ext (by dsimp only [e0, e1, t]; omega)
          have hm_eq : m = if m.val % 2 = 0 then f0 s else f1 s := by
            split_ifs with h <;> exact Fin.ext (by dsimp only [f0, f1, s]; omega)
          by_cases hts : t = s
          · rw [hts] at hj_eq
            rw [hj_eq, hm_eq]
            split_ifs with h1 h2
            · exact hdiag s i 0 0
            · exact hdiag s i 0 1
            · exact hdiag s i 1 0
            · exact hdiag s i 1 1
          · rw [hj_eq, hm_eq]
            split_ifs with h1 h2
            · exact hoff t s hts i 0 0
            · exact hoff t s hts i 0 1
            · exact hoff t s hts i 1 0
            · exact hoff t s hts i 1 1)
  intro T
  obtain ⟨u, v, w, _, hT⟩ := hspan T
  refine ⟨fun t => u (e.symm t), fun t => v (e.symm t), fun t => w (e.symm t), fun i j m => ?_⟩
  have h1 := hT i j m
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1
  rw [h1]
  exact (Equiv.sum_comp e.symm (fun p =>
    u p i * (((yP p j).val : ℂ) * ((zP p m).val : ℂ)) +
      ((xP p i).val : ℂ) * (v p j * ((zP p m).val : ℂ)) +
      ((xP p i).val : ℂ) * (((yP p j).val : ℂ) * w p m))).symm

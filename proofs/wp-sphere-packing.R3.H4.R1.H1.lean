import OMAReductions.R_wp_sphere_packing_R3_H4_R1

/-!
# Covering-radius bound for the 7-dimensional Hamming simplex lattice

Proves `OMA.R_wp_sphere_packing_R3_H4_R1.H1`: every point `x` in `[0, 2)^7` lies
within Euclidean distance `√3` of `c a + 2 z` for some codeword `c a` of the
`[7, 3, 4]` binary simplex code and some integer vector `z : Fin 7 → ℤ`.

Credit: @mauricerobert2004-sys
-/

private def simplexCode : Fin 8 → Fin 7 → ℝ :=
  ![![0, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 1, 0, 1], ![0, 1, 1, 0, 0, 1, 1], ![1, 1, 0, 0, 1, 1, 0],
    ![0, 0, 0, 1, 1, 1, 1], ![1, 0, 1, 1, 0, 1, 0], ![0, 1, 1, 1, 1, 0, 0], ![1, 1, 0, 1, 0, 0, 1]]

private lemma simplexCode_zero_or_one (a : Fin 8) (i : Fin 7) :
    simplexCode a i = 0 ∨ simplexCode a i = 1 := by
  fin_cases a <;> fin_cases i <;> simp [simplexCode]

private lemma sum_walsh (s : Fin 7 → ℝ) :
    ∑ a : Fin 8, ∑ i : Fin 7, (1 - 2 * simplexCode a i) * s i = 0 := by
  simp only [Fin.sum_univ_eight, Fin.sum_univ_seven, simplexCode,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma sum_walsh_sq (s : Fin 7 → ℝ) :
    ∑ a : Fin 8, (∑ i : Fin 7, (1 - 2 * simplexCode a i) * s i) ^ 2 =
      8 * ∑ i : Fin 7, (s i) ^ 2 := by
  simp only [Fin.sum_univ_eight, Fin.sum_univ_seven, simplexCode,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem OMA.solution : OMA.R_wp_sphere_packing_R3_H4_R1.H1 := by
  intro x hx
  let t : Fin 7 → ℝ := fun i => if x i ≤ 1 then x i else 2 - x i
  have ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i
    have hxi := hx i
    dsimp only [t]
    split_ifs <;> constructor <;> linarith
  let s : Fin 7 → ℝ := fun i => 2 * t i - 1
  have hs : ∀ i, -1 ≤ s i ∧ s i ≤ 1 := by
    intro i
    have hti := ht i
    dsimp only [s]
    constructor <;> linarith
  let z : Fin 8 → Fin 7 → ℤ := fun a i => if simplexCode a i = 0 ∧ 1 < x i then 1 else 0
  have hcoord : ∀ (a : Fin 8) (i : Fin 7),
      (x i - (simplexCode a i + 2 * (z a i : ℝ))) ^ 2 =
        (1 + (s i) ^ 2) / 4 + (1 - 2 * simplexCode a i) * s i / 2 := by
    intro a i
    rcases simplexCode_zero_or_one a i with hc | hc
    · by_cases hle : x i ≤ 1
      · have hnot : ¬ (1 < x i) := by linarith
        simp only [z, hc, hnot, and_false, ↓reduceIte, Int.cast_zero, s, t, hle]
        ring
      · have hgt : 1 < x i := by linarith
        simp only [z, hc, hgt, and_self, ↓reduceIte, Int.cast_one, s, t, hle]
        ring
    · by_cases hle : x i ≤ 1
      · simp only [z, hc, one_ne_zero, false_and, ↓reduceIte, Int.cast_zero, s, t, hle]
        ring
      · simp only [z, hc, one_ne_zero, false_and, ↓reduceIte, Int.cast_zero, s, t, hle]
        ring
  let y : Fin 8 → ℝ := fun a => ∑ i : Fin 7, (1 - 2 * simplexCode a i) * s i
  let S : ℝ := ∑ i : Fin 7, (s i) ^ 2
  have hy_sum : ∑ a : Fin 8, y a = 0 := sum_walsh s
  have hy_sq : ∑ a : Fin 8, (y a) ^ 2 = 8 * S := sum_walsh_sq s
  have hy_le : ∀ a : Fin 8, y a ≤ 7 := by
    intro a
    calc
      y a = ∑ i : Fin 7, (1 - 2 * simplexCode a i) * s i := rfl
      _ ≤ ∑ _i : Fin 7, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hsi := hs i
        rcases simplexCode_zero_or_one a i with hc | hc <;> rw [hc] <;> linarith
      _ = 7 := by norm_num
  have hS_le : S ≤ 7 := by
    calc
      S = ∑ i : Fin 7, (s i) ^ 2 := rfl
      _ ≤ ∑ _i : Fin 7, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hsi := hs i
        nlinarith
      _ = 7 := by norm_num
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
  have hprod : 0 ≤ ∑ a : Fin 8, (y a - y a₀) * (7 - y a) := by
    refine Finset.sum_nonneg fun a _ => ?_
    exact mul_nonneg (sub_nonneg.mpr (ha₀ a (Finset.mem_univ a))) (sub_nonneg.mpr (hy_le a))
  have hexpand : ∑ a : Fin 8, (y a - y a₀) * (7 - y a) = -8 * S - 56 * y a₀ := by
    have h1 : ∀ a : Fin 8,
        (y a - y a₀) * (7 - y a) = (7 + y a₀) * y a - (y a) ^ 2 - 7 * y a₀ := by
      intro a; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hy_sum, hy_sq]
    ring
  have hm : y a₀ ≤ -S / 7 := by linarith
  refine ⟨a₀, z a₀, ?_⟩
  rw [EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  have hdist_sq :
      ∑ i : Fin 7, ‖x i - (simplexCode a₀ i + 2 * (z a₀ i : ℝ))‖ ^ 2 =
        (7 + S) / 4 + y a₀ / 2 := by
    have hnorm : ∀ i : Fin 7,
        ‖x i - (simplexCode a₀ i + 2 * (z a₀ i : ℝ))‖ ^ 2 =
          (x i - (simplexCode a₀ i + 2 * (z a₀ i : ℝ))) ^ 2 := by
      intro i
      rw [Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm, hcoord, Finset.sum_add_distrib, ← Finset.sum_div]
    have hsum1 : ∑ i : Fin 7, (1 + (s i) ^ 2) = 7 + S := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num [S]
    rw [hsum1]
  change ∑ i : Fin 7, ‖x i - (simplexCode a₀ i + 2 * (z a₀ i : ℝ))‖ ^ 2 ≤ 3
  rw [hdist_sq]
  linarith

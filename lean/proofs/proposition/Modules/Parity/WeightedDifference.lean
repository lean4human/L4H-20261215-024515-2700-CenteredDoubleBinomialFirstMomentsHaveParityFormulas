import Mathlib

/-! Absolute differences as weighted cumulative sums on a finite ordered set. -/

open Finset

theorem ParityVariation.prefix_split {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (v : ι → ℚ) (i : ι) (hi : i ∈ s) :
    (∑ j ∈ s, if j < i then v j else 0) =
      (∑ j ∈ s, if j ≤ i then v j else 0) - v i := by
  have h : (∑ j ∈ s, if j = i then v j else 0) = v i := by
    simp [hi]
  rw [← h, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with hj | hj | hj
  · simp [hj, hj.le, hj.ne]
  · simp [hj]
  · simp [hj.not_ge, hj.not_gt, hj.ne']

theorem ParityVariation.suffix_split {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (v : ι → ℚ) (i : ι) :
    (∑ j ∈ s, if i < j then v j else 0) =
      (∑ j ∈ s, v j) - ∑ j ∈ s, if j ≤ i then v j else 0 := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rcases le_or_gt j i with hj | hj
  · simp [hj, hj.not_gt]
  · simp [hj, hj.not_ge]

theorem ParityVariation.sum_formula {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (w f : ι → ℚ)
    (hmono : MonotoneOn f (s : Set ι)) (hzero : (∑ j ∈ s, w j * f j) = 0) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * |f i - f j|) =
      ∑ i ∈ s, (-4 * w i * (∑ j ∈ s, if j ≤ i then w j * f j else 0) +
        2 * (w i) ^ 2 * f i) := by
  let h : ι → ι → ℚ := fun i j => if j < i then w i * w j * (f i - f j) else 0
  have habs : (∑ i ∈ s, ∑ j ∈ s, w i * w j * |f i - f j|) =
      (∑ i ∈ s, ∑ j ∈ s, (h i j + h j i)) := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rcases lt_trichotomy j i with hij | rfl | hij
    · have hf := hmono hj hi hij.le
      simp [h, hij, hij.not_gt, abs_of_nonneg (sub_nonneg.mpr hf)]
    · simp [h]
    · have hf := hmono hi hj hij.le
      simp [h, hij, hij.not_gt, abs_of_nonpos (sub_nonpos.mpr hf)]
      simp [mul_comm]
  have hswap : (∑ i ∈ s, ∑ j ∈ s, h j i) = ∑ i ∈ s, ∑ j ∈ s, h i j := sum_comm
  have hsplit : (∑ i ∈ s, ∑ j ∈ s, h i j) =
      (∑ j ∈ s, w j * ∑ i ∈ s, if j < i then w i * f i else 0) -
        (∑ i ∈ s, w i * ∑ j ∈ s, if j < i then w j * f j else 0) := by
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s,
          (w j * (if j < i then w i * f i else 0) -
            w i * (if j < i then w j * f j else 0)) := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        by_cases hij : j < i
        · simp only [h, hij, ite_true]
          ring
        · simp [h, hij]
      _ = _ := by
        simp only [sum_sub_distrib, mul_sum]
        congr 1
        exact sum_comm
  rw [habs]
  simp only [sum_add_distrib, hswap]
  rw [← two_mul, hsplit]
  simp only [ParityVariation.suffix_split s (fun j => w j * f j), hzero, zero_sub]
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [ParityVariation.prefix_split s (fun j => w j * f j) i hi]
  ring

import Parity.BinomialRecurrence
import Parity.PolynomialReduction

/-! Rational normalized moments of even and odd polynomial integrands. -/

open Finset Polynomial

theorem ParityAlgebra.expand_at (p : ParityAlgebra.Bivariate) (n x : ℚ) :
    ParityAlgebra.atPoint n x p =
      ∑ j ∈ range (p.natDegree + 1), (p.coeff j).eval n * x ^ j := by
  exact Polynomial.eval₂_eq_sum_range (Polynomial.evalRingHom n) x

theorem ParityAlgebra.expand_projection (p : ParityAlgebra.Bivariate) (n x : ℚ)
    (odd : Bool) (hp : ParityAlgebra.atPoint n (-x) p =
      (if odd then -1 else 1) * ParityAlgebra.atPoint n x p) :
    ParityAlgebra.atPoint n x p =
      ∑ j ∈ range (p.natDegree + 1),
        if (if odd then j % 2 = 1 else j % 2 = 0) then (p.coeff j).eval n * x ^ j else 0 := by
  let s : ℚ := if odd then -1 else 1
  have hsq : s * s = 1 := by cases odd <;> norm_num [s]
  calc
    _ = (ParityAlgebra.atPoint n x p + s * ParityAlgebra.atPoint n (-x) p) / 2 := by
      rw [hp]
      change _ = (_ + s * (s * _)) / 2
      rw [← mul_assoc, hsq, one_mul]
      ring
    _ = _ := by
      rw [ParityAlgebra.expand_at p n x, ParityAlgebra.expand_at p n (-x),
        mul_sum, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro j _
      by_cases hj : j % 2 = 1
      · have h : Odd j := ⟨j / 2, by omega⟩
        cases odd <;> simp [s, hj, h.neg_pow]; ring
      · have h : Even j := ⟨j / 2, by omega⟩
        have hj' : j % 2 = 0 := by omega
        cases odd <;> simp [s, hj', h.neg_pow]; ring

theorem ParityAlgebra.sum_scaled {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (c : κ → ℚ) (w : ι → ℚ) (f : ι → κ → ℚ) :
    (∑ i ∈ s, w i * (∑ j ∈ t, c j * f i j)) =
      ∑ j ∈ t, c j * (∑ i ∈ s, w i * f i j) := by
  calc
    _ = ∑ i ∈ s, ∑ j ∈ t, c j * (w i * f i j) := by
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [sum_comm]
      simp only [mul_sum]

theorem ParityAlgebra.full_even (p : ParityAlgebra.Bivariate)
    (hp : ∀ n x : ℚ, ParityAlgebra.atPoint n (-x) p = ParityAlgebra.atPoint n x p) :
    ∃ f : ℕ → ℚ, ParityProof.RationalSequence f ∧
      ∀ n : ℕ, (∑ i ∈ Icc (-(n : ℤ)) n,
        (ParityProof.weight n i) ^ 2 * ParityAlgebra.atPoint n (i : ℚ) p) =
        f n * ((4 * n).choose (2 * n) : ℚ) := by
  classical
  choose f hf he using fun j => ParityProof.full_power j 0
  let f' : ℕ → ℕ → ℚ := fun j n =>
    if j % 2 = 0 then f (j / 2) n else 0
  have hf' (j : ℕ) : ParityProof.RationalSequence (f' j) := by
    by_cases h : j % 2 = 0
    · simpa [f', h] using hf (j / 2)
    · simpa [f', h] using ParityProof.rational_eval (0 : Polynomial ℚ)
  refine ⟨fun n => ∑ j ∈ range (p.natDegree + 1), (p.coeff j).eval (n : ℚ) * f' j n,
    ParityProof.rational_sum _ _ (fun j _ =>
      ParityProof.rational_mul (ParityProof.rational_eval _) (hf' j)), ?_⟩
  intro n
  simp_rw [ParityAlgebra.expand_projection p (n : ℚ) _ false (by simp [hp])]
  simp only [Bool.false_eq_true, ite_false]
  conv_lhs =>
    enter [2, i]
    rw [show (∑ j ∈ range (p.natDegree + 1),
        if j % 2 = 0 then (p.coeff j).eval (n : ℚ) * (i : ℚ) ^ j else 0) =
        ∑ j ∈ range (p.natDegree + 1), (p.coeff j).eval (n : ℚ) *
          (if j % 2 = 0 then (i : ℚ) ^ j else 0) by
      apply sum_congr rfl
      intro j _
      split <;> simp_all]
  rw [ParityAlgebra.sum_scaled, sum_mul]
  apply sum_congr rfl
  intro j _
  by_cases h : j % 2 = 0
  · have hj : 2 * (j / 2) = j := by omega
    have hsum := he (j / 2) n
    rw [hj] at hsum
    simp only [f', h, ite_true, mul_assoc]
    simpa [ParityProof.basis, mul_comm] using
      congrArg (fun x : ℚ => (p.coeff j).eval (n : ℚ) * x) hsum
  · simp [f', h]

theorem ParityAlgebra.half_odd (p : ParityAlgebra.Bivariate)
    (hp : ∀ n x : ℚ, ParityAlgebra.atPoint n (-x) p = -ParityAlgebra.atPoint n x p) :
    ∃ f : ℕ → ℚ, ParityProof.RationalSequence f ∧
      ∀ n : ℕ, (∑ i ∈ range n, (ParityProof.weight n ((i : ℤ) + 1)) ^ 2 *
        ParityAlgebra.atPoint n ((i : ℚ) + 1) p) =
        f n * (((2 * n).choose n : ℚ) ^ 2) := by
  classical
  choose f hf he using fun j => ParityProof.half_power j 0
  let f' : ℕ → ℕ → ℚ := fun j n =>
    if j % 2 = 1 then f (j / 2) n else 0
  have hf' (j : ℕ) : ParityProof.RationalSequence (f' j) := by
    by_cases h : j % 2 = 1
    · simpa [f', h] using hf (j / 2)
    · simpa [f', h] using ParityProof.rational_eval (0 : Polynomial ℚ)
  refine ⟨fun n => ∑ j ∈ range (p.natDegree + 1), (p.coeff j).eval (n : ℚ) * f' j n,
    ParityProof.rational_sum _ _ (fun j _ =>
      ParityProof.rational_mul (ParityProof.rational_eval _) (hf' j)), ?_⟩
  intro n
  simp_rw [ParityAlgebra.expand_projection p (n : ℚ) _ true (by simp [hp])]
  simp only [ite_true]
  conv_lhs =>
    enter [2, i]
    rw [show (∑ j ∈ range (p.natDegree + 1),
        if j % 2 = 1 then (p.coeff j).eval (n : ℚ) * ((i : ℚ) + 1) ^ j else 0) =
        ∑ j ∈ range (p.natDegree + 1), (p.coeff j).eval (n : ℚ) *
          (if j % 2 = 1 then ((i : ℚ) + 1) ^ j else 0) by
      apply sum_congr rfl
      intro j _
      split <;> simp_all]
  rw [ParityAlgebra.sum_scaled, sum_mul]
  apply sum_congr rfl
  intro j _
  by_cases h : j % 2 = 1
  · have hj : 2 * (j / 2) + 1 = j := by omega
    have hsum := he (j / 2) n
    rw [hj] at hsum
    simp only [f', h, ite_true, mul_assoc]
    simpa [ParityProof.basis, mul_comm] using
      congrArg (fun x : ℚ => (p.coeff j).eval (n : ℚ) * x) hsum
  · simp [f', h]

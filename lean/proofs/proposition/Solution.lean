import Target
import Parity.PolynomialMoments
import Parity.WeightedDifference
import Parity.Intervals

/-! Apply the moment identities to both parities of the admitted exponent. -/

open Finset Polynomial

noncomputable def ParitySum.diff (n : ℕ) (g : ℤ → ℚ) (i : ℤ) : ℚ :=
  ((n : ℚ) + i) * g i - ((n : ℚ) - i) * g (i + 1)

noncomputable def ParitySum.join (n : ℕ) (g : ℤ → ℚ) (i : ℤ) : ℚ :=
  ((n : ℚ) + i) * g i + ((n : ℚ) - i) * g (i + 1)

theorem ParitySum.prefix (n : ℕ) (g : ℤ → ℚ) (i : ℤ) (hi : -(n : ℤ) ≤ i) :
    (∑ j ∈ Icc (-(n : ℤ)) i, ParityProof.weight n j * ParitySum.diff n g j) =
      -(((n : ℚ) - i) * ParityProof.weight n i * g (i + 1)) := by
  rw [ParityIntervals.interval_as_range]
  let r := (i + 1 - (-(n : ℤ))).toNat
  have hr : (-(n : ℤ)) + (r : ℤ) = i + 1 := by omega
  have ht := ParityProof.weighted_telescope n r (-(n : ℤ)) g
  rw [hr] at ht
  simp only [Int.cast_neg, Int.cast_natCast, add_neg_cancel, zero_mul, zero_sub] at ht
  have h := ParityProof.weight_step n i
  simp only [Int.cast_add, Int.cast_one] at ht
  calc
    _ = -(((n : ℚ) + ((i : ℚ) + 1)) * ParityProof.weight n (i + 1) * g (i + 1)) := by
      simpa only [ParitySum.diff, Int.cast_add, r] using ht
    _ = _ := by rw [← add_assoc, ← h]

theorem ParitySum.zero_total (n : ℕ) (g : ℤ → ℚ) :
    (∑ j ∈ Icc (-(n : ℤ)) n, ParityProof.weight n j * ParitySum.diff n g j) = 0 := by
  rw [ParitySum.prefix n g (n : ℤ) (by omega)]
  simp

theorem ParitySum.folded_positive (n : ℕ) (f : ℤ → ℚ) :
    (∑ i ∈ Icc (0 : ℤ) n, if i = 0 then f 0 else f i) =
      f 0 + (∑ k ∈ range n, f ((k : ℤ) + 1)) := by
  have hd : Disjoint ({0} : Finset ℤ) (Icc 1 (n : ℤ)) := by
    rw [disjoint_left]
    intro i hi hj
    simp only [mem_singleton, mem_Icc] at *
    omega
  have hset : ({0} : Finset ℤ) ∪ Icc 1 (n : ℤ) = Icc 0 (n : ℤ) := by
    ext i
    simp only [mem_union, mem_singleton, mem_Icc]
    omega
  rw [← hset, sum_union hd, sum_singleton]
  simp only [eq_self, ite_true, add_right_inj]
  rw [ParityIntervals.interval_as_range]
  have hn : ((n : ℤ) + 1 - 1).toNat = n := by omega
  rw [hn]
  apply sum_congr rfl
  intro k hk
  have hz : (k : ℤ) + 1 ≠ 0 := by omega
  simp [hz, add_comm]

theorem ParitySum.odd_reduction (n : ℕ) (g : ℤ → ℚ)
    (hm : MonotoneOn (ParitySum.diff n g) (Set.Icc (-(n : ℤ)) (n : ℤ))) :
    (∑ i ∈ Icc (-(n : ℤ)) n, ∑ j ∈ Icc (-(n : ℤ)) n,
      ParityProof.weight n i * ParityProof.weight n j *
        |ParitySum.diff n g i - ParitySum.diff n g j|) =
      2 * ∑ i ∈ Icc (-(n : ℤ)) n,
        (ParityProof.weight n i) ^ 2 * ParitySum.join n g i := by
  rw [ParityVariation.sum_formula _ _ _ (by simpa using hm) (ParitySum.zero_total n g), mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_Icc.mp hi
  rw [ParityIntervals.prefix _ _ _ _ hi'.2, ParitySum.prefix n g i hi'.1]
  unfold ParitySum.diff ParitySum.join
  ring

noncomputable def ParitySum.foldWeight (n : ℕ) (i : ℤ) : ℚ :=
  if i = 0 then ParityProof.weight n i else 2 * ParityProof.weight n i

theorem ParitySum.fold_total (n : ℕ) (g : ℤ → ℚ)
    (he : ∀ j, ParitySum.diff n g (-j) = ParitySum.diff n g j) :
    (∑ j ∈ Icc (0 : ℤ) n, ParitySum.foldWeight n j * ParitySum.diff n g j) = 0 := by
  have h := ParityIntervals.fold n (fun j => ParityProof.weight n j * ParitySum.diff n g j)
    (by intro j; rw [ParityProof.weight_symmetric, he])
  rw [ParitySum.zero_total] at h
  rw [h]
  apply sum_congr rfl
  intro j _
  by_cases hj : j = 0 <;> simp [ParitySum.foldWeight, hj, mul_assoc]

theorem ParitySum.fold_double (n : ℕ) (f : ℤ → ℚ) (hf : ∀ i, f (-i) = f i) :
    (∑ i ∈ Icc (-(n : ℤ)) n, ∑ j ∈ Icc (-(n : ℤ)) n,
      ParityProof.weight n i * ParityProof.weight n j * |f i - f j|) =
    ∑ i ∈ Icc (0 : ℤ) n, ∑ j ∈ Icc (0 : ℤ) n,
      ParitySum.foldWeight n i * ParitySum.foldWeight n j * |f i - f j| := by
  rw [ParityIntervals.fold n _ (by intro i; simp [ParityProof.weight_symmetric, hf])]
  apply sum_congr rfl
  intro i _
  rw [ParityIntervals.fold n _ (by intro j; simp [ParityProof.weight_symmetric, hf])]
  by_cases hi : i = 0
  · simp only [hi, ite_true]
    apply sum_congr rfl
    intro j _
    by_cases hj : j = 0
    · simp [ParitySum.foldWeight, hj]
    · simp [ParitySum.foldWeight, hj]
      ring
  · simp only [hi, ite_false, mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases hj : j = 0 <;> (simp [ParitySum.foldWeight, hi, hj]; ring)

theorem ParitySum.fold_prefix (n : ℕ) (g : ℤ → ℚ) (i : ℤ) (hi : i ∈ Icc 0 (n : ℤ))
    (he : ∀ j, ParitySum.diff n g (-j) = ParitySum.diff n g j) :
    (∑ j ∈ Icc (0 : ℤ) n, if j ≤ i then ParitySum.foldWeight n j * ParitySum.diff n g j else 0) =
      -2 * (((n : ℚ) - i) * ParityProof.weight n i * g (i + 1)) := by
  have hi' := mem_Icc.mp hi
  have hik : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi'.1
  have hkn : i.toNat ≤ n := by omega
  let f : ℤ → ℚ := fun j => ParityProof.weight n j * ParitySum.diff n g j
  have hsym (j : ℤ) : f (-j) = f j := by
    simp [f, ParityProof.weight_symmetric, he]
  rw [ParityIntervals.prefix _ _ _ _ hi'.2]
  calc
    _ = ∑ j ∈ Icc (-(i.toNat : ℤ)) (i.toNat : ℤ), f j := by
      rw [ParityIntervals.fold i.toNat f hsym, hik]
      apply sum_congr rfl
      intro j _
      by_cases hj : j = 0 <;> simp [ParitySum.foldWeight, f, hj, mul_assoc]
    _ = 2 * (∑ j ∈ Icc (-(n : ℤ)) i, f j) := by
      rw [ParityIntervals.centered_prefix n i.toNat hkn f hsym (ParitySum.zero_total n g), hik]
    _ = _ := by
      dsimp only [f]
      rw [ParitySum.prefix n g i (by omega)]
      ring

theorem ParitySum.even_reduction (n : ℕ) (g : ℤ → ℚ)
    (hm : MonotoneOn (ParitySum.diff n g) (Set.Icc (0 : ℤ) (n : ℤ)))
    (he : ∀ j, ParitySum.diff n g (-j) = ParitySum.diff n g j)
    (hg : g 0 = -g 1) :
    (∑ i ∈ Icc (-(n : ℤ)) n, ∑ j ∈ Icc (-(n : ℤ)) n,
      ParityProof.weight n i * ParityProof.weight n j *
        |ParitySum.diff n g i - ParitySum.diff n g j|) =
      4 * (n : ℚ) * g 1 * (((2 * n).choose n : ℚ) ^ 2) +
      8 * ∑ k ∈ range n,
        (ParityProof.weight n ((k : ℤ) + 1)) ^ 2 * ParitySum.join n g ((k : ℤ) + 1) := by
  rw [ParitySum.fold_double n _ he, ParityVariation.sum_formula _ _ _
    (by simpa using hm) (ParitySum.fold_total n g he)]
  let h : ℤ → ℚ := fun i =>
    if i = 0 then 4 * (n : ℚ) * g 1 * (((2 * n).choose n : ℚ) ^ 2) else
      8 * (ParityProof.weight n i) ^ 2 * ParitySum.join n g i
  calc
    _ = ∑ i ∈ Icc (0 : ℤ) n, if i = 0 then h 0 else h i := by
      apply sum_congr rfl
      intro i hi
      rw [ParitySum.fold_prefix n g i hi he]
      by_cases hz : i = 0
      · subst i
        simp only [h, ite_true, ParitySum.foldWeight, ParitySum.diff,
          Int.cast_zero, sub_zero, add_zero, zero_add, ParityProof.weight_zero]
        rw [hg]
        ring
      · simp only [h, hz, ite_false, ParitySum.foldWeight, ParitySum.diff, ParitySum.join]
        ring
    _ = _ := by
      rw [ParitySum.folded_positive, mul_sum]
      congr 1
      apply sum_congr rfl
      intro k _
      have hk : (k : ℤ) + 1 ≠ 0 := by omega
      simp only [h, hk, ite_false]
      ring

noncomputable def ParitySum.joinPoly (g : ParityAlgebra.Bivariate) : ParityAlgebra.Bivariate :=
  (C (X : Polynomial ℚ) + X) * g + (C (X : Polynomial ℚ) - X) * g.comp (X + 1)

theorem ParitySum.at_join (g : ParityAlgebra.Bivariate) (n x : ℚ) :
    ParityAlgebra.atPoint n x (ParitySum.joinPoly g) =
      (n + x) * ParityAlgebra.atPoint n x g + (n - x) * ParityAlgebra.atPoint n (x + 1) g := by
  simp only [ParitySum.joinPoly, map_add, map_mul, map_sub, ParityAlgebra.at_C,
    ParityAlgebra.at_X, eval_X, ParityAlgebra.at_comp, map_one]

theorem ParitySum.join_reflection (g : ParityAlgebra.Bivariate) (s : ℚ)
    (hg : ∀ n x : ℚ, ParityAlgebra.atPoint n (1 - x) g = s * ParityAlgebra.atPoint n x g)
    (n x : ℚ) :
    ParityAlgebra.atPoint n (-x) (ParitySum.joinPoly g) =
      s * ParityAlgebra.atPoint n x (ParitySum.joinPoly g) := by
  have h := hg n (x + 1)
  have h' := hg n x
  have h₁ : 1 - (x + 1) = -x := by ring
  have h₂ : -x + 1 = 1 - x := by ring
  rw [h₁] at h
  rw [ParitySum.at_join, ParitySum.at_join, h₂, h, h']
  ring

theorem ParitySum.from_target (a n : ℕ) (g : ℤ → ℚ) (c : ℚ)
    (hg : ∀ i : ℤ, (i : ℚ) ^ a = ParitySum.diff n g i + c) :
    brentCenteredFirstMoment a n =
      ∑ i ∈ Icc (-(n : ℤ)) n, ∑ j ∈ Icc (-(n : ℤ)) n,
        ParityProof.weight n i * ParityProof.weight n j *
          |ParitySum.diff n g i - ParitySum.diff n g j| := by
  unfold brentCenteredFirstMoment brentCenteredBinomial ParityProof.weight
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [hg i, hg j, add_sub_add_right_eq_sub]

theorem ParitySum.odd_target (a : ℕ) (ha : Odd a) :
    ∃ f : ℕ → ℚ, ParityProof.RationalSequence f ∧
      ∀ n : ℕ, brentCenteredFirstMoment a n = f n * ((4 * n).choose (2 * n) : ℚ) := by
  rcases ParityAlgebra.power_antiderivative a with ⟨g, c, hanti, hreflect⟩
  have href (n x : ℚ) : ParityAlgebra.atPoint n (1 - x) g = 1 * ParityAlgebra.atPoint n x g := by
    simpa [ha.neg_one_pow] using hreflect n x
  rcases ParityAlgebra.full_even (ParitySum.joinPoly g)
      (by intro n x; simpa using ParitySum.join_reflection g 1 href n x) with ⟨u, hu, hue⟩
  refine ⟨fun n => 2 * u n,
    ParityProof.rational_mul (by simpa using ParityProof.rational_eval (C 2 : Polynomial ℚ)) hu, ?_⟩
  intro n
  let F : ℤ → ℚ := fun i => ParityAlgebra.atPoint (n : ℚ) (i : ℚ) g
  have hf (i : ℤ) : (i : ℚ) ^ a = ParitySum.diff n F i + c.eval (n : ℚ) := by
    simpa [F, ParitySum.diff] using hanti (n : ℚ) (i : ℚ)
  have hm : MonotoneOn (ParitySum.diff n F) (Set.Icc (-(n : ℤ)) (n : ℤ)) := by
    intro i hi j hj hij
    rw [← add_le_add_iff_right (c.eval (n : ℚ)), ← hf i, ← hf j]
    exact ha.pow_le_pow.mpr (by exact_mod_cast hij)
  rw [ParitySum.from_target a n F _ hf, ParitySum.odd_reduction n F hm, mul_assoc, ← hue]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [ParitySum.join, ParitySum.at_join, F]

theorem ParitySum.even_target (a : ℕ) (ha : Even a) :
    ∃ f : ℕ → ℚ, ParityProof.RationalSequence f ∧
      ∀ n : ℕ, brentCenteredFirstMoment a n = f n * (((2 * n).choose n : ℚ) ^ 2) := by
  rcases ParityAlgebra.power_antiderivative a with ⟨g, c, hanti, hreflect⟩
  have href (n x : ℚ) : ParityAlgebra.atPoint n (1 - x) g = (-1) * ParityAlgebra.atPoint n x g := by
    simpa [ha.neg_one_pow] using hreflect n x
  rcases ParityAlgebra.half_odd (ParitySum.joinPoly g)
      (by intro n x; simpa using ParitySum.join_reflection g (-1) href n x) with ⟨u, hu, hue⟩
  let p := (g.comp 1).coeff 0
  have hp (n : ℕ) : p.eval (n : ℚ) = ParityAlgebra.atPoint n 1 g := by
    simp [p, ParityAlgebra.atPoint]
  have hlead : ParityProof.RationalSequence (fun n => 4 * (n : ℚ) * ParityAlgebra.atPoint n 1 g) := by
    refine ⟨4 * X * p, 1, fun n => ⟨by simp, ?_⟩⟩
    dsimp only
    rw [eval_one, div_one, eval_mul, eval_mul, eval_X, hp]
    norm_num
  refine ⟨fun n => 4 * (n : ℚ) * ParityAlgebra.atPoint n 1 g + 8 * u n,
    ParityProof.rational_add hlead (ParityProof.rational_mul
      (by simpa using ParityProof.rational_eval (C 8 : Polynomial ℚ)) hu), ?_⟩
  intro n
  let F : ℤ → ℚ := fun i => ParityAlgebra.atPoint (n : ℚ) (i : ℚ) g
  have hf (i : ℤ) : (i : ℚ) ^ a = ParitySum.diff n F i + c.eval (n : ℚ) := by
    simpa [F, ParitySum.diff] using hanti (n : ℚ) (i : ℚ)
  have hm : MonotoneOn (ParitySum.diff n F) (Set.Icc (0 : ℤ) (n : ℤ)) := by
    intro i hi j hj hij
    rw [← add_le_add_iff_right (c.eval (n : ℚ)), ← hf i, ← hf j]
    exact pow_le_pow_left₀ (by exact_mod_cast hi.1) (by exact_mod_cast hij) a
  have he (j : ℤ) : ParitySum.diff n F (-j) = ParitySum.diff n F j := by
    have h := hf (-j)
    rw [Int.cast_neg, ha.neg_pow, hf j] at h
    exact add_right_cancel h.symm
  have hz : F 0 = -F 1 := by
    simpa [F] using href (n : ℚ) 1
  rw [ParitySum.from_target a n F _ hf, ParitySum.even_reduction n F hm he hz,
    add_mul, mul_assoc 8, ← hue]
  simp only [F, Int.cast_one, Int.cast_natCast, Int.cast_add, ParitySum.join, ParitySum.at_join]

theorem wishpool_solution : wishpool_target_prop := by
  intro a ha
  by_cases h : a % 2 = 0
  · have he : Even a := ⟨a / 2, by omega⟩
    rcases ParitySum.even_target a he with ⟨f, ⟨p, q, hp⟩, hf⟩
    refine ⟨p, q, fun n => ⟨(hp n).1, ?_⟩⟩
    simpa [h, (hp n).2] using hf n
  · have ho : Odd a := ⟨a / 2, by omega⟩
    rcases ParitySum.odd_target a ho with ⟨f, ⟨p, q, hp⟩, hf⟩
    refine ⟨p, q, fun n => ⟨(hp n).1, ?_⟩⟩
    simpa [h, (hp n).2] using hf n

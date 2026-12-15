import Mathlib

/-! Reindexing and reflection for finite integer intervals. -/

open Finset

theorem ParityIntervals.reflect (n : ℕ) (f : ℤ → ℚ) :
    (∑ i ∈ Icc (-(n : ℤ)) n, f (-i)) = ∑ i ∈ Icc (-(n : ℤ)) n, f i := by
  refine sum_bij (fun i _ => -i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_Icc] at *
    omega
  · intro i hi j hj hij
    omega
  · intro i hi
    refine ⟨-i, ?_, by simp⟩
    simp only [mem_Icc] at *
    omega
  · intro i hi
    rfl

theorem ParityIntervals.interval_as_range (a b : ℤ) (f : ℤ → ℚ) :
    (∑ i ∈ Icc a b, f i) = ∑ k ∈ range (b + 1 - a).toNat, f (a + (k : ℤ)) := by
  symm
  refine sum_bij (fun k _ => a + (k : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_range, mem_Icc] at *
    omega
  · intro i hi j hj hij
    omega
  · intro i hi
    refine ⟨(i - a).toNat, ?_, ?_⟩
    · simp only [mem_range, mem_Icc] at *
      omega
    · simp only [mem_Icc] at hi
      omega
  · intro i hi
    rfl

theorem ParityIntervals.prefix (a b i : ℤ) (f : ℤ → ℚ) (hi : i ≤ b) :
    (∑ j ∈ Icc a b, if j ≤ i then f j else 0) = ∑ j ∈ Icc a i, f j := by
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_Icc]
  omega

theorem ParityIntervals.fold (n : ℕ) (f : ℤ → ℚ) (hf : ∀ i, f (-i) = f i) :
    (∑ i ∈ Icc (-(n : ℤ)) n, f i) =
      ∑ i ∈ Icc (0 : ℤ) n, (if i = 0 then f i else 2 * f i) := by
  let lo : Finset ℤ := Icc (-(n : ℤ)) (-1)
  let hi : Finset ℤ := Icc 1 n
  have h₁ : (∑ i ∈ lo, f i) = ∑ i ∈ hi, f i := by
    refine sum_bij (fun i _ => -i) ?_ ?_ ?_ ?_
    · intro i hi'
      simp only [lo, hi, mem_Icc] at *
      omega
    · intro i hi' j hj' hij
      omega
    · intro i hi'
      refine ⟨-i, ?_, by simp⟩
      simp only [lo, hi, mem_Icc] at *
      omega
    · intro i hi'
      rw [hf]
  have hlo : Disjoint lo (Icc (0 : ℤ) n) := by
    rw [disjoint_left]
    intro i hi' hj'
    simp only [lo, mem_Icc] at *
    omega
  have hh : Disjoint ({0} : Finset ℤ) hi := by
    rw [disjoint_left]
    intro i hmem hi'
    simp only [mem_singleton] at hmem
    subst i
    simp [hi] at hi'
  have all : lo ∪ Icc (0 : ℤ) n = Icc (-(n : ℤ)) n := by
    ext i
    simp only [lo, mem_union, mem_Icc]
    omega
  have nonneg : ({0} : Finset ℤ) ∪ hi = Icc (0 : ℤ) n := by
    ext i
    simp only [hi, mem_union, mem_singleton, mem_Icc]
    omega
  have hhi : (∑ i ∈ hi, if i = 0 then f i else 2 * f i) = 2 * ∑ i ∈ hi, f i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi'
    have hn : i ≠ 0 := by
      simp only [hi, mem_Icc] at hi'
      omega
    simp [hn]
  calc
    _ = (∑ i ∈ hi, f i) + (f 0 + ∑ i ∈ hi, f i) := by
      rw [← all, sum_union hlo, h₁, ← nonneg, sum_union hh, sum_singleton]
    _ = f 0 + 2 * (∑ i ∈ hi, f i) := by ring
    _ = _ := by
      rw [← nonneg, sum_union hh, sum_singleton, hhi]
      simp

theorem ParityIntervals.centered_prefix (n k : ℕ) (hk : k ≤ n)
    (f : ℤ → ℚ) (hf : ∀ i, f (-i) = f i)
    (hz : (∑ j ∈ Icc (-(n : ℤ)) n, f j) = 0) :
    (∑ j ∈ Icc (-(k : ℤ)) k, f j) =
      2 * ∑ j ∈ Icc (-(n : ℤ)) (k : ℤ), f j := by
  let s := Icc (-(n : ℤ)) (n : ℤ)
  have hsub : Icc (-(k : ℤ)) (k : ℤ) ⊆ s := by
    intro j hj
    simp only [s, mem_Icc] at *
    omega
  have hpair : (∑ j ∈ s, if -j ≤ (k : ℤ) then f j else 0) =
      ∑ j ∈ s, if j ≤ (k : ℤ) then f j else 0 := by
    have h := ParityIntervals.reflect n (fun j => if j ≤ (k : ℤ) then f j else 0)
    simpa [s, hf] using h
  calc
    _ = ∑ j ∈ s, if j ∈ Icc (-(k : ℤ)) (k : ℤ) then f j else 0 := by
      rw [← sum_filter]
      congr 1
      exact (filter_mem_eq_inter.trans (inter_eq_right.mpr hsub)).symm
    _ = ∑ j ∈ s,
          ((if j ≤ (k : ℤ) then f j else 0) + (if -j ≤ (k : ℤ) then f j else 0) - f j) := by
      apply sum_congr rfl
      intro j _
      by_cases hj : j ≤ (k : ℤ) <;> by_cases hj' : -j ≤ (k : ℤ)
      <;> simp only [mem_Icc, hj, hj', ite_true, ite_false]
      · have hh : -(k : ℤ) ≤ j := by omega
        simp [hh]
      · have hh : ¬ -(k : ℤ) ≤ j := by omega
        simp [hh]
      · simp
      · omega
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, hpair, show (∑ j ∈ s, f j) = 0 from hz,
        sub_zero, ← two_mul]
      rw [ParityIntervals.prefix _ _ _ _ (by omega)]

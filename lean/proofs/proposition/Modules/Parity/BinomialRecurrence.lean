import Mathlib

/-! Binomial weight recurrences and rational normalizations for full and half moments. -/

open Finset

noncomputable def ParityProof.weight (n : ℕ) (i : ℤ) : ℚ :=
  if 0 ≤ (n : ℤ) + i then ((2 * n).choose ((n : ℤ) + i).toNat : ℚ) else 0

theorem ParityProof.choose_step (N k : ℕ) :
    ((N : ℚ) - k) * (N.choose k : ℚ) =
      ((k : ℚ) + 1) * (N.choose (k + 1) : ℚ) := by
  by_cases h : k ≤ N
  · have h2 : ((N : ℚ) + 1) * (N.choose k : ℚ) =
        ((N + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq N k)
    have h3 : ((N + 1).choose (k + 1) : ℚ) =
        (N.choose k : ℚ) + (N.choose (k + 1) : ℚ) := by
      exact_mod_cast (Nat.choose_succ_succ N k)
    rw [h3] at h2
    linear_combination h2
  · rw [Nat.choose_eq_zero_of_lt (by omega : N < k),
      Nat.choose_eq_zero_of_lt (by omega : N < k + 1)]
    simp

theorem ParityProof.weight_step (n : ℕ) (i : ℤ) :
    ((n : ℚ) - i) * ParityProof.weight n i =
      ((n : ℚ) + i + 1) * ParityProof.weight n (i + 1) := by
  by_cases h : 0 ≤ (n : ℤ) + i
  · have h' : 0 ≤ (n : ℤ) + (i + 1) := by omega
    have ha : ((n : ℤ) + (i + 1)).toNat = ((n : ℤ) + i).toNat + 1 := by omega
    have hb : (((n : ℤ) + i).toNat : ℚ) = (n : ℚ) + i := by
      have hh := Int.toNat_of_nonneg h
      exact_mod_cast hh
    have hc := ParityProof.choose_step (2 * n) ((n : ℤ) + i).toNat
    simp only [ParityProof.weight, ite_eq_left h, ite_eq_left h', ha, Nat.cast_mul,
      Nat.cast_ofNat] at *
    rw [hb] at hc
    linear_combination hc
  · by_cases h' : 0 ≤ (n : ℤ) + (i + 1)
    · have hs : (n : ℤ) + i + 1 = 0 := by omega
      have hq : (n : ℚ) + i + 1 = 0 := by exact_mod_cast hs
      simp [ParityProof.weight, h, hq]
    · simp [ParityProof.weight, h, h']

theorem ParityProof.range_telescope (f : ℕ → ℚ) (n : ℕ) :
    (∑ k ∈ range n, (f k - f (k + 1))) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

theorem ParityProof.weighted_telescope
    (n r : ℕ) (shift : ℤ) (g : ℤ → ℚ) :
    (∑ k ∈ range r,
      ParityProof.weight n (shift + (k : ℤ)) *
        (((n : ℚ) + (shift + (k : ℤ) : ℤ)) * g (shift + (k : ℤ)) -
          ((n : ℚ) - (shift + (k : ℤ) : ℤ)) * g (shift + (k : ℤ) + 1))) =
      ((n : ℚ) + shift) * ParityProof.weight n shift * g shift -
      ((n : ℚ) + (shift + (r : ℤ) : ℤ)) *
        ParityProof.weight n (shift + (r : ℤ)) * g (shift + (r : ℤ)) := by
  let F : ℕ → ℚ := fun k =>
    ((n : ℚ) + (shift + (k : ℤ) : ℤ)) *
      ParityProof.weight n (shift + (k : ℤ)) * g (shift + (k : ℤ))
  calc
    _ = ∑ k ∈ range r, (F k - F (k + 1)) := by
      apply sum_congr rfl
      intro k hk
      have h := ParityProof.weight_step n (shift + (k : ℤ))
      have hs : shift + ((k + 1 : ℕ) : ℤ) = shift + (k : ℤ) + 1 := by push_cast; ring
      dsimp only [F]
      rw [hs]
      calc
        _ = ((n : ℚ) + (shift + (k : ℤ) : ℤ)) *
              ParityProof.weight n (shift + (k : ℤ)) * g (shift + (k : ℤ)) -
            (((n : ℚ) - (shift + (k : ℤ) : ℤ)) *
              ParityProof.weight n (shift + (k : ℤ))) * g (shift + (k : ℤ) + 1) := by ring
        _ = _ := by rw [h]; push_cast; ring
    _ = _ := by simpa [F] using ParityProof.range_telescope F r

theorem ParityProof.weight_upper (n : ℕ) (i : ℤ) (hi : (n : ℤ) < i) :
    ParityProof.weight n i = 0 := by
  have h : 0 ≤ (n : ℤ) + i := by omega
  have hk : 2 * n < ((n : ℤ) + i).toNat := by omega
  simp [ParityProof.weight, h, Nat.choose_eq_zero_of_lt hk]

theorem ParityProof.weight_zero (n : ℕ) :
    ParityProof.weight n 0 = ((2 * n).choose n : ℚ) := by
  simp [ParityProof.weight]

theorem ParityProof.product_step (n m : ℕ) (i : ℤ) :
    ((n : ℚ) - i) * ((m : ℚ) - i) *
      (ParityProof.weight n i * ParityProof.weight m i) =
    ((n : ℚ) + i + 1) * ((m : ℚ) + i + 1) *
      (ParityProof.weight n (i + 1) * ParityProof.weight m (i + 1)) := by
  calc
    _ = (((n : ℚ) - i) * ParityProof.weight n i) *
        (((m : ℚ) - i) * ParityProof.weight m i) := by ring
    _ = _ := by rw [ParityProof.weight_step n i, ParityProof.weight_step m i]; ring

theorem ParityProof.product_first_moment (n m : ℕ) :
    (2 * ((n : ℚ) + m)) *
        (∑ k ∈ range n, ((k : ℚ) + 1) *
          (ParityProof.weight n ((k : ℤ) + 1) * ParityProof.weight m ((k : ℤ) + 1))) =
      (n : ℚ) * (m : ℚ) * (((2 * n).choose n : ℚ) * ((2 * m).choose m : ℚ)) := by
  let F : ℕ → ℚ := fun k =>
    ((n : ℚ) + k + 1) * ((m : ℚ) + k + 1) *
      (ParityProof.weight n ((k : ℤ) + 1) * ParityProof.weight m ((k : ℤ) + 1))
  rw [Finset.mul_sum]
  calc
    _ = ∑ k ∈ range n, (F k - F (k + 1)) := by
      apply sum_congr rfl
      intro k hk
      have h := ParityProof.product_step n m ((k : ℤ) + 1)
      simp only [F, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add,
        Nat.cast_one] at *
      linear_combination -h
    _ = F 0 - F n := ParityProof.range_telescope F n
    _ = _ := by
      have h := ParityProof.product_step n m 0
      have hz := ParityProof.weight_upper n ((n : ℤ) + 1) (by omega)
      simpa [F, hz, ParityProof.weight_zero] using h.symm

theorem ParityProof.weight_lower (n : ℕ) (i : ℤ) (hi : i < -(n : ℤ)) :
    ParityProof.weight n i = 0 := by
  have h : ¬ 0 ≤ (n : ℤ) + i := by omega
  simp [ParityProof.weight, h]

theorem ParityProof.weight_succ (n : ℕ) (i : ℤ) :
    (((n : ℚ) + 1) ^ 2 - (i : ℚ) ^ 2) * ParityProof.weight (n + 1) i =
      (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) * ParityProof.weight n i := by
  by_cases hlow : i < -(n : ℤ)
  · have hz := ParityProof.weight_lower n i hlow
    by_cases h : i < -((n + 1 : ℕ) : ℤ)
    · rw [ParityProof.weight_lower (n + 1) i h, hz]
      simp
    · have hi : i = -(n : ℤ) - 1 := by omega
      rw [hz, hi]
      push_cast
      ring
  · by_cases hhigh : (n : ℤ) < i
    · have hz := ParityProof.weight_upper n i hhigh
      by_cases h : ((n + 1 : ℕ) : ℤ) < i
      · rw [ParityProof.weight_upper (n + 1) i h, hz]
        simp
      · have hi : i = (n : ℤ) + 1 := by omega
        rw [hz, hi]
        push_cast
        ring
    · let k := ((n : ℤ) + i).toNat
      have h : 0 ≤ (n : ℤ) + i := by omega
      have hs : 0 ≤ ((n + 1 : ℕ) : ℤ) + i := by omega
      have hk : (k : ℤ) = (n : ℤ) + i := Int.toNat_of_nonneg h
      have hks : (((n + 1 : ℕ) : ℤ) + i).toNat = k + 1 := by omega
      have hkn : k ≤ 2 * n := by omega
      have hkq : (k : ℚ) = (n : ℚ) + i := by exact_mod_cast hk
      have h1 : ((2 * n + 1).choose (k + 1) : ℚ) * ((2 * n : ℕ) + 2 : ℕ) =
          ((2 * n + 2).choose (k + 1) : ℚ) * ((2 * n + 2 : ℕ) - (k + 1) : ℕ) := by
        exact_mod_cast (Nat.choose_mul_succ_eq (2 * n + 1) (k + 1))
      have h2 : ((2 * n : ℕ) + 1 : ℕ) * ((2 * n).choose k : ℚ) =
          ((2 * n + 1).choose (k + 1) : ℚ) * (k + 1 : ℕ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq (2 * n) k)
      have hamm : 2 * (n + 1) = 2 * n + 2 := by omega
      simp only [ParityProof.weight, ite_eq_left h, ite_eq_left hs, hks, hamm]
      push_cast [Nat.cast_sub (by omega : k + 1 ≤ 2 * n + 2),
        Nat.cast_sub (by omega : k ≤ 2 * n + 1)] at h1 h2
      rw [hkq] at h1 h2
      change (((n : ℚ) + 1) ^ 2 - (i : ℚ) ^ 2) * ((2 * n + 2).choose (k + 1) : ℚ) =
        (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) * ((2 * n).choose k : ℚ)
      linear_combination -((n : ℚ) + i + 1) * h1 - (2 * (n : ℚ) + 2) * h2

noncomputable def ParityProof.basis (n : ℚ) (r : ℕ) (i : ℚ) : ℚ :=
  ∏ t ∈ range r, ((n - (t : ℚ)) ^ 2 - i ^ 2)

theorem ParityProof.basis_succ (n : ℚ) (r : ℕ) (i : ℚ) :
    ParityProof.basis n (r + 1) i = (n ^ 2 - i ^ 2) * ParityProof.basis (n - 1) r i := by
  rw [ParityProof.basis, prod_range_succ', mul_comm (n ^ 2 - i ^ 2)]
  congr 1
  · unfold ParityProof.basis
    apply prod_congr rfl
    intro j hj
    push_cast
    ring
  · simp

noncomputable def ParityProof.falling (x : ℚ) (r : ℕ) : ℚ :=
  ∏ t ∈ range r, (x - (t : ℚ))

theorem ParityProof.falling_succ (x : ℚ) (r : ℕ) :
    ParityProof.falling x (r + 1) = x * ParityProof.falling (x - 1) r := by
  rw [ParityProof.falling, prod_range_succ', Nat.cast_zero, sub_zero, mul_comm x]
  congr 1
  unfold ParityProof.falling
  apply prod_congr rfl
  intro j hj
  push_cast
  ring

theorem ParityProof.basis_shift (n r : ℕ) (i : ℤ) (hr : r ≤ n) :
    ParityProof.basis n r i * ParityProof.weight n i =
      ParityProof.falling (2 * (n : ℚ)) (2 * r) * ParityProof.weight (n - r) i := by
  induction r generalizing n with
  | zero => simp [ParityProof.basis, ParityProof.falling]
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hr' : r ≤ n := by omega
      have hsub : n + 1 - (r + 1) = n - r := by omega
      have hmul : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
      simp only [Nat.cast_succ, ParityProof.basis_succ, add_sub_cancel_right,
        hmul, hsub, ParityProof.falling_succ]
      have ha : 2 * ((n : ℚ) + 1) - 1 = 2 * (n : ℚ) + 1 := by ring
      have hb : 2 * ((n : ℚ) + 1) - 1 - 1 = 2 * (n : ℚ) := by ring
      rw [ha, add_sub_cancel_right]
      calc
        _ = ParityProof.basis n r i *
            ((((n : ℚ) + 1) ^ 2 - (i : ℚ) ^ 2) * ParityProof.weight (n + 1) i) := by ring
        _ = (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) *
            (ParityProof.basis n r i * ParityProof.weight n i) := by
          rw [ParityProof.weight_succ]
          ring
        _ = _ := by rw [ih n hr']; ring

theorem ParityProof.basis_vanishes (n r : ℕ) (i : ℤ) (hr : n < r)
    (hi : -(n : ℤ) ≤ i) (hi' : i ≤ n) :
    ParityProof.basis n r i = 0 := by
  let j := n - i.natAbs
  have hn : i.natAbs ≤ n := by omega
  have hj : j ∈ range r := mem_range.mpr (by omega)
  unfold ParityProof.basis
  apply prod_eq_zero hj
  have hc : (n : ℚ) - (j : ℚ) = (i.natAbs : ℚ) := by
    dsimp [j]
    rw [Nat.cast_sub hn]
    ring
  rw [hc]
  by_cases hz : 0 ≤ i
  · have he : (i.natAbs : ℤ) = i := by omega
    have he' : (i.natAbs : ℚ) = (i : ℚ) := by
      simpa using congrArg (fun j : ℤ => (j : ℚ)) he
    rw [he', sub_self]
  · have he : (i.natAbs : ℤ) = -i := by omega
    have he' : (i.natAbs : ℚ) = -(i : ℚ) := by
      simpa using congrArg (fun j : ℤ => (j : ℚ)) he
    rw [he']
    ring

theorem ParityProof.weight_symmetric (n : ℕ) (i : ℤ) :
    ParityProof.weight n (-i) = ParityProof.weight n i := by
  by_cases hi : (n : ℤ) < i
  · rw [ParityProof.weight_upper n i hi, ParityProof.weight_lower n (-i) (by omega)]
  · by_cases hl : i < -(n : ℤ)
    · rw [ParityProof.weight_lower n i hl, ParityProof.weight_upper n (-i) (by omega)]
    · have h₁ : 0 ≤ (n : ℤ) + i := by omega
      have h₂ : 0 ≤ (n : ℤ) + -i := by omega
      have h₃ : ((n : ℤ) + i).toNat ≤ 2 * n := by omega
      have h₄ : ((n : ℤ) + -i).toNat = 2 * n - ((n : ℤ) + i).toNat := by omega
      simp only [ParityProof.weight, ite_eq_left h₁, ite_eq_left h₂, h₄,
        Nat.choose_symm h₃]

theorem ParityProof.shifted_interval (n : ℕ) (f : ℤ → ℚ) :
    (∑ i ∈ Icc (-(n : ℤ)) n, f i) =
      ∑ k ∈ range (2 * n + 1), f ((k : ℤ) - n) := by
  symm
  refine sum_bij (fun k _ => (k : ℤ) - n) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_range, mem_Icc] at *
    omega
  · intro a ha b hb hab
    omega
  · intro i hi
    simp only [mem_Icc] at hi
    refine ⟨(i + n).toNat, ?_, ?_⟩
    · simp only [mem_range]
      omega
    · omega
  · intro k hk
    rfl

theorem ParityProof.vandermonde (n m : ℕ) :
    (∑ i ∈ Icc (-(n : ℤ)) n, ParityProof.weight n i * ParityProof.weight m i) =
      ((2 * (n + m)).choose (n + m) : ℚ) := by
  let s := range (2 * n + 1)
  let t := range (n + m + 1)
  let summand : ℕ → ℚ := fun k =>
    ((2 * n).choose k : ℚ) * ParityProof.weight m ((k : ℤ) - n)
  have h₁ : (∑ i ∈ Icc (-(n : ℤ)) n, ParityProof.weight n i * ParityProof.weight m i) =
      ∑ k ∈ s, summand k := by
    rw [ParityProof.shifted_interval]
    apply sum_congr rfl
    intro k hk
    have hi : (n : ℤ) + ((k : ℤ) - (n : ℤ)) = k := by omega
    simp [ParityProof.weight, hi, summand]
  have h₂ : (∑ k ∈ s, summand k) = ∑ k ∈ s ∪ t, summand k := by
    apply sum_subset subset_union_left
    intro k hk hks
    have hkn : 2 * n < k := by simpa [s, mem_range] using hks
    simp [summand, Nat.choose_eq_zero_of_lt hkn]
  have h₃ : (∑ k ∈ s ∪ t, summand k) = ∑ k ∈ t, summand k := by
    symm
    apply sum_subset subset_union_right
    intro k hk hkt
    have hkm : n + m < k := by simpa [t, mem_range] using hkt
    dsimp only [summand]
    rw [ParityProof.weight_upper m ((k : ℤ) - n) (by omega), mul_zero]
  rw [h₁, h₂, h₃, Nat.mul_add, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n + m := Finset.mem_range_succ_iff.mp hk
  have he : (m : ℤ) + -((k : ℤ) - n) = ((n + m - k : ℕ) : ℤ) := by omega
  dsimp only [summand]
  rw [← ParityProof.weight_symmetric m ((k : ℤ) - n)]
  unfold ParityProof.weight
  rw [he]
  simp

theorem ParityProof.basis_at_zero (n : ℚ) (r : ℕ) :
    ParityProof.basis n r 0 = (ParityProof.falling n r) ^ 2 := by
  simp [ParityProof.basis, ParityProof.falling, Finset.prod_pow]

theorem ParityProof.falling_vanishes (n r : ℕ) (hr : n < r) :
    ParityProof.falling n r = 0 := by
  unfold ParityProof.falling
  exact prod_eq_zero (mem_range.mpr hr) (sub_self (n : ℚ))

theorem ParityProof.basis_full (n r : ℕ) (hr : r ≤ n) :
    (∑ i ∈ Icc (-(n : ℤ)) n,
      ParityProof.basis n r i * (ParityProof.weight n i) ^ 2) =
      ParityProof.falling (2 * (n : ℚ)) (2 * r) *
        ((2 * (n + (n - r))).choose (n + (n - r)) : ℚ) := by
  calc
    _ = ParityProof.falling (2 * (n : ℚ)) (2 * r) *
        (∑ i ∈ Icc (-(n : ℤ)) n,
          ParityProof.weight n i * ParityProof.weight (n - r) i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      calc
        _ = (ParityProof.basis n r i * ParityProof.weight n i) *
            ParityProof.weight n i := by ring
        _ = _ := by rw [ParityProof.basis_shift n r i hr]; ring
    _ = _ := by rw [ParityProof.vandermonde]

theorem ParityProof.basis_half (n r : ℕ) (hr : r ≤ n) :
    (2 * ((n : ℚ) + (n - r : ℕ))) *
        (∑ k ∈ range n, ((k : ℚ) + 1) *
          (ParityProof.basis n r ((k : ℚ) + 1) *
            (ParityProof.weight n ((k : ℤ) + 1)) ^ 2)) =
      (n : ℚ) * (n - r : ℕ) * (ParityProof.falling n r) ^ 2 *
        (((2 * n).choose n : ℚ) ^ 2) := by
  let factor := ParityProof.falling (2 * (n : ℚ)) (2 * r)
  have hsum :
      (∑ k ∈ range n, ((k : ℚ) + 1) *
          (ParityProof.basis n r ((k : ℚ) + 1) * (ParityProof.weight n ((k : ℤ) + 1)) ^ 2)) =
        factor * (∑ k ∈ range n, ((k : ℚ) + 1) *
          (ParityProof.weight n ((k : ℤ) + 1) * ParityProof.weight (n - r) ((k : ℤ) + 1))) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    have hs := ParityProof.basis_shift n r ((k : ℤ) + 1) hr
    push_cast at hs
    dsimp only [factor]
    linear_combination ((((k : ℚ) + 1) * ParityProof.weight n ((k : ℤ) + 1))) * hs
  have hzero := ParityProof.basis_shift n r 0 hr
  simp only [Int.cast_zero, ParityProof.basis_at_zero, ParityProof.weight_zero] at hzero
  rw [hsum, ← mul_assoc, mul_comm (2 * _ : ℚ) factor, mul_assoc,
    ParityProof.product_first_moment]
  calc
    _ = ((n : ℚ) * (n - r : ℕ) * ((2 * n).choose n : ℚ)) *
        (factor * ((2 * (n - r)).choose (n - r) : ℚ)) := by ring
    _ = _ := by
      dsimp only [factor]
      rw [← hzero]
      ring

theorem ParityProof.central_step (m : ℕ) :
    ((m : ℚ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℚ) =
      2 * (2 * (m : ℚ) + 1) * ((2 * m).choose m : ℚ) := by
  have h := ParityProof.weight_succ m 0
  simp only [Int.cast_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, ParityProof.weight_zero] at h
  have hm : (m : ℚ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hm
  linear_combination h

noncomputable def ParityProof.centralDen (x : ℚ) (r : ℕ) : ℚ :=
  ∏ t ∈ range r, (2 * (2 * (x - (t : ℚ)) - 1))

theorem ParityProof.central_den_succ (x : ℚ) (r : ℕ) :
    ParityProof.centralDen x (r + 1) =
      (2 * (2 * x - 1)) * ParityProof.centralDen (x - 1) r := by
  rw [ParityProof.centralDen, prod_range_succ']
  simp only [Nat.cast_zero, sub_zero]
  rw [mul_comm (2 * (2 * x - 1))]
  congr 1
  unfold ParityProof.centralDen
  apply prod_congr rfl
  intro j _
  push_cast
  ring

theorem ParityProof.central_shift (m r : ℕ) (hr : r ≤ m) :
    ParityProof.centralDen m r * ((2 * (m - r)).choose (m - r) : ℚ) =
      ParityProof.falling m r * ((2 * m).choose m : ℚ) := by
  induction r generalizing m with
  | zero => simp [ParityProof.centralDen, ParityProof.falling]
  | succ r ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hr' : r ≤ m := by omega
      have hm : m + 1 - (r + 1) = m - r := by omega
      simp only [Nat.cast_succ, ParityProof.central_den_succ, ParityProof.falling_succ,
        add_sub_cancel_right, hm]
      calc
        _ = (2 * (2 * ((m : ℚ) + 1) - 1)) *
            (ParityProof.centralDen m r * ((2 * (m - r)).choose (m - r) : ℚ)) := by ring
        _ = ParityProof.falling m r *
            (2 * (2 * (m : ℚ) + 1) * ((2 * m).choose m : ℚ)) := by
          rw [ih m hr']
          ring
        _ = _ := by rw [← ParityProof.central_step]; ring

theorem ParityProof.central_den_ne_zero (m r : ℕ) : ParityProof.centralDen m r ≠ 0 := by
  unfold ParityProof.centralDen
  apply prod_ne_zero_iff.mpr
  intro t _
  have hn : 2 * (2 * ((m : ℤ) - (t : ℤ)) - 1) ≠ 0 := by omega
  exact_mod_cast hn

theorem ParityProof.basis_full_normalized (n r : ℕ) :
    (∑ i ∈ Icc (-(n : ℤ)) n,
      ParityProof.basis n r i * (ParityProof.weight n i) ^ 2) =
      (ParityProof.falling (2 * (n : ℚ)) (2 * r) *
        ParityProof.falling (2 * (n : ℚ)) r /
        ParityProof.centralDen (2 * (n : ℚ)) r) *
        ((4 * n).choose (2 * n) : ℚ) := by
  by_cases hr : r ≤ n
  · rw [ParityProof.basis_full n r hr]
    have hm : n + (n - r) = 2 * n - r := by omega
    have hmul : 2 * (2 * n) = 4 * n := by omega
    have h := ParityProof.central_shift (2 * n) r (by omega)
    have hd := ParityProof.central_den_ne_zero (2 * n) r
    push_cast at h hd
    rw [hmul] at h
    rw [hm]
    rw [mul_comm (ParityProof.centralDen (2 * (n : ℚ)) r)] at h
    have hc := (eq_div_iff hd).mpr h
    rw [hc]
    ring
  · have hf := ParityProof.falling_vanishes (2 * n) (2 * r) (by omega)
    push_cast at hf
    rw [hf, zero_mul, zero_div, zero_mul]
    apply sum_eq_zero
    intro i hi
    have hi' := mem_Icc.mp hi
    rw [ParityProof.basis_vanishes n r i (by omega) hi'.1 hi'.2, zero_mul]

noncomputable def ParityProof.halfMoment (n r : ℕ) : ℚ :=
  ∑ k ∈ range n, ((k : ℚ) + 1) *
    (ParityProof.basis n r ((k : ℚ) + 1) * (ParityProof.weight n ((k : ℤ) + 1)) ^ 2)

theorem ParityProof.halfMoment_small (n r : ℕ) (hr : n < r) :
    ParityProof.halfMoment n r = 0 := by
  unfold ParityProof.halfMoment
  apply sum_eq_zero
  intro k hk
  have hk' := mem_range.mp hk
  have h := ParityProof.basis_vanishes n r ((k : ℤ) + 1) hr (by omega) (by omega)
  push_cast at h
  rw [h]
  ring

theorem ParityProof.basis_half_cleared (n r : ℕ) :
    (2 * (2 * (n : ℚ) - r)) * ParityProof.halfMoment n r =
      (n : ℚ) * ((n : ℚ) - r) * (ParityProof.falling n r) ^ 2 *
        (((2 * n).choose n : ℚ) ^ 2) := by
  by_cases hr : r ≤ n
  · have h := ParityProof.basis_half n r hr
    push_cast [Nat.cast_sub hr] at h
    unfold ParityProof.halfMoment
    linear_combination h
  · rw [ParityProof.halfMoment_small n r (by omega),
      ParityProof.falling_vanishes n r (by omega)]
    ring

theorem ParityProof.basis_half_zero (n : ℕ) :
    ParityProof.halfMoment n 0 = (n : ℚ) / 4 * (((2 * n).choose n : ℚ) ^ 2) := by
  cases n with
  | zero => simp [ParityProof.halfMoment]
  | succ n =>
    have h := ParityProof.basis_half_cleared (n + 1) 0
    simp only [Nat.cast_zero, sub_zero] at h
    simp only [ParityProof.falling, range_zero, prod_empty, one_pow, mul_one] at h
    have hn : 4 * ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hn
    linear_combination h

theorem ParityProof.basis_half_odd (n s : ℕ) :
    ParityProof.halfMoment n (2 * s + 1) =
      ((n : ℚ) * ((n : ℚ) - (2 * s + 1 : ℕ)) *
        (ParityProof.falling n (2 * s + 1)) ^ 2 /
        (2 * (2 * (n : ℚ) - (2 * s + 1 : ℕ)))) *
        (((2 * n).choose n : ℚ) ^ 2) := by
  have h := ParityProof.basis_half_cleared n (2 * s + 1)
  have hd : 2 * (2 * (n : ℤ) - (2 * s + 1 : ℕ)) ≠ 0 := by omega
  have hd' : 2 * (2 * (n : ℚ) - (2 * s + 1 : ℕ)) ≠ 0 := by exact_mod_cast hd
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hd').mpr
  linear_combination h

noncomputable def ParityProof.fallingOmit (x : ℚ) (r s : ℕ) : ℚ :=
  ∏ t ∈ (range r).erase s, (x - (t : ℚ))

theorem ParityProof.falling_omit_mul (x : ℚ) (r s : ℕ) (hs : s < r) :
    ParityProof.fallingOmit x r s * (x - s) = ParityProof.falling x r := by
  unfold ParityProof.fallingOmit ParityProof.falling
  exact prod_erase_mul _ _ (mem_range.mpr hs)

theorem ParityProof.basis_half_positive_even (n s : ℕ) (hs : 0 < s) :
    ParityProof.halfMoment n (2 * s) =
      ((n : ℚ) * ((n : ℚ) - (2 * s : ℕ)) * ParityProof.falling n (2 * s) *
        ParityProof.fallingOmit n (2 * s) s / 4) * (((2 * n).choose n : ℚ) ^ 2) := by
  by_cases he : n = s
  · subst n
    rw [ParityProof.halfMoment_small s (2 * s) (by omega),
      ParityProof.falling_vanishes s (2 * s) (by omega)]
    ring
  · have hd : (n : ℚ) - (s : ℚ) ≠ 0 := by
      intro h
      apply he
      exact_mod_cast sub_eq_zero.mp h
    have h := ParityProof.basis_half_cleared n (2 * s)
    have ha := ParityProof.falling_omit_mul (n : ℚ) (2 * s) s (by omega)
    apply mul_left_cancel₀ hd
    push_cast at *
    linear_combination h / 4 -
      (n : ℚ) * ((n : ℚ) - 2 * (s : ℚ)) * ParityProof.falling n (2 * s) *
      (((2 * n).choose n : ℚ) ^ 2) * ha / 4

def ParityProof.RationalSequence (f : ℕ → ℚ) : Prop :=
  ∃ p q : Polynomial ℚ, ∀ n : ℕ,
    q.eval (n : ℚ) ≠ 0 ∧ f n = p.eval (n : ℚ) / q.eval (n : ℚ)

theorem ParityProof.rational_eval (p : Polynomial ℚ) :
    ParityProof.RationalSequence (fun n => p.eval (n : ℚ)) := by
  exact ⟨p, 1, fun n => by simp⟩

theorem ParityProof.rational_eval_div (p q : Polynomial ℚ)
    (hq : ∀ n : ℕ, q.eval (n : ℚ) ≠ 0) :
    ParityProof.RationalSequence (fun n => p.eval (n : ℚ) / q.eval (n : ℚ)) := by
  exact ⟨p, q, fun n => ⟨hq n, rfl⟩⟩

theorem ParityProof.rational_mul {f g : ℕ → ℚ} (hf : ParityProof.RationalSequence f)
    (hg : ParityProof.RationalSequence g) : ParityProof.RationalSequence (fun n => f n * g n) := by
  rcases hf with ⟨p, q, hp⟩
  rcases hg with ⟨r, s, hr⟩
  refine ⟨p * r, q * s, fun n => ⟨?_, ?_⟩⟩
  · simpa using mul_ne_zero (hp n).1 (hr n).1
  · dsimp only
    rw [(hp n).2, (hr n).2]
    simp [div_mul_div_comm]

theorem ParityProof.rational_add {f g : ℕ → ℚ} (hf : ParityProof.RationalSequence f)
    (hg : ParityProof.RationalSequence g) : ParityProof.RationalSequence (fun n => f n + g n) := by
  rcases hf with ⟨p, q, hp⟩
  rcases hg with ⟨r, s, hr⟩
  refine ⟨p * s + r * q, q * s, fun n => ⟨?_, ?_⟩⟩
  · simpa using mul_ne_zero (hp n).1 (hr n).1
  · dsimp only
    rw [(hp n).2, (hr n).2]
    simpa [mul_comm (q.eval (n : ℚ))] using
      div_add_div (p.eval (n : ℚ)) (r.eval (n : ℚ)) (hp n).1 (hr n).1

theorem ParityProof.rational_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℚ)
    (hf : ∀ i ∈ s, ParityProof.RationalSequence (f i)) :
    ParityProof.RationalSequence (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ParityProof.rational_eval (0 : Polynomial ℚ)
  | insert i s h ih =>
    simp only [sum_insert h]
    exact ParityProof.rational_add (hf i (mem_insert_self _ _))
      (ih (fun j hj => hf j (mem_insert_of_mem hj)))

noncomputable def ParityProof.fallingPoly (p : Polynomial ℚ) (r : ℕ) : Polynomial ℚ :=
  ∏ t ∈ range r, (p - Polynomial.C (t : ℚ))

theorem ParityProof.eval_falling_poly (p : Polynomial ℚ) (r : ℕ) (x : ℚ) :
    (ParityProof.fallingPoly p r).eval x = ParityProof.falling (p.eval x) r := by
  simp [ParityProof.fallingPoly, ParityProof.falling, Polynomial.eval_prod]

noncomputable def ParityProof.centralDenPoly (p : Polynomial ℚ) (r : ℕ) : Polynomial ℚ :=
  ∏ t ∈ range r, (2 * (2 * (p - Polynomial.C (t : ℚ)) - 1))

theorem ParityProof.eval_central_den_poly (p : Polynomial ℚ) (r : ℕ) (x : ℚ) :
    (ParityProof.centralDenPoly p r).eval x = ParityProof.centralDen (p.eval x) r := by
  simp [ParityProof.centralDenPoly, ParityProof.centralDen, Polynomial.eval_prod]

theorem ParityProof.full_rational (r : ℕ) :
    ∃ f : ℕ → ℚ, ParityProof.RationalSequence f ∧
      ∀ n : ℕ, (∑ i ∈ Icc (-(n : ℤ)) n,
        ParityProof.basis n r i * (ParityProof.weight n i) ^ 2) =
        f n * ((4 * n).choose (2 * n) : ℚ) := by
  let twoX : Polynomial ℚ := 2 * Polynomial.X
  let p := ParityProof.fallingPoly twoX (2 * r) * ParityProof.fallingPoly twoX r
  let q := ParityProof.centralDenPoly twoX r
  refine ⟨fun n => p.eval (n : ℚ) / q.eval (n : ℚ), ParityProof.rational_eval_div p q ?_, ?_⟩
  · intro n
    have h := ParityProof.central_den_ne_zero (2 * n) r
    simpa [q, twoX, ParityProof.eval_central_den_poly] using h
  · intro n
    simpa [p, q, twoX, ParityProof.eval_falling_poly, ParityProof.eval_central_den_poly] using
      ParityProof.basis_full_normalized n r

noncomputable def ParityProof.fallingOmitPoly (p : Polynomial ℚ) (r s : ℕ) : Polynomial ℚ :=
  ∏ t ∈ (range r).erase s, (p - Polynomial.C (t : ℚ))

theorem ParityProof.eval_falling_omit_poly (p : Polynomial ℚ) (r s : ℕ) (x : ℚ) :
    (ParityProof.fallingOmitPoly p r s).eval x = ParityProof.fallingOmit (p.eval x) r s := by
  simp [ParityProof.fallingOmitPoly, ParityProof.fallingOmit, Polynomial.eval_prod]

theorem ParityProof.half_rational (r : ℕ) :
    ∃ f : ℕ → ℚ, ParityProof.RationalSequence f ∧
      ∀ n : ℕ, ParityProof.halfMoment n r = f n * (((2 * n).choose n : ℚ) ^ 2) := by
  by_cases hz : r = 0
  · subst r
    let p : Polynomial ℚ := Polynomial.X * Polynomial.C (1 / 4)
    exact ⟨fun n => p.eval (n : ℚ), ParityProof.rational_eval p, fun n => by
      rw [ParityProof.basis_half_zero]
      simp [p, div_eq_mul_inv, mul_comm (n : ℚ)]⟩
  · by_cases h : r % 2 = 0
    · let s := r / 2
      have hs : 0 < s := by omega
      have hr : r = 2 * s := by omega
      let p : Polynomial ℚ := Polynomial.X * (Polynomial.X - Polynomial.C (r : ℚ)) *
        ParityProof.fallingPoly Polynomial.X r *
        ParityProof.fallingOmitPoly Polynomial.X r s * Polynomial.C (1 / 4)
      exact ⟨fun n => p.eval (n : ℚ), ParityProof.rational_eval p, fun n => by
        rw [hr, ParityProof.basis_half_positive_even n s hs]
        simp [p, hr, ParityProof.eval_falling_poly, ParityProof.eval_falling_omit_poly,
          div_eq_mul_inv]⟩
    · let s := r / 2
      have hr : r = 2 * s + 1 := by omega
      let p : Polynomial ℚ := Polynomial.X * (Polynomial.X - Polynomial.C (r : ℚ)) *
        (ParityProof.fallingPoly Polynomial.X r) ^ 2
      let q : Polynomial ℚ := 2 * (2 * Polynomial.X - Polynomial.C (r : ℚ))
      refine ⟨fun n => p.eval (n : ℚ) / q.eval (n : ℚ), ParityProof.rational_eval_div p q ?_, ?_⟩
      · intro n
        have hn : 2 * (2 * (n : ℤ) - (r : ℤ)) ≠ 0 := by omega
        have hn' : 2 * (2 * (n : ℚ) - (r : ℚ)) ≠ 0 := by exact_mod_cast hn
        simpa [q] using hn'
      · intro n
        rw [hr, ParityProof.basis_half_odd]
        simp [p, q, hr, ParityProof.eval_falling_poly]

theorem ParityProof.rational_sub {f g : ℕ → ℚ} (hf : ParityProof.RationalSequence f)
    (hg : ParityProof.RationalSequence g) : ParityProof.RationalSequence (fun n => f n - g n) := by
  rcases hg with ⟨p, q, hp⟩
  have hneg : ParityProof.RationalSequence (fun n => -g n) := by
    refine ⟨-p, q, fun n => ⟨(hp n).1, ?_⟩⟩
    simp [(hp n).2, neg_div]
  simpa [sub_eq_add_neg] using ParityProof.rational_add hf hneg

theorem ParityProof.basis_mul_sq (n i : ℚ) (r : ℕ) :
    i ^ 2 * ParityProof.basis n r i =
      (n - (r : ℚ)) ^ 2 * ParityProof.basis n r i - ParityProof.basis n (r + 1) i := by
  unfold ParityProof.basis
  rw [prod_range_succ]
  ring

theorem ParityProof.full_power (j r : ℕ) :
    ∃ f : ℕ → ℚ, ParityProof.RationalSequence f ∧
      ∀ n : ℕ, (∑ i ∈ Icc (-(n : ℤ)) n,
        (i : ℚ) ^ (2 * j) * ParityProof.basis n r i * (ParityProof.weight n i) ^ 2) =
        f n * ((4 * n).choose (2 * n) : ℚ) := by
  induction j generalizing r with
  | zero => simpa using ParityProof.full_rational r
  | succ j ih =>
    rcases ih r with ⟨f, hf, hfe⟩
    rcases ih (r + 1) with ⟨g, hg, hge⟩
    let p : Polynomial ℚ := (Polynomial.X - Polynomial.C (r : ℚ)) ^ 2
    refine ⟨fun n => p.eval (n : ℚ) * f n - g n,
      ParityProof.rational_sub (ParityProof.rational_mul (ParityProof.rational_eval p) hf) hg, ?_⟩
    intro n
    rw [sub_mul, mul_assoc, ← hfe, ← hge, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have h := ParityProof.basis_mul_sq n (i : ℚ) r
    have hpow : (i : ℚ) ^ (2 * (j + 1)) = (i : ℚ) ^ (2 * j) * (i : ℚ) ^ 2 := by
      rw [Nat.mul_add, pow_add]
    rw [hpow]
    simp only [p, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    linear_combination (i : ℚ) ^ (2 * j) * (ParityProof.weight n i) ^ 2 * h

theorem ParityProof.half_power (j r : ℕ) :
    ∃ f : ℕ → ℚ, ParityProof.RationalSequence f ∧
      ∀ n : ℕ, (∑ k ∈ range n,
        ((k : ℚ) + 1) ^ (2 * j + 1) * ParityProof.basis n r ((k : ℚ) + 1) *
          (ParityProof.weight n ((k : ℤ) + 1)) ^ 2) =
        f n * (((2 * n).choose n : ℚ) ^ 2) := by
  induction j generalizing r with
  | zero =>
    rcases ParityProof.half_rational r with ⟨f, hf, he⟩
    refine ⟨f, hf, fun n => ?_⟩
    simpa [ParityProof.halfMoment, mul_assoc] using he n
  | succ j ih =>
    rcases ih r with ⟨f, hf, hfe⟩
    rcases ih (r + 1) with ⟨g, hg, hge⟩
    let p : Polynomial ℚ := (Polynomial.X - Polynomial.C (r : ℚ)) ^ 2
    refine ⟨fun n => p.eval (n : ℚ) * f n - g n,
      ParityProof.rational_sub (ParityProof.rational_mul (ParityProof.rational_eval p) hf) hg, ?_⟩
    intro n
    rw [sub_mul, mul_assoc, ← hfe, ← hge, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    let i : ℚ := (k : ℚ) + 1
    have h := ParityProof.basis_mul_sq n i r
    have hpow : i ^ (2 * (j + 1) + 1) = i ^ (2 * j + 1) * i ^ 2 := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]
    rw [hpow]
    simp only [p, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    dsimp only [i] at *
    linear_combination ((k : ℚ) + 1) ^ (2 * j + 1) *
      (ParityProof.weight n ((k : ℤ) + 1)) ^ 2 * h

import Mathlib

/-! A polynomial antiderivative and its parity under reflection. -/

open Polynomial Finset

abbrev ParityAlgebra.Bivariate := Polynomial (Polynomial ℚ)

noncomputable def ParityAlgebra.D (g : ParityAlgebra.Bivariate) : ParityAlgebra.Bivariate :=
  X * (g + g.comp (X + 1)) + C (X : Polynomial ℚ) * (g - g.comp (X + 1))

theorem ParityAlgebra.degree_shift :
    (X + 1 : ParityAlgebra.Bivariate).natDegree = 1 := by
  simpa only [map_one] using (natDegree_X_add_C (1 : Polynomial ℚ))

theorem ParityAlgebra.leading_shift :
    (X + 1 : ParityAlgebra.Bivariate).leadingCoeff = 1 := by
  simpa only [map_one] using (leadingCoeff_X_add_C (1 : Polynomial ℚ))

theorem ParityAlgebra.D_add (g h : ParityAlgebra.Bivariate) :
    ParityAlgebra.D (g + h) = ParityAlgebra.D g + ParityAlgebra.D h := by
  simp only [ParityAlgebra.D, add_comp]
  ring

theorem ParityAlgebra.D_deg (g : ParityAlgebra.Bivariate) :
    (ParityAlgebra.D g).natDegree ≤ g.natDegree + 1 := by
  have hcomp : (g.comp (X + 1)).natDegree ≤ g.natDegree := by
    rw [natDegree_comp, ParityAlgebra.degree_shift, Nat.mul_one]
  have hs : (g + g.comp (X + 1)).natDegree ≤ g.natDegree :=
    (natDegree_add_le _ _).trans (max_le le_rfl hcomp)
  have hd : (g - g.comp (X + 1)).natDegree ≤ g.natDegree :=
    (natDegree_sub_le _ _).trans (max_le le_rfl hcomp)
  unfold ParityAlgebra.D
  apply (natDegree_add_le _ _).trans
  apply max_le
  · calc
      _ ≤ X.natDegree + (g + g.comp (X + 1)).natDegree := natDegree_mul_le
      _ ≤ g.natDegree + 1 := by rw [natDegree_X]; omega
  · have h := (natDegree_mul_le).trans (Nat.add_le_add_left hd (C (X : Polynomial ℚ)).natDegree)
    have hh : (C (X : Polynomial ℚ)).natDegree = 0 := natDegree_C _
    rw [hh, zero_add] at h
    exact h.trans (Nat.le_succ _)

theorem ParityAlgebra.D_top (g : ParityAlgebra.Bivariate) :
    (ParityAlgebra.D g).coeff (g.natDegree + 1) = 2 * g.leadingCoeff := by
  have hcomp : (g.comp (X + 1)).natDegree ≤ g.natDegree := by
    rw [natDegree_comp, ParityAlgebra.degree_shift, Nat.mul_one]
  have hd : (g - g.comp (X + 1)).natDegree ≤ g.natDegree :=
    (natDegree_sub_le _ _).trans (max_le le_rfl hcomp)
  have hl : (g.comp (X + 1)).coeff g.natDegree = g.leadingCoeff := by
    have hdeg : (g.comp (X + 1)).natDegree = g.natDegree := by rw [natDegree_comp, ParityAlgebra.degree_shift, Nat.mul_one]
    rw [← hdeg, coeff_natDegree, leadingCoeff_comp (by rw [ParityAlgebra.degree_shift]; decide : (X + 1 : ParityAlgebra.Bivariate).natDegree ≠ 0)]
    simp [ParityAlgebra.leading_shift]
  unfold ParityAlgebra.D
  rw [coeff_add, coeff_X_mul, coeff_add, coeff_natDegree, hl, coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (hd.trans_lt (Nat.lt_succ_self _))]
  ring

theorem ParityAlgebra.antiderivative (p : ParityAlgebra.Bivariate) :
    ∃ (g : ParityAlgebra.Bivariate) (c : Polynomial ℚ), p = ParityAlgebra.D g + C c := by
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | h k ih =>
    cases k with
    | zero =>
      exact ⟨0, p.coeff 0, by simpa [ParityAlgebra.D] using eq_C_of_natDegree_eq_zero hd⟩
    | succ k =>
      let c := C (1 / 2 : ℚ) * p.leadingCoeff
      have hc : 2 * c = p.leadingCoeff := by
        dsimp [c]
        rw [← mul_assoc]
        have h : (2 : Polynomial ℚ) * C (1 / 2 : ℚ) = 1 := by
          rw [← C_ofNat 2, ← C_mul]
          norm_num
        rw [h, one_mul]
      have hp : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
        intro h
        simp [h] at hd)
      have hc0 : c ≠ 0 := by
        intro h
        rw [h, mul_zero] at hc
        exact hp hc.symm
      let ant : ParityAlgebra.Bivariate := C c * X ^ k
      have hk : ant.natDegree = k := natDegree_C_mul_X_pow _ _ hc0
      have hlead : ant.leadingCoeff = c := by
        rw [← coeff_natDegree, hk]
        simp [ant, coeff_C_mul]
      let q := p - ParityAlgebra.D ant
      have hq : q.natDegree ≤ k + 1 := by
        have h := (ParityAlgebra.D_deg ant)
        rw [hk] at h
        exact (natDegree_sub_le _ _).trans (max_le (by omega) h)
      have hqcoeff : q.coeff (k + 1) = 0 := by
        dsimp [q]
        rw [coeff_sub, ← hk, ParityAlgebra.D_top, hlead, hk, hc,
          ← hd, coeff_natDegree, sub_self]
      have hqt : q.natDegree < k + 1 := by
        by_contra! hnot
        have he : q.natDegree = k + 1 := le_antisymm hq hnot
        rw [← he, coeff_natDegree, leadingCoeff_eq_zero] at hqcoeff
        simp [hqcoeff] at he
      rcases ih q.natDegree hqt q rfl with ⟨g, d, hg⟩
      refine ⟨g + ant, d, ?_⟩
      rw [ParityAlgebra.D_add]
      dsimp [q] at hg
      linear_combination hg

noncomputable def ParityAlgebra.atPoint (n x : ℚ) : ParityAlgebra.Bivariate →+* ℚ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom n) x

theorem ParityAlgebra.at_C (n x : ℚ) (p : Polynomial ℚ) :
    ParityAlgebra.atPoint n x (C p) = p.eval n := by
  simp [ParityAlgebra.atPoint]

theorem ParityAlgebra.at_X (n x : ℚ) :
    ParityAlgebra.atPoint n x X = x := by
  simp [ParityAlgebra.atPoint]

theorem ParityAlgebra.at_comp (n x : ℚ) (p q : ParityAlgebra.Bivariate) :
    ParityAlgebra.atPoint n x (p.comp q) =
      ParityAlgebra.atPoint n (ParityAlgebra.atPoint n x q) p := by
  exact Polynomial.eval₂_comp _

theorem ParityAlgebra.at_D (n x : ℚ) (g : ParityAlgebra.Bivariate) :
    ParityAlgebra.atPoint n x (ParityAlgebra.D g) =
      (n + x) * ParityAlgebra.atPoint n x g -
        (n - x) * ParityAlgebra.atPoint n (x + 1) g := by
  simp only [ParityAlgebra.D, map_add, map_sub, map_mul, ParityAlgebra.at_X,
    ParityAlgebra.at_C, eval_X, ParityAlgebra.at_comp, map_one]
  ring

theorem ParityAlgebra.power_antiderivative (a : ℕ) :
    ∃ (g : ParityAlgebra.Bivariate) (c : Polynomial ℚ),
      (∀ n x : ℚ, x ^ a = (n + x) * ParityAlgebra.atPoint n x g -
        (n - x) * ParityAlgebra.atPoint n (x + 1) g + c.eval n) ∧
      (∀ n x : ℚ, ParityAlgebra.atPoint n (1 - x) g =
        -((-1 : ℚ) ^ a) * ParityAlgebra.atPoint n x g) := by
  rcases ParityAlgebra.antiderivative (X ^ a) with ⟨g, c, hg⟩
  let s : ℚ := (-1) ^ a
  have hsign : s * s = 1 := by
    dsimp [s]
    rw [← mul_pow]
    norm_num
  let u : ParityAlgebra.Bivariate := C (C (1 / 2 : ℚ)) * (g - C (C s) * g.comp (1 - X))
  have hu (n x : ℚ) : ParityAlgebra.atPoint n x u =
      (ParityAlgebra.atPoint n x g - s * ParityAlgebra.atPoint n (1 - x) g) / 2 := by
    simp only [u, map_mul, map_sub, ParityAlgebra.at_C, eval_C, ParityAlgebra.at_comp,
      ParityAlgebra.at_X, map_one]
    ring
  have hbase (n x : ℚ) : x ^ a =
      (n + x) * ParityAlgebra.atPoint n x g -
        (n - x) * ParityAlgebra.atPoint n (x + 1) g + c.eval n := by
    have h := congrArg (ParityAlgebra.atPoint n x) hg
    simpa only [map_pow, ParityAlgebra.at_X, map_add, ParityAlgebra.at_D, ParityAlgebra.at_C] using h
  refine ⟨u, C ((1 + s) / 2) * c, ?_, ?_⟩
  · intro n x
    have h₁ := hbase n x
    have h₂ := hbase n (-x)
    rw [neg_eq_neg_one_mul, mul_pow] at h₂
    change s * x ^ a = _ at h₂
    have he : 1 - (x + 1) = -x := by ring
    have hflip : -1 * x + 1 = 1 - x := by ring
    rw [hflip, neg_one_mul] at h₂
    simp only [hu, he, eval_mul, eval_C]
    linear_combination (h₁ + s * h₂ - x ^ a * hsign) / 2
  · intro n x
    have he : 1 - (1 - x) = x := by ring
    simp only [hu, he]
    change _ = -s * _
    linear_combination -ParityAlgebra.atPoint n (1 - x) g * hsign / 2

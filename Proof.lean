import OMAStatements.S_mo_508309

-- Problem: MathOverflow 508309, the digits of 1/P(n) in base n+m.
-- Disproof credit: @tlliuca (with OpenAI Codex).
-- Source conjecture: John C. Lean statement: @YevhenDiachenko0, PR #127483.

namespace DigitWork
open Polynomial OMA.S_mo_508309

noncomputable def P : ℤ[X] := ((X + 1)^2 - 2) * ((X + 1)^3 - 1)

theorem P_degree : P.natDegree = 5 := by
  unfold P
  compute_degree!

private theorem P_normal : P = X^5 + C 5 * X^4 + C 8 * X^3 + C 3 * X^2 - C 3 * X := by
  norm_num [P]
  ring

theorem P_monic : P.Monic := by
  rw [Monic, leadingCoeff, P_degree, P_normal]
  norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X]

theorem P_denom : denomPoly P 1 = (1 - 2 * X^2) * (1 - X^3) := by
  unfold denomPoly
  rw [P_degree, P_normal]
  norm_num [Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  simp only [Polynomial.C_ofNat]
  ring

end DigitWork

namespace DigitWork

/-- The coefficients of X² / (1 - 2X²). -/
def halfTerm (k : ℕ) : ℕ :=
  if k % 2 = 0 ∧ 2 ≤ k then 2 ^ (k / 2 - 1) else 0

/-- The coefficients after a shift by three and division by 1 - X³. -/
def coeff : ℕ → ℕ
  | 0 | 1 | 2 => 0
  | k + 3 => coeff k + halfTerm k

theorem coeff_step3 (k : ℕ) : coeff (k + 3) = coeff k + halfTerm k := by
  rw [coeff]

private theorem half_even (s : ℕ) : halfTerm (2 * s + 2) = 2 ^ s := by
  simp [halfTerm]

private theorem half_odd (s : ℕ) : halfTerm (2 * s + 1) = 0 := by
  simp [halfTerm]

private theorem half_step (k : ℕ) :
    halfTerm (k + 2) = 2 * halfTerm k + (if k = 0 then 1 else 0) := by
  by_cases hz : k = 0
  · subst k; decide
  by_cases he : k % 2 = 0
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, k = 2 * s + 2 := ⟨k/2-1, by omega⟩
    rw [show 2*s+2+2 = 2*(s+1)+2 by omega, half_even, half_even, if_neg hz, pow_succ]
    omega
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, k = 2*s+1 := ⟨k/2, by omega⟩
    rw [show 2*s+1+2 = 2*(s+1)+1 by omega, half_odd, half_odd, if_neg hz]

theorem coeff_pos (k : ℕ) (hk : 7 ≤ k) : 0 < coeff k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega
  | 7 | 8 | 9 => decide
  | k+10 =>
    rw [show k+10=(k+7)+3 by omega, coeff_step3]
    have := coeff_pos (k+7) (by omega)
    omega
termination_by k

private theorem coeff_six_odd (s : ℕ) :
    coeff (2*s+13) = coeff (2*s+7) + 2^(s+4) := by
  rw [show 2*s+13 = ((2*s+7)+3)+3 by omega, coeff_step3, coeff_step3,
    show 2*s+7=2*(s+3)+1 by omega, half_odd,
    show 2*s+10=2*(s+4)+2 by omega, half_even, Nat.add_zero]

private theorem coeff_six_even (s : ℕ) :
    coeff (2*s+14) = coeff (2*s+8) + 2^(s+3) := by
  rw [show 2*s+14 = ((2*s+8)+3)+3 by omega, coeff_step3, coeff_step3,
    show 2*s+8=2*(s+3)+2 by omega, half_even,
    show 2*s+11=2*(s+5)+1 by omega, half_odd, Nat.add_zero]

theorem coeff_gap (s : ℕ) : 2^s + coeff (2*s+8) ≤ coeff (2*s+7) := by
  match s with
  | 0 | 1 | 2 => decide
  | s+3 =>
    rw [show 2*(s+3)+8=2*s+14 by omega, show 2*(s+3)+7=2*s+13 by omega,
      coeff_six_even, coeff_six_odd, pow_succ (2 : ℕ) (s+3)]
    have hb : coeff (2*s+8) ≤ coeff (2*s+7) := le_trans (Nat.le_add_left _ _) (coeff_gap s)
    omega
termination_by s

private noncomputable def hSeries : PowerSeries ℚ :=
  PowerSeries.mk (fun k => (halfTerm k : ℚ))

private noncomputable def cSeries : PowerSeries ℚ :=
  PowerSeries.mk (fun k => (coeff k : ℚ))

private theorem h_identity :
    hSeries * (1 - 2 * PowerSeries.X^2) = PowerSeries.X^2 := by
  rw [show hSeries * (1 - 2 * PowerSeries.X^2) =
    hSeries - (hSeries * PowerSeries.X^2 + hSeries * PowerSeries.X^2) by ring]
  ext k
  match k with
  | 0 | 1 =>
    norm_num [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, hSeries, halfTerm]
  | k+2 =>
    simp only [map_sub, map_add, PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_X_pow,
      hSeries, PowerSeries.coeff_mk, half_step]
    split_ifs <;> push_cast <;> first | omega | ring

private theorem c_identity :
    cSeries * (1 - PowerSeries.X^3) = hSeries * PowerSeries.X^3 := by
  rw [mul_sub, mul_one]
  ext k
  match k with
  | 0 | 1 | 2 =>
    norm_num [PowerSeries.coeff_mul_X_pow', cSeries, coeff]
  | k+3 =>
    simp [cSeries, hSeries, coeff_step3]

theorem a_eq_coeff (k : ℕ) : OMA.S_mo_508309.a P 1 k = (coeff k : ℚ) := by
  let D : PowerSeries ℚ := (1 - 2*PowerSeries.X^2) * (1 - PowerSeries.X^3)
  have den : ((OMA.S_mo_508309.denomPoly P 1 : Polynomial ℚ) : PowerSeries ℚ) = D := by
    rw [P_denom]
    have hc2 : ((2 : Polynomial ℚ) : PowerSeries ℚ) = 2 := by
      exact map_ofNat (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) 2
    simp [D, hc2]
  have hmul : cSeries * D = PowerSeries.X^5 := by
    calc
      cSeries * D = (cSeries * (1 - PowerSeries.X^3)) * (1 - 2*PowerSeries.X^2) := by dsimp [D]; ring
      _ = (hSeries * (1 - 2*PowerSeries.X^2)) * PowerSeries.X^3 := by rw [c_identity]; ring
      _ = PowerSeries.X^5 := by rw [h_identity]; ring
  have hunit : PowerSeries.constantCoeff D ≠ 0 := by simp [D]
  have hc : PowerSeries.X^5 * D⁻¹ = cSeries := by
    rw [← hmul, mul_assoc, PowerSeries.mul_inv_cancel _ hunit, mul_one]
  simp only [OMA.S_mo_508309.a, P_degree, den, hc, cSeries, PowerSeries.coeff_mk]

end DigitWork

namespace DigitWork
open Polynomial Filter

/-- Every integer polynomial of degree less than five is eventually below the monic
quintic denominator, on evaluation at the increasing base. -/
theorem rem_lt_den (r : ℤ[X]) (hrdeg : r.natDegree < 5) :
    ∀ᶠ n : ℕ in atTop, r.eval ((n : ℤ) + 1) <
      (((n : ℤ) + 1)^2 - 2) * (((n : ℤ) + 1)^3 - 1) := by
  let D : ℚ[X] := (X ^ 2 - 2) * (X ^ 3 - 1)
  let R := r.map (Int.castRingHom ℚ)
  have hd : D.natDegree = 5 := by dsimp [D]; compute_degree!
  have hlead : D.leadingCoeff = 1 := by rw [leadingCoeff, hd]; dsimp [D]; compute_degree!
  have hlt : R.natDegree < D.natDegree := by
    rw [hd]
    exact lt_of_le_of_lt Polynomial.natDegree_map_le hrdeg
  have hdiff : 0 < (D - R).degree := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt (Polynomial.degree_lt_degree hlt)]
    exact Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have hlc : 0 ≤ (D - R).leadingCoeff := by
    rw [Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hlt), hlead]
    norm_num
  have hpoly := (D-R).tendsto_atTop_of_leadingCoeff_nonneg hdiff hlc
  have hbase : Tendsto (fun n : ℕ => (n : ℚ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [(hpoly.comp hbase).eventually_gt_atTop 0] with n hn
  have hmap : R.eval ((n : ℚ) + 1) = ((r.eval ((n : ℤ) + 1) : ℤ) : ℚ) := by
    convert Polynomial.eval_map_apply (p := r) (Int.castRingHom ℚ) ((n : ℤ) + 1) using 1 <;> simp [R]
  change 0 < (D - R).eval ((n : ℚ) + 1) at hn
  rw [Polynomial.eval_sub, hmap] at hn
  simp [D] at hn
  exact_mod_cast hn

/-- Polynomial division supplies the eventual value of a base digit. -/
theorem floor_stabilizes (k : ℕ) (q r : ℤ[X])
    (hdiv : ∀ b : ℤ, b^k = (b^2 - 2) * (b^3 - 1) * q.eval b + r.eval b)
    (hrdeg : r.natDegree < 5)
    (hr : ∀ᶠ n : ℕ in atTop, 0 ≤ r.eval ((n : ℤ) + 1)) (hq : 0 ≤ q.eval 0) :
    ∀ᶠ n : ℕ in atTop,
      (⌊(((n : ℚ) + 1)^k / ((((n : ℚ) + 1)^2 - 2) * (((n : ℚ) + 1)^3 - 1)))⌋ : ℤ) %
        ((n : ℤ) + 1) = q.eval 0 := by
  filter_upwards [hr, rem_lt_den r hrdeg, eventually_ge_atTop (q.eval 0).toNat] with n hn hupper hnq
  let b : ℤ := (n : ℤ) + 1
  let d : ℤ := (b^2 - 2) * (b^3 - 1)
  have hpos : 0 < d := lt_of_le_of_lt hn hupper
  have he : ((b : ℚ)^k) = (d : ℚ) * ((q.eval b : ℤ) : ℚ) + ((r.eval b : ℤ) : ℚ) := by exact_mod_cast hdiv b
  have hdpos : (0 : ℚ) < d := by exact_mod_cast hpos
  have hn' : (0 : ℚ) ≤ r.eval b := by exact_mod_cast hn
  have hu' : ((r.eval b : ℤ) : ℚ) < d := by exact_mod_cast hupper
  have hfloor : ⌊(b : ℚ)^k / d⌋ = q.eval b := by
    apply Int.floor_eq_iff.mpr
    constructor
    · apply (le_div_iff₀ hdpos).mpr
      linarith
    · apply (div_lt_iff₀ hdpos).mpr
      linarith
  have hmod : q.eval b ≡ q.eval 0 [ZMOD b] := by
    apply Int.modEq_iff_dvd.mpr
    simpa using (Polynomial.sub_dvd_eval_sub 0 b q)
  have hq' : q.eval 0 < b := by dsimp [b]; omega
  have h : ⌊(b : ℚ)^k / d⌋ % b = q.eval 0 := by
    rw [hfloor, hmod, Int.emod_eq_of_lt hq hq']
  simpa [b, d] using h

end DigitWork

namespace DigitWork
open Polynomial Filter OMA.S_mo_508309

private noncomputable def qTwo : ℕ → ℤ[X]
  | 0 | 1 => 0
  | k + 2 => X ^ k + 2 * qTwo k

private noncomputable def rTwo : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X
  | k + 2 => 2 * rTwo k

private theorem divTwo (b : ℤ) : ∀ k,
    b ^ k = (b^2 - 2) * (qTwo k).eval b + (rTwo k).eval b
  | 0 => by simp [qTwo, rTwo]
  | 1 => by simp [qTwo, rTwo]
  | k+2 => by
    rw [qTwo, rTwo]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    have h := divTwo b k
    rw [pow_add]
    linear_combination 2 * h

private theorem smallTwo : ∀ k, (rTwo k).natDegree ≤ 1
  | 0 => by simp [rTwo]
  | 1 => by simp [rTwo]
  | k+2 => by
    rw [rTwo]
    exact (natDegree_mul_le).trans (by simpa using smallTwo k)

private theorem positiveTwo (b : ℤ) (hb : 0 ≤ b) : ∀ k, 0 ≤ (rTwo k).eval b
  | 0 => by simp [rTwo]
  | 1 => by simpa [rTwo] using hb
  | k+2 => by simpa [rTwo] using mul_nonneg (by decide : (0 : ℤ) ≤ 2) (positiveTwo b hb k)

private noncomputable def qBoth : ℕ → ℤ[X]
  | 0 | 1 | 2 => 0
  | k + 3 => qTwo k + qBoth k

private noncomputable def rBoth : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X
  | 2 => X ^ 2
  | k + 3 => (X ^ 3 - 1) * rTwo k + rBoth k

private theorem divBoth (b : ℤ) : ∀ k,
    b ^ k = (b ^ 2 - 2) * (b ^ 3 - 1) * (qBoth k).eval b + (rBoth k).eval b
  | 0 => by simp [qBoth, rBoth]
  | 1 => by simp [qBoth, rBoth]
  | 2 => by simp [qBoth, rBoth]
  | k+3 => by
    rw [qBoth, rBoth]
    simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
    have h₂ := divTwo b k
    have h₃ := divBoth b k
    rw [pow_add]
    linear_combination (b^3-1)*h₂ + h₃

private theorem smallBoth : ∀ k, (rBoth k).natDegree ≤ 4
  | 0 => by simp [rBoth]
  | 1 => by simp [rBoth]
  | 2 => by simp [rBoth]
  | k+3 => by
    rw [rBoth]
    apply natDegree_add_le_of_degree_le _ (smallBoth k)
    exact natDegree_mul_le_of_le (m := 3) (n := 1)
      ((natDegree_sub_le _ _).trans (by simp)) (smallTwo k)

private theorem positiveBoth (b : ℤ) (hb : 1 ≤ b) : ∀ k, 0 ≤ (rBoth k).eval b
  | 0 => by simp [rBoth]
  | 1 => by simpa [rBoth] using (show 0 ≤ b by omega)
  | 2 => by simp [rBoth, sq_nonneg]
  | k+3 => by
    simp only [rBoth, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one]
    exact add_nonneg (mul_nonneg (by nlinarith [show 1 ≤ b^3 by simpa using one_le_pow₀ hb (n := 3)])
      (positiveTwo b (by omega) k)) (positiveBoth b hb k)

private theorem zeroTwo : ∀ k : ℕ, (qTwo k).eval 0 =
    ((if k % 2 = 0 ∧ 2 ≤ k then 2^(k/2 - 1) else 0 : ℕ) : ℤ)
  | 0 => by norm_num [qTwo]
  | 1 => by norm_num [qTwo]
  | 2 => by norm_num [qTwo]
  | 3 => by norm_num [qTwo]
  | k+4 => by
    change (X ^ (k+2) + 2 * qTwo (k+2)).eval 0 = _
    rw [eval_add, eval_pow, eval_X, eval_mul, eval_ofNat, zeroTwo (k+2)]
    have hp : (k+4) % 2 = (k+2) % 2 := by omega
    have hd : (k+4)/2 - 1 = ((k+2)/2 - 1) + 1 := by omega
    by_cases h : (k+2) % 2 = 0 <;> simp [h, hp, hd, pow_succ']

private theorem zeroBoth_nonneg : ∀ k, 0 ≤ (qBoth k).eval 0
  | 0 => by simp [qBoth]
  | 1 => by simp [qBoth]
  | 2 => by simp [qBoth]
  | k+3 => by
    rw [qBoth, eval_add, zeroTwo]
    exact add_nonneg (by positivity) (zeroBoth_nonneg k)

private theorem stabilizes_eval (k : ℕ) : ∀ᶠ n : ℕ in atTop,
    digit P 1 k n = (qBoth k).eval 0 := by
  have H := floor_stabilizes k (qBoth k) (rBoth k) (fun b => divBoth b k)
    (Nat.lt_succ_of_le (smallBoth k))
    (.of_forall (fun n => positiveBoth ((n : ℤ)+1) (by omega) k)) (zeroBoth_nonneg k)
  filter_upwards [H] with n hn
  simpa [digit, P] using hn

private theorem zeroBoth : ∀ k, (qBoth k).eval 0 = (coeff k : ℤ)
  | 0 => by simp [qBoth, coeff]
  | 1 => by simp [qBoth, coeff]
  | 2 => by simp [qBoth, coeff]
  | k+3 => by
    rw [qBoth, eval_add, zeroTwo, zeroBoth k, coeff_step3, Nat.cast_add]
    simp only [halfTerm, add_comm]

/-- Every fixed digit eventually equals its corresponding series coefficient. -/
theorem stabilizes (k : ℕ) (_hk : 7 ≤ k) : ∀ᶠ n in atTop,
    (digit P 1 k n : ℚ) = OMA.S_mo_508309.a P 1 k := by
  filter_upwards [stabilizes_eval k] with n hn
  rw [hn, zeroBoth, a_eq_coeff]
  norm_cast

end DigitWork

namespace DigitWork
open OMA.S_mo_508309 Filter Set

private def Good (k : ℕ) : Set ℤ :=
  {j | ∀ n : ℕ, a P 1 (k+1) + (j : ℚ) ≤ (n : ℚ) → (digit P 1 k n : ℚ) = a P 1 k}

private theorem thresholds (c : ℕ → ℕ) (hc : ∀ k, a P 1 k = (c k : ℚ))
    (hpos : ∀ k, 7 ≤ k → 0 < c k)
    (hst : ∀ k, 7 ≤ k → ∀ᶠ n in atTop, (digit P 1 k n : ℚ) = a P 1 k)
    (k : ℕ) (hk : 7 ≤ k) : ∃ z, IsLeast (Good k) z := by
  apply Int.exists_least_of_bdd
  · refine ⟨-(c (k+1) : ℤ), ?_⟩
    intro z hz
    by_contra! h
    have bad := hz 0 (by rw [hc]; exact_mod_cast (by omega : (c (k+1) : ℤ) + z ≤ 0))
    have z0 : digit P 1 k 0 = 0 := by simp [digit]
    rw [z0, hc] at bad
    have := hpos k hk
    have eq : (0 : ℕ) = c k := by exact_mod_cast bad
    omega
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (hst k hk)
    refine ⟨(N : ℤ), ?_⟩
    intro n hn
    apply hN n
    rw [hc] at hn
    have : (N : ℚ) ≤ (n : ℚ) := by push_cast at hn; linarith [show (0 : ℚ) ≤ c (k+1) by positivity]
    exact_mod_cast this

private theorem no_limit_of_gaps (c : ℕ → ℕ) (hc : ∀ k, a P 1 k = (c k : ℚ))
    (hp : ∀ k, 7 ≤ k → 0 < c k)
    (hg : ∀ s, 2^s + c (2*s+8) ≤ c (2*s+7))
    (i : ℕ → ℤ) (hi : ∀ k, 7 ≤ k → IsLeast (Good k) (i k)) :
    ¬ ∃ L : ℝ, Tendsto (fun k => (i k : ℝ)) atTop (nhds L) := by
  rintro ⟨L, hL⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hL.eventually_lt_const (show L < L+1 by linarith))
  obtain ⟨M : ℕ, hM⟩ := exists_nat_gt (L+1)
  let s := M + N
  let k := 2*s+7
  have hk : 7 ≤ k := by dsimp [k]; omega
  have hgap : 2^s + c (k+1) ≤ c k := hg s
  have hpow : s < 2^s := Nat.lt_two_pow_self
  have hcmp : (M : ℤ) < 2^s := by exact_mod_cast (show M < 2^s by dsimp [s] at *; omega)
  have hg' : (2:ℤ)^s + c (k+1) ≤ c k := by exact_mod_cast hgap
  have hck := hp k hk
  have hbase : c k - 1 + 1 = c k := by omega
  have h_i : (2:ℤ)^s ≤ i k := by
    by_contra! h
    have hb := (hi k hk).1 (c k - 1) (by
      rw [hc]
      have he : ((c k - 1 : ℕ) : ℤ) = (c k : ℤ)-1 := by omega
      exact_mod_cast (show (c (k+1) : ℤ) + i k ≤ (c k - 1 : ℕ) by omega))
    rw [hc] at hb
    have hbad : digit P 1 k (c k-1) < (c k : ℤ) := by
      unfold digit
      rw [hbase]
      apply Int.emod_lt_of_pos
      exact_mod_cast hck
    exact hbad.ne (by exact_mod_cast hb)
  have hNk : N ≤ k := by dsimp [k,s]; omega
  have hm : (M : ℝ) < (i k : ℝ) := by exact_mod_cast lt_of_lt_of_le hcmp h_i
  linarith [hN k hNk]

private theorem refute (c : ℕ → ℕ) (hc : ∀ k, a P 1 k = (c k : ℚ))
    (hpos : ∀ k, 7 ≤ k → 0 < c k)
    (hst : ∀ k, 7 ≤ k → ∀ᶠ n in atTop, (digit P 1 k n : ℚ) = a P 1 k)
    (hg : ∀ s, 2^s + c (2*s+8) ≤ c (2*s+7)) :
    ¬ (type_of% @OMA.S_mo_508309.main) := by
  classical
  intro conjecture
  let i (k : ℕ) : ℤ := if h : 7 ≤ k then (thresholds c hc hpos hst k h).choose else 0
  have hi (k : ℕ) (hk : 7 ≤ k) : IsLeast (Good k) (i k) := by
    simpa [i, hk] using (thresholds c hc hpos hst k hk).choose_spec
  apply no_limit_of_gaps c hc hpos hg i hi
  apply conjecture P 1 P_monic
  · filter_upwards [eventually_ge_atTop 7] with k hk
    rw [hc]
    exact_mod_cast hpos k hk
  · filter_upwards [eventually_ge_atTop 7] with k hk
    exact hi k hk

end DigitWork

/-- The least offsets for the counterexample have an unbounded subsequence. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508309.main) := by
  exact DigitWork.refute DigitWork.coeff DigitWork.a_eq_coeff DigitWork.coeff_pos
    DigitWork.stabilizes DigitWork.coeff_gap

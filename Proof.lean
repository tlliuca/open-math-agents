import OMAStatements.S_oeis_a101513

-- Credit: @tlliuca with OpenAI Codex
-- Leroy Quet's triangle, OEIS A101513. This proves N. J. A. Sloane's 2005
-- permutation conjecture. The window argument is related to David Wasserman's
-- 2008 observation for the sister triangle A101543.


namespace Quet

/-- Primes and nonprimes in half-open integer intervals. -/
def primes (a b : ℕ) : Finset ℕ := (Finset.Ioc a b).filter Nat.Prime
def comps (a b : ℕ) : Finset ℕ := (Finset.Ioc a b).filter (fun m => ¬ Nat.Prime m)

/-- Above 2, the next nonprime lies one or two steps away. -/
def nextComp (a : ℕ) : ℕ := if (a + 1).Prime then a + 2 else a + 1

def takeComp (a : ℕ) : ℕ → ℕ
  | 0 => a
  | t + 1 => nextComp (takeComp a t)

/-- Track consecutive endpoints together so their computation is linear in the row count. -/
def endpointPair : ℕ → ℕ × ℕ
  | 0 => (8, 14)
  | n + 1 =>
    let (a, b) := endpointPair n
    (b, takeComp b (n + 5 - (primes (a / 2) (b / 2)).card))

def E : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 8
  | n + 4 => (endpointPair n).2

theorem E_rec (n : ℕ) : E (n+5) = takeComp (E (n+4))
    (n+5 - (primes (E (n+3)/2) (E (n+4)/2)).card) := by
  cases n <;> rfl

@[simp] theorem mem_primes {m a b : ℕ} : m ∈ primes a b ↔ a < m ∧ m ≤ b ∧ m.Prime := by
  simp [primes, and_assoc]
@[simp] theorem mem_comps {m a b : ℕ} : m ∈ comps a b ↔ a < m ∧ m ≤ b ∧ ¬ m.Prime := by
  simp [comps, and_assoc]

theorem counts_sum {a b : ℕ} (_hab : a ≤ b) :
    (primes a b).card + (comps a b).card = b - a := by
  simpa [primes, comps] using
    (Finset.card_filter_add_card_filter_not (s := Finset.Ioc a b) (p := Nat.Prime))

theorem nextComp_bounds (a : ℕ) : a < nextComp a ∧ nextComp a ≤ a + 2 := by
  unfold nextComp
  split <;> omega

theorem nextComp_not_prime {a : ℕ} (ha : 2 ≤ a) : ¬ (nextComp a).Prime := by
  unfold nextComp
  split
  next hp =>
    intro h
    have := hp.eq_two_or_odd
    have := h.eq_two_or_odd
    omega
  next hp => exact hp

theorem takeComp_bounds (a t : ℕ) : a + t ≤ takeComp a t ∧ takeComp a t ≤ a + 2*t := by
  induction t with
  | zero => simp [takeComp]
  | succ t ih =>
    have := nextComp_bounds (takeComp a t)
    change a + (t + 1) ≤ nextComp (takeComp a t) ∧ nextComp (takeComp a t) ≤ a + 2*(t+1)
    omega

theorem takeComp_not_prime {a t : ℕ} (ha : 2 ≤ a) (ht : 0 < t) : ¬ (takeComp a t).Prime := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  apply nextComp_not_prime
  have := takeComp_bounds a t
  omega

theorem card_comps_takeComp {a : ℕ} (ha : 2 ≤ a) (t : ℕ) : (comps a (takeComp a t)).card = t := by
  induction t with
  | zero => simp [comps, takeComp]
  | succ t ih =>
    let b := takeComp a t
    have hab : a ≤ b := by have := takeComp_bounds a t; omega
    have hstep := nextComp_bounds b
    have hnp := nextComp_not_prime (show 2 ≤ b by omega)
    have heq : comps a (nextComp b) = insert (nextComp b) (comps a b) := by
      ext m
      simp only [mem_comps, Finset.mem_insert]
      constructor
      · rintro ⟨h₁,h₂,h₃⟩
        by_cases hm : m ≤ b
        · exact Or.inr ⟨h₁,hm,h₃⟩
        · left
          by_cases hp : (b+1).Prime
          · have hne : m ≠ b+1 := fun he => h₃ (he ▸ hp)
            simp only [nextComp, if_pos hp] at h₂ ⊢
            omega
          · simp only [nextComp, if_neg hp] at h₂ ⊢
            omega
      · rintro (rfl | ⟨h₁,h₂,h₃⟩)
        · exact ⟨by omega, le_rfl, hnp⟩
        · exact ⟨h₁,by omega,h₃⟩
    have hnot : nextComp b ∉ comps a b := by simp only [mem_comps]; omega
    change (comps a (nextComp b)).card = t + 1
    rw [heq, Finset.card_insert_of_notMem hnot, show (comps a b).card = t from ih]

theorem E_step_hi (n : ℕ) : E (n+1) ≤ E n + 2*(n+1) := by
  rcases n with _ | _ | _ | _ | n
  all_goals first | decide | skip
  change E (n+5) ≤ E (n+4) + 2*(n+5)
  rw [E_rec]
  have := takeComp_bounds (E (n+4)) (n+5 - (primes (E (n+3)/2) (E (n+4)/2)).card)
  omega

theorem primes_card_le (a b : ℕ) : (primes a b).card ≤ b-a := by
  simpa [primes] using (Finset.card_filter_le (s := Finset.Ioc a b) Nat.Prime)

theorem promoted_le (n : ℕ) : (primes (E n / 2) (E (n+1) / 2)).card ≤ n+1 := by
  have := primes_card_le (E n / 2) (E (n+1) / 2)
  have := E_step_hi n
  omega

theorem E_step_lo (n : ℕ) : E n < E (n+1) := by
  rcases n with _ | _ | _ | _ | n
  all_goals first | decide | skip
  change E (n+4) < E (n+5)
  rw [E_rec]
  have := takeComp_bounds (E (n+4)) (n+5 - (primes (E (n+3)/2) (E (n+4)/2)).card)
  have hx : (primes (E (n+3)/2) (E (n+4)/2)).card ≤ n+4 := promoted_le (n+3)
  omega

theorem E_strictMono : StrictMono E := strictMono_nat_of_lt_succ E_step_lo

theorem E_not_prime {n : ℕ} (hn : 3 ≤ n) : ¬ (E n).Prime := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
  rcases n with _ | _ | n
  all_goals first | decide | skip
  rw [show 3+(n+2) = n+5 by omega, E_rec]
  apply takeComp_not_prime
  · have h := E_strictMono.monotone (show 2 ≤ n+4 by omega)
    exact (by decide : 2 ≤ E 2).trans h
  · have hx : (primes (E (n+3)/2) (E (n+4)/2)).card ≤ n+4 := promoted_le (n+3)
    omega

theorem E_card {n : ℕ} (hn : 4 ≤ n) :
    (primes (E (n-1)/2) (E n/2)).card + (comps (E n) (E (n+1))).card = n+1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 4+n = n+4 by omega]
  change (primes (E (n+3)/2) (E (n+4)/2)).card + (comps (E (n+4)) (E (n+5))).card = n+5
  rw [E_rec, card_comps_takeComp]
  · have hx : (primes (E (n+3)/2) (E (n+4)/2)).card ≤ n+4 := promoted_le (n+3)
    omega
  · have h := E_strictMono.monotone (show 2 ≤ n+4 by omega)
    exact (by decide : 2 ≤ E 2).trans h


private theorem card_interval_split (P : ℕ → Prop) [DecidablePred P]
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ((Finset.Ioc a b).filter P).card + ((Finset.Ioc b c).filter P).card =
      ((Finset.Ioc a c).filter P).card := by
  have hd : Disjoint ((Finset.Ioc a b).filter P) ((Finset.Ioc b c).filter P) := by
    apply Finset.disjoint_left.mpr
    intro m h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_Ioc] at h₁ h₂
    omega
  rw [← Finset.card_union_of_disjoint hd, ← Finset.filter_union,
    Finset.Ioc_union_Ioc_eq_Ioc hab hbc]

theorem primes_add {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (primes a b).card + (primes b c).card = (primes a c).card :=
  card_interval_split Nat.Prime hab hbc

theorem comps_add {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (comps a b).card + (comps b c).card = (comps a c).card :=
  card_interval_split (fun m => ¬ m.Prime) hab hbc

theorem E_prefix {n : ℕ} (hn : 4 ≤ n) :
    2*((primes 0 (E (n-1)/2)).card + (comps 0 (E n)).card) = n*(n+1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hcard := E_card hn
    have hp := primes_add (Nat.zero_le (E (n-1)/2))
      (Nat.div_le_div_right (c := 2) (E_strictMono.monotone (Nat.sub_le n 1)))
    have hc := comps_add (Nat.zero_le (E n)) (E_step_lo n).le
    rw [Nat.add_sub_cancel]
    rw [show (n + 1)*(n + 1 + 1) = n*(n+1) + 2*(n+1) by ring]
    omega

theorem E_tri_lower (n : ℕ) : n*(n+1) ≤ 2*E n := by
  by_cases hn : 4 ≤ n
  · have hcut : E (n-1)/2 ≤ E n :=
      (Nat.div_le_self _ _).trans (E_strictMono.monotone (Nat.sub_le n 1))
    have hp := primes_add (Nat.zero_le (E (n-1)/2)) hcut
    have hc := counts_sum (Nat.zero_le (E n))
    have := E_prefix hn
    omega
  · interval_cases n <;> decide

theorem E_tri_upper (n : ℕ) : 2*E n ≤ n*(n+1)+2*(primes 0 (E n)).card := by
  by_cases hn : 4 ≤ n
  · have hc := counts_sum (Nat.zero_le (E n))
    have := E_prefix hn
    omega
  · interval_cases n <;> decide

end Quet

namespace Quet

/-- Shift by 45 so that the discrepancy over one period is nonnegative. -/
private def weight : ℕ → ℕ
  | 0 => 45
  | n + 1 => (weight n + (if Nat.Coprime (n + 1) 210 then 35 else 0)) - 8

private def potential (n : ℕ) := weight (n % 210)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem wheel :
    ∀ r : Fin 210,
      weight r ≤ 98 ∧
      weight ((r.val + 1) % 210) + 8 =
        weight r + (if Nat.Coprime (r.val + 1) 210 then 35 else 0) := by
  decide +kernel

private theorem potential_le (n : ℕ) : potential n ≤ 98 :=
  (wheel ⟨n % 210, Nat.mod_lt _ (by decide)⟩).1

private theorem potential_step (n : ℕ) :
    potential (n + 1) + 8 =
      potential n + (if Nat.Coprime (n+1) 210 then 35 else 0) := by
  have h := (wheel ⟨n % 210, Nat.mod_lt _ (by decide)⟩).2
  change weight (((n % 210)+1) % 210) + 8 =
     weight (n % 210) + (if Nat.Coprime ((n%210)+1) 210 then 35 else 0) at h
  have hr : ((n % 210) + 1) % 210 = (n+1) % 210 := Nat.mod_add_mod _ _ _
  have hc : Nat.Coprime ((n%210)+1) 210 ↔ Nat.Coprime (n+1) 210 := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm ((n%210)+1), Nat.gcd_rec, hr, ← Nat.gcd_rec, Nat.gcd_comm]
  simpa only [potential, hr, hc] using h

private theorem prime_wheel (p : ℕ) (hp : Nat.Prime p) (h7 : 7 < p) :
    Nat.Coprime p 210 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  change p ∣ 2 * (3 * (5 * 7)) at hd
  rcases hp.dvd_mul.mp hd with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  rcases hp.dvd_mul.mp h with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega
  rcases hp.dvd_mul.mp h with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 5) h
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 7) h
    omega

private theorem prime_interval_aux (a b : ℕ) (ha : 7 ≤ a) (hab : a ≤ b) :
    35 * ((Finset.Ioc a b).filter Nat.Prime).card + potential a ≤
      8 * (b-a) + potential b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hstep := potential_step b
    have hI : Finset.Ioc a (b+1) = insert (b+1) (Finset.Ioc a b) :=
      (Finset.insert_Ioc_right_eq_Ioc_succ hab).symm
    have hn : b+1 ∉ Finset.Ioc a b := by simp
    rw [hI, Finset.filter_insert]
    by_cases hp : Nat.Prime (b+1)
    · have hw := prime_wheel (b+1) hp (by omega)
      simp only [hp, if_true, Finset.card_insert_of_notMem (fun h => hn (Finset.mem_filter.mp h).1)]
      rw [if_pos hw] at hstep
      omega
    · simp only [hp, if_false]
      split at hstep <;> omega

/-- The 210-wheel has 48 admissible residues and discrepancy width 98. -/
theorem prime_interval (a b : ℕ) (ha : 7 ≤ a) :
    35 * ((Finset.Ioc a b).filter Nat.Prime).card ≤ 8 * (b-a) + 98 := by
  by_cases hab : a ≤ b
  · have h := prime_interval_aux a b ha hab
    have h' := potential_le b
    omega
  · simp [Finset.Ioc_eq_empty (by omega : ¬ a < b)]

theorem prime_prefix (b : ℕ) :
    35 * ((Finset.Ioc 0 b).filter Nat.Prime).card ≤ 8 * b + 238 := by
  have h4 : ((Finset.Ioc 0 7).filter Nat.Prime).card = 4 := by decide
  by_cases hb : 7 ≤ b
  · have hI := Finset.Ioc_union_Ioc_eq_Ioc (by decide : 0 ≤ 7) hb
    rw [← hI, Finset.filter_union]
    have h := Finset.card_union_le ((Finset.Ioc 0 7).filter Nat.Prime) ((Finset.Ioc 7 b).filter Nat.Prime)
    have hp := prime_interval 7 b (by decide)
    omega
  · have h := Finset.card_le_card (Finset.filter_subset_filter Nat.Prime
          (Finset.Ioc_subset_Ioc (le_refl 0) (by omega : b ≤ 7)))
    omega

end Quet

namespace Quet

/-- The 210-wheel applied to a row and the count of its nonprimes. -/
theorem width_estimate {n a b : ℕ} (ha : 7 ≤ a)
    (h : b-a ≤ n + ((Finset.Ioc a b).filter Nat.Prime).card) :
    27 * (b-a) ≤ 35*n + 98 := by
  have h' := prime_interval a b ha
  omega

/-- Halving both endpoints converts the sieve into a bound on prime promotions. -/
theorem half_prime_estimate {a b : ℕ} (ha : 14 ≤ a) :
    35 * ((Finset.Ioc (a/2) (b/2)).filter Nat.Prime).card ≤ 4*(b-a)+102 := by
  have h' := prime_interval (a/2) (b/2) (by omega)
  omega

/-- After counting all rows through an endpoint, the prefix sieve bounds its size. -/
theorem endpoint_estimate {n e : ℕ}
    (h : 2*e ≤ n*(n+1) + 2*((Finset.Ioc 0 e).filter Nat.Prime).card) :
    54*e ≤ 35*(n*(n+1))+476 := by
  have h' := prime_prefix e
  omega

theorem room_estimate {n w p : ℕ} (hn : 6 ≤ n)
    (hw : 27*w ≤ 35*n+98) (hp : 35*p ≤ 4*w+102) : p < n+1 := by
  omega

/-- Removing prime promotions costs less than one sixth of the row, up to rounding. -/
theorem lower_width_estimate {n v w p : ℕ} (hn : 150 ≤ n)
    (hv : 27*v ≤ 35*(n-1)+98) (hp : 35*p ≤ 4*v+102) (hw : n ≤ w+p) :
    5*n ≤ 6*(w+1) := by
  omega

theorem sqrt_estimate {n w e : ℕ} (hn : 150 ≤ n) (hw : 5*n ≤ 6*(w+1))
    (he : 54*e ≤ 35*((n+1)*(n+1+1))+476) : Nat.sqrt e ≤ w := by
  have hs := Nat.mul_self_le_mul_self hw
  have hn2 : 150*n ≤ n*n := Nat.mul_le_mul_right n hn
  have h : e < (w+1)*(w+1) := by
    nlinarith only [he, hs, hn, hn2]
  by_contra! bad
  have h' := (Nat.le_sqrt.mp (show w+1 ≤ Nat.sqrt e by omega))
  omega

theorem start_estimate {n w a : ℕ} (hn : 150 ≤ n) (hw : 27*w ≤ 35*n+98)
    (ha : (n-1)*n ≤ 2*a) : w ≤ a := by
  have hn2 := Nat.mul_le_mul_right n (show 149 ≤ n-1 by omega)
  omega


/-- The width of a model row counts its nonprimes and all skipped primes. -/
theorem width_balance {n : ℕ} (hn : 5 ≤ n) :
    E n - E (n-1) + (primes (E (n-2)/2) (E (n-1)/2)).card =
      n + (primes (E (n-1)) (E n)).card := by
  have h := E_card (n := n-1) (by omega)
  rw [show n-1+1 = n by omega, show n-1-1 = n-2 by omega] at h
  have h' := counts_sum (E_strictMono.monotone (show n-1 ≤ n by omega))
  omega

theorem E_width_upper {n : ℕ} (hn : 5 ≤ n) :
    27*(E n - E (n-1)) ≤ 35*n+98 := by
  have h7 : 7 ≤ E (n-1) :=
    (by decide : 7 ≤ E 4).trans (E_strictMono.monotone (by omega))
  apply width_estimate h7
  change E n - E (n-1) ≤ n + (primes (E (n-1)) (E n)).card
  have := width_balance hn
  omega

theorem E_width_lower {n : ℕ} (hn : 150 ≤ n) :
    5*n ≤ 6*(E n - E (n-1) + 1) := by
  have h14 : 14 ≤ E (n-2) :=
    (by decide : 14 ≤ E 4).trans (E_strictMono.monotone (by omega))
  have hp := half_prime_estimate (b := E (n-1)) h14
  change 35 * (primes (E (n-2)/2) (E (n-1)/2)).card ≤ _ at hp
  have hv := E_width_upper (n := n-1) (by omega)
  rw [show n-1-1 = n-2 by omega] at hv
  apply lower_width_estimate hn hv hp
  have := width_balance (n := n) (by omega)
  omega

/-- Every sufficiently late model row reaches all potential least prime factors
of the next row, and starts beyond its own width. -/
theorem large_row_geometry {n : ℕ} (hn : 150 ≤ n) :
    Nat.sqrt (E (n+1)) ≤ E n - E (n-1) ∧ E n - E (n-1) ≤ E (n-1) := by
  constructor
  · apply sqrt_estimate hn (E_width_lower hn)
    exact endpoint_estimate (E_tri_upper (n+1))
  · apply start_estimate hn (E_width_upper (by omega))
    simpa only [show n-1+1 = n by omega] using E_tri_lower (n-1)

end Quet

namespace Quet

open OMA.S_oeis_a101513

/-- The candidates for the next row. -/
def eligible (cur used : Finset ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ used ∧ ∃ x ∈ cur, 1 < Nat.gcd m x

instance (cur used : Finset ℕ) : DecidablePred (eligible cur used) :=
  fun m => by unfold eligible; infer_instance

/-- Exactly k candidates up to the cutoff implies that these are the first k candidates. -/
theorem first_eq_filter {cur used : Finset ℕ} {B k : ℕ}
    (hc : ((Finset.Icc 1 B).filter (eligible cur used)).card = k) :
    (Finset.range k).image (Nat.nth (eligible cur used)) =
    (Finset.Icc 1 B).filter (eligible cur used) := by
  let p := eligible cur used
  have he : (Finset.range (B+1)).filter p = (Finset.Icc 1 B).filter p := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨hn,hp⟩ => ⟨⟨hp.1, by omega⟩, hp⟩,
      fun ⟨⟨_,hn⟩,hp⟩ => ⟨by omega,hp⟩⟩
  have hcount : Nat.count p (B+1) = k := by rw [Nat.count_eq_card_filter_range, he]; exact hc
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro n hn
    obtain ⟨hn,hp⟩ := Finset.mem_filter.mp hn
    have hnB := (Finset.mem_Icc.mp hn).2
    apply Finset.mem_image.mpr
    refine ⟨Nat.count p n, Finset.mem_range.mpr ?_, Nat.nth_count hp⟩
    rw [← hcount]
    exact Nat.count_strict_mono hp (by omega)
  · exact Finset.card_image_le.trans (by simp [hc])

theorem st_step (k : ℕ) : st (k+2) =
    let r := (Finset.range (k+3)).image (Nat.nth (eligible (st (k+1)).1 (st (k+1)).2))
    (r, (st (k+1)).2 ∪ r) := by rfl

theorem used_le_succ (k : ℕ) : (st k).2 ⊆ (st (k+1)).2 := by
  cases k with
  | zero => decide +kernel
  | succ k => rw [st_step]; exact Finset.subset_union_left

theorem used_mono : Monotone (fun k => (st k).2) := monotone_nat_of_le_succ used_le_succ

theorem row_subset_used (k : ℕ) : row k ⊆ (st k).2 := by
  rcases k with _ | _ | k
  · decide +kernel
  · decide +kernel
  · unfold row; rw [st_step]; exact Finset.subset_union_right

theorem exists_row_of_used {k m : ℕ} (hm : m ∈ (st k).2) : ∃ j ≤ k, m ∈ row j := by
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨0, le_rfl, hm⟩
  | one =>
    change m ∈ ({1,2,3} : Finset ℕ) at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨0, by decide, by decide +kernel⟩
    · exact ⟨1, by decide, by decide +kernel⟩
    · exact ⟨1, by decide, by decide +kernel⟩
  | more k _ ih =>
    rw [st_step] at hm
    rcases Finset.mem_union.mp hm with old | new
    · obtain ⟨j,hle,hj⟩ := ih old
      exact ⟨j,by omega,hj⟩
    · exact ⟨k+2,le_rfl,new⟩

private theorem candidates_infinite {cur used : Finset ℕ} {x : ℕ}
    (hx : x ∈ cur) (h2 : 1 < x) : (Set.ofPred (eligible cur used)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  let m := max n (used.sup id) + 1
  have hgt : max n (used.sup id) < m*x := by
    have hm := Nat.mul_le_mul_left m (show 1 ≤ x by omega)
    simp only [Nat.mul_one] at hm
    dsimp [m] at *
    omega
  refine ⟨m*x, ?_, (le_max_left _ _).trans_lt hgt⟩
  refine ⟨by omega, fun h => ?_, x, hx, ?_⟩
  · have hle : m*x ≤ used.sup id := Finset.le_sup (f := id) h
    exact (not_lt_of_ge (hle.trans (le_max_right _ _))) hgt
  · simpa using h2

private theorem row_ready (k : ℕ) : ∃ x ∈ row (k+1), 1 < x := by
  induction k with
  | zero => exact ⟨2, by decide +kernel, by decide⟩
  | succ k ih =>
    obtain ⟨x,hx,h2⟩ := ih
    let p := eligible (st (k+1)).1 (st (k+1)).2
    have inf : (Set.ofPred p).Infinite := candidates_infinite hx h2
    let a := Nat.nth p 0
    have ha : p a := Nat.nth_mem_of_infinite inf 0
    refine ⟨a, ?_, ?_⟩
    · unfold row
      rw [st_step]
      exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩
    · obtain ⟨hp,_,y,_,hg⟩ := ha
      by_contra! hn
      have he : a = 1 := by omega
      simp [he] at hg

theorem eligible_infinite (k : ℕ) :
    (Set.ofPred (eligible (st (k+1)).1 (st (k+1)).2)).Infinite := by
  obtain ⟨x,hx,h2⟩ := row_ready k
  exact candidates_infinite hx h2

theorem row_mem_eligible {k n : ℕ} (hn : n ∈ row (k+2)) :
    eligible (st (k+1)).1 (st (k+1)).2 n := by
  unfold row at hn
  rw [st_step] at hn
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
  exact Nat.nth_mem_of_infinite (eligible_infinite k) i

theorem rows_pos (k : ℕ) : ∀ m ∈ row k, 0 < m := by
  rcases k with _ | _ | k
  · decide +kernel
  · decide +kernel
  · exact fun _ h => (row_mem_eligible h).1

theorem rows_card (k : ℕ) : (row k).card = k+1 := by
  rcases k with _ | _ | k
  · decide +kernel
  · decide +kernel
  · unfold row
    rw [st_step]
    exact (Finset.card_image_of_injective _ (Nat.nth_injective (eligible_infinite k))).trans
      (Finset.card_range _)

theorem rows_disjoint (k l : ℕ) (hne : k ≠ l) : Disjoint (row k) (row l) := by
  suffices aux : ∀ i j : ℕ, i < j → Disjoint (row i) (row j) by
    rcases lt_or_gt_of_ne hne with h|h
    · exact aux _ _ h
    · exact (aux _ _ h).symm
  intro i j h
  rcases j with _ | _ | j
  · omega
  · obtain rfl : i = 0 := by omega
    decide +kernel
  · apply Finset.disjoint_left.mpr
    intro m hm hm'
    exact (row_mem_eligible hm').2.1 ((used_mono (show i ≤ j+1 by omega)) (row_subset_used i hm))

end Quet

namespace Quet

/-- The previous row contains a multiple of the least prime factor of each
composite tested, provided that the completely covered interval is wide enough. -/
theorem composite_contact {R : Finset ℕ} {A B C x : ℕ}
    (cover : ∀ z : ℕ, A < z → z ≤ B → ¬z.Prime → z ∈ R)
    (width : Nat.sqrt C ≤ B - A) (start : B - A ≤ A)
    (hx : 1 < x) (hc : ¬x.Prime) (end_ : x ≤ C) :
    ∃ y ∈ R, 1 < Nat.gcd x y := by
  let p := x.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hp2 := hp.two_le
  have hp_sq : p * p ≤ C := by
    simpa [p, pow_two] using (Nat.minFac_sq_le_self (by omega : 0 < x) hc).trans end_
  have hpC : p ≤ Nat.sqrt C := Nat.le_sqrt.mpr hp_sq
  have hw : p ≤ B - A := hpC.trans width
  have ha : p ≤ A := hw.trans start
  let y := p * (A / p + 1)
  have lo : A < y := Nat.lt_mul_div_succ A hp.pos
  have hmul : p * (A / p) ≤ A := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self A p
  have hi : y ≤ B := by dsimp [y]; rw [Nat.mul_add]; omega
  have hquot := Nat.div_pos ha hp.pos
  have hcomp : ¬y.Prime := Nat.not_prime_mul (by omega) (by omega)
  have hdvd : p ∣ Nat.gcd x y := Nat.dvd_gcd (Nat.minFac_dvd x) (Nat.dvd_mul_right _ _)
  exact ⟨y, cover y lo hi hcomp, (show 1 < p by omega).trans_le
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y (by omega)) hdvd)⟩

/-- A fresh prime first has a factor in the previous row when that row
reaches its double. -/
theorem prime_contact_iff {R : Finset ℕ} {A B p : ℕ}
    (cover : ∀ z : ℕ, A < z → z ≤ B → ¬z.Prime → z ∈ R)
    (bound : ∀ y ∈ R, 0 < y ∧ y ≤ B) (hp : p.Prime)
    (fresh : p ∉ R) (above : A < 2 * p) :
    (∃ y ∈ R, 1 < Nat.gcd p y) ↔ 2 * p ≤ B := by
  constructor
  · rintro ⟨y, hy, hg⟩
    have ⟨hy0, hyB⟩ := bound y hy
    have hd : p ∣ y := (Nat.coprime_or_dvd_of_prime hp y).resolve_left
      (by intro h; change p.gcd y = 1 at h; omega)
    obtain ⟨k, rfl⟩ := hd
    have h1 : k ≠ 1 := by rintro rfl; exact fresh (by simpa using hy)
    have h0 : k ≠ 0 := by rintro rfl; simp at hy0
    calc
      2*p = p*2 := Nat.mul_comm _ _
      _ ≤ p*k := Nat.mul_le_mul_left p (by omega)
      _ ≤ B := hyB
  · intro h
    have heq : p.gcd (2*p) = p := Nat.gcd_eq_left (Nat.dvd_mul_left _ _)
    exact ⟨2*p, cover _ above h (Nat.not_prime_mul (by decide) hp.ne_one), by rw [heq]; exact hp.one_lt⟩

end Quet

namespace Quet

/-- The used nonprimes end at B, while the used primes stop at half the previous endpoint. -/
def modelUsed (A B : ℕ) := comps 0 B ∪ primes 0 (A / 2)

private theorem mem_comps_window {a b n : ℕ} :
    n ∈ comps a b ↔ a < n ∧ n ≤ b ∧ ¬n.Prime := by
  simp [comps, and_assoc]

private theorem mem_primes_window {a b n : ℕ} :
    n ∈ primes a b ↔ a < n ∧ n ≤ b ∧ n.Prime := by
  simp [primes, and_assoc]

/-- Membership in the model depends on primality and the associated cutoff. -/
theorem mem_modelUsed {a b n : ℕ} :
    n ∈ modelUsed a b ↔ 0 < n ∧ ((¬n.Prime ∧ n ≤ b) ∨ (n.Prime ∧ n ≤ a/2)) := by
  simp only [modelUsed, Finset.mem_union, mem_comps_window, mem_primes_window]
  tauto

/-- Up to the new endpoint, the eligible entries are exactly the newly released
primes and the nonprimes beyond the old endpoint. -/
theorem window_step {R : Finset ℕ} {A B C : ℕ}
    (hAB : A ≤ B) (hBC : B ≤ C) (hB : 1 ≤ B)
    (cover : comps A B ⊆ R) (hR : R ⊆ modelUsed A B)
    (width : Nat.sqrt C ≤ B-A) (start : B-A ≤ A) :
    ((Finset.Icc 1 C).filter (eligible R (modelUsed A B))) =
      primes (A/2) (B/2) ∪ comps B C := by
  have hcov (z : ℕ) (hz : A < z) (hy : z ≤ B) (hn : ¬z.Prime) : z ∈ R :=
    cover (mem_comps_window.mpr ⟨hz, hy, hn⟩)
  have hbound (y : ℕ) (hy : y ∈ R) : 0 < y ∧ y ≤ B := by
    have hs := mem_modelUsed.mp (hR hy)
    rcases hs with ⟨hpos, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> constructor <;> omega
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, eligible, Finset.mem_union,
    mem_primes_window, mem_comps_window]
  by_cases hp : x.Prime
  · simp only [hp, and_true, not_true_eq_false, and_false, or_false]
    constructor
    · rintro ⟨⟨_, _⟩, _, hf, contact⟩
      have hA : A < 2*x := by
        by_contra! h
        apply hf
        exact mem_modelUsed.mpr ⟨hp.pos, Or.inr ⟨hp, by omega⟩⟩
      have he := (prime_contact_iff hcov hbound hp (fun hx => hf (hR hx)) hA).mp contact
      omega
    · rintro ⟨hlo,hhi⟩
      have hf : x ∉ modelUsed A B := by
        simp only [mem_modelUsed, hp, not_true_eq_false, false_and, true_and, false_or]
        omega
      have ht := (prime_contact_iff hcov hbound hp (fun hx => hf (hR hx)) (by omega)).mpr (by omega)
      exact ⟨⟨hp.pos, by omega⟩, hp.pos, hf, ht⟩
  · simp only [hp, and_false, not_false_eq_true, and_true, false_or]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, hf, _⟩
      by_contra! he
      apply hf
      exact mem_modelUsed.mpr ⟨h1, Or.inl ⟨hp, by omega⟩⟩
    · rintro ⟨hlo,hhi⟩
      have hf : x ∉ modelUsed A B := by
        simp only [mem_modelUsed, hp, not_false_eq_true, true_and, false_and, or_false]
        omega
      exact ⟨⟨by omega,hhi⟩, by omega, hf,
        composite_contact hcov width start (by omega) hp hhi⟩

theorem modelUsed_step {A B C : ℕ} (hAB : A ≤ B) (hBC : B ≤ C) :
    modelUsed A B ∪ (primes (A/2) (B/2) ∪ comps B C) = modelUsed B C := by
  ext x
  simp only [Finset.mem_union, mem_modelUsed, mem_primes_window, mem_comps_window]
  by_cases h : x.Prime <;> simp [h] <;> omega

theorem modelRow_card (A B C : ℕ) :
    (primes (A/2) (B/2) ∪ comps B C).card =
      (primes (A/2) (B/2)).card + (comps B C).card := by
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact (mem_comps_window.mp hy).2.2 (mem_primes_window.mp hx).2.2

end Quet

namespace Quet

open OMA.S_oeis_a101513

private theorem seed_step {k B : ℕ} {cur used next used' : Finset ℕ}
    (prev : st (k+1) = (cur,used))
    (cards : ((Finset.Icc 1 B).filter (eligible cur used)).card = k+3)
    (vals : (Finset.Icc 1 B).filter (eligible cur used) = next)
    (un : used ∪ next = used') : st (k+2) = (next,used') := by
  rw [st_step,prev]
  simp only
  rw [first_eq_filter cards,vals,un]

/-- The sixth row and all entries seen through that row. -/
theorem small_state : st 5 =
    ({20,21,22,24,25,26}, {1,2,3,4,5,6,7,8,9,10,12,14,15,16,18,20,21,22,24,25,26}) := by
  have s1 : st 1 = ({2,3},{1,2,3}) := rfl
  have s2 : st 2 = ({4,6,8},{1,2,3,4,6,8}) :=
    seed_step (k:=0) (B:=8) s1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s3 : st 3 = ({9,10,12,14},{1,2,3,4,6,8,9,10,12,14}) :=
    seed_step (k:=1) (B:=14) s2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s4 : st 4 = ({5,7,15,16,18},{1,2,3,4,5,6,7,8,9,10,12,14,15,16,18}) :=
    seed_step (k:=2) (B:=18) s3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact seed_step (k:=3) (B:=26) s4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Quet

namespace Quet

private def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (n.sqrt - 1)).all (fun k => n % k != 0)

private theorem primeTest_spec (n : ℕ) : primeTest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range'_1, bne_iff_ne]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun m hm hle => fun hd => h m ⟨hm, by omega⟩ (Nat.mod_eq_zero_of_dvd hd)⟩
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun m hm => fun hd => h m hm.1 (by omega) (Nat.dvd_of_mod_eq_zero hd)⟩

private def primeFast (a b : ℕ) := ((Finset.Ioc a b).filter (fun n => primeTest n)).card


private theorem primeFast_eq (a b : ℕ) : primeFast a b = (primes a b).card := by
  unfold primeFast primes
  congr 1
  ext n
  simp [primeTest_spec]

private def fastTake (a : ℕ) : ℕ → ℕ
  | 0 => a
  | t + 1 =>
    let v := fastTake a t
    if primeTest (v+1) then v+2 else v+1

private theorem fastTake_eq (a t : ℕ) : fastTake a t = takeComp a t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [fastTake, takeComp, nextComp, ih, primeTest_spec]

/-- Proposed endpoints, checked below against the defining recurrence. -/
private def finiteEndpoints : List ℕ := [
  0, 1, 3, 8, 14, 18, 26, 33, 44, 52, 64, 76,
  90, 104, 120, 135, 153, 171, 190, 213, 234, 255, 282, 304,
  330, 358, 386, 414, 446, 478, 510, 542, 575, 611, 651, 688,
  726, 766, 804, 847, 892, 933, 978, 1025, 1073, 1124, 1172, 1221,
  1270, 1326, 1374, 1426, 1486, 1541, 1600, 1661, 1718, 1779, 1839, 1904,
  1966, 2033, 2100, 2166, 2231, 2301, 2373, 2446, 2514, 2587, 2660, 2738,
  2818, 2896, 2975, 3051, 3130, 3211, 3291, 3377, 3460, 3549, 3638, 3725,
  3815, 3902, 3994, 4088, 4181, 4276, 4369, 4466, 4565, 4662, 4762, 4857,
  4959, 5063, 5169, 5272, 5376, 5486, 5590, 5700, 5809, 5922, 6031, 6147,
  6260, 6382, 6495, 6613, 6731, 6848, 6970, 7092, 7210, 7335, 7453, 7584,
  7712, 7836, 7967, 8095, 8224, 8355, 8486, 8618, 8758, 8896, 9033, 9170,
  9309, 9452, 9592, 9735, 9884, 10024, 10167, 10316, 10464, 10610, 10761, 10915,
  11058, 11210, 11365, 11520, 11669, 11828, 11985]

private def tab (n : ℕ) := finiteEndpoints[n]?.getD 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem finite_steps : ∀ i : Fin 146,
    tab (i.val+5) = fastTake (tab (i.val+4))
      (i.val+5 - primeFast (tab (i.val+3)/2) (tab (i.val+4)/2)) := by
  decide +kernel

private theorem eq_tab (n : ℕ) (hn : n ≤ 150) : E n = tab n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | _ | _ | k
    all_goals first | rfl | skip
    rw [E_rec, ih (k+4) (by omega) (by omega), ih (k+3) (by omega) (by omega),
      ← primeFast_eq, ← fastTake_eq]
    exact (finite_steps ⟨k, by omega⟩).symm

set_option maxRecDepth 100000 in
private theorem finite_widths : ∀ i : Fin 144,
    tab (i.val+7) < (tab (i.val+6) - tab (i.val+5) + 1)^2 ∧
    tab (i.val+6) - tab (i.val+5) ≤ tab (i.val+5) := by
  decide +kernel

theorem small_width {n : ℕ} (hlo : 6 ≤ n) (hhi : n < 150) :
    E (n+1) < (E n - E (n-1) + 1)^2 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hlo
  rw [eq_tab _ (by omega), eq_tab _ (by omega), eq_tab _ (by omega)]
  rw [show 6+i+1 = i+7 by omega, show 6+i-1 = i+5 by omega, Nat.add_comm 6 i]
  exact (finite_widths ⟨i, by omega⟩).1

theorem small_start {n : ℕ} (hlo : 6 ≤ n) (hhi : n < 150) :
    E n - E (n-1) ≤ E (n-1) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hlo
  rw [eq_tab _ (by omega), eq_tab _ (by omega)]
  rw [show 6+i-1 = i+5 by omega, Nat.add_comm 6 i]
  exact (finite_widths ⟨i, by omega⟩).2

end Quet

namespace Quet

open OMA.S_oeis_a101513

/-- At the end of row n the used nonprimes and the used primes each form a prefix
of their own sequence; the whole newly reached interval of composites lies in the last row. -/
def invariant (n : ℕ) : Prop :=
  (st (n-1)).2 = modelUsed (E (n-1)) (E n) ∧
  comps (E (n-1)) (E n) ⊆ (st (n-1)).1

theorem invariant_step {n : ℕ} (hn : 6 ≤ n) (ih : invariant n)
    (hwide : Nat.sqrt (E (n+1)) ≤ E n - E (n-1))
    (hstart : E n - E (n-1) ≤ E (n-1)) : invariant (n+1) := by
  let A := E (n-1)
  let B := E n
  let C := E (n+1)
  let R := (st (n-1)).1
  let S := primes (A/2) (B/2) ∪ comps B C
  have hprev : n-1+1 = n := by omega
  have hAB : A ≤ B := by simpa [A, B, hprev] using (E_step_lo (n-1)).le
  have hBC : B ≤ C := (E_step_lo n).le
  have hB : 1 ≤ B := by have := E_step_lo (n-1); rw [hprev] at this; exact Nat.zero_lt_of_lt this
  obtain ⟨hused,hcover⟩ := ih
  have hR : R ⊆ modelUsed A B := by
    rw [← hused]
    exact row_subset_used _
  have hset : (Finset.Icc 1 C).filter (eligible R (modelUsed A B)) = S :=
    window_step hAB hBC hB hcover hR hwide hstart
  have hcard : ((Finset.Icc 1 C).filter (eligible R (modelUsed A B))).card = n+1 := by
    rw [hset, show S = _ from rfl, modelRow_card]
    exact E_card (by omega)
  have hfirst := first_eq_filter hcard
  have hactual : st n = (S, modelUsed A B ∪ S) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    rw [st_step]
    dsimp only
    have hu : (st (k+1)).2 = modelUsed A B := hused
    rw [hu]
    rw [show (Finset.range (k+3)).image (Nat.nth (eligible (st (k+1)).1 (modelUsed A B))) = S from hfirst.trans hset]
  unfold invariant
  rw [Nat.add_sub_cancel, hactual]
  refine ⟨modelUsed_step hAB hBC, ?_⟩
  exact Finset.subset_union_right

end Quet

namespace Quet

open OMA.S_oeis_a101513

theorem all_invariants (n : ℕ) (hlen : 6 ≤ n) : invariant n := by
  induction n, hlen using Nat.le_induction with
  | base =>
    unfold invariant
    change (st 5).2 = modelUsed (E 5) (E 6) ∧ comps (E 5) (E 6) ⊆ (st 5).1
    rw [small_state]
    decide +kernel
  | succ n hn ih =>
    apply invariant_step hn ih
    · by_cases hl : 150 ≤ n
      · exact (large_row_geometry hl).1
      · have hw := small_width hn (by omega : n < 150)
        by_contra! bad
        have hf := Nat.le_sqrt.mp (show E n - E (n-1) + 1 ≤ Nat.sqrt (E (n+1)) by omega)
        rw [pow_two] at hw
        omega
    · by_cases hl : 150 ≤ n
      · exact (large_row_geometry hl).2
      · exact small_start hn (by omega)

/-- Every positive integer occurs; in fact it has appeared by row 2m+7. -/
theorem appears_by (m : ℕ) (hm : 0 < m) : ∃ k ≤ 2*m+6, m ∈ row k := by
  let n := 2*m+7
  have hn : 6 ≤ n := by dsimp [n]; omega
  have ih := (all_invariants n hn).1
  have indexBound : ∀ i, i ≤ E i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih => have := E_step_lo i; omega
  have hn1 := indexBound (n-1)
  have hn2 := indexBound n
  have he : m ∈ modelUsed (E (n-1)) (E n) := by
    apply mem_modelUsed.mpr
    refine ⟨hm, ?_⟩
    by_cases h : m.Prime
    · right; exact ⟨h, by dsimp [n] at *; omega⟩
    · left; exact ⟨h, by dsimp [n] at *; omega⟩
  have hused := exists_row_of_used (ih.symm ▸ he)
  simpa [n] using hused

end Quet

theorem OMA.solution : type_of% @OMA.S_oeis_a101513.main := by
  refine ⟨Quet.rows_pos, Quet.rows_card, Quet.rows_disjoint, ?_⟩
  intro m hm
  obtain ⟨k, _, hk⟩ := Quet.appears_by m hm
  exact ⟨k, hk⟩

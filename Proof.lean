import OMAStatements.S_arxiv_1807_11899

-- Credit: @tlliuca, with OpenAI Codex
-- Rampersad and Stipulanti, Journal of Integer Sequences 21 (2018), Problem 27.
-- Solve the zero-position problem by detecting consecutive triples of even terms.

open OMA.S_arxiv_1807_11899 (u b)

namespace PeriodWork

/-- A deterministic finite state updated when a base-k digit is appended on the right. -/
def Recognizable (k : ℕ) (S : Set ℕ) : Prop :=
  ∃ (σ : Type) (_ : Finite σ) (state : ℕ → σ) (step : σ → ℕ → σ) (accept : σ → Prop),
    (∀ n d, d < k → state (n * k + d) = step (state n) d) ∧
    (∀ n, n ∈ S ↔ accept (state n))

end PeriodWork

namespace PeriodWork

/-- Integral linear representation of a k-regular sequence; digits append on the right. -/
def RegularInt (k : ℕ) (b : ℕ → ℤ) : Prop :=
  ∃ (r : ℕ) (v : ℕ → Fin r → ℤ) (M : ℕ → Matrix (Fin r) (Fin r) ℤ) (out : Fin r → ℤ),
    (∀ n d, d < k → v (n * k + d) = Matrix.mulVec (M d) (v n)) ∧
    ∀ n, b n = ∑ i, out i * v n i

/-- An arbitrary predicate of three successive output residues of an integral
linear representation is recognizable in the same base. -/
theorem recognizable_window {k m : ℕ} [NeZero m] {b : ℕ → ℤ} (hk : 2 ≤ k)
    (hb : RegularInt k b) (test : (Fin 3 → ZMod m) → Prop) :
    Recognizable k {n | test (fun j => (b (n + j.val) : ZMod m))} := by
  classical
  obtain ⟨r,v,M,out,hv,ho⟩ := hb
  let σ := Fin 3 → Fin r → ZMod m
  let f (n : ℕ) : σ := fun j i => (v (n + j.val) i : ZMod m)
  let step (s : σ) (d : ℕ) : σ := fun j i =>
    ∑ l, (M ((d + j.val) % k) i l : ZMod m) * s ⟨((d + j.val) / k) % 3, Nat.mod_lt _ (by decide)⟩ l
  let acc (s : σ) : Prop := test fun j => ∑ i, (out i : ZMod m) * s j i
  refine ⟨σ, inferInstance, f, step, acc, ?_, ?_⟩
  · intro n d hd
    funext j i
    have hj := j.isLt
    have hpos : 0 < k := by omega
    have hq : (d + j.val) / k < 3 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
    have hdecomp : n*k+d+j.val = (n + (d+j.val)/k)*k + (d+j.val)%k := by
      rw [Nat.add_mul, Nat.mul_comm ((d+j.val)/k) k]
      have h := Nat.div_add_mod (d+j.val) k
      omega
    change (v (n*k+d+j.val) i : ZMod m) = _
    rw [hdecomp, hv _ _ (Nat.mod_lt _ hpos)]
    simp [step, f, Nat.mod_eq_of_lt hq, Matrix.mulVec, dotProduct]
  · intro n
    change test _ ↔ test _
    have heq : (fun j : Fin 3 => (b (n+j.val) : ZMod m)) =
        (fun j => ∑ i, (out i : ZMod m) * f n j i) := by
      funext j
      rw [ho]
      push_cast
      rfl
    rw [heq]

/-- Simultaneously test three adjacent values for evenness. -/
theorem recognizable_three_even {k : ℕ} {b : ℕ → ℤ} (hk : 2 ≤ k) (hb : RegularInt k b) :
    Recognizable k {n | Even (b n) ∧ Even (b (n+1)) ∧ Even (b (n+2))} := by
  have h := recognizable_window (m := 2) hk hb (fun f => f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0)
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd] using h

end PeriodWork

namespace PeriodWork

/-- Store the states at three successive indices. When a digit is appended, division
with remainder identifies which of those states supplies each new index. -/
theorem recognizable_consecutive_three {k : ℕ} {S : Set ℕ} (hk : 2 ≤ k)
    (hS : Recognizable k S) :
    Recognizable k {n | n ∈ S ∧ n+1 ∈ S ∧ n+2 ∈ S} := by
  obtain ⟨σ,hσ,state,step,accept,hstep,haccept⟩ := hS
  let window (n : ℕ) (j : Fin 3) := state (n+j.val)
  let update (s : Fin 3 → σ) (d : ℕ) (j : Fin 3) :=
    step (s ⟨((d+j.val)/k)%3, Nat.mod_lt _ (by decide)⟩) ((d+j.val)%k)
  refine ⟨Fin 3 → σ, inferInstance, window, update,
    (fun s => accept (s 0) ∧ accept (s 1) ∧ accept (s 2)), ?_, ?_⟩
  · intro n d hd
    funext j
    have hk0 : 0 < k := by omega
    have hj := j.isLt
    have hq : (d+j.val)/k < 3 := (Nat.div_lt_iff_lt_mul hk0).2 (by omega)
    have he : n*k+d+j.val = (n+(d+j.val)/k)*k+(d+j.val)%k := by
      rw [Nat.add_mul, Nat.mul_comm ((d+j.val)/k) k]
      have := Nat.div_add_mod (d+j.val) k
      omega
    change state (n*k+d+j.val) = _
    rw [he, hstep _ _ (Nat.mod_lt _ hk0)]
    simp [update, window, Nat.mod_eq_of_lt hq]
  · intro n
    change (n ∈ S ∧ n+1 ∈ S ∧ n+2 ∈ S) ↔ _
    simpa [window] using and_congr (haccept n) (and_congr (haccept (n+1)) (haccept (n+2)))

end PeriodWork

namespace PeriodWork

/-- The arithmetic subsequences at all depths in the base-k kernel. -/
def kernelSequences (k : ℕ) (b : ℕ → ℤ) : Set (ℕ → ℤ) :=
  {f | ∃ e j : ℕ, j < k^e ∧ f = fun n => b (k^e*n+j)}

/-- The original definition of k-regularity via the integral module spanned by the k-kernel. -/
def KernelRegular (k : ℕ) (b : ℕ → ℤ) : Prop :=
  (Submodule.span ℤ (kernelSequences k b)).FG

private theorem kernel_shift {k d : ℕ} {b f : ℕ → ℤ} (hd : d < k)
    (hf : f ∈ Submodule.span ℤ (kernelSequences k b)) :
    (fun n => f (n*k+d)) ∈ Submodule.span ℤ (kernelSequences k b) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨e,j,hj,rfl⟩ := h
    apply Submodule.subset_span
    refine ⟨e+1,k^e*d+j,?_,?_⟩
    · rw [pow_succ]
      calc
        k^e*d+j < k^e*d + k^e := by omega
        _ = k^e*(d+1) := by ring
        _ ≤ k^e*k := Nat.mul_le_mul_left _ hd
    · funext n
      change b (k^e*(n*k+d)+j) = b (k^(e+1)*n+(k^e*d+j))
      apply congrArg b
      rw [pow_succ]
      ring
  | zero => exact Submodule.zero_mem _
  | add f g _ _ hf hg => exact Submodule.add_mem _ hf hg
  | smul a f _ hf => exact Submodule.smul_mem _ a hf

/-- Finite generation of the span of the arithmetic kernel gives integral matrices
for appending every base-k digit. -/
theorem regularInt_of_kernelRegular {k : ℕ} {b : ℕ → ℤ} (_hk : 2 ≤ k)
    (h : KernelRegular k b) : RegularInt k b := by
  classical
  obtain ⟨r,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp h
  have linearCombo (f : ℕ → ℤ) (hf : f ∈ Submodule.span ℤ (kernelSequences k b)) :
      ∃ c : Fin r → ℤ, ∀ n, f n = ∑ i, c i * g i n := by
    rw [← hg] at hf
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hf
    refine ⟨c,fun n => ?_⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc.symm n
  have memg (i : Fin r) : g i ∈ Submodule.span ℤ (kernelSequences k b) :=
    hg ▸ Submodule.subset_span (Set.mem_range_self i)
  have hmatrix (d : ℕ) (i : Fin r) : ∃ c : Fin r → ℤ, ∀ n, d < k →
      g i (n*k+d) = ∑ j, c j * g j n := by
    by_cases hd : d < k
    · obtain ⟨c,hc⟩ := linearCombo _ (kernel_shift hd (memg i))
      exact ⟨c,fun n _ => hc n⟩
    · exact ⟨0,fun _ h => (hd h).elim⟩
  choose M hM using hmatrix
  have memB : b ∈ Submodule.span ℤ (kernelSequences k b) := by
    apply Submodule.subset_span
    exact ⟨0,0,by simp,by simp⟩
  obtain ⟨out,hout⟩ := linearCombo b memB
  refine ⟨r,fun n i => g i n, M, out, ?_, hout⟩
  intro n d hd
  funext i
  exact hM d i n hd

end PeriodWork

namespace PeriodWork

/-- Equal states stay equal after appending a block of digits of a prescribed length,
including any leading zeroes of the block. -/
private theorem sameSuffix {σ : Type} {k : ℕ} (hk : 2 ≤ k)
    (state : ℕ → σ) (step : σ → ℕ → σ)
    (transition : ∀ n d, d < k → state (n*k+d) = step (state n) d)
    {a b : ℕ} (hab : state a = state b) (i s : ℕ) (hs : s < k^i) :
    state (a*k^i+s) = state (b*k^i+s) := by
  induction i generalizing s with
  | zero =>
    have : s = 0 := by simpa using hs
    simpa [this] using hab
  | succ i ih =>
    have hk0 : 0 < k := by omega
    have hu : s/k < k^i := (Nat.div_lt_iff_lt_mul hk0).2 (by simpa [pow_succ] using hs)
    have he (t : ℕ) : t*k^(i+1)+s = (t*k^i+s/k)*k+s%k := by
      rw [pow_succ, Nat.add_mul, Nat.mul_comm (s/k) k, Nat.add_assoc, Nat.div_add_mod]
      ring
    rw [he a, he b, transition _ _ (Nat.mod_lt _ hk0), transition _ _ (Nat.mod_lt _ hk0), ih _ hu]

/-- An infinite recognizable subset contains an increasing orbit of a single integer
affine map. The repeated prefix states identify a nonempty block which can be pumped. -/
theorem affine_pump {k : ℕ} {S : Set ℕ} (hk : 2 ≤ k) (hinf : S.Infinite)
    (hrec : Recognizable k S) :
    ∃ (q : ℕ) (c : ℤ) (x : ℕ → ℕ), 2 ≤ q ∧ StrictMono x ∧ (∀ t, x t ∈ S) ∧
      ∀ t, (x (t+1) : ℤ) = (q : ℤ) * (x t : ℤ) + c := by
  classical
  obtain ⟨σ, hσ, state, step, accept, trans, acc⟩ := hrec
  let _ : Fintype σ := Fintype.ofFinite σ
  let L := Fintype.card σ
  have hk0 : 0 < k := by omega
  obtain ⟨n, hn, hsize⟩ := hinf.exists_gt (k^L)
  obtain ⟨i,j,hij,heq⟩ : ∃ i j : Fin (L+1), i < j ∧ state (n/k^i.val) = state (n/k^j.val) := by
    obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (L+1) => state (n/k^i.val)) (by simp [L])
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i,j,h,heq⟩
    · exact ⟨j,i,h,heq.symm⟩
  let q := k^(j.val - i.val)
  let start := n/k^j.val
  let middle := n/k^i.val
  let block := middle % q
  let suffix := n % k^i.val
  have hij' : i.val < j.val := hij
  have hq : 2 ≤ q := by
    exact hk.trans (by simpa [q] using (Nat.pow_le_pow_right hk0 (show 1 ≤ j.val-i.val by omega)))
  have hcap : k^j.val ≤ k^L := Nat.pow_le_pow_right hk0 (by have := j.isLt; omega)
  have hstart : 0 < start := Nat.div_pos (by omega) (pow_pos hk0 _)
  have hprefix : middle / q = start := by
    dsimp [middle,q,start]
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hij')]
  have hjoin : start*q + block = middle := by
    rw [← hprefix, Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have hloop : state (start*q+block) = state start := by simpa [hjoin] using heq
  let grow (z : ℕ) := z*q+block
  let pref (t : ℕ) := grow^[t] start
  have hp0 : pref 0 = start := rfl
  have hps (t : ℕ) : pref (t+1) = pref t*q+block := Function.iterate_succ_apply' _ _ _
  have hpos (t : ℕ) : 0 < pref t := by
    induction t with
    | zero => exact hstart
    | succ t ih => rw [hps]; exact Nat.add_pos_left (Nat.mul_pos ih (by omega)) _
  have hstate (t : ℕ) : state (pref t) = state start := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [hps, ← hloop]
      exact sameSuffix hk state step trans ih _ _ (Nat.mod_lt _ (by omega : 0 < q))
  let x (t : ℕ) := pref t * k^i.val + suffix
  refine ⟨q, (block : ℤ) * (k : ℤ)^i.val + (suffix : ℤ) - (q : ℤ) * suffix, x, hq, ?_, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro t
    apply Nat.add_lt_add_right
    apply Nat.mul_lt_mul_of_pos_right _ (pow_pos hk0 _)
    rw [hps]
    have := Nat.mul_le_mul_left (pref t) hq
    have := hpos t
    omega
  · intro t
    have hsuf : suffix < k^i.val := Nat.mod_lt _ (pow_pos hk0 _)
    have he := sameSuffix hk state step trans ((hstate t).trans heq.symm) i.val suffix hsuf
    have full : middle*k^i.val + suffix = n := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    change state (x t) = state (middle*k^i.val+suffix) at he
    rw [full] at he
    exact (acc _).mpr (he.symm ▸ ((acc _).mp hn))
  · intro t
    dsimp only [x]
    rw [hps]
    push_cast
    ring

end PeriodWork

namespace PeriodDoubling

@[simp] theorem u_even (n : ℕ) : u (2 * n) = false := by
  rw [u]
  simp [show 2 * n ≠ 1 by omega]

@[simp] theorem u_one : u 1 = true := by rw [u]; decide

@[simp] theorem u_four_add_one (n : ℕ) : u (4 * n + 5) = u (2 * n + 1) := by
  conv_lhs => rw [u]
  simp only [if_neg (show 4 * n + 5 ≠ 1 by omega),
    if_neg (show (4 * n + 5) % 2 ≠ 0 by omega),
    if_neg (show (4 * n + 5) % 4 ≠ 3 by omega)]
  congr 1
  omega

@[simp] theorem u_four_add_three (n : ℕ) : u (4 * n + 3) = u n := by
  conv_lhs => rw [u]
  simp only [if_neg (show 4 * n + 3 ≠ 1 by omega),
    if_neg (show (4 * n + 3) % 2 ≠ 0 by omega),
    if_pos (show (4 * n + 3) % 4 = 3 by omega)]
  congr 1
  omega

/-- Two ones cannot occur at n and its odd descendant 2n+1. -/
theorem no_odd_descendant (n : ℕ) : ¬ (u n = true ∧ u (2 * n + 1) = true) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro ⟨hn, hs⟩
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · rw [show n = 2 * (n / 2) by omega, u_even] at hn
      contradiction
    · let m := n / 2
      have hm : n = 2 * m + 1 := by dsimp [m]; omega
      rw [show 2 * n + 1 = 4 * m + 3 by omega, u_four_add_three] at hs
      exact ih m (by dsimp [m]; omega) ⟨hs, hm ▸ hn⟩

private def Twin (x : ℕ) : Prop := u x = true ∧ u (x + 2) = true

/-- Removing the last two binary digits of the upper member gives the preceding pair. -/
private theorem twin_lift (m : ℕ) : Twin (8 * m + 13) ↔ Twin (2 * m + 1) := by
  unfold Twin
  rw [show 8*m+13 = 4*(2*m+2)+5 by omega, u_four_add_one,
      show 2*(2*m+2)+1 = 4*m+5 by omega, u_four_add_one,
      show 4*(2*m+2)+5+2 = 4*(2*m+3)+3 by omega, u_four_add_three]

private theorem twin_five : Twin 5 := by unfold Twin; decide +kernel

private theorem twin_shape (x : ℕ) (h : Twin x) :
    x = 5 ∨ ∃ m, x = 8*m+13 ∧ Twin (2*m+1) := by
  rcases Nat.mod_two_eq_zero_or_one x with he | ho
  · have hx := h.1
    rw [show x = 2*(x/2) by omega, u_even] at hx
    contradiction
  · by_cases h3 : x % 4 = 3
    · let n := x/4
      have hn : x = 4*n+3 := by dsimp [n]; omega
      have ht := h
      unfold Twin at ht
      rw [hn, u_four_add_three, show 4*n+3+2=4*n+5 by omega, u_four_add_one] at ht
      exact (no_odd_descendant n ht).elim
    · by_cases h1 : x%8 = 1
      · have hx := h.2
        rw [show x+2 = 4*(2*(x/8))+3 by omega, u_four_add_three, u_even] at hx
        contradiction
      · by_cases h5 : x = 5
        · exact Or.inl h5
        · let m := (x-13)/8
          have hm : x = 8*m+13 := by dsimp [m]; omega
          exact Or.inr ⟨m, hm, (twin_lift m).mp (hm ▸ h)⟩

private theorem twin_necessary (x : ℕ) : Twin x → ∃ t : ℕ, 1 ≤ t ∧ x+3=2^(2*t+1) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro ht
    rcases twin_shape x ht with rfl | ⟨m,rfl,hm⟩
    · exact ⟨1, by decide, by decide⟩
    · obtain ⟨t, ht, heq⟩ := ih (2*m+1) (by omega) hm
      refine ⟨t+1, by omega, ?_⟩
      rw [show 2*(t+1)+1 = (2*t+1)+2 by omega, pow_add, ← heq]
      omega

private theorem twin_of_power (t : ℕ) (h : 1 ≤ t) :
    ∀ x : ℕ, x+3=2^(2*t+1) → Twin x := by
  induction t with
  | zero => omega
  | succ t ih =>
    intro x hx
    cases t with
    | zero =>
      norm_num at hx
      exact (show x=5 by omega) ▸ twin_five
    | succ s =>
      let y := 2^(2*(s+1)+1)-3
      have hp : 8 ≤ (2:ℕ)^(2*(s+1)+1) := by
        exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 3 ≤ 2*(s+1)+1 by omega)
      have hy : y+3=2^(2*(s+1)+1) := by dsimp [y]; omega
      have ht := ih (by omega) y hy
      rw [show 2*(s+1+1)+1=(2*(s+1)+1)+2 by omega, pow_add, ← hy] at hx
      have hodd : y % 2 = 1 := by
        have he : 2 ∣ (2:ℕ)^(2*(s+1)+1) := dvd_pow_self _ (by omega)
        omega
      let m := y/2
      have hm : y = 2*m+1 := by dsimp [m]; omega
      have heq : x = 8*m+13 := by omega
      exact heq ▸ (twin_lift m).mpr (hm ▸ ht)

/-- All pairs of one-positions at distance two. -/
theorem twins (x : ℕ) : (u x = true ∧ u (x+2) = true) ↔
    ∃ t : ℕ, 1 ≤ t ∧ x+3=2^(2*t+1) := by
  exact ⟨twin_necessary x, fun ⟨t,ht,hx⟩ => twin_of_power t ht x hx⟩

end PeriodDoubling

namespace PeriodDoubling

private abbrev ones (x : ℕ) := Nat.count (fun i => u i = true) x
private abbrev bit (i : ℕ) := if u i = true then 1 else 0

private theorem ones_step (i : ℕ) : ones (i+1) = ones i + bit i :=
  Nat.count_succ _ i

/-- Below 4m+3 the two odd residue classes give two shorter prefixes.
The initial one at index 1 supplies the constant term. -/
private theorem ones_four (m : ℕ) : ones (4*m+3) = 1 + ones (2*m+1) + ones m := by
  induction m with
  | zero =>
    have h0 : u 0 = false := u_even 0
    have h2 : u 2 = false := u_even 1
    change ones (2+1) = 1 + ones 1 + ones 0
    rw [ones_step 2, show 2 = 1+1 by decide, ones_step 1, ones_step 0]
    simp [ones, bit, h0, h2, u_one]
  | succ m ih =>
    have h1 := ones_step (4*m+3)
    have h2 := ones_step (4*m+4)
    have h3 := ones_step (4*m+5)
    have h4 := ones_step (4*m+6)
    have h5 := ones_step (2*m+1)
    have h6 := ones_step (2*m+2)
    have h7 := ones_step m
    have he4 : u (4*m+4) = false := by rw [show 4*m+4 = 2*(2*m+2) by omega, u_even]
    have he6 : u (4*m+6) = false := by rw [show 4*m+6 = 2*(2*m+3) by omega, u_even]
    have he2 : u (2*m+2) = false := by rw [show 2*m+2 = 2*(m+1) by omega, u_even]
    simp only [bit, he4, he6, he2, u_four_add_one, u_four_add_three, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 h4 h5 h6 h7
    rw [show 4*(m+1)+3 = 4*m+6+1 by omega, show 2*(m+1)+1 = 2*m+2+1 by omega]
    simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4 h5 h6 h7 ⊢
    omega

/-- Omitting the last point of a dyadic interval leaves the ordinary
Fibonacci recurrence after adding one. -/
private theorem ones_dyadic_aux (k : ℕ) :
    ones (2^(k+1)-1)+1 = Nat.fib (k+2) ∧
    ones (2^(k+2)-1)+1 = Nat.fib (k+3) := by
  induction k with
  | zero =>
    have h0 : u 0 = false := u_even 0
    have h : ones 1 = 0 := by
      rw [show 1 = 0+1 by decide, ones_step]; simp [ones, bit, h0]
    have h3 := ones_four 0
    norm_num [ones] at h3 h ⊢
    omega
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    let d := 2^(k+1)
    have hd : 0 < d := by dsimp [d]; positivity
    have first : ones (d-1)+1 = Nat.fib (k+2) := ih.1
    have second : ones (2*d-1)+1 = Nat.fib (k+3) := by
      simpa only [d, Nat.pow_succ (2:ℕ) (k+1), Nat.mul_comm (2^(k+1)) 2] using ih.2
    have add := ones_four (d-1)
    rw [show 4*(d-1)+3 = 4*d-1 by omega, show 2*(d-1)+1 = 2*d-1 by omega] at add
    have power : 2^(k+1+2) = 4*d := by dsimp [d]; ring
    rw [power, show k+1+3 = (k+2)+2 by omega, Nat.fib_add_two, show k+2+1 = k+3 by omega]
    omega

private theorem endpoint_odd (t : ℕ) : u (2^(2*t+1)-1) = true := by
  induction t with
  | zero => exact u_one
  | succ t ih =>
    have h : 0 < 2^(2*t+1) := by positivity
    have e : 2^(2*(t+1)+1)-1 = 4*(2^(2*t+1)-1)+3 := by
      rw [show 2*(t+1)+1 = (2*t+1)+2 by omega, pow_add]; norm_num; omega
    rwa [e, u_four_add_three]

theorem ones_below (t : ℕ) (_ht : 1 ≤ t) :
    Nat.count (fun i => u i = true) (2^(2*t+1)) = Nat.fib (2*t+2) := by
  have h := (ones_dyadic_aux (2*t)).1
  have hp : 0 < 2^(2*t+1) := by positivity
  change ones _ = _
  rw [show 2^(2*t+1) = (2^(2*t+1)-1)+1 by omega, ones_step, bit, endpoint_odd]
  simpa using h

end PeriodDoubling

namespace PeriodDoubling

/-- The zero-based position of a residue transition. -/
def markerIndex (t : ℕ) : ℕ := 2 ^ (2*t+1) - Nat.fib (2*t+2) - 1

private def f (t : ℕ) : ℕ := Nat.fib (2*t+2)

private theorem f_step (t : ℕ) : f (t+1) ≤ 3 * f t := by
  unfold f
  have h₁ := Nat.fib_add_two (n := 2*t+2)
  have h₂ := Nat.fib_add_two (n := 2*t+1)
  have h₃ := Nat.fib_le_fib_succ (n := 2*t+1)
  rw [show 2*t+1+1 = 2*t+2 by omega] at h₂ h₃
  rw [show 2*t+1+2 = 2*t+2+1 by omega] at h₂
  rw [show 2*(t+1)+2 = 2*t+2+2 by omega]
  omega

private theorem f_bound (t : ℕ) : f t ≤ 3^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ]
    exact (f_step t).trans (by omega)

private theorem marker_eq (t : ℕ) : markerIndex t + f t + 1 = 2 * 4^t := by
  have h := f_bound t
  have h' : (3:ℕ)^t ≤ 4^t := Nat.pow_le_pow_left (by decide) t
  have hp : 0 < (4:ℕ)^t := by positivity
  change (2^(2*t+1) - f t - 1) + f t + 1 = _
  rw [pow_succ, pow_mul]
  change (4^t*2 - f t - 1) + f t + 1 = _
  omega

private theorem marker_step (t : ℕ) : 4*markerIndex t + f t + 3 ≤ markerIndex (t+1) := by
  have h := marker_eq t
  have h' := marker_eq (t+1)
  rw [pow_succ] at h'
  have hf := f_step t
  omega

private theorem marker_strict : StrictMono markerIndex := by
  apply strictMono_nat_of_lt_succ
  intro t
  have h := marker_step t
  omega

private theorem marker_offset (t d : ℕ) :
    4^(d+1) * markerIndex t + f t ≤ markerIndex (t+d+1) := by
  induction d with
  | zero => simpa using (show 4 * markerIndex t + f t ≤ markerIndex (t+1) by
      have h := marker_step t
      omega)
  | succ d ih =>
    have h := marker_step (t+d+1)
    rw [pow_succ (4:ℕ) (d+1)]
    rw [Nat.mul_right_comm _ 4]
    have he : t + (d+1) + 1 = t+d+1+1 := by omega
    rw [he]
    omega

private theorem ratio_bound (t : ℕ) : (t+3) * 3^t ≤ 3 * 4^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    simp only [pow_succ]
    nlinarith [show 0 ≤ t * 3^t by positivity]

/-- An increasing affine orbit cannot be supported on the marker indices. -/
theorem no_affine_markers (q : ℕ) (hq : 2 ≤ q) (c : ℤ) (x : ℕ → ℕ)
    (hx : StrictMono x) (hmem : ∀ m, ∃ t, 1 ≤ t ∧ x m = markerIndex t)
    (hrec : ∀ m, (x (m+1) : ℤ) = (q : ℤ) * (x m : ℤ) + c) : False := by
  let T := 3 * (q+c.natAbs+2)
  let m := markerIndex T
  obtain ⟨t, _, ht⟩ := hmem m
  obtain ⟨s, _, hs⟩ := hmem (m+1)
  have htT : T ≤ t := marker_strict.le_iff_le.mp (by
    change m ≤ markerIndex t
    rw [← ht]
    exact hx.id_le m)
  have hts : t < s := marker_strict.lt_iff_lt.mp (by
    rw [← ht, ← hs]
    exact hx (Nat.lt_succ_self _))
  obtain ⟨d, rfl⟩ : ∃ d, s = t+d+1 := ⟨s-t-1, by omega⟩
  have h := hrec m
  rw [ht, hs] at h
  have ha : c ≤ (c.natAbs : ℤ) := Int.le_natAbs
  have hb : -(c.natAbs : ℤ) ≤ c := by
    have hh := Int.le_natAbs (a := -c)
    simpa using neg_le_neg hh
  have hup : markerIndex (t+d+1) ≤ q*markerIndex t + c.natAbs := by
    exact_mod_cast (show (markerIndex (t+d+1) : ℤ) ≤ (q:ℤ) * (markerIndex t:ℤ) + (c.natAbs:ℤ) by omega)
  have hlo : q * markerIndex t ≤ markerIndex (t+d+1) + c.natAbs := by
    exact_mod_cast (show (q:ℤ)*(markerIndex t:ℤ) ≤ (markerIndex (t+d+1):ℤ) + (c.natAbs:ℤ) by omega)
  by_cases hqpow : q ≤ 4^(d+1)
  · have hmg := marker_offset t d
    have hle := Nat.mul_le_mul_right (markerIndex t) hqpow
    have hf : 2*t+2 ≤ f t := Nat.le_fib_self (by dsimp [T] at htT; omega)
    dsimp [T] at htT
    omega
  · have hlow : 4^(d+1) + 1 ≤ q := by omega
    have hm := marker_eq (t+d+1)
    rw [show t+d+1 = t+(d+1) by omega, pow_add] at hm
    have hm' := marker_eq t
    have hf := f_bound t
    have hr := ratio_bound t
    have hT : 3 * (q+c.natAbs+2) ≤ t + 3 := by dsimp [T] at htT; omega
    have hr' : (q+c.natAbs+2)*3^t ≤ 4^t := by
      have hh := (Nat.mul_le_mul_right (3^t) hT).trans hr
      nlinarith
    have h1 : 1 ≤ (3:ℕ)^t := Nat.one_le_pow _ _ (by decide)
    have h2 := Nat.mul_le_mul_left q hf
    have h3 := Nat.mul_le_mul_right (2*4^t) hlow
    have h4 := congrArg (fun z : ℕ => q*z) hm'
    have h5 := Nat.mul_le_mul_left (q+c.natAbs+2) h1
    have h6 : q * 3^t ≤ 4^t := (Nat.mul_le_mul_right _ (show q ≤ q+c.natAbs+2 by omega)).trans hr'
    have h7 : q + c.natAbs + 2 ≤ 4^t := (by simpa only [Nat.mul_one] using h5 : q+c.natAbs+2 ≤ (q+c.natAbs+2)*3^t).trans hr'
    ring_nf at h3 h4 hm hlo h2 h6 h7
    omega

end PeriodDoubling

namespace PeriodDoubling

private abbrev zeroCount (x : ℕ) := Nat.count (fun i => u i = false) x

private theorem count_skip_one {x : ℕ} (h0 : u x = false) (h1 : u (x+1) = true) :
    zeroCount (x+2) = zeroCount x + 1 := by
  change Nat.count _ ((x+1)+1) = _
  rw [Nat.count_succ, Nat.count_succ]
  simp [h0, h1, zeroCount]

/-- The last two one-positions below the indicated power of two have
three consecutive zero-positions interleaved with them. -/
theorem marker_exists (t : ℕ) (ht : 1 ≤ t) :
    ∃ j, (Even (b j) ∧ Even (b (j+1)) ∧ Even (b (j+2))) ∧ b (j+2) = 2^(2*t+1) := by
  let v := 2^(2*t) - 2
  let l := 2*v
  have hp : 2 ≤ (2:ℕ)^(2*t) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 1 ≤ 2*t by omega)
  have hl : l+4 = 2^(2*t+1) := by dsimp [l,v]; rw [pow_succ]; omega
  have htwin := (twins (l+1)).mpr ⟨t, ht, by omega⟩
  have he0 : u l = false := u_even v
  have he2 : u (l+2) = false := by
    rw [show l+2 = 2*(v+1) by dsimp [l]; omega, u_even]
  have he4 : u (l+4) = false := by
    rw [show l+4 = 2*(v+2) by dsimp [l]; omega, u_even]
  have hc2 : zeroCount (l+2) = zeroCount l+1 := count_skip_one he0 htwin.1
  have hc4 : zeroCount (l+4) = zeroCount l+2 := by
    have h := count_skip_one he2 (show u ((l+2)+1) = true from htwin.2)
    simpa [Nat.add_assoc, hc2] using h
  have h0 : b (zeroCount l) = l := Nat.nth_count he0
  have h2 : b (zeroCount l+1) = l+2 := hc2 ▸ (show b (zeroCount (l+2)) = l+2 from Nat.nth_count he2)
  have h4 : b (zeroCount l+2) = l+4 := hc4 ▸ (show b (zeroCount (l+4)) = l+4 from Nat.nth_count he4)
  refine ⟨zeroCount l, ?_, h4.trans hl⟩
  rw [h0, h2, h4]
  exact ⟨⟨v, by dsimp [l]; omega⟩, ⟨v+1, by dsimp [l]; omega⟩, ⟨v+2, by dsimp [l]; omega⟩⟩

theorem triple_infinite :
    {j | Even (b j) ∧ Even (b (j+1)) ∧ Even (b (j+2))}.Infinite := by
  intro hf
  obtain ⟨M, hM⟩ := (hf.image (fun j => b (j+2))).bddAbove
  obtain ⟨j, hj, hb⟩ := marker_exists (M+1) (by omega)
  have hle : b (j+2) ≤ M := hM ⟨j, hj, rfl⟩
  have hlt : 2*(M+1)+1 < 2^(2*(M+1)+1) := Nat.lt_two_pow_self
  omega

end PeriodDoubling

namespace PeriodDoubling

private def zeroes : Set ℕ := Set.ofPred fun x => u x = false

private theorem zeroes_inf : zeroes.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  exact ⟨2*(n+1), u_even _, by omega⟩

private theorem b_strict : StrictMono b := Nat.nth_strictMono zeroes_inf

private theorem b_before_next {j y : ℕ} (hy : u y = false) (hlt : b j < y) :
    b (j+1) ≤ y := by
  have hr : b (Nat.count (fun x => u x = false) y) = y := Nat.nth_count hy
  have h : j < Nat.count (fun x => u x = false) y := b_strict.lt_iff_lt.mp (hr.symm ▸ hlt)
  exact hr ▸ b_strict.monotone h

private theorem step_even (j : ℕ) (hj : Even (b j)) (hn : Even (b (j+1))) :
    b (j+1) = b j + 2 ∧ u (b j + 1) = true := by
  obtain ⟨v,hv⟩ := hj
  obtain ⟨w,hw⟩ := hn
  have hlt := b_strict (show j < j+1 by omega)
  have hz : u (b j+2) = false := by rw [show b j+2=2*(v+1) by omega]; exact u_even _
  have htwo := b_before_next hz (show b j < b j+2 by omega)
  constructor
  · omega
  · cases h : u (b j+1)
    · have hle := b_before_next h (show b j < b j+1 by omega)
      omega
    · rfl

private theorem count_sum (n : ℕ) :
    Nat.count (fun x => u x = false) n + Nat.count (fun x => u x = true) n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.count_succ]
    cases u n <;> simp_all <;> omega

theorem triple_rank (j : ℕ) (h : Even (b j) ∧ Even (b (j+1)) ∧ Even (b (j+2))) :
    ∃ t, 1 ≤ t ∧ j+1 = markerIndex t := by
  obtain ⟨h1,h2⟩ := step_even j h.1 h.2.1
  obtain ⟨h3,h4⟩ := step_even (j+1) h.2.1 h.2.2
  have htwin : u (b j + 1) = true ∧ u ((b j + 1)+2) = true :=
    ⟨h2, by rwa [show b j+1+2 = b (j+1)+1 by omega]⟩
  obtain ⟨t,ht,he⟩ := (twins _).1 htwin
  refine ⟨t, ht, ?_⟩
  change b (j+2) = b (j+1)+2 at h3
  have he' : b (j+2) = 2^(2*t+1) := by rw [h3,h1]; omega
  have hc : Nat.count (fun x => u x = false) (b (j+2)) = j+2 := Nat.count_nth_of_infinite zeroes_inf _
  have hs := count_sum (2^(2*t+1))
  rw [he'] at hc
  rw [ones_below t ht, hc] at hs
  unfold markerIndex
  omega

end PeriodDoubling

namespace PeriodDoubling
open PeriodWork

theorem triple_unrecognizable {k : ℕ} (hk : 2 ≤ k) :
    ¬ Recognizable k {n | Even (b n) ∧ Even (b (n+1)) ∧ Even (b (n+2))} := by
  intro h
  obtain ⟨q,c,x,hq,hx,hmem,hrec⟩ := affine_pump hk triple_infinite h
  apply no_affine_markers q hq (c + 1 - (q : ℤ)) (fun n => x n + 1)
  · intro i j hij
    exact Nat.succ_lt_succ (hx hij)
  · intro n
    exact triple_rank (x n) (hmem n)
  · intro n
    push_cast
    linarith [hrec n]

theorem zero_positions_not_regular {k : ℕ} (hk : 2 ≤ k) :
    ¬ KernelRegular k (fun n => (b n : ℤ)) := by
  intro h
  have hr := recognizable_three_even hk (regularInt_of_kernelRegular hk h)
  exact triple_unrecognizable hk (by simpa using hr)

end PeriodDoubling

/-- Even the set of indices where the zero position is even is not recognizable
in any integer base at least two. -/
theorem PeriodDoubling.parity_unrecognizable {k : ℕ} (hk : 2 ≤ k) :
    ¬ PeriodWork.Recognizable k {n | Even (b n)} := by
  intro h
  exact PeriodDoubling.triple_unrecognizable hk (PeriodWork.recognizable_consecutive_three hk h)

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1807_11899.main) := by
  rintro ⟨k, hk, h⟩
  exact PeriodDoubling.zero_positions_not_regular hk h

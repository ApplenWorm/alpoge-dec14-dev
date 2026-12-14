import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import P.M71359

namespace w403962.w732699

open Complex Matrix Topology Filter

variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

theorem w928827 (s t : ℂ) : w244397 (s + t) = w244397 s * w244397 t := by
  unfold w244397; rw [mul_add, exp_add]

theorem w922061 : w244397 0 = 1 := by simp [w244397]

theorem w232323 (t : ℂ) : w244397 t ≠ 0 := exp_ne_zero _

theorem w755702 (N : ℤ) : w244397 N = (-1 : ℂ) ^ N := by
  unfold w244397; rw [mul_comm, exp_int_mul, exp_pi_mul_I]

theorem w487193 (N : ℤ) : w244397 (2 * N) = 1 := by
  unfold w244397
  rw [← exp_int_mul_two_pi_mul_I N]; congr 1; ring

theorem w980224 {α : Type} (s : Finset α) (t : α → ℂ) :
    w244397 (∑ i ∈ s, t i) = ∏ i ∈ s, w244397 (t i) := by
  unfold w244397; rw [Finset.mul_sum, exp_sum]

theorem w647813 (t : ℂ) : ‖w244397 t‖ = Real.exp (-(Real.pi * t.im)) := by
  unfold w244397; rw [norm_exp]; congr 1; simp

theorem w230902 : Differentiable ℂ w244397 := by
  unfold w244397; fun_prop

omit [Fintype n] [DecidableEq n] in
theorem w897630 (a b : n → ℝ) :
    w903786 (a + b) = w903786 a + w903786 b := by
  funext i; simp [w903786]

omit [Fintype n] [DecidableEq n] in
theorem w159735 (a : n → ℝ) : w903786 (-a) = -w903786 a := by
  funext i; simp [w903786]

omit [Fintype n] [DecidableEq n] in
theorem w985513 (c : ℝ) (a : n → ℝ) :
    w903786 (c • a) = (c : ℂ) • w903786 a := by
  funext i; simp [w903786]

omit [DecidableEq n] in
theorem w563256 (a b : n → ℝ) :
    w903786 a ⬝ᵥ w903786 b = ((a ⬝ᵥ b : ℝ) : ℂ) := by
  simp [w903786, dotProduct]

omit [DecidableEq n] in
theorem w489543 (a b : w340506 n) :
    w635763 Ω (a + b) = w635763 Ω a + w635763 Ω b := by
  simp only [w635763, Prod.fst_add, Prod.snd_add, w897630, mulVec_add]; abel

omit [DecidableEq n] in
theorem w130166 (a : w340506 n) : w635763 Ω (-a) = -w635763 Ω a := by
  simp only [w635763, Prod.fst_neg, Prod.snd_neg, w159735, mulVec_neg]; abel

omit [DecidableEq n] in
theorem w731808 (c : ℝ) (a : w340506 n) :
    w635763 Ω (c • a) = (c : ℂ) • w635763 Ω a := by
  simp only [w635763, Prod.smul_fst, Prod.smul_snd, w985513, mulVec_smul, smul_add]

omit [DecidableEq n] in
theorem w121944 (h : Ω.IsSymm) (x y : n → ℂ) :
    x ⬝ᵥ Ω *ᵥ y = y ⬝ᵥ Ω *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]

omit [DecidableEq n] in
theorem w062911 (h : Ω.IsSymm) (a b : w340506 n) :
    w903786 a.1 ⬝ᵥ w635763 Ω b = w903786 b.1 ⬝ᵥ w635763 Ω a + w040172 a
      b := by
  simp only [w635763, dotProduct_add, w040172, w563256]
  rw [w121944 h (w903786 a.1), dotProduct_comm b.1 a.2]
  push_cast; ring

omit [DecidableEq n] in
theorem w196356 (a b : w340506 n) : w040172 b a = -w040172 a b := by
  simp only [w040172]; rw [dotProduct_comm b.1, dotProduct_comm b.2]; ring

omit [DecidableEq n] in
theorem w857453 (a b c : w340506 n) :
    w040172 (a + b) c = w040172 a c + w040172 b c := by
  simp only [w040172, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem w799320 (a b c : w340506 n) :
    w040172 a (b + c) = w040172 a b + w040172 a c := by
  simp only [w040172, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem w549011 (c : ℝ) (a b : w340506 n) :
    w040172 (c • a) b = c * w040172 a b := by
  simp only [w040172, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem w369214 (c : ℝ) (a b : w340506 n) :
    w040172 a (c • b) = c * w040172 a b := by
  simp only [w040172, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem w110276 (l l' : (n → ℤ) × (n → ℤ)) :
    w040172 (w099752 l) (w099752 l') =
      ((l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) : ℝ) := by
  simp [w040172, w099752, dotProduct]

omit [DecidableEq n] in
theorem w436402 (x : n → ℝ) (z : n → ℂ) :
    (w903786 x ⬝ᵥ z).im = x ⬝ᵥ fun i => (z i).im := by
  simp [w903786, dotProduct]

omit [DecidableEq n] in
theorem w436713 (x : n → ℝ) :
    (fun i => ((Ω *ᵥ w903786 x) i).im) = Ω.map im *ᵥ x := by
  funext i; simp [w903786, mulVec, dotProduct]

omit [DecidableEq n] in
theorem w125543 (h : Ω.IsSymm) (z : n → ℂ) (l : (n → ℤ) × (n → ℤ)) :
    w798998 Ω (z + w635763 Ω (w099752 l)) =
      w244397 (-(w903786 (w099752 l).1 ⬝ᵥ
        (Ω *ᵥ w903786 (w099752 l).1 + 2 • z))) * w798998 Ω z := by
  unfold w798998
  conv_rhs => rw [← (Equiv.addRight l.1).tsum_eq]
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← w928827]
  have e1 : (fun i => (((Equiv.addRight l.1) m i : ℤ) : ℂ)) =
      (fun i => (m i : ℂ)) + w903786 (w099752 l).1 := by
    funext i; simp [w903786, w099752]
  have e2 : (fun i => (m i : ℂ)) ⬝ᵥ w903786 (w099752 l).2 = ((m ⬝ᵥ l.2 : ℤ) : ℂ) := by
    simp [w903786, w099752, dotProduct]
  rw [e1]
  have w694113 : (fun i => (m i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i =>
    (m i : ℂ)) + 2 • (z + w635763 Ω (w099752 l))) =
      (-(w903786 (w099752 l).1 ⬝ᵥ (Ω *ᵥ w903786 (w099752 l).1 + 2 • z)) +
      ((fun i => (m i : ℂ)) + w903786 (w099752 l).1) ⬝ᵥ
        (Ω *ᵥ ((fun i => (m i : ℂ)) + w903786 (w099752 l).1) + 2 • z)) + 2 *
          ((m ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [← e2]
    simp only [w635763, two_smul, mulVec_add, dotProduct_add, add_dotProduct]
    rw [w121944 h (w903786 (w099752 l).1) (fun i => (m i : ℂ))]
    ring
  rw [w694113, w928827, w487193, mul_one]

omit [DecidableEq n] in
theorem w039224 (z : n → ℂ) : w798998 Ω (-z) = w798998 Ω z := by
  unfold w798998
  rw [← (Equiv.neg (n → ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  have e1 : (fun i => (((Equiv.neg (n → ℤ)) m i : ℤ) : ℂ)) = -(fun i => (m i : ℂ)) := by
    funext i; simp
  rw [e1]
  congr 1
  simp only [two_smul, mulVec_neg, dotProduct_add, neg_dotProduct, dotProduct_neg, neg_neg]

theorem w685938 : Summable fun l : n → ℤ => Real.exp (-∑ i, |(l i : ℝ)|) := by
  have h1 : Summable fun k : ℤ => Real.exp (-|(k : ℝ)|) := by
    apply Summable.of_nat_of_neg <;> simpa using Real.summable_exp_neg_nat
  refine summable_of_sum_le (c := ∏ _i : n, ∑' k : ℤ, Real.exp (-|(k : ℝ)|))
    (fun l => (Real.exp_pos _).le) fun s => ?_
  set t : Finset ℤ := s.biUnion fun l => Finset.univ.image l with ht
  have hs : s ⊆ Fintype.piFinset fun _ : n => t := by
    intro l hl
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
  calc ∑ l ∈ s, Real.exp (-∑ i, |(l i : ℝ)|)
      ≤ ∑ l ∈ Fintype.piFinset fun _ : n => t, Real.exp (-∑ i, |(l i : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (Real.exp_pos _).le
    _ = ∏ _i : n, ∑ k ∈ t, Real.exp (-|(k : ℝ)|) := by
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
          fun _ _ => h1.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

omit [DecidableEq n] in
theorem w141359 {Y : Matrix n n ℝ} (h : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : n → ℝ, c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  have hc : Continuous fun x : n → ℝ => x ⬝ᵥ Y *ᵥ x := by
    simp only [dotProduct, mulVec]; fun_prop
  obtain ⟨c, c0, hc⟩ := (isCompact_sphere (0 : n → ℝ) 1).exists_forall_le' (a := 0)
    hc.continuousOn fun x hx => by
      have : x ≠ 0 := by rintro rfl; simp at hx
      simpa using h.dotProduct_mulVec_pos this
  set N : ℝ := Fintype.card n + 1 with hN
  have w314287 : 0 < N := by positivity
  refine ⟨c / N ^ 2, by positivity, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  have w575353 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 := hc (‖x‖⁻¹ • x) (by simp [norm_smul, w575353.ne'])
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h1
  have h2 : c * ‖x‖ ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x‖)
    refine this.trans (le_of_eq ?_)
    field_simp
  have h3 : ∑ i, |x i| ≤ N * ‖x‖ := by
    calc ∑ i, |x i| ≤ ∑ _i : n, ‖x‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm x i
      _ = Fintype.card n * ‖x‖ := by simp
      _ ≤ _ := by rw [hN]; nlinarith
  have h4 : (∑ i, |x i|) ^ 2 ≤ (N * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h3 2
  calc c / N ^ 2 * (∑ i, |x i|) ^ 2 ≤ c / N ^ 2 * (N * ‖x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = c * ‖x‖ ^ 2 := by field_simp
    _ ≤ _ := h2

omit [DecidableEq n] in
theorem w646072 (x y : n → ℝ) {R : ℝ} (h : ∀ i, |y i| ≤ R) :
    |x ⬝ᵥ y| ≤ R * ∑ i, |x i| := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

omit [DecidableEq n] in
theorem w658486 {Y : Matrix n n ℝ} {c R : ℝ} (c0 : 0 < c)
    (hY : ∀ x : n → ℝ, 2 * c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x)
    (w976298 : ∀ i j, |(Ω i j).im - Y i j| ≤ c) {z : n → ℂ} (hz : ∀ i, |(z i).im| ≤ R) (l : n → ℤ) :
    ‖w244397 ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))‖ ≤
      Real.exp (Real.pi * ((2 * R + 1) ^ 2 / (4 * c))) * Real.exp (-∑ i, |(l i : ℝ)|) := by
  set x : n → ℝ := fun i => l i with hx
  have e : (fun i => (l i : ℂ)) = w903786 x := by funext i; simp [w903786, hx]
  rw [e, w647813, ← Real.exp_add, Real.exp_le_exp]
  change _ ≤ _ + -∑ i, |x i|
  set s := ∑ i, |x i| with hs
  have s0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e2 : (w903786 x ⬝ᵥ (Ω *ᵥ w903786 x + 2 • z)).im =
      x ⬝ᵥ Y *ᵥ x + x ⬝ᵥ (Ω.map im - Y) *ᵥ x + 2 * x ⬝ᵥ fun i => (z i).im := by
    rw [two_smul, dotProduct_add, dotProduct_add, add_im, add_im, w436402,
      w436402,
      w436713, sub_mulVec, dotProduct_sub]
    ring
  have h1 := hY x
  have h2 : |x ⬝ᵥ (Ω.map im - Y) *ᵥ x| ≤ c * s * s := by
    refine w646072 _ _ fun i => ?_
    change |(Ω.map im - Y) i ⬝ᵥ x| ≤ _
    rw [dotProduct_comm]
    exact w646072 _ _ fun j => by simpa using w976298 i j
  have h3 : |x ⬝ᵥ fun i => (z i).im| ≤ R * s := w646072 _ _ hz
  have h4 : s - (2 * R + 1) ^ 2 / (4 * c) ≤ c * s ^ 2 - 2 * R * s := by
    have : 0 ≤ (2 * c * s - (2 * R + 1)) ^ 2 / (4 * c) := by positivity
    have e : (2 * c * s - (2 * R + 1)) ^ 2 / (4 * c) =
      c * s ^ 2 - (2 * R + 1) * s + (2 * R + 1) ^ 2 / (4 * c) := by field_simp; ring
    rw [e] at this; linarith
  have h5 : s - (2 * R + 1) ^ 2 / (4 * c) ≤
    (w903786 x ⬝ᵥ (Ω *ᵥ w903786 x + 2 • z)).im := by
    rw [e2]
    have := (abs_le.1 h2).1
    have := (abs_le.1 h3).1
    rw [← hs] at h1
    nlinarith
  have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have := mul_le_mul_of_nonneg_left h5 Real.pi_pos.le
  nlinarith

end w403962.w732699

namespace w403962.w732699

open Matrix MvPolynomial
section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r : ℕ} {e : ℚ →
    k} {θ : w882018 n → k}

def w370593 (n : Type) [Fintype n] : w882018 n →ₗ[ℚ] w882018 n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ w126535
  (fun a b c => by simp only [w126535, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
  (fun s a b => by
    simp only [w126535, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
  (fun a b c => by simp only [w126535, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
  fun s a b => by
    simp only [w126535, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem w735552 (a b : w882018 n) :
    w126535 a b = w370593 n a b := rfl

omit [DecidableEq n] in
theorem w249457 (a b : w882018 n) :
    w370593 n a b = -w370593 n b a := by
  simp only [← w735552, w126535, dotProduct_comm a.1,
    dotProduct_comm a.2]; ring

def w134191 (z : (n → ℤ) × (n → ℤ)) : w882018 n := (fun i => z.1 i, fun i => z.2 i)

omit [Fintype n] [DecidableEq n] in
theorem w894262 {l : w882018 n} :
    l ∈ w429632 n ↔ ∃ z, l = w134191 z := by
  simp only [w429632, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one]
  constructor
  · rintro ⟨h1, h2⟩
    choose a ha using h1
    choose b hb using h2
    exact ⟨(a, b), Prod.ext (funext fun i => (ha i).symm) (funext fun i => (hb i).symm)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem w841925 {m : ℕ} (hm : m ≠ 0) (b : v892385 n m) :
    m • w560311 b = w134191 (fun i => b.1 i, fun i => b.2 i) := by
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  ext i <;> simp [w560311, w134191] <;> field_simp

omit [Fintype n] [DecidableEq n] in
theorem w664965 {m : ℕ} (hm : m ≠ 0) (b : v892385 n m) :
    m • w560311 b ∈ w429632 n :=
  w894262.2 ⟨_, w841925 hm b⟩

omit [Fintype n] [DecidableEq n] in
theorem w637333 {a : w882018 n} (h : r • a ∈ w429632 n) :
    r ^ 2 • a ∈ w429632 n := by
  rw [sq, mul_smul]
  exact nsmul_mem h r

omit [Fintype n] [DecidableEq n] in
theorem w783984 {m : ℕ} (hm : m ≠ 0) {z : (n → ℤ) × (n → ℤ)} {β : w882018 n}
    (h : m • β = w134191 z) :
    ∃ b : v892385 n m, β - w560311 b ∈ w429632 n ∧ ∀ i,
      ((b.1 i : ℕ) : ℤ) = z.1 i % m ∧
      ((b.2 i : ℕ) : ℤ) = z.2 i % m := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have m1 : (0 : ℤ) < m := by omega
  let f : ℤ → Fin m := fun a => ⟨(a % m).toNat, by have := Int.emod_lt_of_pos a m1; omega⟩
  have hf : ∀ a, ((f a : ℕ) : ℤ) = a % m := fun a => Int.toNat_of_nonneg (Int.emod_nonneg _ m1.ne')
  have k : ∀ (a : ℤ) (x : ℚ), m * x = a → x - ((f a : ℕ) : ℚ) / m = (a / m : ℤ) := fun a x h => by
    have := congrArg (Int.cast : ℤ → ℚ) ((congrArg (· + m * (a / m)) (hf a)).trans
      (Int.emod_add_mul_ediv a m))
    push_cast at this
    field_simp
    linear_combination h - this
  refine ⟨(fun i => f (z.1 i), fun i => f (z.2 i)), w894262.2
    ⟨(fun i => z.1 i / m, fun i => z.2 i / m), ?_⟩, fun i => ⟨hf _, hf _⟩⟩
  ext i
  · exact k _ _ (by simpa [w134191] using congrFun (congrArg Prod.fst h) i)
  · exact k _ _ (by simpa [w134191] using congrFun (congrArg Prod.snd h) i)

def w564317 (e : ℚ → k) (θ : w882018 n → k) (A β : w882018 n) : k :=
  e (w126535 β A) * θ (A + β)

variable (h : w282979 r e θ)
include h

theorem w214203 : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

theorem w067214 (t : ℚ) : e t ≠ 0 :=
  left_ne_zero_of_mul_eq_one ((h.add t (-t)).symm.trans (by rw [add_neg_cancel, w214203 h]))

theorem w790086 {J : Type} (s : Finset J) (f : J → ℚ) :
    ∏ j ∈ s, e (f j) = e (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w214203 h]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, h.add, ih]

theorem w506375 (z : ℤ) : e (2 * z) = 1 := by
  have h2 : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  induction z with
  | zero => simp [w214203 h]
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, mul_add, mul_one, h.add, ih, h2, mul_one]
  | pred i ih =>
    have := h.add (2 * ((-i - 1 : ℤ) : ℚ)) 2
    rw [h2, mul_one, show 2 * ((-i - 1 : ℤ) : ℚ) + 2 = 2 * ((-i : ℤ) : ℚ) by
      push_cast; ring] at this
    rw [← this, ih]

theorem w316293 (A β : w882018 n) :
    w564317 e θ (-A) (-β) = w564317 e θ A β := by
  rw [w564317, w564317, ← neg_add, h.even, w735552,
    w735552]
  simp

theorem w215904 (β : w882018 n) : w564317 e θ 0 β = θ β := by
  rw [w564317, w735552, map_zero, w214203 h, zero_add, one_mul]

theorem w841318 {β β' : w882018 n} (hl : β - β' ∈ w429632 n) :
    ∃ u, u ≠ 0 ∧ ∀ A, w564317 e θ A β = u * w564317 e θ A β' := by
  obtain ⟨l, rfl⟩ : ∃ l, β = β' + l := ⟨β - β', by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨e (l.1 ⬝ᵥ l.2 + w126535 β' l), w067214 h _, fun A => ?_⟩
  rw [w564317, w564317, ← add_assoc, h.w443008 _ l hl, ← mul_assoc, ← mul_assoc, ← h.add,
    ← h.add]
  simp only [w735552, map_add, LinearMap.add_apply, w249457 l A]
  congr 2
  ring

theorem w929007 (hr : r ≠ 0) (h₀ : (r : k) ≠ 0) {J : Type} [Fintype J]
    (w513829 : Fintype.card J = 2 * r)
    (β : J → w882018 n) (h₁ : ∀ j, r ^ 2 • β j ∈ w429632 n) (h₂ : r • ∑ j,
      β j ∈ w429632 n) :
    ∃ (κ : v892385 n r → k) (ι : v892385 n r → J → v892385 n (r ^ 2)),
      ∀ (A : J → w882018 n) (B : w882018 n),
      ∑ j, A j = r • B → ∏ j, w564317 e θ (A j) (β j) = ∑ b, κ b * ∏ j,
        w564317 e θ (A j - B) (w560311 (ι b j)) := by
  have w575353 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  obtain ⟨c, hc⟩ := h.w833144
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = r • δ := ⟨(r : ℚ)⁻¹ • ∑ j, β j, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ w575353]⟩
  have : ∀ (b : v892385 n r) j, ∃ i : v892385 n (r ^ 2), ∃ u, ∀ A,
      w564317 e θ A (β j - δ + w560311 b) = u * w564317 e θ A
        (w560311 i) := fun b j => by
    obtain ⟨z, hz⟩ :=
      w894262.1
      (show r ^ 2 • (β j - δ + w560311 b) ∈ w429632 n by
      rw [smul_add, smul_sub]
      exact add_mem (sub_mem (h₁ j) (by
        rwa [sq, mul_smul,
          ← hδ])) (w637333 (w664965 hr b)))
    obtain ⟨i, h1, -⟩ := w783984 (pow_ne_zero 2 hr) hz
    obtain ⟨u, -, hu⟩ := w841318 h h1
    exact ⟨i, u, hu⟩
  choose ι u hu using this
  refine ⟨fun b => ((r : k) ^ Fintype.card n)⁻¹ * e (c b - w126535 (w560311 b)
    (r • δ)) * ∏ j, u b j, ι,
    fun A B hA => ?_⟩
  let q := (Fintype.equivFinOfCardEq w513829).symm
  have s1 : ∀ (A : J → w882018 n) B, ∑ j, A j = r • B → ∑ j, (A j - B) = -(r • B) :=
    fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, w513829]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(r • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := hc fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s2] at e1
  rw [q.prod_comp fun j => θ (A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)))] at e1
  simp only [fun b => q.prod_comp fun j =>
    θ (A j - B + (β j - δ) + w560311 (m := r) b)] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)) = A j + β j := fun j => by
    rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ w575353]
    abel
  simp only [e2] at e1
  simp only [w564317, Finset.prod_mul_distrib, w790086 h]
  rw [← (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h₀)).2 e1.symm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have w694113 := Finset.prod_congr (rfl : (Finset.univ : Finset J) = _) fun j _ => hu b j (A j - B)
  simp only [w564317, Finset.prod_mul_distrib, w790086 h,
    ← add_assoc] at w694113
  simp only [add_sub_assoc'] at w694113 ⊢
  rw [mul_assoc _ (∏ j, u b j), ← w694113]
  have w033666 : ∑ j, w126535 (β j) (A j) + (c b + w126535 (w560311 b)
    (-(r • (B + δ)))) =
      c b - w126535 (w560311 b) (r • δ) + ∑ j,
        w126535 (β j - δ + w560311 b) (A j - B) := by
    simp only [w735552, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, w513829]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [mul_left_comm, ← mul_assoc (e _), ← h.add, w033666, h.add]
  ring

end

end w403962.w732699

module

public import P.M44989

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

structure w584766 where
  𝒰 : Ultrafilter ℕ
  le : (𝒰 : Filter ℕ) ≤ atTop
  u : ℕ → ℝ
  w578772 : Tendsto u 𝒰 atTop

def w990057 (u ϑ : ℝ) : ℚ := if 0 ≤ ϑ then ⌈Real.exp (ϑ * u)⌉ else (⌈Real.exp (-ϑ * u)⌉ : ℚ)⁻¹

namespace w113337

theorem w521276 (x : ℝ) : (0 : ℚ) < ⌈Real.exp x⌉ := by
  exact_mod_cast Int.ceil_pos.2 (Real.exp_pos x)

theorem w317509 (u ϑ : ℝ) : 0 < w990057 u ϑ := by
  unfold w990057
  split_ifs
  exacts [w521276 _, inv_pos.2 (w521276 _)]

theorem w699459 {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (⌈Real.exp x⌉ : ℤ) - x| ≤ Real.log 2 := by
  have hle : Real.exp x ≤ (⌈Real.exp x⌉ : ℝ) := Int.le_ceil _
  have lo := Real.log_le_log (Real.exp_pos x) hle
  have hi := Real.log_le_log ((Real.exp_pos x).trans_le hle) (y := 2 * Real.exp x)
    (by linarith [Int.ceil_lt_add_one (Real.exp x), Real.one_le_exp hx])
  rw [Real.log_exp] at lo
  rw [Real.log_mul two_ne_zero (Real.exp_ne_zero x), Real.log_exp] at hi
  rw [abs_le]
  constructor <;> linarith [Real.log_pos one_lt_two]

theorem w120709 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) :
    |Real.log (w990057 u ϑ) - ϑ * u| ≤ Real.log 2 := by
  unfold w990057
  split_ifs with h
  · rw [Rat.cast_intCast]
    exact w699459 (mul_nonneg h hu)
  · rw [Rat.cast_inv, Rat.cast_intCast, Real.log_inv, ← abs_neg]
    convert w699459 (x := -ϑ * u) (by nlinarith) using 2
    ring

variable {σ : w584766}

theorem w580555 (σ : w584766) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J :=
  σ.w578772.eventually_gt_atTop 0

theorem w027654 (σ : w584766) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ ε * σ.u J :=
  (σ.w578772.eventually_ge_atTop (C / ε)).mono fun J w513829 => by
    rw [div_le_iff₀ hε] at w513829
    linarith

def w503960 (σ : w584766) (f g : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + ε * σ.u J

section w503960
variable {f g h : ℕ → ℝ} {a b : ℝ}

theorem w503960.v058612 {K : ℝ} (hK : 0 < K)
    (H : ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + K * (ε * σ.u J)) :
    w503960 σ f g := by
  intro ε hε
  filter_upwards [H (ε / K) (div_pos hε hK)] with J w513829
  have e : K * (ε / K * σ.u J) = ε * σ.u J := by field_simp
  linarith

theorem w503960.trans (h₁ : w503960 σ f g) (h₂ : w503960 σ g h) : w503960 σ f h := by
  intro ε hε
  filter_upwards [h₁ (ε / 2) (half_pos hε), h₂ (ε / 2) (half_pos hε)] with J a b
  linarith

theorem w503960.v463046 (H : w503960 σ f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J / σ.u J ≤ g J / σ.u J + ε := by
  filter_upwards [H ε hε, w580555 σ] with J h hu
  rw [div_add' _ _ _ hu.ne']
  exact div_le_div_of_nonneg_right h hu.le

theorem w503960.v414092 (H : w503960 σ f g) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto hf (hg.add_const ε) (H.v463046 hε)

theorem w561805 (h₁ : w503960 σ f g) (h₂ : w503960 σ g h)
    (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hh : Tendsto (fun J => h J / σ.u J) σ.𝒰 (𝓝 b)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 (w973788 σ.𝒰 fun J => g J / σ.u J)) := by
  refine w329950 σ.𝒰 (C := |a| + |b| + 2) ?_
  filter_upwards [h₁.v463046 one_pos, h₂.v463046 one_pos,
    hf.eventually (eventually_gt_nhds (sub_one_lt a)),
    hh.eventually (eventually_lt_nhds (lt_add_one b))] with J x y z w
  rw [abs_le]
  constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]

theorem w780586 (h₁ : w503960 σ f g) (h₂ : w503960 σ g f)
    (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a) := by
  have hg := w561805 h₁ h₂ hf hf
  rwa [le_antisymm (h₂.v414092 hg hf) (h₁.v414092 hf hg)] at hg

theorem w528323 (σ : w584766) (a : ℝ) : Tendsto (fun J => a * σ.u J / σ.u J) σ.𝒰 (𝓝 a) :=
  tendsto_const_nhds.congr' ((w580555 σ).mono fun J w513829 => by
    show a = a * σ.u J / σ.u J
    rw [mul_div_assoc, div_self w513829.ne', mul_one])

theorem w320129 (σ : w584766) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (w990057 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  have hb : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |Real.log (w990057 (σ.u J) ϑ) - ϑ * σ.u J| ≤ Real.log 2 :=
    (w580555 σ).mono fun J w513829 => w120709 w513829.le ϑ
  refine w780586 (f := fun J => ϑ * σ.u J) ?_ ?_ (w528323 σ ϑ)
  all_goals
    intro ε hε
    filter_upwards [hb, w027654 σ (Real.log 2) hε] with J h₁ h₂
    linarith [(abs_le.1 h₁).1, (abs_le.1 h₁).2]

end w503960

def w493815 (σ : w584766) (m : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

section w493815
variable {m m' : ℕ → ℕ}

theorem w363778 (σ : w584766) (k : ℕ) : w493815 σ fun _ => k :=
  ⟨(k : ℝ) ^ 3, (σ.w578772.eventually_ge_atTop 1).mono fun _ w513829 =>
    le_mul_of_one_le_right (by positivity) w513829⟩

theorem w493815.add (h : w493815 σ m) (h' : w493815 σ m') : w493815 σ fun J => m J + m' J := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h₁ h₂
  have ha : (0 : ℝ) ≤ m J := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ m' J := Nat.cast_nonneg _
  push_cast
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg ((m J : ℝ) - m' J))]

theorem w493815.v078602 {κ : Type} (s : Finset κ) {m : κ → ℕ → ℕ} (h : ∀ i, w493815 σ (m i)) :
    w493815 σ fun J => ∑ i ∈ s, m i J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w363778 σ 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem w588556 {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ m : ℕ, m * w894435 m ≤ δ * (m : ℝ) ^ 3 + C := by
  set L := |Real.log (4 / δ)|
  set a := 4 * L / (3 * δ) with ha
  have hL : 0 ≤ L := abs_nonneg _
  have ha0 : 0 ≤ a := by positivity
  have w364312 : L = 3 * δ * a / 4 := by rw [ha]; field_simp
  refine ⟨δ * a ^ 3 / 4, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, w894435, zero_mul]
    positivity
  have hx : (0 : ℝ) < m := by exact_mod_cast hm
  have w463900 : Real.log (2 * m) ≤ δ * m / 2 + 3 * δ * a / 4 := by
    have h2 : (2 * m : ℝ) = (δ * m / 2) * (4 / δ) := by field_simp; ring
    rw [h2, Real.log_mul (by positivity) (by positivity), ← w364312]
    linarith [Real.log_le_sub_one_of_pos (show 0 < δ * m / 2 by positivity),
      le_abs_self (Real.log (4 / δ))]
  have key : 0 ≤ δ / 2 * ((m : ℝ) - a) ^ 2 * (m + a / 2) := by positivity
  unfold w894435
  nlinarith [mul_le_mul_of_nonneg_left w463900 (by positivity : (0 : ℝ) ≤ m * m)]

theorem w493815.w374935 (h : w493815 σ m) : w503960 σ (fun J => m J * w894435 (m J)) fun _ => 0 := by
  obtain ⟨c, hc⟩ := h
  have hc' : (0 : ℝ) < max c 1 := one_pos.trans_le (le_max_right _ _)
  refine w503960.v058612 (mul_pos two_pos hc') fun ε hε => ?_
  obtain ⟨C, hC⟩ := w588556 hε
  filter_upwards [hc, w580555 σ, w027654 σ C (mul_pos hc' hε)] with J h₁ h₂ h₃
  linarith [hC (m J), mul_le_mul_of_nonneg_left h₁ hε.le,
    mul_le_mul_of_nonneg_right (le_max_left c 1) (mul_pos hε h₂).le]

private theorem w524340 (m : ℕ) : m * Real.log 2 ≤ w894435 m ∧ w894435 m ≤ m * w894435 m := by
  unfold w894435
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h
  have := Real.log_le_log two_pos (by linarith : (2 : ℝ) ≤ 2 * m)
  exact ⟨mul_le_mul_of_nonneg_left this (by positivity),
    le_mul_of_one_le_left (mul_nonneg (by positivity) ((Real.log_pos one_lt_two).le.trans this)) hm⟩

theorem w493815.w549371 (h : w493815 σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), w894435 (m J) ≤ ε * σ.u J := by
  filter_upwards [h.w374935 ε hε] with J h₁
  linarith [(w524340 (m J)).2]

theorem w493815.w604309 (h : w493815 σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ≤ Real.exp (ε * σ.u J) := by
  have h2 := Real.log_pos one_lt_two
  filter_upwards [h.w549371 (mul_pos hε h2)] with J w513829
  have : (m J : ℝ) ≤ ε * σ.u J := by nlinarith [(w524340 (m J)).1]
  linarith [Real.add_one_le_exp (ε * σ.u J)]

end w493815

def w874599 (σ : w584766) (a : ℝ) (c : ℕ → ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), |(c J : ℝ)| ≤ Real.exp ((a + ε) * σ.u J)
def w771498 (σ : w584766) (a : ℝ) {ι κ : ℕ → Type} (g : ∀ J, Matrix (κ J) (ι J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), w027489 (g J) (Real.exp ((a + ε) * σ.u J))

section w771498
variable {ι ι' κ κ' μ : ℕ → Type} {a b : ℝ} {c c' : ℕ → ℚ} {g g' : ∀ J, Matrix (κ J) (ι J) ℚ}

theorem w458424 (σ : w584766) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ Real.exp (ε * σ.u J) :=
  (w027654 σ C hε).mono fun J w513829 => by linarith [Real.add_one_le_exp (ε * σ.u J)]

theorem w208227 (a b ε u : ℝ) :
    Real.exp ((a + ε / 2) * u) * Real.exp ((b + ε / 2) * u) = Real.exp ((a + b + ε) * u) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem w846024 (σ : w584766) (x : ℚ) : w874599 σ 0 fun _ => x := fun ε hε =>
  (w458424 σ |(x : ℝ)| hε).mono fun J w513829 => by rwa [zero_add]

theorem w874599.mul (h : w874599 σ a c) (h' : w874599 σ b c') :
    w874599 σ (a + b) fun J => c J * c' J := by
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε)] with J h₁ h₂
  rw [Rat.cast_mul, abs_mul, ← w208227 a b ε]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) (Real.exp_pos _).le

theorem w786663 (pos : ∀ J, 0 < c J)
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), Real.log (c J) ≤ a * σ.u J + Real.log 2) :
    w874599 σ a c := by
  intro ε hε
  filter_upwards [h, w027654 σ (Real.log 2) hε] with J h₁ h₂
  have hc : (0 : ℝ) < c J := by exact_mod_cast pos J
  rw [abs_of_pos hc, ← Real.exp_log hc]
  exact Real.exp_le_exp.2 (by linarith)

theorem w730006 (σ : w584766) (ϑ : ℝ) : w874599 σ ϑ fun J => w990057 (σ.u J) ϑ :=
  w786663 (fun _ => w317509 _ _) ((w580555 σ).mono fun J w513829 => by
    linarith [(abs_le.1 (w120709 w513829.le ϑ)).2])

theorem w153428 (σ : w584766) (ϑ : ℝ) : w874599 σ (-ϑ) fun J => (w990057 (σ.u J) ϑ)⁻¹ :=
  w786663 (fun _ => inv_pos.2 (w317509 _ _)) ((w580555 σ).mono fun J w513829 => by
    rw [Rat.cast_inv, Real.log_inv]
    linarith [(abs_le.1 (w120709 w513829.le ϑ)).1])

theorem w771498.mono (h : w771498 σ a g) (le : a ≤ b) : w771498 σ b g := fun ε hε =>
  ((h ε hε).and (w580555 σ)).mono fun _ w513829 k i =>
    (w513829.1 k i).trans (Real.exp_le_exp.2 (by nlinarith [w513829.2]))

theorem w727943 (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), w027489 (g J) (Real.exp (a * σ.u J))) :
    w771498 σ a g := fun ε hε => (h.and (w580555 σ)).mono fun _ w513829 k i =>
  (w513829.1 k i).trans (Real.exp_le_exp.2 (by nlinarith [w513829.2]))

theorem w001985 {C : ℝ} (h : ∀ J k i, |(g J k i : ℝ)| ≤ C) : w771498 σ 0 g := by
  intro ε hε
  filter_upwards [w458424 σ C hε] with J w513829
  exact fun k i => (h J k i).trans (by rwa [zero_add])

theorem w887300 : w771498 σ a fun J => (0 : Matrix (κ J) (ι J) ℚ) :=
  fun _ _ => Eventually.of_forall fun _ _ _ => by simp [(Real.exp_pos _).le]

theorem w610339 (f : ∀ J, κ J → ι J) : w771498 σ 0 fun J => w996693 ℚ (f J) := by
  refine w001985 (C := 1) fun J k i => ?_
  simp only [w996693]
  split_ifs <;> simp

theorem w391799 {ρ ρ' : Type} [Finite ρ] [Finite ρ'] (p : Matrix ρ' ρ ℚ) :
    w771498 σ 0 fun _ => p := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun q : ρ' × ρ => |(p q.1 q.2 : ℝ)|).bddAbove
  exact w001985 fun _ k i => hC ⟨(k, i), rfl⟩

theorem w771498.v877746 (h : w771498 σ a g) : w771498 σ a fun J => (g J).transpose :=
  fun ε hε => (h ε hε).mono fun _ w513829 k i => w513829 i k

theorem w771498.smul (hc : w874599 σ a c) (h : w771498 σ b g) : w771498 σ (a + b) fun J => c J • g J := by
  intro ε hε
  filter_upwards [hc (ε / 2) (half_pos hε), h (ε / 2) (half_pos hε)] with J h₁ h₂
  intro k i
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, ← w208227 a b ε]
  exact mul_le_mul h₁ (h₂ k i) (abs_nonneg _) (Real.exp_pos _).le

theorem w771498.add (h : w771498 σ a g) (h' : w771498 σ a g') : w771498 σ a fun J => g J + g' J := by
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε),
    w027654 σ (Real.log 2) (half_pos hε)] with J h₁ h₂ h₃ k i
  have := Real.exp_le_exp.2 (show Real.log 2 + (a + ε / 2) * σ.u J ≤ (a + ε) * σ.u J by linarith)
  rw [Real.exp_add, Real.exp_log two_pos] at this
  rw [Matrix.add_apply, Rat.cast_add]
  linarith [abs_add_le (g J k i : ℝ) (g' J k i), h₁ k i, h₂ k i]

theorem w771498.mul [∀ J, Fintype (κ J)] (w456294 : w493815 σ fun J => Fintype.card (κ J))
    {s : ∀ J, Matrix (μ J) (κ J) ℚ} (hs : w771498 σ a s) (h : w771498 σ b g) :
    w771498 σ (a + b) fun J => s J * g J := by
  intro ε hε
  have w208376 : 0 < ε / 3 := by positivity
  filter_upwards [hs (ε / 3) w208376, h (ε / 3) w208376, w456294.w604309 w208376] with J h₁ h₂ h₃
  intro k i
  set A := Real.exp ((a + ε / 3) * σ.u J) * Real.exp ((b + ε / 3) * σ.u J)
  rw [Matrix.mul_apply, Rat.cast_sum]
  calc _ ≤ ∑ j, |((s J k j * g J j i : ℚ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : κ J, A := Finset.sum_le_sum fun j _ => by
        rw [Rat.cast_mul, abs_mul]
        exact mul_le_mul (h₁ k j) (h₂ j i) (abs_nonneg _) (by positivity)
    _ ≤ Real.exp (ε / 3 * σ.u J) * A := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; gcongr
    _ = _ := by simp only [A, ← Real.exp_add]; congr 1; ring

theorem w771498.v860718 {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : w771498 σ a g) (h' : w771498 σ a g') :
    w771498 σ a fun J => Matrix.fromCols (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J h₁ h₂
  rintro k (i | i)
  exacts [h₁ k i, h₂ k i]

theorem w771498.v754757 {I : Type} [Finite I] {ι : I → ℕ → Type} {g : ∀ i J, Matrix (κ J) (ι i J) ℚ}
    (h : ∀ i, w771498 σ a (g i)) :
    w771498 σ a fun J => Matrix.of fun k (p : Σ i, ι i J) => g p.1 J k p.2 := by
  intro ε hε
  filter_upwards [Filter.eventually_all.2 fun i => h i ε hε] with J w513829
  intro k p
  exact w513829 p.1 k p.2

end w771498

end w113337
end w357961

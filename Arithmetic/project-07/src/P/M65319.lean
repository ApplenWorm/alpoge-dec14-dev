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

theorem w521276 (x : ℝ) : (0 : ℚ) < ⌈Real.exp x⌉ := by exact_mod_cast Int.ceil_pos.2 (Real.exp_pos x)

theorem w317509 (u ϑ : ℝ) : 0 < w990057 u ϑ := by
  unfold w990057
  split_ifs
  exacts [w521276 _, inv_pos.2 (w521276 _)]

theorem w699459 {x : ℝ} (hx : 0 ≤ x) : |Real.log (⌈Real.exp x⌉ : ℤ) - x| ≤ Real.log 2 := by
  have h₁ : Real.exp x ≤ (⌈Real.exp x⌉ : ℤ) := Int.le_ceil _
  have h₂ : ((⌈Real.exp x⌉ : ℤ) : ℝ) ≤ 2 * Real.exp x := by
    linarith [Int.ceil_lt_add_one (Real.exp x), Real.one_le_exp hx]
  have h₃ := Real.log_le_log (Real.exp_pos x) h₁
  have h₄ := Real.log_le_log ((Real.exp_pos x).trans_le h₁) h₂
  rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne'] at h₄
  rw [Real.log_exp] at h₃ h₄
  rw [abs_of_nonneg (sub_nonneg.2 h₃)]
  linarith

theorem w120709 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (w990057 u ϑ) - ϑ * u| ≤ Real.log 2 := by
  unfold w990057
  split_ifs with h
  · simpa using w699459 (mul_nonneg h hu)
  · have := w699459 (mul_nonneg (neg_nonneg.2 (not_le.1 h).le) hu)
    rw [Rat.cast_inv, Real.log_inv, Rat.cast_intCast, ← abs_neg]
    convert this using 2
    ring

variable {σ : w584766}

theorem w580555 (σ : w584766) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J := σ.w578772.eventually_gt_atTop 0

theorem w027654 (σ : w584766) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ ε * σ.u J :=
  (σ.w578772.const_mul_atTop hε).eventually_ge_atTop C

def w503960 (σ : w584766) (f g : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + ε * σ.u J

section w503960
variable {f g h : ℕ → ℝ} {a b : ℝ}

theorem w503960.v058612 {K : ℝ} (hK : 0 < K) (H : ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + K * (ε * σ.u J)) :
    w503960 σ f g := fun ε hε => (H (ε / K) (div_pos hε hK)).mono fun J w513829 => by
  rwa [← mul_assoc, mul_div_cancel₀ _ hK.ne'] at w513829

theorem w503960.trans (h₁ : w503960 σ f g) (h₂ : w503960 σ g h) : w503960 σ f h :=
  .v058612 two_pos fun ε hε => by
    filter_upwards [h₁ ε hε, h₂ ε hε] with J h₁ h₂
    linarith

theorem w503960.v463046 (H : w503960 σ f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J / σ.u J ≤ g J / σ.u J + ε := by
  filter_upwards [H ε hε, w580555 σ] with J w513829 pos
  rwa [div_add' _ _ _ pos.ne', div_le_div_iff_of_pos_right pos]

theorem w503960.v414092 (H : w503960 σ f g) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto hf (hg.add_const ε) (H.v463046 hε)

theorem w561805 (h₁ : w503960 σ f g) (h₂ : w503960 σ g h) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hh : Tendsto (fun J => h J / σ.u J) σ.𝒰 (𝓝 b)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 (w973788 σ.𝒰 fun J => g J / σ.u J)) := by
  refine w329950 σ.𝒰 (C := |a| + |b| + 2) ?_
  filter_upwards [h₁.v463046 one_pos, h₂.v463046 one_pos, hf.eventually (lt_mem_nhds (sub_one_lt a)),
    hh.eventually (gt_mem_nhds (lt_add_one b))] with J h₁ h₂ h₃ h₄
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]

theorem w780586 (h₁ : w503960 σ f g) (h₂ : w503960 σ g f) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a) := by
  have hg := w561805 h₁ h₂ hf hf
  rwa [le_antisymm (h₁.v414092 hf hg) (h₂.v414092 hg hf)]

theorem w528323 (σ : w584766) (a : ℝ) : Tendsto (fun J => a * σ.u J / σ.u J) σ.𝒰 (𝓝 a) :=
  tendsto_const_nhds.congr' ((w580555 σ).mono fun _ w513829 => (mul_div_cancel_right₀ _ w513829.ne').symm)

theorem w320129 (σ : w584766) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (w990057 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine w780586 (fun ε hε => ?_) (fun ε hε => ?_) (w528323 σ ϑ) <;>
  filter_upwards [w580555 σ, w027654 σ (Real.log 2) hε] with J pos w513829 <;>
  linarith [abs_le.1 (w120709 pos.le ϑ)]
end w503960

def w493815 (σ : w584766) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

section w493815
variable {m m' : ℕ → ℕ}

theorem w363778 (σ : w584766) (k : ℕ) : w493815 σ fun _ => k :=
  ⟨1, w027654 σ _ one_pos⟩

theorem w493815.add (h : w493815 σ m) (h' : w493815 σ m') : w493815 σ fun J => m J + m' J := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [h, h'] with J h h'
  have : ((m J : ℝ) + m' J) ^ 3 ≤ 4 * ((m J : ℝ) ^ 3 + (m' J : ℝ) ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)))
      (sq_nonneg ((m J : ℝ) - m' J))]
  push_cast
  linarith

theorem w493815.v078602 {κ : Type} (s : Finset κ) {m : κ → ℕ → ℕ} (h : ∀ i, w493815 σ (m i)) :
    w493815 σ fun J => ∑ i ∈ s, m i J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w363778 σ 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem w588556 {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ m : ℕ, m * w894435 m ≤ δ * (m : ℝ) ^ 3 + C := by
  have lim : Tendsto (fun m : ℕ => Real.log (2 * m) / m) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    simp only [Function.comp, id]
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((lim.eventually (gt_mem_nhds hδ)).and (eventually_gt_atTop 0))
  refine ⟨k * w894435 k, fun m => ?_⟩
  rcases le_total k m with h | h
  · have pos : (0 : ℝ) < m := by exact_mod_cast (hk m h).2
    have := mul_le_mul_of_nonneg_left ((div_lt_iff₀ pos).1 (hk m h).1).le (mul_pos pos pos).le
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (w075866 k)
    rw [w894435]
    nlinarith
  · have : (m : ℝ) * w894435 m ≤ k * w894435 k :=
      mul_le_mul (by exact_mod_cast h) (w818903 h) (w075866 m) (Nat.cast_nonneg k)
    have : 0 ≤ δ * (m : ℝ) ^ 3 := by positivity
    linarith

theorem w493815.w374935 (h : w493815 σ m) : w503960 σ (fun J => m J * w894435 (m J)) fun _ => 0 := by
  obtain ⟨c, h⟩ := h
  refine .v058612 (K := |c| + 1) (by positivity) fun ε hε => ?_
  obtain ⟨C, hC⟩ := w588556 hε
  filter_upwards [h, w580555 σ, w027654 σ C hε] with J w513829 pos w413845
  have := mul_le_mul_of_nonneg_left (w513829.trans (mul_le_mul_of_nonneg_right (le_abs_self c) pos.le)) hε.le
  linarith [hC (m J)]

theorem w493815.w549371 (h : w493815 σ m) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), w894435 (m J) ≤ ε * σ.u J := by
  filter_upwards [h.w374935 ε hε] with J w513829
  refine le_trans ?_ (w513829.trans_eq (zero_add _))
  rcases (m J).eq_zero_or_pos with e | pos
  · simp [e, w894435]
  · exact le_mul_of_one_le_left (w075866 _) (by exact_mod_cast pos)

theorem w493815.w604309 (h : w493815 σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ≤ Real.exp (ε * σ.u J) := by
  filter_upwards [h.w549371 hε, w580555 σ] with J w513829 pos
  rcases (m J).eq_zero_or_pos with e | hm
  · rw [e, Nat.cast_zero]
    positivity
  · have hm : (1 : ℝ) ≤ m J := by exact_mod_cast hm
    rw [← Real.log_le_iff_le_exp (by linarith)]
    refine le_trans ((Real.log_le_log (y := 2 * m J) (by linarith) (by linarith)).trans ?_) w513829
    exact le_mul_of_one_le_left (Real.log_nonneg (by linarith)) hm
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
  ring_nf

theorem w846024 (σ : w584766) (x : ℚ) : w874599 σ 0 fun _ => x := fun ε hε => by
  simpa using w458424 σ _ hε

theorem w874599.mul (h : w874599 σ a c) (h' : w874599 σ b c') : w874599 σ (a + b) fun J => c J * c' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with J h h'
  rw [Rat.cast_mul, abs_mul, ← w208227]
  gcongr

theorem w786663 (pos : ∀ J, 0 < c J) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), Real.log (c J) ≤ a * σ.u J + Real.log 2) :
    w874599 σ a c := fun ε hε => by
  filter_upwards [h, w027654 σ (Real.log 2) hε] with J h w513829
  have : (0 : ℝ) < c J := by exact_mod_cast pos J
  rw [abs_of_pos this, ← Real.log_le_iff_le_exp this]
  linarith

theorem w730006 (σ : w584766) (ϑ : ℝ) : w874599 σ ϑ fun J => w990057 (σ.u J) ϑ :=
  w786663 (fun _ => w317509 _ _) <| (w580555 σ).mono fun J w513829 => by
    linarith [(abs_le.1 (w120709 w513829.le ϑ)).2]

theorem w153428 (σ : w584766) (ϑ : ℝ) : w874599 σ (-ϑ) fun J => (w990057 (σ.u J) ϑ)⁻¹ :=
  w786663 (fun _ => inv_pos.2 (w317509 _ _)) <| (w580555 σ).mono fun J w513829 => by
    rw [Rat.cast_inv, Real.log_inv]
    linarith [(abs_le.1 (w120709 w513829.le ϑ)).1]

theorem w771498.mono (h : w771498 σ a g) (le : a ≤ b) : w771498 σ b g := fun ε hε => by
  filter_upwards [h ε hε, w580555 σ] with J h pos k i
  exact (h k i).trans (by gcongr)

theorem w727943 (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), w027489 (g J) (Real.exp (a * σ.u J))) : w771498 σ a g :=
  fun ε hε => by
    filter_upwards [h, w580555 σ] with J h pos k i
    exact (h k i).trans (by gcongr; linarith)

theorem w001985 {C : ℝ} (h : ∀ J k i, |(g J k i : ℝ)| ≤ C) : w771498 σ 0 g := fun ε hε => by
  filter_upwards [w458424 σ C hε] with J w513829 k i
  rw [zero_add]
  exact (h J k i).trans w513829

theorem w887300 : w771498 σ a fun J => (0 : Matrix (κ J) (ι J) ℚ) :=
  fun _ _ => .of_forall fun _ _ _ => by simp [Real.exp_nonneg]

theorem w610339 (f : ∀ J, κ J → ι J) : w771498 σ 0 fun J => w996693 ℚ (f J) :=
  w001985 (C := 1) fun J k i => by unfold w996693; split_ifs <;> simp

theorem w391799 {ρ ρ' : Type} [Finite ρ] [Finite ρ'] (p : Matrix ρ' ρ ℚ) : w771498 σ 0 fun _ => p := by
  obtain ⟨C, hC⟩ := Finite.bddAbove_range fun q : ρ' × ρ => |(p q.1 q.2 : ℝ)|
  exact w001985 fun _ k i => hC ⟨(k, i), rfl⟩

theorem w771498.v877746 (h : w771498 σ a g) : w771498 σ a fun J => (g J).transpose :=
  fun ε hε => (h ε hε).mono fun _ w513829 k i => w513829 i k

theorem w771498.smul (hc : w874599 σ a c) (h : w771498 σ b g) : w771498 σ (a + b) fun J => c J • g J := fun ε hε => by
  filter_upwards [hc _ (half_pos hε), h _ (half_pos hε)] with J hc h k i
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, ← w208227]
  exact mul_le_mul hc (h k i) (abs_nonneg _) (Real.exp_nonneg _)

theorem w771498.add (h : w771498 σ a g) (h' : w771498 σ a g') : w771498 σ a fun J => g J + g' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε), w458424 σ 2 (half_pos hε)] with J h h' two k i
  have e := w208227 a 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.add_apply, Rat.cast_add, ← e]
  have := mul_le_mul_of_nonneg_left two (Real.exp_nonneg ((a + ε / 2) * σ.u J))
  linarith [abs_add_le (g J k i : ℝ) (g' J k i), h k i, h' k i]

theorem w771498.mul [∀ J, Fintype (κ J)] (w456294 : w493815 σ fun J => Fintype.card (κ J)) {s : ∀ J, Matrix (μ J) (κ J) ℚ}
    (hs : w771498 σ a s) (h : w771498 σ b g) : w771498 σ (a + b) fun J => s J * g J := fun ε hε => by
  have hε' := half_pos (half_pos hε)
  filter_upwards [hs _ hε', h _ hε', w456294.w604309 (half_pos hε)] with J hs h hm k i
  have e := w208227 (a + b) 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.mul_apply, Rat.cast_sum, ← e, mul_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (Real.exp ((a + b + ε / 2) * σ.u J)) fun j _ => ?_).trans ?_
  · rw [Rat.cast_mul, abs_mul, ← w208227]
    exact mul_le_mul (hs k j) (h j i) (abs_nonneg _) (Real.exp_nonneg _)
  · rw [nsmul_eq_mul, Finset.card_univ]
    gcongr

theorem w771498.v860718 {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : w771498 σ a g) (h' : w771498 σ a g') :
    w771498 σ a fun J => Matrix.fromCols (g J) (g' J) := fun ε hε => by
  filter_upwards [h ε hε, h' ε hε] with J h h' k i
  cases i
  exacts [h _ _, h' _ _]

theorem w771498.v754757 {I : Type} [Finite I] {ι : I → ℕ → Type} {g : ∀ i J, Matrix (κ J) (ι i J) ℚ}
    (h : ∀ i, w771498 σ a (g i)) : w771498 σ a fun J => Matrix.of fun k (p : Σ i, ι i J) => g p.1 J k p.2 :=
  fun ε hε => (eventually_all.2 fun i => h i ε hε).mono fun _ w513829 k p => w513829 p.1 k p.2
end w771498

end w113337
end w357961

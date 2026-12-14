module
public import P.M78807
public import P.M68759

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 w919496
namespace w904492
namespace w398523
variable {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {x y : w775528 Λ M} {ε δ : ℝ}

def w416919 (x : w775528 Λ M) : ℝ := ∑ v ∈ N, w775528.v748064 v (z v) x - x.v201174.toReal

theorem w253695 (s : OnePoint K) (y : M.F) : w775528.v748064 s y (⊥ : w775528 Λ M) = 0 := by
  rw [← w775528.w985357, w775528.w075439, w560912.w390320, w468558]
theorem w391850 (s : OnePoint K) (y : M.F) : w775528.v748064 s y (⊤ : w775528 Λ M) = y.v463997 := by
  rw [← w775528.w070763, w775528.w075439, w560912.w259590]
theorem w470578 : w775528.v201174 (⊥ : w775528 Λ M) = 0 := by rw [← w775528.w985357]; exact w775528.w537502 _
theorem w012331 : w775528.v201174 (⊤ : w775528 Λ M) = 0 := by rw [← w775528.w070763]; exact w775528.w537502 _
theorem w733634 : w416919 N z (⊥ : w775528 Λ M) = 0 := by simp [w416919, w253695, w470578]
theorem w000824 : w416919 N z (⊤ : w775528 Λ M) = ∑ v ∈ N, (z v).v463997 := by simp [w416919, w391850, w012331]

theorem w969089 (f : ℕ) (𝔟 : w657597 M) (h : 𝔟.w015542) : (w775528.gen Λ f 𝔟 h).v201174 ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (w775528.w107534 f 𝔟 h)

theorem w686619 (hx : x.v201174 ≠ ∞) (hy : y.v201174 ≠ ∞) : (x ⊔ y).v201174 ≠ ∞ ∧ (x ⊓ y).v201174 ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (w775528.w315555 x y))

theorem w437970 (f : ℕ) {𝔟 : w657597 M} (h : 𝔟.w015542) : w445346 Λ N z f 𝔟 ≤ w416919 N z (w775528.gen Λ f 𝔟 h) := by
  simp only [w445346, w416919, w775528.w176096]
  linarith [ENNReal.toReal_le_of_le_ofReal (div_nonneg 𝔟.w609642 (Λ.Q f).coe_nonneg)
    (w775528.w107534 (Λ := Λ) f 𝔟 h)]

theorem w491709 (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : w775528 Λ M, v560712 x y ≤ δ → ∑ v ∈ N, w775528.v748064 v (z v) x ≤ ∑ v ∈ N, w775528.v748064 v (z v) y + ε := by
  set S := ∑ v ∈ N, w225675 (z v)
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => w603083 _
  refine ⟨(ε / (S + 1)) ^ 2, by positivity, fun x y hxy => ?_⟩
  have hr : √(v560712 x y) ≤ ε / (S + 1) := (Real.sqrt_le_sqrt hxy).trans_eq
      (Real.sqrt_sq (by positivity))
  have key := Finset.sum_le_sum fun v (_ : v ∈ N) =>
    (w775528.w253446 v (z v) x y).trans (mul_le_mul_of_nonneg_left hr (w603083 _))
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_div_assoc', le_div_iff₀ (by positivity)] at key
  nlinarith

theorem w723512 (y : w775528 Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : w775528 Λ M, x.v201174 ≠ ∞ → v560712 x y ≤ δ → y.v201174.toReal ≤ x.v201174.toReal + ε := by
  by_contra hno
  push Not at hno
  choose u hu using fun n : ℕ => hno (1 / (n + 1)) Nat.one_div_pos_of_nat
  have pos : 0 ≤ y.v201174.toReal - ε := by linarith [(hu 0).2.2, ENNReal.toReal_nonneg (a := (u 0).v201174)]
  have hle := w775528.w930467 u y (ENNReal.ofReal (y.v201174.toReal - ε))
    (squeeze_zero (fun n => w678893 _ _) (fun n => (hu n).2.1)
      tendsto_one_div_add_atTop_nhds_zero_nat) fun n => by
    rw [← ENNReal.ofReal_toReal (hu n).1]
    exact ENNReal.ofReal_le_ofReal (by linarith [(hu n).2.2])
  linarith [ENNReal.toReal_le_of_le_ofReal pos hle]

theorem w566078 (y : w775528 Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : w775528 Λ M, x.v201174 ≠ ∞ → v560712 x y ≤ δ → w416919 N z x ≤ w416919 N z y + ε := by
  obtain ⟨δ₁, h₁, H₁⟩ := w491709 N z (half_pos hε)
  obtain ⟨δ₂, h₂, H₂⟩ := w723512 y (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun x hx hxy => ?_⟩
  simp only [w416919]
  linarith [H₁ x y (hxy.trans (min_le_left _ _)), H₂ x hx (hxy.trans (min_le_right _ _))]

private theorem v768555 (f n : ℕ) (𝔟 : w657597 M) (h : 𝔟.w015542) : ∃ (𝔠 : w657597 M) (hc : 𝔠.w015542),
    w775528.gen Λ (f + n) 𝔠 hc = w775528.gen Λ f 𝔟 h ∧ 𝔠.v201174 / Λ.Q (f + n) = 𝔟.v201174 / Λ.Q f := by
  induction n with
  | zero => exact ⟨𝔟, h, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨𝔠, hc, e, d⟩ := ih
    refine ⟨𝔠.pull Λ, (𝔠.w101167 Λ).2.1.2 hc, (w775528.w927745 (f + n) hc).trans e, ?_⟩
    rw [← d, (𝔠.w101167 Λ).2.2, ← add_assoc, w920938, NNReal.coe_mul, NNReal.coe_natCast,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.2 Λ.q_pos.ne')]

theorem w155695 (hx : x.v201174 ≠ ∞) (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ (𝔟 : w657597 M) (h : 𝔟.w015542),
    v560712 (w775528.gen Λ f 𝔟 h) x ≤ ε ∧ 𝔟.v201174 / Λ.Q f ≤ x.v201174.toReal + ε := by
  obtain ⟨f₀, -, 𝔟, ⟨h, w305471⟩, hd⟩ := w775528.w409602 x hx hε 0
  refine eventually_atTop.2 ⟨f₀, fun f hf => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨𝔠, hc, e, d⟩ := v768555 f₀ n 𝔟 h
  refine ⟨𝔠, hc, ?_, d.le.trans hd⟩
  rw [e, w640794]
  exact (w775528.w898529 _ _ _).2 w305471

theorem w278411 (hx : x.v201174 ≠ ∞) (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ f in atTop, ∃ (𝔟 : w657597 M) (h : 𝔟.w015542),
    v560712 (w775528.gen Λ f 𝔟 h) x ≤ δ ∧ w416919 N z x ≤ w445346 Λ N z f 𝔟 + ε := by
  obtain ⟨η, hη, H⟩ := w491709 N z (half_pos hε)
  have m := min_le_right δ (min η (ε / 2))
  filter_upwards [w155695 hx (lt_min hδ (lt_min hη (half_pos hε)))] with f ⟨𝔟, h, w305471, hd⟩
  refine ⟨𝔟, h, w305471.trans (min_le_left _ _), ?_⟩
  have c := H x _ ((w640794 _ _).le.trans (w305471.trans (m.trans (min_le_left _ _))))
  simp only [w416919, w445346, w775528.w176096] at c ⊢
  linarith [m.trans (min_le_right η (ε / 2))]

private theorem w374854 {M' : w322504.{0} K} (d : w322504.w976979 M M') (a b : w775528 Λ M) :
    v560712 (w775528.w954380 d a) (w775528.w954380 d b) ≤ v560712 a b := by
  have h₁ := w919496.w472769 ((w775528.w954380 d).mono.le_map_sup a b)
  have h₂ := w919496.w472769 ((w775528.w954380 d).mono.map_inf_le a b)
  rw [w775528.w453174] at h₁ h₂
  simp only [w919496.v560712]
  linarith

section Bounded
variable {z} {R : ℝ} (hz : ∀ v, (z v).v804745 R)
include hz

theorem w855994 (hx : x.v201174 ≠ ∞) (hy : y.v201174 ≠ ∞) :
    w416919 N z x + w416919 N z y ≤ w416919 N z (x ⊔ y) + w416919 N z (x ⊓ y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have w921095 : 0 < ε / 4 := by positivity
  obtain ⟨δ₁, h₁, H₁⟩ := w566078 N z (x ⊔ y) w921095
  obtain ⟨δ₂, h₂, H₂⟩ := w566078 N z (x ⊓ y) w921095
  have hδ : 0 < min δ₁ δ₂ / 2 := by positivity
  obtain ⟨f, ⟨𝔞, ha, w173738, w015032⟩, ⟨𝔟, hb, nb, w271599⟩⟩ :=
    ((w278411 N z hx w921095 hδ).and (w278411 N z hy w921095 hδ)).exists
  have j := w775528.w537346 f ha hb ▸ w437970 (Λ := Λ) N z f (ha.v769418 hb)
  have i := w775528.w044243 f ha hb ▸ w437970 (Λ := Λ) N z f (ha.v467638 hb)
  set a := w775528.gen Λ f 𝔞 ha
  set b := w775528.gen Λ f 𝔟 hb
  have w305471 := w452387 a x b y
  have := w678893 (a ⊔ b) (x ⊔ y)
  have := w678893 (a ⊓ b) (x ⊓ y)
  have := min_le_left δ₁ δ₂
  have := min_le_right δ₁ δ₂
  have fab := w686619 (w969089 (Λ := Λ) f 𝔞 ha) (w969089 (Λ := Λ) f 𝔟 hb)
  linarith [w034256 Λ (N := N) hz f ha hb, H₁ _ fab.1 (by linarith),
    H₂ _ fab.2 (by linarith)]

theorem w021615 {M' : w322504.{0} K} (d : w322504.w976979 M M') (hx : x.v201174 ≠ ∞) :
    w416919 N z x ≤ w416919 N (fun v => d.w392085 (z v)) (w775528.w954380 d x) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, H⟩ := w566078 N (fun v => d.w392085 (z v)) (w775528.w954380 d x) (half_pos hε)
  obtain ⟨f, 𝔟, h, w305471, hd⟩ := (w278411 N z hx (half_pos hε) hδ).exists
  have w396367 := w783498 Λ (N := N) d hz f h
  have le := w775528.w903238 d f h ▸
    w437970 (Λ := Λ) N (fun v => d.w392085 (z v)) f (𝔟.w829260 d h).1
  linarith [H _ (ne_top_of_le_ne_top (w969089 f 𝔟 h) (w775528.w977251 d _))
    ((w374854 d _ _).trans w305471)]
end Bounded

theorem w263436 (s : OnePoint K) (y : M.F) (x : w775528 Λ M) : w628217.v748064 s y (w560912.v777704 x) = w775528.v748064 s y x :=
  w560912.w401945 (w253695 s y) x

theorem w516575 (s : OnePoint K) (x : w775528 Λ M) : Continuous fun y : M.F => w775528.v748064 s y x := by
  refine (LipschitzWith.of_le_add_mul' (w225675 (w560912.v777704 x : w628217 Λ M)) fun y y' => ?_).continuous
  rw [← w263436, ← w263436]
  linarith [w628217.w887848 (w560912.v777704 x) s y y']

theorem w318978 (x : w775528 Λ M) :
    Tendsto (fun A : ℝ≥0 => w416919 N (fun v => (z v).v311397 A) x) atTop (𝓝 (w416919 N z x)) := by
  simp only [w416919]
  exact (tendsto_finsetSum _ fun v _ => ((w516575 v x).tendsto (z v)).comp
      (w560912.w805022 (z v))).sub_const _

theorem w822458 (hx : x.v201174 ≠ ∞) (hy : y.v201174 ≠ ∞) :
    w416919 N z x + w416919 N z y ≤ w416919 N z (x ⊔ y) + w416919 N z (x ⊓ y) :=
  le_of_tendsto_of_tendsto' ((w318978 N z x).add (w318978 N z y))
    ((w318978 N z _).add (w318978 N z _))
    fun A => w855994 N (fun v => w560912.w750666 (z v) A) hx hy

theorem w506174 {M' : w322504.{0} K} (d : w322504.w976979 M M') (hx : x.v201174 ≠ ∞) :
    w416919 N z x ≤ w416919 N (fun v => d.w392085 (z v)) (w775528.w954380 d x) := by
  have clip (A : ℝ≥0) (y : M.F) : d.w392085 (y.v311397 A) = (d.w392085 y).v311397 A := w560912.w444383 _ _ _ A y
  refine le_of_tendsto_of_tendsto' (w318978 N z x) ?_
    fun A => w021615 N (fun v => w560912.w750666 (z v) A) d hx
  simpa only [clip] using w318978 N (fun v => d.w392085 (z v)) (w775528.w954380 d x)

end w398523
end w904492
end w357961

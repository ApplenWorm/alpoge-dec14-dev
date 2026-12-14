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
theorem w470578 : w775528.v201174 (⊥ : w775528 Λ M) = 0 := by rw [← w775528.w985357, w775528.w537502]
theorem w012331 : w775528.v201174 (⊤ : w775528 Λ M) = 0 := by rw [← w775528.w070763, w775528.w537502]
theorem w733634 : w416919 N z (⊥ : w775528 Λ M) = 0 := by simp [w416919, w253695, w470578]
theorem w000824 : w416919 N z (⊤ : w775528 Λ M) = ∑ v ∈ N, (z v).v463997 := by simp [w416919, w391850, w012331]

theorem w969089 (f : ℕ) (𝔟 : w657597 M) (h : 𝔟.w015542) : (w775528.gen Λ f 𝔟 h).v201174 ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (w775528.w107534 f 𝔟 h)

theorem w686619 (hx : x.v201174 ≠ ∞) (hy : y.v201174 ≠ ∞) : (x ⊔ y).v201174 ≠ ∞ ∧ (x ⊓ y).v201174 ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (w775528.w315555 x y))

theorem w437970 (f : ℕ) {𝔟 : w657597 M} (h : 𝔟.w015542) : w445346 Λ N z f 𝔟 ≤ w416919 N z (w775528.gen Λ f 𝔟 h) := by
  simp only [w445346, w416919, w775528.w176096]
  exact sub_le_sub_left (ENNReal.toReal_le_of_le_ofReal (div_nonneg 𝔟.w609642 (Λ.Q f).coe_nonneg)
    (w775528.w107534 f 𝔟 h)) _

theorem w491709 (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : w775528 Λ M, v560712 x y ≤ δ → ∑ v ∈ N, w775528.v748064 v (z v) x ≤ ∑ v ∈ N, w775528.v748064 v (z v) y + ε := by
  have hC : 0 ≤ ∑ v ∈ N, w225675 (z v) := Finset.sum_nonneg fun v _ => w603083 _
  refine ⟨(ε / (∑ v ∈ N, w225675 (z v) + 1)) ^ 2, by positivity, fun x y h => ?_⟩
  have h₁ : ∑ v ∈ N, (w775528.v748064 v (z v) x - w775528.v748064 v (z v) y) ≤ ∑ v ∈ N, w225675 (z v) * √(v560712 x y) :=
    Finset.sum_le_sum fun v _ => w775528.w253446 v (z v) x y
  have h₂ : √(v560712 x y) ≤ ε / (∑ v ∈ N, w225675 (z v) + 1) := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₁
  rw [le_div_iff₀ (by positivity)] at h₂
  nlinarith [Real.sqrt_nonneg (v560712 x y)]

theorem w723512 (y : w775528 Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : w775528 Λ M, x.v201174 ≠ ∞ → v560712 x y ≤ δ → y.v201174.toReal ≤ x.v201174.toReal + ε := by
  by_contra! w757149
  choose x fin w305471 lt using fun n : ℕ => w757149 (1 / (n + 1)) Nat.one_div_pos_of_nat
  have le : y.v201174 ≤ ENNReal.ofReal (y.v201174.toReal - ε) :=
    w775528.w930467 x y _ (squeeze_zero (fun _ => w678893 _ _) w305471 tendsto_one_div_add_atTop_nhds_zero_nat)
      fun n => (ENNReal.le_ofReal_iff_toReal_le (fin n) (by linarith [lt n, ENNReal.toReal_nonneg (a := (x n).v201174)])).2
        (by linarith [lt n])
  have := ENNReal.toReal_le_of_le_ofReal (by linarith [lt 0, ENNReal.toReal_nonneg (a := (x 0).v201174)]) le
  linarith

theorem w566078 (y : w775528 Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : w775528 Λ M, x.v201174 ≠ ∞ → v560712 x y ≤ δ → w416919 N z x ≤ w416919 N z y + ε := by
  obtain ⟨δ₁, h₁, con⟩ := w491709 (Λ := Λ) N z (half_pos hε)
  obtain ⟨δ₂, h₂, dg⟩ := w723512 y (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun x hx h => ?_⟩
  have := con x y (h.trans (min_le_left _ _))
  have := dg x hx (h.trans (min_le_right _ _))
  simp only [w416919]
  linarith

theorem w155695 (hx : x.v201174 ≠ ∞) (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ (𝔟 : w657597 M) (h : 𝔟.w015542),
    v560712 (w775528.gen Λ f 𝔟 h) x ≤ ε ∧ 𝔟.v201174 / Λ.Q f ≤ x.v201174.toReal + ε := by
  obtain ⟨f₀, -, 𝔟, w305471, w375690⟩ := x.w409602 hx hε 0
  refine eventually_atTop.2 ⟨f₀, Nat.le_induction
    ⟨𝔟, w305471.1, w640794 x _ ▸ (w775528.w898529 _ _ ε).2 w305471.2, w375690⟩ ?_⟩
  rintro f - ⟨𝔠, h, w305471, w375690⟩
  refine ⟨𝔠.pull Λ, (𝔠.w101167 Λ).2.1.2 h, by rwa [w775528.w927745], w375690.trans_eq' ?_⟩
  have hq : (Λ.q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Λ.q_pos.ne'
  rw [(𝔠.w101167 Λ).2.2, w920938, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]

theorem w278411 (hx : x.v201174 ≠ ∞) (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ f in atTop, ∃ (𝔟 : w657597 M) (h : 𝔟.w015542),
    v560712 (w775528.gen Λ f 𝔟 h) x ≤ δ ∧ w416919 N z x ≤ w445346 Λ N z f 𝔟 + ε := by
  obtain ⟨δ₁, h₁, con⟩ := w491709 (Λ := Λ) N z (half_pos hε)
  filter_upwards [w155695 hx (lt_min (lt_min hδ h₁) (half_pos hε))] with f ⟨𝔟, h, w305471, w375690⟩
  refine ⟨𝔟, h, w305471.trans ((min_le_left _ _).trans (min_le_left _ _)), ?_⟩
  have := con x _ (w640794 x _ ▸ w305471.trans ((min_le_left _ _).trans (min_le_right _ _)))
  simp only [w775528.w176096] at this
  simp only [w416919, w445346]
  linarith [min_le_right (min δ δ₁) (ε / 2)]

section Bounded
variable {z} {R : ℝ} (hz : ∀ v, (z v).v804745 R)
include hz

theorem w855994 (hx : x.v201174 ≠ ∞) (hy : y.v201174 ≠ ∞) :
    w416919 N z x + w416919 N z y ≤ w416919 N z (x ⊔ y) + w416919 N z (x ⊓ y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨δ₁, h₁, sup⟩ := w566078 N z (x ⊔ y) hε'
  obtain ⟨δ₂, h₂, inf⟩ := w566078 N z (x ⊓ y) hε'
  have hδ := half_pos (lt_min h₁ h₂)
  obtain ⟨f, ⟨𝔟, h, w305471, low⟩, w359321, h', w040689, w926000⟩ :=
    ((w278411 N z hx hε' hδ).and (w278411 N z hy hε' hδ)).exists
  have w994276 := w452387 (w775528.gen Λ f 𝔟 h) x (w775528.gen Λ f w359321 h') y
  rw [← w775528.w537346, ← w775528.w044243] at w994276
  have := sup _ (w969089 f _ (h.v769418 h'))
    (by linarith [min_le_left δ₁ δ₂, w678893 (w775528.gen Λ f _ (h.v467638 h')) (x ⊓ y)])
  have := inf _ (w969089 f _ (h.v467638 h'))
    (by linarith [min_le_right δ₁ δ₂, w678893 (w775528.gen Λ f _ (h.v769418 h')) (x ⊔ y)])
  linarith [w034256 Λ (N := N) hz f h h', w437970 (Λ := Λ) N z f (h.v769418 h'),
    w437970 (Λ := Λ) N z f (h.v467638 h')]

theorem w021615 {M' : w322504.{0} K} (d : w322504.w976979 M M') (hx : x.v201174 ≠ ∞) :
    w416919 N z x ≤ w416919 N (fun v => d.w392085 (z v)) (w775528.w954380 d x) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, w873438⟩ := w566078 N (fun v => d.w392085 (z v)) (w775528.w954380 d x) (half_pos hε)
  obtain ⟨f, 𝔟, h, w305471, low⟩ := (w278411 N z hx (half_pos hε) hδ).exists
  have w994276 := w446086 (w775528.w954380 (Λ := Λ) d).monotone (w775528.w453174 d) (w775528.gen Λ f 𝔟 h) x
  rw [w775528.w903238] at w994276
  linarith [w873438 _ (w969089 f _ _) (w994276.trans w305471), w783498 Λ (N := N) d hz f h,
    w437970 (Λ := Λ) N (fun v => d.w392085 (z v)) f (𝔟.w829260 d h).1]
end Bounded

theorem w263436 (s : OnePoint K) (y : M.F) (x : w775528 Λ M) : w628217.v748064 s y (w560912.v777704 x) = w775528.v748064 s y x :=
  w560912.w401945 (w253695 s y) x

theorem w516575 (s : OnePoint K) (x : w775528 Λ M) : Continuous fun y : M.F => w775528.v748064 s y x := by
  refine (LipschitzWith.of_le_add_mul' (w225675 (w560912.v777704 x)) fun y y' => ?_).continuous
  have := w628217.w887848 (w560912.v777704 x) s y y'
  rw [w263436, w263436] at this
  linarith

theorem w318978 (x : w775528 Λ M) :
    Tendsto (fun A : ℝ≥0 => w416919 N (fun v => (z v).v311397 A) x) atTop (𝓝 (w416919 N z x)) :=
  (tendsto_finsetSum N fun v _ => ((w516575 v x).tendsto _).comp (z v).w805022).sub_const _

theorem w822458 (hx : x.v201174 ≠ ∞) (hy : y.v201174 ≠ ∞) :
    w416919 N z x + w416919 N z y ≤ w416919 N z (x ⊔ y) + w416919 N z (x ⊓ y) :=
  le_of_tendsto_of_tendsto' ((w318978 N z x).add (w318978 N z y))
    ((w318978 N z _).add (w318978 N z _))
    fun A => w855994 N (fun v => (z v).w750666 A) hx hy

theorem w506174 {M' : w322504.{0} K} (d : w322504.w976979 M M') (hx : x.v201174 ≠ ∞) :
    w416919 N z x ≤ w416919 N (fun v => d.w392085 (z v)) (w775528.w954380 d x) := by
  refine le_of_tendsto_of_tendsto' (w318978 N z x) (w318978 N _ _) fun A => ?_
  simpa only [w322504.w976979.w392085, w560912.w444383] using
    w021615 N (fun v => (z v).w750666 A) d hx

end w398523
end w904492
end w357961

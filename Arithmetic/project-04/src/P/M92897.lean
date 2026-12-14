module

public import P.M60385
import P.M54415
import P.M05311
import P.M26432

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
open w904492
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
open v287062 w765227
variable [IsAlgClosed K] (hM : M.v296260 = 1) (X : v287062 a)
include hM
theorem w643508 {ε : ℝ} (hε : 0 < ε) : ∃ j₀ w150348, ∀ j ≥ j₀, ∀ ϱ ≥ w150348, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
    ∃ Φ : v996760 X ε, Φ.H = X.w883963 j θ ϱ ∧ (∀ Z, Φ.v010796 0 Z) ∧ (∀ Y, Φ.v973332 ε Y) ∧ Φ.v240138 0 := by
  have hS := w603083 X.w725965
  obtain ⟨η, w928210, w090949, hη⟩ := ((w390638 (E := fun η => 4 * (p + 1) * η * w225675 X.w725965)
    (by fun_prop) (by simp) hε).and ((w390638 (E := fun η =>
      (p + 1) * (2 * η * w225675 X.w725965) + p * (2 * η * w225675 (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * w225675 X.w725965 + p * w225675 (X.f 0)) + ((2 * p + 1) * η) ^ 2)
    (by fun_prop) (by simp) hε).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := hη
  have w962775 : 2 * η * w225675 X.w725965 ≤ ε := by nlinarith [mul_nonneg hη.le hS, Nat.cast_nonneg (α := ℝ) p]
  have w484530 : Tendsto (fun j : ℕ => 2 / (p : ℝ) ^ j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop 2
  obtain ⟨j₀, w095346⟩ := eventually_atTop.1 (w484530.eventually (eventually_le_nhds (half_pos hη)))
  obtain ⟨w150348, w970925⟩ :=
    eventually_atTop.1 ((w560912.w829514 (X.f 0)).eventually (eventually_le_nhds (half_pos hη)))
  refine ⟨j₀, w150348, fun j hj ϱ w041845 θ hθ => ?_⟩
  have w253013 := w992269 hM X j hθ ϱ
  have le : dist (X.f 0) ((X.f 0).v311397 ϱ) + 2 / p ^ j ≤ η := by linarith [w095346 j hj, w970925 ϱ w041845]
  have h : w514595 X j (w231339 p X.w224517 j θ ϱ) η := ⟨w253013.inv, w253013.w990904, w253013.w305471.trans le, w253013.w040689.trans le⟩
  refine ⟨{ H := w029595 X j (w231339 p X.w224517 j θ ϱ)
            w985462 := fun g _ => h.w046898 g
            w524043 := fun _ v hr => w776745 X j _ hr v
            tail := fun A => by rw [w755638]; linarith
            norm := by rw [w879535, sub_self, abs_zero]; exact hε.le
            mean := by rw [w827572, abs_zero]; exact hε.le
            w403448 := fun i hi => (h.w403448 i hi).trans w962775
            w070766 := h.w537969.trans w962775
            w284285 := h.w284285.trans (add_le_add le_rfl w090949) }, rfl, fun Z w512847 => ?_, fun Y hY => ?_,
    fun N φ hφ n n' hn hk => ?_⟩
  · simpa using h.v585129 w512847
  · refine (h.v910903 hY).trans (add_le_add le_rfl (w928210.trans ?_))
    exact le_mul_of_one_le_right hε.le (one_le_pow₀ (le_add_of_nonneg_right (w603083 _)))
  · simpa using w985784 X j θ ϱ φ (hφ Unit) hn hk
theorem w811398 (j θ ϱ) : X.w883963 j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V' =
    (w351248 X.w803705).w467236 j (0 : K) (w231339 p X.w224517 j θ ϱ) := by
  have keep := w922839 j (0 : K) X.w816516 (fun s => (X.w863753.w341521 s).1)
    (w476594 (p := p) X.w224517 j θ ϱ (w159319 X)) (w476594 X.w224517 j θ ϱ (w092353 X)) (1 / 2)
  simp only [(X.w354287 _).1, mul_one_div] at keep
  rw [w883963, w027984, keep]
theorem w270094 (h : w560912.w880964 (X.h 1) (X.f 1)) (j θ ϱ) :
    a.w392085 (w825630 p 0 1) (X.v757872.w883963 j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.v757872.V') =
      (w351248 X.w803705).w467236 j (0 : K) (w231339 p h j θ ϱ) := by
  obtain ⟨γ, h₁, h₂⟩ := w786169 (p := p) (neg_ne_zero.2 one_ne_zero)
  have w224517 := (w253856 (a.hom (w825630 p 0 1)) (a.w553964 _ Unit)).2 X.v757872.w224517
  have cells := w084261 (p := p) X.v757872.w224517 j θ ϱ _ _ w224517
  have hf : a.w392085 (w825630 p 0 1) (X.v757872.f 0) = X.h 1 := by rw [w150260, w556330, Equiv.swap_apply_left]
  have hh : a.w392085 (w825630 p 0 1) (X.v757872.h 0) = X.f 1 := by rw [w810725, w463884, Equiv.swap_apply_left]
  rw [w649201 (p := p) w224517 h hf hh] at cells
  have w933840 : (fun s => w322504.w842033 (a.hom (w825630 p 0 1)) (a.w553964 _ Unit) (X.v757872.w803705 s)) = fun s => X.w803705 (γ • s) :=
    funext (w086457 X h₁ h₂)
  rw [w811398 hM, w696799.w392085, w814280 _ _ _ _ _ _ _ cells.1 cells.2, w933840, ← w291200 (p := p), w113395,
    h₂, mul_zero]
theorem v996760.w836453 {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ (Φ : v996760 X η) (c : w904492.v174840 M),
    (∀ g, a.w392085 (w121142 p w383107 g) c.z = c.z ∧ a.w392085 (w121142 p w383107 g) c.z' = c.z') →
    (∀ i ≤ 1, w560912.w746031 c.z c.z' (X.f i) ∧ w560912.w746031 c.z c.z' (X.h i)) →
    ∃ Φ' : v996760 X ε, (∀ v, Φ'.H v = c.w954380.w392085 (Φ.H v)) ∧ ∀ δ, Φ.v240138 δ → Φ'.v240138 δ := by
  obtain ⟨η, w928210, w090949, hη⟩ := ((w390638 (E := fun η => 3 * η) (by fun_prop) (by simp) hε).and
    ((w390638 (E := fun η => η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (w225675 X.w725965 + η + w225675 (X.f 0))))
      (by fun_prop) (by simp) hε).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := hη
  have le : η ≤ ε := by linarith
  refine ⟨η, hη, fun Φ c inv w990904 => ?_⟩
  have h : v232118 X c := ⟨inv, w990904⟩
  have tail (A : ℝ≥0) : dist (c.w954380.w392085 Φ.H₀) ((c.w954380.w392085 Φ.H₀).v311397 A) = dist Φ.H₀ (Φ.H₀.v311397 A) := by
    rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, w560912.w387374, w560912.w387374, w524952]
  refine ⟨{ H := fun v => c.w954380.w392085 (Φ.H v)
            w985462 := fun g v w573381 => by rw [h.w176014, Φ.w985462 g v w573381]
            w524043 := fun r v hr => by rw [Φ.w524043 r v hr]
            tail := fun A => (tail A).trans_le ((Φ.tail A).trans (add_le_add le_rfl le))
            norm := by rw [w305770]; exact Φ.norm.trans le
            mean := by rw [w321507]; exact Φ.mean.trans le
            w403448 := fun i hi => (h.w403448 Φ i hi).trans le
            w070766 := (h.w537969 Φ).trans w928210
            w284285 := (h.w284285 Φ hM).trans (add_le_add le_rfl w090949) }, fun _ => rfl,
    fun δ w050415 N φ hφ n n' hn hk => ?_⟩
  exact (w050415 N φ hφ n n' hn hk).trans (w673105 c φ (hφ Unit) hn hk _)

end w357961.w080701

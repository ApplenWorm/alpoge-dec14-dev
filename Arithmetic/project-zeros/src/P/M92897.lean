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
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
open v287062 w765227
variable [IsAlgClosed K] (hM : M.v296260 = 1) (X : v287062 a)
include hM
theorem w643508 {ε : ℝ} (hε : 0 < ε) : ∃ j₀ w150348, ∀ j ≥ j₀, ∀ ϱ ≥ w150348, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
    ∃ Φ : v996760 X ε, Φ.H = X.w883963 j θ ϱ ∧ (∀ Z, Φ.v010796 0 Z) ∧ (∀ Y, Φ.v973332 ε Y) ∧ Φ.v240138 0 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have e₁ := w390638 (E := fun η => 2 * η * w225675 X.w725965) (by fun_prop) (by simp) hε
  have e₂ := w390638 (E := fun η => 4 * (p + 1) * η * w225675 X.w725965) (by fun_prop)
    (by simp) hε
  have e₃ := w390638 (E := fun η => (p + 1) * (2 * η * w225675 X.w725965) +
    p * (2 * η * w225675 (X.f 0) + η ^ 2) + 2 * ((2 * p + 1) * η) * ((p + 1) * w225675 X.w725965 +
      p * w225675 (X.f 0)) + ((2 * p + 1) * η) ^ 2) (by fun_prop) (by simp) hε
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (e₁.and (e₂.and e₃))
  obtain ⟨j₀, w095346⟩ := eventually_atTop.1 ((tendsto_order.1
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp))).2
      (δ / 2) (half_pos hδ))
  obtain ⟨w150348, w970925⟩ := eventually_atTop.1
    ((tendsto_order.1 (w560912.w829514 (X.f 0))).2 (δ / 2) (half_pos hδ))
  refine ⟨j₀, w150348, fun j hj ϱ w041845 θ hθ => ?_⟩
  have hF := w992269 hM X j hθ ϱ
  obtain ⟨b₁, b₂, b₃⟩ := hsub ⟨add_pos_of_nonneg_of_pos dist_nonneg
    (div_pos two_pos (pow_pos (one_pos.trans hp) j)), by linarith [w095346 j hj, w970925 ϱ w041845]⟩
  refine ⟨{
    H := w029595 X j (w231339 p X.w224517 j θ ϱ)
    w985462 g v w573381 := hF.w046898 g w573381
    w524043 r v hr := w776745 X j _ hr v
    tail A := (w755638 X j _ A).trans_le (le_add_of_nonneg_right hε.le)
    norm := by simp [w879535, hε.le]
    mean := by simp [w827572, hε.le]
    w403448 i hi := (hF.w403448 i hi).trans b₁
    w070766 := hF.w537969.trans b₁
    w284285 := hF.w284285.trans (by linarith) }, rfl, fun Z w512847 => ?_, fun Y hY => ?_,
    fun N φ hφ n n' hn hk => ?_⟩
  · simpa using hF.v585129 w512847
  · linarith [hF.v910903 hY, le_mul_of_one_le_right hε.le
      (one_le_pow₀ (le_add_of_nonneg_right (w603083 _)) : 1 ≤ (1 + w225675 (Y.f 0 ⊞₂ X.h 0)) ^ 2)]
  · simpa using w985784 X j θ ϱ φ (hφ Unit) hn hk

theorem w811398 (j θ ϱ) : X.w883963 j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V' =
    (w351248 X.w803705).w467236 j (0 : K) (w231339 p X.w224517 j θ ϱ) := by
  have key := w922839 (c := w231339 p X.w224517 j θ ϱ) j (0 : K) X.w816516
    (fun s => (X.w863753.w341521 s).1) (w476594 X.w224517 j θ ϱ (w159319 X))
    (w476594 X.w224517 j θ ϱ (w092353 X)) (1 / 2 : ℝ≥0)
  have w933840 : (fun s => X.w803705 s ⊞₂ (1 / 2 : ℝ≥0) • X.V) = fun s => X.F (w101917 (e p 0) s) := by
    funext s; rw [w027984]; exact (X.w354287 s).1
  rwa [w933840, mul_one_div] at key

theorem w270094 (h : w560912.w880964 (X.h 1) (X.f 1)) (j θ ϱ) :
    a.w392085 (w825630 p 0 1) (X.v757872.w883963 j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.v757872.V') =
      (w351248 X.w803705).w467236 j (0 : K) (w231339 p h j θ ϱ) := by
  obtain ⟨γ, hinf, hγ⟩ := w786169 (neg_ne_zero.2 (one_ne_zero : (1 : ZMod p) ≠ 0))
  have hz : a.w392085 (w825630 p 0 1) (X.v757872.f 0) = X.h 1 := by rw [w150260, w556330]; rfl
  have hz' : a.w392085 (w825630 p 0 1) (X.v757872.h 0) = X.f 1 := by rw [w810725, w463884]; rfl
  have h' : w560912.w880964 (a.w392085 (w825630 p 0 1) (X.v757872.f 0))
      (a.w392085 (w825630 p 0 1) (X.v757872.h 0)) := hz ▸ hz' ▸ h
  have hc := w084261 (p := p) X.v757872.w224517 j θ ϱ (a.hom (w825630 p 0 1)) (a.w553964 (w825630 p 0 1) Unit) h'
  rw [w649201 h h' hz.symm hz'.symm, w811398 hM X.v757872, w696799.w392085,
    w814280 (p := p) _ _ _ _ _ _ _ hc.1 hc.2]
  have w933840 : (fun s => w322504.w842033 _ _ (X.v757872.w803705 s)) = fun s => X.w803705 (γ • s) :=
    funext (w086457 X hinf hγ)
  rw [w933840, ← w291200 (K := K) (p := p), w113395, hγ, mul_zero]
  rfl

theorem v996760.w836453 {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ (Φ : v996760 X η) (c : w904492.v174840 M),
    (∀ g, a.w392085 (w121142 p w383107 g) c.z = c.z ∧ a.w392085 (w121142 p w383107 g) c.z' = c.z') →
    (∀ i ≤ 1, w560912.w746031 c.z c.z' (X.f i) ∧ w560912.w746031 c.z c.z' (X.h i)) →
    ∃ Φ' : v996760 X ε, (∀ v, Φ'.H v = c.w954380.w392085 (Φ.H v)) ∧ ∀ δ, Φ.v240138 δ → Φ'.v240138 δ := by
  have e₁ := w390638 (E := fun η => 3 * η) (by fun_prop) (by simp) hε
  have e₂ := w390638 (E := fun η => η + 2 * ((p + 1) * √(2 * η)) *
    ((p + 1) * (w225675 X.w725965 + η + w225675 (X.f 0)))) (by fun_prop) (by simp) hε
  obtain ⟨η, ⟨b₁, b₂⟩, hη⟩ := ((e₁.and e₂).and self_mem_nhdsWithin).exists
  refine ⟨η, hη, fun Φ c inv w990904 => ?_⟩
  have hc : v232118 X c := ⟨inv, w990904⟩
  refine ⟨{
    H := fun v => c.w954380.w392085 (Φ.H v)
    w985462 g v w573381 := by rw [hc.w176014, Φ.w985462 g v w573381]
    w524043 r v hr := by rw [Φ.w524043 r v hr]
    tail A := by
      have e := w560912.w387374 A (c.w954380.w392085 Φ.H₀)
      rw [w524952, ← w560912.w387374, sq_eq_sq₀ dist_nonneg dist_nonneg] at e
      linarith [Φ.tail A]
    norm := by rw [w305770]; linarith [Φ.norm]
    mean := by rw [w321507]; linarith [Φ.mean]
    w403448 i hi := (hc.w403448 Φ i hi).trans (by linarith)
    w070766 := (hc.w537969 Φ).trans (by linarith)
    w284285 := (hc.w284285 Φ hM).trans (by linarith) }, fun _ => rfl,
    fun δ hs N φ hφ n n' hn hk =>
      (hs N φ hφ n n' hn hk).trans (w673105 c φ (hφ Unit) hn hk _)⟩

end w357961.w080701

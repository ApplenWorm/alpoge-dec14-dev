module

public import P.M81629
public import P.M52418

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w859841
universe u
open w903466 w560912

section One
variable {L : Type*} [w694147 L]

theorem w519821 (x : w560912 L) : Integrable (fun a : ℝ => ‖a‖ ^ 2) x.v008408 := by
  simpa only [Real.norm_eq_abs, sq_abs] using (w292617 x).integrable_sq

theorem w891747 (A : ℝ≥0) (x : w560912 L) : dist x (x.v311397 A) ^ 2 = ∫ a, w336717 A a ∂x.v008408 := w387374 A x

theorem w053346 {φ : ℝ → ℝ} (h : w143928 φ) (x : w560912 L) : (comp φ h x).v008408 = x.v008408.map φ := by
  have hm := h.mono.measurable
  rw [v008408, w658064, ← w687610 x x, Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map hm measurable_fst]
  rfl

theorem w767555 {φ : ℝ → ℝ} (h : w143928 φ) {K : ℝ≥0} (hK : ∀ a, |φ a| ≤ K * (1 + |a|)) (A : ℝ≥0)
    (x : w560912 L) : dist (comp φ h x) ((comp φ h x).v311397 (K * (1 + A))) ≤ K * dist x (x.v311397 A) := by
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [mul_pow, w891747, w891747, w053346,
    integral_map h.mono.measurable.aemeasurable (w645517 _).aestronglyMeasurable, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun a => sq_nonneg _)
    ((w935884 (w519821 x) A).const_mul _) (ae_of_all _ fun a => ?_)
  simp only [w336717, ← mul_pow, Real.norm_eq_abs]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
  have := mul_le_mul_of_nonneg_left (le_max_left (|a| - A) 0) K.coe_nonneg
  push_cast
  linarith [hK a]

theorem w756584 {x : w560912 L} {R : ℝ} (h₁ : const (-R) ≤ x) (h₂ : x ≤ const R) : v804745 x R :=
  w075250.2 ⟨h₁, h₂⟩

theorem w953733 {x y : w560912 L} {R R' : ℝ} (hx : v804745 x R) (hy : v804745 y R') : v804745 (x ⊞₂ y) (R + R') := by
  have sum : ∀ c d : ℝ, (const c : w560912 L) ⊞₂ const d = const (c + d) := fun c d => by
    rw [w618397, ← w787464, w028171, w787464]
  refine w756584 ?_ ?_
  · rw [neg_add, ← sum]; exact w570544 (w075250.1 hx).1 (w075250.1 hy).1
  · rw [← sum]; exact w570544 (w075250.1 hx).2 (w075250.1 hy).2

end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, w694147 (L i)] {x y : ∀ i, w560912 (L i)}

def w307669 (𝒰 : Ultrafilter I) (x : ∀ i, w560912 (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).v311397 A) ≤ ε

namespace w307669

theorem w990939 {R : ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), v804745 (x i) R) : w307669 𝒰 x :=
  fun _ hε => ⟨R.toNNReal, h.mono fun _ hi => by
    rw [(hi.mono (Real.le_coe_toNNReal R)).w630759, dist_self]; exact hε.le⟩

theorem v886026 (h : ∀ ε > 0, ∃ y, w307669 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) : w307669 𝒰 x := by
  intro ε hε
  obtain ⟨y, hy, w305471⟩ := h (ε / 4) (by positivity)
  obtain ⟨A, hA⟩ := hy (ε / 4) (by positivity)
  refine ⟨A, (w305471.and hA).mono fun i hi => ?_⟩
  linarith [w813828 (x := x i) (w750666 (y i) A), dist_triangle (x i) (y i) ((y i).v311397 A),
    hi.1, hi.2]

theorem congr (hx : w307669 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : w307669 𝒰 y :=
  fun ε hε => (hx ε hε).imp fun _ hA => (hA.and h).mono fun _ hi => hi.2 ▸ hi.1

theorem w575245 {L' : I → Type u} [∀ i, w694147 (L' i)] {x' : ∀ i, w560912 (L' i)} (hx : w307669 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).v008408 = (x i).v008408) : w307669 𝒰 x' := fun ε hε =>
  (hx ε hε).imp fun A hA => (hA.and h).mono fun i hi => le_trans (le_of_eq <|
    (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [w387374, w387374, hi.2])) hi.1

theorem w439627 {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).v008408 = μ) : w307669 𝒰 x := by
  obtain ⟨j, hj⟩ := h.exists
  intro ε hε
  obtain ⟨A, hA⟩ := (Metric.tendsto_nhds.1 (w805022 (x j)) ε hε).exists
  refine ⟨A, h.mono fun i hi => le_trans (le_of_eq ?_) (dist_comm (x j) _ ▸ hA).le⟩
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [w387374, w387374, hi, hj])

theorem w181075 {ι : Type*} (s : Finset ι) {z : ι → ∀ i, w560912 (L i)} (h : ∀ k ∈ s, w307669 𝒰 (z k)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ s, dist (z k i) ((z k i).v311397 A) ≤ ε := by
  choose! A hA using fun k hk => h k hk (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun k hk => (hA k hk).mono fun i hi => ?_⟩
  linarith [w296011 (z k i) (Finset.le_sup (f := A) hk)]

theorem v908891 (hx : w307669 𝒰 x) (hy : w307669 𝒰 y) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I),
    dist (x i) ((x i).v311397 A) ≤ ε ∧ dist (y i) ((y i).v311397 A) ≤ ε := by
  obtain ⟨A, hA⟩ := w181075 Finset.univ (z := fun b : Bool => if b then x else y)
    (fun b _ => by cases b; exacts [hy, hx]) hε
  exact ⟨A, hA.mono fun i hi => ⟨hi true (Finset.mem_univ _), hi false (Finset.mem_univ _)⟩⟩

theorem comp (hx : w307669 𝒰 x) {φ : ℝ → ℝ} (h : w143928 φ) : w307669 𝒰 fun i => (x i).comp φ h := by
  obtain ⟨C, hC⟩ := h.w127987
  have hK : ∀ a, |φ a| ≤ C.toNNReal * (1 + |a|) := fun a =>
    (hC a).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (by positivity))
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (C.toNNReal + 1)) (by positivity)
  refine ⟨_, hA.mono fun i hi => (w767555 h hK A (x i)).trans ?_⟩
  rw [le_div_iff₀ (by positivity)] at hi
  nlinarith [dist_nonneg (x := x i) (y := (x i).v311397 A)]

theorem box (hx : w307669 𝒰 x) (hy : w307669 𝒰 y) : w307669 𝒰 fun i => x i ⊞₂ y i := by
  refine v886026 fun ε hε => ?_
  obtain ⟨A, hA⟩ := hx.v908891 hy (half_pos hε)
  refine ⟨fun i => (x i).v311397 A ⊞₂ (y i).v311397 A, w990939 (.of_forall fun i =>
    w953733 (w750666 _ A) (w750666 _ A)), hA.mono fun i hi => (w933315 _ _ _ _).trans ?_⟩
  linarith [hi.1, hi.2]

end w307669
end w357961.w859841

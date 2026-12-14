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
  simpa [Real.norm_eq_abs, sq_abs] using (w292617 x).integrable_sq

theorem w891747 (A : ℝ≥0) (x : w560912 L) : dist x (x.v311397 A) ^ 2 = ∫ a, w336717 A a ∂x.v008408 := by
  simpa [w336717, Real.norm_eq_abs] using w560912.w387374 A x

theorem w053346 {φ : ℝ → ℝ} (h : w143928 φ) (x : w560912 L) : (comp φ h x).v008408 = x.v008408.map φ := by
  have hφ : Measurable φ := h.mono.measurable
  simp only [w560912.v008408]
  rw [w658064 φ φ h h x x, Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map hφ measurable_fst]
  rfl

theorem w767555 {φ : ℝ → ℝ} (h : w143928 φ) {K : ℝ≥0} (hK : ∀ a, |φ a| ≤ K * (1 + |a|))
    (A : ℝ≥0) (x : w560912 L) :
    dist (comp φ h x) ((comp φ h x).v311397 (K * (1 + A))) ≤ K * dist x (x.v311397 A) := by
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, w891747, w891747, w053346, ← integral_const_mul,
    integral_map h.mono.measurable.aemeasurable (w645517 _).aestronglyMeasurable]
  refine integral_mono_of_nonneg (ae_of_all _ fun a => by simp only [w336717]; positivity)
    ((w935884 (w519821 x) A).const_mul _) (ae_of_all _ fun a => ?_)
  simp only [w336717, Real.norm_eq_abs, ← mul_pow]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
  push_cast
  nlinarith [hK a, mul_le_mul_of_nonneg_left (le_max_left (|a| - A) 0) K.coe_nonneg]

theorem w756584 {x : w560912 L} {R : ℝ} (h₁ : const (-R) ≤ x) (h₂ : x ≤ const R) : v804745 x R :=
  w075250.2 ⟨h₁, h₂⟩

theorem w953733 {x y : w560912 L} {R R' : ℝ} (hx : v804745 x R) (hy : v804745 y R') :
    v804745 (x ⊞₂ y) (R + R') := by
  obtain ⟨hx₁, hx₂⟩ := w075250.1 hx
  obtain ⟨hy₁, hy₂⟩ := w075250.1 hy
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · refine top_unique ((le_of_eq ?_).trans (w570544 (L := L) hx₁ hy₁ a))
    rw [w618397, w328518, w747297 (by linarith)]
  · refine le_bot_iff.1 ((w570544 (L := L) hx₂ hy₂ a).trans (le_of_eq ?_))
    rw [w618397, w328518, w185575 (by linarith)]

end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, w694147 (L i)] {x y : ∀ i, w560912 (L i)}

def w307669 (𝒰 : Ultrafilter I) (x : ∀ i, w560912 (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).v311397 A) ≤ ε

namespace w307669

theorem w990939 {R : ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), v804745 (x i) R) : w307669 𝒰 x := by
  intro ε hε
  refine ⟨R.toNNReal, h.mono fun i hi => ?_⟩
  rw [(hi.mono (Real.le_coe_toNNReal R)).w630759, dist_self]
  exact hε.le

theorem v886026 (h : ∀ ε > 0, ∃ y, w307669 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) :
    w307669 𝒰 x := by
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := h (ε / 3) (by positivity)
  obtain ⟨A, hA⟩ := hy (ε / 3) (by positivity)
  refine ⟨A, (hxy.and hA).mono fun i ⟨h₁, h₂⟩ => ?_⟩
  have h₃ : dist ((y i).v311397 A) ((x i).v311397 A) ≤ dist (x i) (y i) := by
    simpa [dist_comm] using (w743507 (L := L i) A).dist_le_mul (y i) (x i)
  linarith [dist_triangle4 (x i) (y i) ((y i).v311397 A) ((x i).v311397 A)]

theorem congr (hx : w307669 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : w307669 𝒰 y := by
  intro ε hε
  obtain ⟨A, hA⟩ := hx ε hε
  exact ⟨A, (hA.and h).mono fun i ⟨h₁, h₂⟩ => h₂ ▸ h₁⟩

theorem w575245 {L' : I → Type u} [∀ i, w694147 (L' i)] {x' : ∀ i, w560912 (L' i)} (hx : w307669 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).v008408 = (x i).v008408) : w307669 𝒰 x' := by
  intro ε hε
  obtain ⟨A, hA⟩ := hx ε hε
  refine ⟨A, (hA.and h).mono fun i ⟨h₁, h₂⟩ => Eq.trans_le ?_ h₁⟩
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, w891747, w891747, h₂]

theorem w439627 {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).v008408 = μ) : w307669 𝒰 x := by
  obtain ⟨i₀, hi₀⟩ := h.exists
  have hc : w307669 𝒰 (L := fun _ => L i₀) fun _ => x i₀ := by
    intro ε hε
    obtain ⟨n, hn⟩ := ((tendsto_order.1 (w829514 (x i₀))).2 ε hε).exists
    exact ⟨n, Eventually.of_forall fun _ => by simpa using hn.le⟩
  exact w575245 hc (h.mono fun i hi => hi.trans hi₀.symm)

theorem w181075 {ι : Type*} (s : Finset ι) {z : ι → ∀ i, w560912 (L i)}
    (h : ∀ k ∈ s, w307669 𝒰 (z k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ s, dist (z k i) ((z k i).v311397 A) ≤ ε := by
  choose! A hA using fun k hk => h k hk (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun k hk => (hA k hk).mono fun i hi => ?_⟩
  linarith [w296011 (z k i) (Finset.le_sup (f := A) hk)]

theorem v908891 (hx : w307669 𝒰 x) (hy : w307669 𝒰 y) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I),
    dist (x i) ((x i).v311397 A) ≤ ε ∧ dist (y i) ((y i).v311397 A) ≤ ε := by
  obtain ⟨A, hA⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨B, hB⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨max A B, (hA.and hB).mono fun i ⟨h₁, h₂⟩ => ⟨?_, ?_⟩⟩
  · linarith [w296011 (x i) (le_max_left A B)]
  · linarith [w296011 (y i) (le_max_right A B)]

theorem comp (hx : w307669 𝒰 x) {φ : ℝ → ℝ} (h : w143928 φ) : w307669 𝒰 fun i => (x i).comp φ h := by
  obtain ⟨C, hC⟩ := h.w127987
  set K : ℝ≥0 := C.toNNReal
  have hK : ∀ a, |φ a| ≤ K * (1 + |a|) := fun a =>
    (hC a).trans (by gcongr; exact Real.le_coe_toNNReal C)
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (K + 1)) (by positivity)
  refine ⟨K * (1 + A), hA.mono fun i hi => (w767555 h hK A (x i)).trans ?_⟩
  have hq : ε / (K + 1) * (K + 1) = ε := div_mul_cancel₀ ε (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hi K.coe_nonneg,
    div_nonneg hε.le (by positivity : (0 : ℝ) ≤ K + 1)]

theorem box (hx : w307669 𝒰 x) (hy : w307669 𝒰 y) : w307669 𝒰 fun i => x i ⊞₂ y i := by
  refine v886026 fun ε hε => ?_
  obtain ⟨A, hA⟩ := v908891 hx hy (half_pos hε)
  refine ⟨fun i => (x i).v311397 A ⊞₂ (y i).v311397 A,
    w990939 (R := A + A) (Eventually.of_forall fun i =>
      w953733 (w750666 _ _) (w750666 _ _)),
    hA.mono fun i ⟨h₁, h₂⟩ => (w933315 _ _ _ _).trans (by linarith)⟩

end w307669
end w357961.w859841

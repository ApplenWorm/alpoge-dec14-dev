import P.M17190

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace w439130.w705092.v262492
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma w066974 {W : w166840 X n} {A : Set (X → ℂ)} (hA : ∀ f ∈ A, W.w750543 f ∧ ∀ x ∉ W.Ω, f x = 0)
    {f : X → ℂ} (hf : f ∈ Submodule.span ℂ A) : W.w750543 f ∧ ∀ x ∉ W.Ω, f x = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact hA g hg
  | zero => exact ⟨fun O σ _ => differentiableOn_const (0 : ℂ), fun _ _ => rfl⟩
  | add g g' _ _ hg hg' =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx, hg'.2 x hx]⟩
    exact (hg.1 O σ hσ).add (hg'.1 O σ hσ)
  | smul c g _ hg =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx]⟩
    exact (hg.1 O σ hσ).const_smul c

private lemma w163694 {W : w166840 X n} {φ β ψ : X → ℝ} {h f : X → ℂ} (k : ℕ)
    (hψ : ∀ x, ψ x = φ x + k * β x) (hh : h ∈ W.v832321 β) (hf : f ∈ W.v179057 φ) :
    (fun x => h x ^ k) * f ∈ W.v179057 ψ := by
  obtain ⟨w938110, w579418, C, hC⟩ := hh
  obtain ⟨w056795, w386288, w035823⟩ := hf
  refine ⟨fun O σ hσ => ?_, fun x hx => by simp [w386288 x hx], ?_⟩
  · exact ((w938110 O σ hσ).pow k).mul (w056795 O σ hσ)
  set C₀ := max C 0
  have key : ∀ x ∈ W.Ω, ‖((fun x => h x ^ k) * f) x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)) ≤
      ENNReal.ofReal (C₀ ^ k) * (‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) := by
    intro x hx
    have hb : ‖h x‖ ^ 2 ≤ C₀ * Real.exp (β x) :=
      (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have hC₀ : 0 ≤ C₀ := le_max_right _ _
    simp only [Pi.mul_apply, hψ, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (pow_nonneg hC₀ _)]
    apply ENNReal.ofReal_le_ofReal
    have e1 : Real.exp (-(φ x + k * β x)) * Real.exp (β x) ^ k = Real.exp (-φ x) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    have w462571 : (‖h x‖ ^ 2) ^ k ≤ (C₀ * Real.exp (β x)) ^ k := pow_le_pow_left₀ (sq_nonneg _) hb k
    calc ‖h x ^ k * f x‖ ^ 2 * Real.exp (-(φ x + k * β x))
        = (‖h x‖ ^ 2) ^ k * (‖f x‖ ^ 2 * Real.exp (-(φ x + k * β x))) := by
          rw [norm_mul, norm_pow]; ring
      _ ≤ (C₀ * Real.exp (β x)) ^ k * (‖f x‖ ^ 2 * Real.exp (-(φ x + k * β x))) :=
          mul_le_mul_of_nonneg_right w462571 (by positivity)
      _ = C₀ ^ k * (‖f x‖ ^ 2 * (Real.exp (-(φ x + k * β x)) * Real.exp (β x) ^ k)) := by ring
      _ = C₀ ^ k * (‖f x‖ ^ 2 * Real.exp (-φ x)) := by rw [e1]
  calc W.v296260 (fun x => ‖((fun x => h x ^ k) * f) x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)))
      ≤ W.v296260 (fun x => ENNReal.ofReal (C₀ ^ k) * (‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)))) := by
        refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => key x x.2.1
    _ = ENNReal.ofReal (C₀ ^ k) * W.v296260 (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) := by
        simp only [w166840.v296260, ENNReal.tsum_mul_left]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top w035823

private lemma w998367 (w793227 : w742713) {W : w166840 X n} (hW : W.w169128) {φ β ψ : X → ℝ}
    {h : X → ℂ} (k : ℕ) (hψ : ∀ x, ψ x = φ x + k * β x) (hh : h ∈ W.v832321 β)
    (w692779 : W.Ω ⊆ closure {x ∈ W.Ω | h x ≠ 0}) (hfin : Module.Finite ℂ (Submodule.span ℂ (W.v179057 ψ))) :
    dim (W.v179057 φ) ≤ dim (W.v179057 ψ) := by
  have w727006 := w793227 n X W hW
  set M : (X → ℂ) →ₗ[ℂ] (X → ℂ) := LinearMap.mulLeft ℂ (fun x => h x ^ k)
  have w428092 : (Submodule.span ℂ (W.v179057 φ)).map M ≤ Submodule.span ℂ (W.v179057 ψ) := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨f, hf, rfl⟩
    exact w163694 k hψ hh hf
  let L : Submodule.span ℂ (W.v179057 φ) →ₗ[ℂ] Submodule.span ℂ (W.v179057 ψ) :=
    (M.comp (Submodule.span ℂ (W.v179057 φ)).subtype).codRestrict _ fun f => w428092 (Submodule.mem_map_of_mem f.2)
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, hf⟩ w620509
    have hMf : ∀ x, h x ^ k * f x = 0 := fun x => congrFun (congrArg Subtype.val w620509) x
    obtain ⟨w056795, w386288⟩ := w066974 (fun g hg => ⟨hg.1, hg.2.1⟩) hf
    have hcont := w727006.2.2.2.2.2.1 f w056795
    have heq : EqOn f 0 W.Ω := by
      refine EqOn.of_subset_closure (s := {x ∈ W.Ω | h x ≠ 0}) ?_ hcont continuousOn_const
        (fun x hx => hx.1) w692779
      intro x hx
      simpa [hx.2] using hMf x
    ext x
    by_cases hx : x ∈ W.Ω
    · exact heq hx
    · exact w386288 x hx
  exact LinearMap.finrank_le_finrank_of_injective hinj

private lemma w023959 {X' : Type} [TopologicalSpace X'] {π : X' → X} {s D : Set X}
    (hπ : IsCoveringMapOn π s) (hD : s ⊆ closure D) : π ⁻¹' s ⊆ closure (π ⁻¹' D) := by
  intro z hz
  obtain ⟨e, w629826, rfl⟩ := hπ.isLocalHomeomorphOn z hz
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨_, ⟨z', w861172, rfl⟩, w315020⟩ := mem_closure_iff_nhds.mp (hD hz) _ (e.image_mem_nhds w629826 ht)
  exact ⟨z', w861172, w315020⟩

theorem w920514 : w975597 := by
  intro l n X X' _ _ U π d φ β h k hU hcov hφ hβ hh h0
  have w217862 : U.w169128 := hU.1
  have cover := l.cover n X X' U π d w217862 hcov
  have w123776 : U.w021741 (φ + (k : ℝ) • β) := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hβ)
  obtain ⟨x₀, hx₀⟩ : ∃ x, h x ≠ 0 := Function.ne_iff.mp h0
  have w123348 : x₀ ∈ U.Ω := by
    by_contra hx
    exact hx₀ (hh.2.1 x₀ hx)
  have w692779 : U.Ω ⊆ closure {x ∈ U.Ω | h x ≠ 0} :=
    ((l.w793227 n X U w217862).2.2.2.2.2.2.1 hU.2.isPreconnected h hh.1 ⟨x₀, w123348, hx₀⟩).1
  refine ⟨w998367 l.w793227 w217862 k (fun _ => rfl) hh w692779
    (l.w329465 n X U w217862 |>.2 _ w123776).1, ?_⟩
  have w852274 : h ∘ π ∈ (U.pull π).v832321 (β ∘ π) := by
    obtain ⟨w938110, w579418, C, hC⟩ := hh
    exact ⟨cover.2.2.1 h w938110, fun z hz => w579418 (π z) hz, C, fun z hz => hC (π z) hz⟩
  have w688470 : (U.pull π).Ω ⊆ closure {z ∈ (U.pull π).Ω | (h ∘ π) z ≠ 0} := by
    exact w023959 hcov.1 w692779
  exact w998367 l.w793227 cover.1 k (fun _ => rfl) w852274 w688470
    (l.w329465 n X' (U.pull π) cover.1 |>.2 _ (cover.2.2.2.2.2.1 _ w123776)).1

end w439130.w705092.v262492

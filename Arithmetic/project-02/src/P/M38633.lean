module

public import P.M69628
import P.M19465

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380
open w322504 v747052

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace w342987
variable (S : w342987 dep)
theorem w064603 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.X.v129527 S.P ≤ S.w824822 z T θ ∧ S.w824822 z T θ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.w298902⟩
theorem w761950 (ω : ι → ℝ≥0) (γ : ℝ) : S.X.v129527 S.P ≤ S.w257974 ω γ ∧ S.w257974 ω γ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.w298902⟩
theorem w060536 {t C₀} (h : S.v893965 t C₀) (φ : w846893.v129527 (w646443 S.p) dep) {Z : S.Ω.Sub Unit} (w512847 : S.X.v129527 S.P ≤ Z)
    (hφ : (S.v382616 t).v945542 (S.h.ϱ φ) ≤ S.m.lift Z) :
    (S.v382616 t).v345744 (S.h.bas.equivFun (S.h.π S.P.N φ)) ≤ S.w626286 t Z := by
  set v := S.h.bas.equivFun (S.h.π S.P.N φ)
  have w118672 : S.h.π S.P.N (∑ a, v a • MvPolynomial.monomial a.1 1) = S.h.π S.P.N φ := by
    simp only [map_sum, map_smul, ← S.h.w378108]
    exact S.h.bas.sum_equivFun _
  have w278090 : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ w602720.w995028 S t (S.m.lift (S.X.v129527 S.P)) := by
    refine w602720.w014731 h ((S.h.dist.ker _ S.w314989).le ?_)
    rw [LinearMap.mem_ker, map_sub, w118672, sub_self]
  have w860195 : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ w602720.w995028 S t (S.m.lift Z) := le_trans w278090 (S.m.mono w512847)
  exact w602720.w185997 (((w602720.w995028 S t (S.m.lift Z)).sub_mem_iff_right hφ).1 w860195)
private theorem w363166 {t C₀} (h : S.v893965 t C₀) {U : Submodule (w646443 S.p) (w846893.v129527 (w646443 S.p) dep)}
    {Z : S.Ω.Sub Unit} (w512847 : S.X.v129527 S.P ≤ Z) (hU : U ≤ w602720.w995028 S t (S.m.lift Z)) :
    S.v804134 t (U.map (S.h.π S.P.N)) ≤ S.w626286 t Z := by
  refine w599750.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.w060536 h φ w512847 (hU hφ)
theorem w752206 {t C₀} (h : S.v893965 t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.v804134 t (S.w421557 z T (θ - 3 * Fintype.card (w846893.v973332 dep) * S.P.Δ)) ≤ S.w626286 t (S.w824822 z T θ) := by
  rw [w421557, ← S.h.dist.w905348 _ S.w314989]
  exact S.w363166 h (S.w064603 z T θ).1 (w602720.w444316 h z T θ)
theorem w894821 {t C₀} (h : S.v893965 t C₀) (ω : ι → ℝ≥0) (γ : ℝ) : S.v804134 t (S.w694382 ω γ) ≤ S.w626286 t (S.w257974 ω γ) := by
  rw [w694382, ← S.h.dist.w278090 _ S.w314989 _ fun l => (ω l).coe_nonneg]
  exact S.w363166 h (S.w761950 ω γ).1 (w602720.w401075 h ω γ)
theorem w598321 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : w553964 (S.w824822 z T θ) - w553964 (S.X.v129527 S.P) ≤ (w733344 (w957165 dep) S.κ).real
    (S.P.w040854 (w799124 (fun β => w344779 (v834982 dep T) β) (θ + Fintype.card (w846893.v973332 dep) * S.P.Δ) S.P.N)) :=
  w602720.w467218 S.X S.P (by linarith [S.w360961]) _ _ θ
theorem w718334 (ω : ι → ℝ≥0) (γ : ℝ) : w553964 (S.w257974 ω γ) - w553964 (S.X.v129527 S.P) ≤
    S.X.w702372 S.P - (w733344 (w957165 dep) S.κ).real (S.P.w040854 (w799124 (fun β => ω β.1.1) (γ - 1) S.P.N)) :=
  w602720.w832843 S.X S.P _ γ
end w342987
theorem w071309 (dep : ι → ℕ) (C₀ : ℝ) : w874003 dep fun S C => ∀ t, S.v893965 t C₀ → ∀ z T θ, (v834982 dep T).Nonempty →
    w919496.v560712 (S.w626286 t (S.w824822 z T θ)) (S.v804134 t (S.w421557 z T θ)) ≤ C * S.P.ε * S.X.w702372 S.P := by
  obtain ⟨C₁, ε₀, hC₁, hε₀, w626286⟩ := w843673 dep C₀
  obtain ⟨C₂, hC₂, w721853⟩ := w602720.w822113 dep
  obtain ⟨C₃, w512983, count⟩ := w602720.w704530 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (w846893.v973332 dep) + C₂ + C₃ + 4 * |C₀|, ε₀, by positivity, hε₀,
    fun S hε t h z T θ hT => ?_⟩
  have hτ := w602720.w430413 hT
  have wide : (Fintype.card (w846893.v973332 dep) : ℝ) * 1 ≤ Fintype.card (w846893.v973332 dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.w360961]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (w846893.v973332 dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (w846893.v973332 dep) * S.P.Δ with w425588
  have below := S.w752206 h z T θ
  have w650123 := w602720.w172157 S t (w602720.w896499 S z T (show θ' ≤ θ by linarith))
  have w881442 := w919496.w654087 (S.w626286 t (S.w824822 z T θ)) (S.v804134 t (S.w421557 z T θ')) (S.v804134 t (S.w421557 z T θ))
  rw [w919496.w640794 _ (S.v804134 t (S.w421557 z T θ')), w919496.w217093 below, w919496.w217093 w650123] at w881442
  simp only [w230914, w602720.w357344, w602720.w338527] at w881442
  have len := (abs_le.1 (w626286 S hε t h _ (S.w064603 z T θ).1 (S.w064603 z T θ).2)).2
  have w185648 := S.w598321 z T θ
  have flat := (abs_le.1 (w602720.w100459 S (fun β => w344779 (v834982 dep T) β) (θ + Fintype.card (w846893.v973332 dep) * S.P.Δ))).2
  have cut := (w602720.w433690 S _ (c := θ + Fintype.card (w846893.v973332 dep) * S.P.Δ) (N₁ := S.P.N) (by linarith)
    (by linarith)).trans (w721853 S _ θ' hτ)
  have low := w602720.w641486 h hτ θ'
  have high := count S t h _ θ θ' hτ (by linarith)
  linarith
theorem w780895 (dep : ι → ℕ) (C₀ : ℝ) : w874003 dep fun S C => ∀ t, S.v893965 t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : w846893.v973332 dep, 1 / 2 ≤ ω β.1.1) →
    w919496.v560712 (S.w626286 t (S.w257974 ω γ)) (S.v804134 t (S.w694382 ω γ)) ≤ C * S.P.ε * S.X.w702372 S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, w626286⟩ := w843673 dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, all⟩ := v333875 dep C₀
  obtain ⟨C₃, w512983, count⟩ := w602720.w704530 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (w846893.v973332 dep) + C₂ + C₃, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂,
    fun S hε t h ω γ hω w755921 => ?_⟩
  have hτ : w602720.w654877 fun β : w846893.v973332 dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, w755921.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (w846893.v973332 dep) : ℝ) * 1 ≤ Fintype.card (w846893.v973332 dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.w360961]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (w846893.v973332 dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨w755921.choose⟩)
  rw [w919496.w640794, w919496.w217093 (S.w894821 h ω γ), w230914, w230914, w602720.w357344]
  have len := (abs_le.1 (w626286 S (hε.trans (min_le_left _ _)) t h _ (S.w761950 ω γ).1 (S.w761950 ω γ).2)).2
  have w185648 := S.w718334 ω γ
  have flat := (abs_le.1 (w602720.w100459 S (fun β => ω β.1.1) (γ - 1))).1
  have w012600 := (abs_le.1 (all S (hε.trans (min_le_right _ _)) t h)).1
  have dim := mul_le_mul_of_nonneg_right (w602720.w445104 S ω γ) (w694147.w919790 (S.v382616 t))
  have high := count S t h _ γ (γ - 1) hτ (by linarith)
  rw [w230914] at dim
  linarith

end w357961.w560388.w779380

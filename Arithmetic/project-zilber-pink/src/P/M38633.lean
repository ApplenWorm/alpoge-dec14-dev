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
theorem w064603 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.X.v129527 S.P ≤ S.w824822 z T θ ∧ S.w824822 z T θ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.w298902⟩
theorem w761950 (ω : ι → ℝ≥0) (γ : ℝ) : S.X.v129527 S.P ≤ S.w257974 ω γ ∧ S.w257974 ω γ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.w298902⟩
theorem w060536 {t C₀} (h : S.v893965 t C₀) (φ : w846893.v129527 (w646443 S.p) dep)
    {Z : S.Ω.Sub Unit} (w512847 : S.X.v129527 S.P ≤ Z)
    (hφ : (S.v382616 t).v945542 (S.h.ϱ φ) ≤ S.m.lift Z) :
    (S.v382616 t).v345744 (S.h.bas.equivFun (S.h.π S.P.N φ)) ≤ S.w626286 t Z := by
  have hk : φ - ∑ a, S.h.bas.equivFun (S.h.π S.P.N φ) a • MvPolynomial.monomial a.1 1 ∈
      LinearMap.ker (S.h.π S.P.N) := by
    simp only [LinearMap.mem_ker, map_sub, map_sum, map_smul, ← S.h.w378108,
      S.h.bas.sum_equivFun, sub_self]
  rw [S.h.dist.ker _ S.w314989] at hk
  exact w602720.w185997 ((Submodule.sub_mem_iff_right _
    (show φ ∈ w602720.w995028 S t (S.m.lift Z) from hφ)).1
    ((show (S.v382616 t).v945542 (S.h.ϱ _) ≤ _ from w602720.w014731 h hk).trans
      (S.m.mono w512847)))
private theorem w363166 {t C₀} (h : S.v893965 t C₀)
    {U : Submodule (w646443 S.p) (w846893.v129527 (w646443 S.p) dep)}
    {Z : S.Ω.Sub Unit} (w512847 : S.X.v129527 S.P ≤ Z) (hU : U ≤ w602720.w995028 S t (S.m.lift Z)) :
    S.v804134 t (U.map (S.h.π S.P.N)) ≤ S.w626286 t Z :=
  w599750.2 <| by rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩; exact S.w060536 h φ w512847 (hU hφ)
theorem w752206 {t C₀} (h : S.v893965 t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.v804134 t (S.w421557 z T (θ - 3 * Fintype.card (w846893.v973332 dep) * S.P.Δ)) ≤
      S.w626286 t (S.w824822 z T θ) := by
  rw [w342987.w421557, ← S.h.dist.w905348 _ S.w314989]
  exact S.w363166 h (S.w064603 z T θ).1 (w602720.w444316 h z T θ)
theorem w894821 {t C₀} (h : S.v893965 t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    S.v804134 t (S.w694382 ω γ) ≤ S.w626286 t (S.w257974 ω γ) := by
  rw [w342987.w694382, ← S.h.dist.w278090 _ S.w314989 (fun l => ω l) fun l => (ω l).coe_nonneg]
  exact S.w363166 h (S.w761950 ω γ).1 (w602720.w401075 h ω γ)
theorem w598321 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    w553964 (S.w824822 z T θ) - w553964 (S.X.v129527 S.P) ≤ (w733344 (w957165 dep) S.κ).real
      (S.P.w040854 (w799124 (fun β => w344779 (v834982 dep T) β)
        (θ + Fintype.card (w846893.v973332 dep) * S.P.Δ) S.P.N)) :=
  w602720.w467218 S.X S.P (by linarith [S.w360961]) (fun β => z β.1.1) (v834982 dep T) θ
theorem w718334 (ω : ι → ℝ≥0) (γ : ℝ) : w553964 (S.w257974 ω γ) - w553964 (S.X.v129527 S.P) ≤
    S.X.w702372 S.P - (w733344 (w957165 dep) S.κ).real (S.P.w040854 (w799124 (fun β => ω β.1.1) (γ - 1) S.P.N)) :=
  w602720.w832843 S.X S.P (fun β => ω β.1.1) γ
end w342987
theorem w071309 (dep : ι → ℕ) (C₀ : ℝ) : w874003 dep fun S C => ∀ t, S.v893965 t C₀ → ∀ z T θ,
    (v834982 dep T).Nonempty →
    w919496.v560712 (S.w626286 t (S.w824822 z T θ)) (S.v804134 t (S.w421557 z T θ)) ≤ C * S.P.ε * S.X.w702372 S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, hc⟩ := w843673 dep C₀
  obtain ⟨C₂, hC₂, w721853⟩ := w602720.w822113 dep
  obtain ⟨C₃, w512983, count⟩ := w602720.w704530 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (w846893.v973332 dep) + C₂ + C₃ + 4 * |C₀|, ε₁, by positivity,
    hε₁, fun S hS t ht z T θ hT => ?_⟩
  have h0 := Nat.cast_nonneg (α := ℝ) (Fintype.card (w846893.v973332 dep))
  have hb := le_mul_of_one_le_right h0 (show 1 ≤ S.P.Δ by linarith [S.w360961])
  have wt := w602720.w430413 hT
  obtain ⟨θ', w425588⟩ : ∃ θ', θ' = θ - 3 * Fintype.card (w846893.v973332 dep) * S.P.Δ := ⟨_, rfl⟩
  have low := S.w752206 ht z T θ
  rw [← w425588] at low
  have e1 := w217093 low
  have e2 := (w919496.w640794 _ _).trans (w217093 (w602720.w172157 S t
    (w602720.w896499 S z T (show θ' ≤ θ by linarith))))
  rw [w602720.w357344, w602720.w338527] at e1
  rw [w602720.w357344, w602720.w357344, w602720.w338527,
    w602720.w338527] at e2
  have m : w602720.w830936 S (fun β => w344779 (v834982 dep T) β)
      (θ + Fintype.card (w846893.v973332 dep) * S.P.Δ) S.P.N ≤ _ :=
    (w602720.w433690 S _ (by linarith) (by linarith)).trans (w721853 S _ θ' wt)
  linarith [w919496.w654087 (S.w626286 t (S.w824822 z T θ)) (S.v804134 t (S.w421557 z T θ'))
      (S.v804134 t (S.w421557 z T θ)),
    abs_le.1 (hc S hS t ht _ (S.w064603 z T θ).1 (S.w064603 z T θ).2), S.w598321 z T θ,
    abs_le.1 (w602720.w100459 S (fun β => w344779 (v834982 dep T) β)
      (θ + Fintype.card (w846893.v973332 dep) * S.P.Δ)),
    w602720.w641486 ht wt θ', count S t ht _ θ θ' wt (by linarith)]
theorem w780895 (dep : ι → ℕ) (C₀ : ℝ) : w874003 dep fun S C => ∀ t, S.v893965 t C₀ →
    ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : w846893.v973332 dep, 1 / 2 ≤ ω β.1.1) →
    w919496.v560712 (S.w626286 t (S.w257974 ω γ)) (S.v804134 t (S.w694382 ω γ)) ≤ C * S.P.ε * S.X.w702372 S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, hc⟩ := w843673 dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, tot⟩ := v333875 dep C₀
  obtain ⟨C₃, w512983, count⟩ := w602720.w704530 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (w846893.v973332 dep) + C₂ + C₃, min ε₁ ε₂, by positivity,
    lt_min hε₁ hε₂, fun S hS t ht ω γ hω hβ => ?_⟩
  obtain ⟨β, hβ⟩ := hβ
  have h1 : (1 : ℝ) ≤ Fintype.card (w846893.v973332 dep) :=
    Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨β⟩)
  have hb := le_mul_of_one_le_right (zero_le_one.trans h1) (show 1 ≤ S.P.Δ by linarith [S.w360961])
  have wt : w602720.w654877 fun β : w846893.v973332 dep => (ω β.1.1 : ℝ) :=
    ⟨fun _ => ⟨(ω _).coe_nonneg, by exact_mod_cast hω _⟩, β, by exact_mod_cast hβ⟩
  rw [w217093 (S.w894821 ht ω γ), w602720.w357344]
  linarith [abs_le.1 (hc S (hS.trans (min_le_left ..)) t ht _ (S.w761950 ω γ).1
      (S.w761950 ω γ).2), S.w718334 ω γ,
    abs_le.1 (w602720.w100459 S (fun β => ω β.1.1) (γ - 1)),
    abs_le.1 (tot S (hS.trans (min_le_right ..)) t ht), count S t ht _ γ (γ - 1) wt (by linarith),
    mul_le_mul_of_nonneg_right (w602720.w445104 S ω γ) (w847496 (S.v382616 t))]

end w357961.w560388.w779380

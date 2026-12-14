module

public import P.M97387
import P.M17862
import P.M68071

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w920300.w379801
open w357961 w903466 v767560 w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {c : v916385 h.toExt} {p : v921748 L}
  (S : w379801 h c p)

theorem w136935 (g : w354531 v642603) (y : h.W.M.F) : S.v040221 (g • y) = g • S.v040221 y := by
  apply w560912.ext; funext a
  show (S.res.w420401 (h.W.v481252 g y)).step a = (S.w399316.w392085 g (S.res.w420401 y)).step a
  simp only [w507421.w420401, w560912.w040377, w058570.w372066, w322504.w696799.w120855]
  exact S.w009409 g _

theorem w305464 (g : w354531 v642603) (y : h.W.M.F) (hy : (Set.range y.step).Finite) :
    S.v485645.w893878 (h.W.v481252 g y) = S.w167406.w640331 g (S.v485645.w893878 y) := by
  have w495259 : (Set.range (h.W.v481252 g y).step).Finite := by
    have e : Set.range (h.W.v481252 g y).step = (fun U => (h.W.act.hom g).app Unit U) '' Set.range y.step := by
      ext U; simp [h.W.w372066]
    rw [e]; exact hy.image _
  have hu := S.v485645.w255624 y hy
  have hw := S.v485645.w255624 _ w495259
  have w420738 : ∀ (U : h.W.M.Sub Unit) (β : ℝ), S.w683382.T.w857491 β (S.w683382.w199037 U) ∈ S.w683382.T.C Unit :=
    fun U β => S.w683382.T.w647272 β _ (S.w683382.w087250 U).1.1
  have key : ∀ β : ℝ, S.w683382.T.w857491 (-β) (S.w683382.w199037 ((h.W.v481252 g y).step β)) =
      S.w167406.app g (S.w683382.T.w857491 (-β) (S.w683382.w199037 (y.step β))) := by
    intro β
    rw [h.W.w372066, ← S.w774904 g]
    exact (S.w167406.w857491 g (-β) _ (S.w683382.w087250 _).1.1).symm
  set u := (S.v485645.w893878 y).pt.1 with w428303
  set w := (S.v485645.w893878 (h.W.v481252 g y)).pt.1 with w032782
  have w259060 : u ∈ S.w683382.T.C Unit := S.w683382.T.w455080 Unit (S.v485645.w893878 y).pt.2
  have w901389 : w ∈ S.w683382.T.C Unit := S.w683382.T.w455080 Unit (S.v485645.w893878 (h.W.v481252 g y)).pt.2
  have w399561 : w ≤ S.w167406.app g u := by
    refine hw.2 ?_
    rintro _ ⟨β, rfl⟩
    show S.w683382.T.w857491 (-β) (S.w683382.w199037 ((h.W.v481252 g y).step β)) ≤ _
    rw [key, S.w167406.v171196 g (w420738 _ _) w259060]
    exact hu.1 ⟨β, rfl⟩
  have w879885 : S.w167406.app g⁻¹ w ∈ S.w683382.T.C Unit := S.w167406.mem g⁻¹ _ w901389
  have w400025 : S.w167406.app g u ≤ w := by
    have e := S.w167406.v886177 g w901389
    have : u ≤ S.w167406.app g⁻¹ w := by
      refine hu.2 ?_
      rintro _ ⟨β, rfl⟩
      show S.w683382.T.w857491 (-β) (S.w683382.w199037 (y.step β)) ≤ _
      rw [← S.w167406.v171196 g (w420738 _ _) w879885, e, ← key]
      exact hw.1 ⟨β, rfl⟩
    rw [← e]
    exact (S.w167406.v171196 g w259060 w879885).2 this
  exact v887503.ext (Subtype.ext (le_antisymm w399561 w400025))

theorem w330228 (g : w354531 v642603) (y : h.W.M.F) (n : S.X) :
    S.v485645.v885041 (h.W.v481252 g y) = S.w167406.w640331 g (S.v485645.v885041 y) ∧
      S.v485645.b (h.W.v481252 g y) (S.w167406.w640331 g n) = S.v485645.b y n := by
  refine S.v485645.w635701 (S.w167406.w640331 g) (S.w167406.w733720 g) (h.W.v481252 g)
    (h.W.w342734 g).continuous (fun ξ y => h.W.w527087 g ξ y) (fun y => ?_)
    (fun y hy => w305464 S g y hy) y n
  show h.W.v481252 g (y.v933416 (-y.v463997)) = (h.W.v481252 g y).v933416 (-(h.W.v481252 g y).v463997)
  rw [h.W.w136304, h.W.w882102]

theorem w275783 (g : w354531 v642603) (y : h.W.M.F) : S.v885041 (g • y) = g • S.v885041 y :=
  (w330228 S g y v887503.o).1

theorem w115964 (g : w354531 v642603) (y : h.W.M.F) (n : S.X) : S.b (g • y) (g • n) = S.b y n :=
  (w330228 S g y n).2

theorem w844759 (y z : h.W.M.F) (s : ℝ≥0) :
    S.b y (S.v885041 (s • z)) ≤ s * w530770 (S.v040221 y).w219048 (S.v040221 z).w219048 + 2 * w225675 y.w219048 :=
  w883580.Field.v640539.w337537 S.res y z s

theorem w717169 {Γ : Type} (g : w354531 v642603) {Z : w131897 → Γ} (w512847 : Loc Z) : S.w664428 (w205776 g Z) = g • S.w664428 Z := by
  show S.v040221 (w851296 h.W (w205776 g Z)) = g • S.v040221 (w851296 h.W Z)
  rw [← w700113 g w512847, w136935]

theorem _root_.w920300.Indep.mono {𝒢 𝒢' : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ γ' : ℝ} (hS : Indep S 𝒢 A ρ γ)
    (h𝒢 : 𝒢' ⊆ 𝒢) (hγ : γ ≤ γ') : Indep S 𝒢' A ρ γ' := by
  have hA : (A : ℝ) * γ ≤ A * γ' := mul_le_mul_of_nonneg_left hγ A.2
  refine ⟨fun y u hm => hS.size y u (h𝒢 hm), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y u hm z hz hap m hm0 w424745
    linarith [hS.sup y u (h𝒢 hm) z hz hap m hm0 w424745]
  · intro y u hm z hz hap o ho hR
    linarith [hS.w775305 y u (h𝒢 hm) z hz hap o ho hR]
  · intro y u hm z w hz hw hap
    exact (hS.w341588 y u (h𝒢 hm) z w hz hw hap).trans hA
  · intro y u hm z w hz hw hap
    exact (hS.drop y u (h𝒢 hm) z w hz hw hap).trans hA
  · intro y u hm z w hz hw hap
    linarith [hS.sub y u (h𝒢 hm) z w hz hw hap]
  · intro y u hm z w hz hw hap o ho hR
    linarith [hS.strip y u (h𝒢 hm) z w hz hw hap o ho hR]

end w920300.w379801

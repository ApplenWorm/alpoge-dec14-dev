module

public import P.M09897
public import P.M48901
import P.M00811
import P.M59130

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {a₂ : w696799 (w921064 p) N}
open v287062
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem w395794 (O : v011500 K (w921064 p)) {ι : Type} (𝒢 : ι → v287062 O.a)
    (h : ∀ i k, v874542 (𝒢 i) (𝒢 k)) :
    ∃ (O₁ w848696 : v011500 K (w921064 p)) (d : w202324 O.a O₁.a) (j : w024512 w848696.a O₁.a) (w862875 : ι → v287062 w848696.a),
      v088131 w848696.a ∧ ∀ i, d.w891620 (𝒢 i) ((w862875 i).w386463 j) := by
  obtain ⟨O₁, d, w990904, min⟩ := w299846 O (fun i => (𝒢 i).f 0) (fun i => (𝒢 i).h 0) fun i => (𝒢 i).w224517
  let w080890 : ι → v287062 O₁.a := fun i => (𝒢 i).map d (w990904 i)
  have h₁ : ∀ i k, v874542 (w080890 i) (w080890 k) := fun i k =>
    ((w753386 d (w990904 i)).v670676 (w753386 d (w990904 k)) (h i k)).1
  obtain ⟨w848696, j, w862875, eqv, cl, gen⟩ := w268306 O₁ w080890
  refine ⟨O₁, w848696, d, j, w862875, fun u hu => ?_, eqv⟩
  have fix : ∀ g, O₁.a.w392085 g (j.w392085 u) = j.w392085 u := fun g => by rw [← j.w861383, hu]
  obtain ⟨O₂, c, V', w779923, -⟩ := w630060 O₁ (j.w392085 u) fix
  have w118672 := min O₂ c fun i => (w871867 w779923 (w990904 i) fun t =>
    w730562 (fun k => h₁ k i) (cl (u.step t)) fun g => congrArg (w560912.step · t) (fix g)).1
  let 𝒰 : Set (w848696.M.Sub Unit) := {S | j.hom.app Unit S ∈ Set.range (d.w779923 Unit)}
  have top : ⊤ ∈ 𝒰 := ⟨⊤, (d.w572680 Unit).trans j.hom.w922136.symm⟩
  have w941395 : ∀ κ [Fintype κ], w848696.M.w056596 𝒰 κ = Set.univ := fun κ _ => by
    refine Set.eq_univ_of_univ_subset ((gen κ).ge.trans (w322504.w885135 ?_))
    rintro S ⟨i, t, ⟨v, -, e⟩ | ⟨φ, -, e⟩⟩
    exacts [⟨_, e.symm⟩, ⟨_, e.symm⟩]
  obtain ⟨φ, hφ⟩ := w242366 (j.w954380.trans c).tow976979 top w941395 fun m n t A hA => by
    choose B hB using hA
    have e := congrFun w118672 ⟨m, n, t, B⟩
    simp only [w921695, w202324.trans, OrderHom.comp_coe, Function.comp_apply, hB] at e
    rw [← j.w553964, w322504.w315712]
    simp only [v747052.Hom.w294839]
    exact e
  have w553964 : ∀ κ [Fintype κ] (A : w848696.M.Sub κ), w322504.w553964 (M := O₂.M) (φ.app κ A) = w322504.w553964 A :=
    fun κ _ A => by rw [hφ, w322504.w976979.w554937]
  have w392085 : ∀ x, w322504.w842033 φ (w553964 Unit) x = c.w392085 (j.w392085 x) := fun x => w560912.ext (funext fun t => hφ Unit _)
  exact ⟨O₂.M, φ, w553964, V', w392085 u ▸ w779923.w224517, fun x => w392085 u ▸ w392085 x ▸ w779923.w990904 _⟩
set_option linter.unusedVariables false in
theorem v996760.w437486 (hM : M.v296260 = 1) (hc : v088131 a) {X : v287062 a} {ε ε' : ℝ} (Φ : v996760 X ε) (hΦ : Φ.v240138 ε)
    (Ψ : v996760 X.v757872 ε') : w530770 Φ.w283160 (a.w392085 (w825630 p 0 1) Ψ.w283160) ≤ ε * w225675 Ψ.w283160 := by
  have hw := Ψ.w903957
  refine (w964058 hw Φ.w799355).trans ((Φ.w582416 hc hΦ (w078921 hw)).trans ?_)
  exact mul_le_mul_of_nonneg_left ((w320056 hw).w437044.trans_eq (w438667 _ _ _))
    ((abs_nonneg _).trans Φ.norm)

end w357961.w080701

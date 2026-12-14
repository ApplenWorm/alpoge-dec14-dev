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

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {a₂ : w696799 (w921064 p) N}
open v287062

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem w395794 (O : v011500 K (w921064 p)) {ι : Type} (𝒢 : ι → v287062 O.a)
    (h : ∀ i k, v874542 (𝒢 i) (𝒢 k)) :
    ∃ (O₁ w848696 : v011500 K (w921064 p)) (d : w202324 O.a O₁.a) (j : w024512 w848696.a O₁.a) (w862875 : ι → v287062 w848696.a),
      v088131 w848696.a ∧ ∀ i, d.w891620 (𝒢 i) ((w862875 i).w386463 j) := by
  obtain ⟨O₁, d, hd, w159613⟩ := w299846 O (fun i => (𝒢 i).f 0) (fun i => (𝒢 i).h 0)
    fun i => (𝒢 i).w224517
  let w080890 := fun i => (𝒢 i).map d (hd i)
  obtain ⟨w848696, j, w862875, heqv, w005232, hgen⟩ := w268306 O₁ w080890
  refine ⟨O₁, w848696, d, j, w862875, fun u hu => ?_, heqv⟩
  have hc k i : v874542 (w080890 k) (w080890 i) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h k i
    exact ⟨(w033369 _ (hd i) h₁).1, (w033369 _ (hd i) h₂).1, (w033369 _ (hd i) h₃).1,
      (w033369 _ (hd i) h₄).1⟩
  have hV : ∀ g, O₁.a.w392085 g (j.w392085 u) = j.w392085 u := fun g => by rw [← j.w861383, hu]
  obtain ⟨O', c, V', w789970, -⟩ := w630060 O₁ (j.w392085 u) hV
  have w855199 := w159613 O' c fun i => (w871867 w789970 (hd i) fun t => w730562
    (fun k => hc k i) (w005232 (u.step t)) fun g => congrArg (w560912.step · t) (hV g)).1
  obtain ⟨φ, hφ⟩ := w242366 (j.w954380.trans c).tow976979
    (𝒰 := {S | ∃ B, d.w779923 Unit B = j.hom.app Unit S}) ⟨⊤, by rw [d.w572680, v747052.Hom.w922136]⟩
    (fun κ _ => Set.eq_univ_of_univ_subset ((hgen κ).ge.trans (w322504.w885135
      (by rintro S ⟨i, t, ⟨v, -, e⟩ | ⟨φ, -, e⟩⟩ <;> exact ⟨_, e.symm⟩))))
    fun m n t A hA => by
      choose B hB using hA
      have e : w322504.w553964 (w174429 t fun i => c.w779923 Unit (d.w779923 Unit (B i))) =
        w322504.w553964 (w174429 t fun i => d.w779923 Unit (B i)) := congrFun w855199 ⟨m, n, t, B⟩
      simp only [hB] at e
      refine e.trans ?_
      rw [← j.w553964, w174429, w322504.w289513.w962411 j.w553964]
      simp only [v747052.Hom.w294839]
  have hl : w322504.w289513 φ := fun ι _ A => by rw [hφ]; exact (j.w954380.trans c).w554937 ι A
  have e x : w322504.w842033 φ (hl Unit) x = c.w392085 (j.w392085 x) := w560912.ext (funext fun _ => hφ Unit _)
  refine ⟨O'.M, φ, hl, V', ?_, fun x => ?_⟩ <;> simp only [e]
  exacts [w789970.w224517, w789970.w990904 _]

set_option linter.unusedVariables false in
theorem v996760.w437486 (hM : M.v296260 = 1) (hc : v088131 a) {X : v287062 a} {ε ε' : ℝ} (Φ : v996760 X ε)
    (hΦ : Φ.v240138 ε) (Ψ : v996760 X.v757872 ε') :
    w530770 Φ.w283160 (a.w392085 (w825630 p 0 1) Ψ.w283160) ≤ ε * w225675 Ψ.w283160 := by
  have hw := Ψ.w903957
  calc w530770 Φ.w283160 (a.w392085 (w825630 p 0 1) Ψ.w283160)
      ≤ w530770 Φ.w283160 (v042171 fun n => a.w392085 (w825630 p 0 n) Ψ.w283160) := w964058 hw Φ.w799355
    _ ≤ ε * w225675 (v042171 fun n => a.w392085 (w825630 p 0 n) Ψ.w283160) :=
        Φ.w582416 hc hΦ (w078921 hw)
    _ ≤ ε * w225675 Ψ.w283160 :=
        mul_le_mul_of_nonneg_left ((w320056 hw).w437044.trans (w438667 _ _ _).le)
          ((abs_nonneg _).trans Φ.norm)

end w357961.w080701

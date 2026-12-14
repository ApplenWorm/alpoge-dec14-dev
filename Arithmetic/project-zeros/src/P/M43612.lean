module

public import P.M48901
import P.M23618
import P.M95519

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w163986
open w903466 v767560
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : w322504.{0} K}
  {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
open v287062 w830403
theorem w069798 {L : Type*} [w694147 L] {x y : w560912 L} (hx : x.v463997 = 0)
    (h : ∀ t, 0 ≤ w530770 (w560912.v777704 (y.step t)) x) : 0 ≤ w530770 y x := by
  rw [w560912.w447700]
  exact integral_nonneg fun t => by simpa [hx] using h t
theorem w329430 (Q : w960669 a) (i : w024512 a b) :
    ∃ Q' : w960669 b, ∀ v, Q'.F v = i.w392085 (Q.F v) :=
  ⟨⟨fun v => i.w392085 (Q.F v), fun g d hd => by rw [← i.w861383, Q.w062493 g d hd],
    fun c d hc => congrArg i.w392085 (Q.w306921 c d hc), (w028751 _ _ _).trans Q.mean,
    (w314965 _ _ _ _).trans Q.w365569, by simp only [w024512.w392085, ← w127528, Q.w357752]⟩, fun _ => rfl⟩
theorem w021577 {v : v954643 p} {ψ : w042895 p} (w573381 : w864331 p 1 v = 0) (hψ : w736061 p ψ)
    (h : ψ v = 1) :
    ∃ g : w921064 p, g.1 (e p 0) = v ∧ w246182 g (w864331 p 0) = ψ ∧ w246182 g (w864331 p 1) = w864331 p 1 := by
  set u := e p 1 - ψ (e p 1) • v
  have h₁ : w864331 p 1 u = 1 := by
    rw [map_sub, map_smul, w573381, _root_.smul_zero, sub_zero]
    simp [e, w864331]
  have h₀ : ψ u = 0 := by simp [u, h]
  obtain ⟨g, hg⟩ := w921064.w911203 ![v, u] ![ψ, w864331 p 1]
    (Fin.forall_fin_two.2 ⟨hψ, w689043 1⟩) (by simp [Fin.forall_fin_two, h, h₀, h₁, w573381])
  exact ⟨g, (hg 0).1, (hg 0).2, (hg 1).2⟩
theorem w642828 (X : v287062 a) {z : M.F}
    (hz : ∀ g, w246182 g (w864331 p 1) = w864331 p 1 → a.w392085 g z = z)
    (h : X.w628572 0 z) {v ψ} (w573381 : w864331 p 1 v = 0) (hψ : w736061 p ψ) (h' : ψ v ≠ 0) :
    w560912.w746031 (X.F v) (X.H ψ) z := by
  obtain ⟨g, hg₀, hg₁, hg⟩ :=
    w021577 w573381 (hψ.smul (inv_ne_zero h')) (inv_mul_cancel₀ h')
  rw [← X.w524043 _ ψ (inv_ne_zero h'), ← hg₁, ← hg₀, ← X.w062493 g _ (v107074 0),
    ← X.w985462 g _ (w689043 0), ← hz g hg]
  exact (w391645 (a.hom g) (a.w553964 g Unit)).2 h
theorem w538923 (Q : w960669 a) (g : w921064 p) (hg : w246182 g (w864331 p 1) = w864331 p 1) :
    (a.comp (v918804 p)).w392085 g (Q.F (e p 1)) = Q.F (e p 1) := by
  rw [w696799.w936682, Q.w062493 _ _ (v107074 1), ← w601462, w610687 g (w689043 1), hg]

end w357961.w080701.w163986

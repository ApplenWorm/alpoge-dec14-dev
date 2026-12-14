module

public import P.M13756

public import P.M83911

public import P.M57263

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w080701.w138473

open w903466 v767560

section w696799

variable {K : Type} [Field K] {M : w322504.{0} K} {Γ : Type} [Group Γ]

def toF (a : w696799 Γ M) : w322504.w696799 Γ M := ⟨a.tow696799, a.w553964⟩

def w527711 (a : w322504.w696799 Γ M) : w696799 Γ M := ⟨a.tow696799, a.w553964⟩

end w696799

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)}

variable (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p))

theorem w264318 (f : M.F → ℝ) :
    ∑ v ∈ C.map (v343061 (K := w702044 p) p), f (z (Function.invFun (v343061 p) v)) = ∑ v ∈ C, f (z v) := by
  simp [Function.leftInverse_invFun (v343061 p).injective _]

theorem w317264 {I : Type} {𝒰 : Ultrafilter I} (D : I → M.w392143) {N : w322504.{0} (w702044 p)}
    (U : w322504.v821677 𝒰 (fun i => (D i).w779923) N) {V : M.F}
    (hD : ∀ i j, (D i).c j = ⊤ ∨ (D i).c j = ⊥ ∨ ∃ t, (D i).c j = V.step t)
    (h : w530770 V (v812354 p C z s) ≤ ∑ v ∈ C, w530770 V (z v)) :
    (U.w954380 fun i => (D i).w954380).w392085 (v812354 p C z s) =
      v812354 p C (fun v => (U.w954380 fun i => (D i).w954380).w392085 (z v)) s :=
  w583611 p _ _ _ D U hD (by rwa [w264318 C z (w530770 V)])

theorem w523226 {I : Type} {𝒰 : Ultrafilter I} {P : I → w322504.{0} (w702044 p)} {N : w322504.{0} (w702044 p)}
    (U : w322504.v821677 𝒰 P N) (d : ∀ i, w322504.w976979 M (P i))
    (h : ∀ᶠ i in (𝒰 : Filter I), (d i).w392085 (v812354 p C z s) = v812354 p C (fun v => (d i).w392085 (z v)) s) :
    (U.w954380 d).w392085 (v812354 p C z s) = v812354 p C (fun v => (U.w954380 d).w392085 (z v)) s := by
  have hm (i) : (P i).v296260 ≤ M.v296260 := by
    unfold w322504.v296260; rw [← (d i).w572680, (d i).w554937]
  rw [U.w768032, w322504.v821677.v054060, (U.w521594 Unit).w369019 h]; simp only [v812354, U.w768032]
  exact (w844592 p _ _ U hm _ fun v _ => w322504.v821677.w988071 d _).symm

end w357961.w080701.w138473

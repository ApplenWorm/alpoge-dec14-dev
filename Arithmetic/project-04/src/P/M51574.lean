import P.M42318

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w823547

private theorem w466053 {n : ℕ} {X : Type} (U : w166840 X (n + 1)) (L : v506607 (n + 1) × v506607 (n + 1))
    (s : v506607 1) : MvPolynomial.eval s (U.v532100 L).Δ = MvPolynomial.eval (L.1 + s 0 • L.2) U.Δ := by
  simp only [w166840.v532100, MvPolynomial.aeval_eq_bind₁]
  rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [MvPolynomial.aeval_bind₁]
  congr 2
  funext i
  simp [mul_comm]

private theorem w621261 {n : ℕ} {X : Type} {U V : w166840 X n} (h₁ : U.Ω = V.Ω) (h₂ : U.p = V.p)
    (h₃ : ∀ z, MvPolynomial.eval z U.Δ = MvPolynomial.eval z V.Δ) : U = V := by
  cases U
  cases V
  simp only [w166840.mk.injEq]
  exact ⟨h₁, h₂, MvPolynomial.funext h₃⟩

private theorem w579952 (z : v506607 1) : (0 : v506607 1) + z 0 • (1 : v506607 1) = z := by
  funext i
  simp [Subsingleton.elim i 0]

theorem w468231 (X : Type) (C : w166840 X 1) : C.v532100 (0, 1) = C := by
  refine w621261 ?_ ?_ fun z => ?_
  · ext x
    exact ⟨fun h => h.1, fun h => ⟨h, (w579952 (C.p x)).symm⟩⟩
  · funext x i
    exact congrArg (C.p x) (Subsingleton.elim _ _)
  · rw [w466053, w579952]

theorem w875706 {n : ℕ} (X : Type) (U : w166840 X (n + 2)) (a : v506607 (n + 2)) (L : v506607 (n + 1) × v506607 (n + 1)) :
    (U.slice a).v532100 L =
      U.v532100 (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * L.1 i) L.1, Fin.cons (∑ i, a (Fin.succ i) * L.2 i) L.2) := by
  refine w621261 ?_ rfl fun z => ?_
  · ext x
    have e := w450704 a L.1 L.2 (U.p x (Fin.last (n + 1)))
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨h₃, h₄⟩ := (w475707 U a x).1 h₁
      exact ⟨h₃, (h₄.symm.trans (congrArg (v076777 a) h₂)).trans e⟩
    · rintro ⟨h₁, h₂⟩
      have h₃ : U.p x = v076777 a (L.1 + U.p x (Fin.last (n + 1)) • L.2) := h₂.trans e.symm
      have h₄ : (U.slice a).p x = L.1 + U.p x (Fin.last (n + 1)) • L.2 :=
        (congrArg Fin.tail h₃).trans (w612160 _ _)
      exact ⟨(w475707 U a x).2 ⟨h₁, by rw [h₄, ← h₃]⟩, h₄⟩
  · rw [w466053, w466053, w328206, w450704]
    rfl

end w823547

end w439130.w705092.v776857

import P.M93208
import P.M12677
import P.M39144
import P.M53942
set_option autoImplicit false

noncomputable section
namespace w249175.P.w078161
open CategoryTheory AlgebraicGeometry
open w217432 (w589644 w870640 w340002)
open w357067.w664428 (w632472 w391106)

theorem w053718 {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : w589644 K) {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i')
    (P : v790910.w300491 A i) {U : A.X.left.Opens} (m : ⊤ ≤ P.v207258 ⁻¹ᵁ U) :
    ⊤ ≤ (v790910.w300491.map A ψ h P).v207258 ⁻¹ᵁ U ∧ ∀ s, v790910.ev (v790910.w300491.map A ψ h P).v207258 U s = ψ (v790910.ev P.v207258 U s) := by
  rw [v790910.w415653]
  exact v790910.w505485.w888505 m ψ

theorem v467982 {K : w870640} {A : w589644 K} {e : w340002 →+* ℂ} (P : w632472 A e) (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z), w391106 A (fun z _ => k z) P = P) :
    ∃ P' : v790910.w207321 A, v790910.w300491.map A e rfl P' = P := by
  obtain ⟨y, hy⟩ := w357067.w664428.w628616 e P.v207258 fun σ k => (v790910.w415653 A _ _ P).symm.trans (congrArg v790910.w300491.v207258 (h σ k))
  have := w357067.w664428.w289778 e
  have w : y ≫ A.X.hom = v790910.w756521 (algebraMap K w340002) := v387518 (algebraMap K w340002) e A.X.hom y ((congrArg (· ≫ A.X.hom) hy).trans (Over.w P.hom))
  let P' : v790910.w207321 A := Additive.ofMul (Over.homMk (U := v790910.spec (algebraMap K w340002)) (V := A.X) y w)
  exact ⟨P', v790910.w300491.ext ((v790910.w415653 A e rfl P').trans hy)⟩

theorem w501216 {R : Type} [Field R] {Y : Scheme.{0}} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (h : ⊤ ≤ P ⁻¹ᵁ U) : v790910.ev P U 1 = 1 :=
  (dif_pos h).trans (v122109 P U h)

theorem w206100 {R : Type} [Field R] {Y : Scheme.{0}} (P : Spec (.of R) ⟶ Y) {U U' : Y.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) (n : v790910.ev P U s ≠ 0)
    (e : U ⊓ U' = Y.basicOpen s) : ⊤ ≤ P ⁻¹ᵁ U' :=
  (v674953 P U').2 ((e.ge.trans inf_le_right) ((v674953 P _).1 (v072991 P U h s fun z => n ((dif_pos h).trans z))))

end w249175.P.w078161

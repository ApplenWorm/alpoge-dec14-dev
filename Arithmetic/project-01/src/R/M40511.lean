import Mathlib
import R.M43716
import R.M66304
import R.M91027
import R.M56247
import R.M17065
import R.M10244
import R.M76172
import R.M41129
import R.M99152

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w027093

private theorem w454303 {α : Type*} (p : α → Bool) (g : α → α)
    (hpg : ∀ a, p a = false → p (g a) = false) {A B : List α}
    (hAB : List.filter p A = List.filter p B) :
    List.filter p (A.map g) = List.filter p (B.map g) := by
  have key : ∀ L : List α,
      List.filter p (L.map g) = List.filter p ((List.filter p L).map g) := by
    intro L
    induction L with
    | nil => rfl
    | cons a t ih =>
      by_cases ha : p a = true
      · simp [List.filter_cons, ha, ih]
      · have ha' : p a = false := by simpa using ha
        have hga : p (g a) = false := hpg a ha'
        simp [ha', hga, ih]
  rw [key A, key B, hAB]

private theorem w808503 {X : Scheme.{u}} (g : X.IdealSheafData → X.IdealSheafData)
    (hg : g ⊤ = ⊤) {A B : List X.IdealSheafData} (h : w933046.w189128 A B) :
    w933046.w189128 (A.map g) (B.map g) := by
  rw [w933046.w384787] at h ⊢
  unfold w933046.w063304 at h ⊢
  refine w454303 _ g ?_ h
  intro a ha
  have ha' : a = ⊤ := by simpa using ha
  subst ha'
  simp [hg]

private theorem w919452 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (A B : List X.IdealSheafData) (a b : ℕ) (ha : a < A.length) (hb : b < B.length)
    (h : w933046.w189128 (A.eraseIdx a) (B.eraseIdx b)) :
    w933046.w189128
      (List.take (A.length - 1)
        ((List.map (w138317 (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) A)
          ++ [w642662 (𝟙 X) Z]).eraseIdx a))
      (List.take (B.length - 1)
        ((List.map (w138317 (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) B)
          ++ [w642662 (𝟙 X) Z]).eraseIdx b)) := by
  have hcomap : ∀ I : X.IdealSheafData, I.comap (𝟙 X) = I := by
    intro I
    simp
  have hgtop : (fun D : X.IdealSheafData => w138317 (𝟙 X) Z (D.comap (𝟙 X))) ⊤
      = (⊤ : X.IdealSheafData) := by
    show w138317 (𝟙 X) Z ((⊤ : X.IdealSheafData).comap (𝟙 X)) = ⊤
    rw [hcomap]
    have h1 := w828430 (𝟙 X) Z (⊤ : X.IdealSheafData)
    rw [hcomap] at h1
    exact le_antisymm le_top h1
  have key : ∀ (C : List X.IdealSheafData) (c : ℕ), c < C.length →
      List.take (C.length - 1)
        ((List.map (w138317 (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) C)
          ++ [w642662 (𝟙 X) Z]).eraseIdx c)
        = List.map (fun D : X.IdealSheafData => w138317 (𝟙 X) Z (D.comap (𝟙 X)))
            (C.eraseIdx c) := by
    intro C c hc
    have hlen : (List.map (fun D : X.IdealSheafData =>
        w138317 (𝟙 X) Z (D.comap (𝟙 X))) (C.eraseIdx c)).length = C.length - 1 := by
      rw [List.length_map]
      exact List.length_eraseIdx_of_lt hc
    have w428092 : ∀ f : X.IdealSheafData → X.IdealSheafData, c < (C.map f).length := by
      intro f
      rw [List.length_map]
      exact hc
    simp only [List.map_map, Function.comp_def]
    rw [List.eraseIdx_append_of_lt_length (w428092 _)]
    rw [List.eraseIdx_map, ← hlen, List.take_append_of_le_length (Nat.le_refl _),
      List.take_length]
  rw [key A a ha, key B b hb]
  exact w808503 (fun D : X.IdealSheafData => w138317 (𝟙 X) Z (D.comap (𝟙 X)))
    hgtop h

theorem w024880 (T : w933046.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩) :
    w006557 (T.w430183 L₂) j₂ hj₂ = w006557 (T.w430183 L₁) j₁ hj₁ := by
  unfold w006557
  rw [w815311 T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
  rfl

theorem w651529 (T : w933046.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (w550553 : w933046.w189128 (L₂.eraseIdx j₂) (L₁.eraseIdx j₁)) :
    w933046.w189128
      (List.take (L₂.length - 1) ((w969189 (T.w430183 L₂) j₂ hj₂).eraseIdx j₂))
      (List.take (L₁.length - 1) ((w969189 (T.w430183 L₁) j₁ hj₁).eraseIdx j₁)) := by
  unfold w969189
  rw [w815311 T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
  exact w919452
    (w411115 (T.w430183 L₂) j₂ hj₂) L₂ L₁ j₂ j₁ hj₂ hj₁ w550553

theorem w624526 : w041423.{u} :=
  ⟨w064297, w774502, w024880, w651529⟩

end w027093

end w947660

end

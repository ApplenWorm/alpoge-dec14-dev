module

public import P.M85788
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305
public import P.M75316
public import P.M28661
public import P.M27058
public import P.M00706
public import P.M94311

@[expose] public section

noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w920300.w296662
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289)

namespace w820635

theorem w517104 {L : Type} [w694147 L] {x y : w560912 L} (h : w623087 x y 0) : x = y := by
  ext a
  have h₁ := h.1 a
  have h₂ := h.2 a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end w820635

theorem w103334 : w820635 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k x y hk w990904 h
  obtain ⟨o₁, w542027, -, w123209, w166791⟩ := S.w291541 (ι := ι) ok i (le_refl (m + 1))
  obtain ⟨o₂, w373843, -, w442274, -⟩ := S.w291541 (ι := ι) ok i hk
  have line : ∀ j ≤ m + 1, S.w966821 (w868153 U) lam ι (v642264 (v663444 i : w617383 p m) j) = S.G (w868153 U) (m + 1) j (w357546 ι (v663444 i : w617383 p m)) :=
    fun j hj => (S.w530185 (w616680 _ _)).trans (S.w930692 ok.pf w884232 hj)
  have w345646 : ∀ j ≤ m + 1, w080701.w964890 {w573943 p m ι i} (S.G (w868153 U) (m + 1) j (w357546 ι (v663444 i : w617383 p m))) := by
    intro j hj
    have := ((S.w907751 ok.pf hj).eqv.v062926 (w575947 (ι := ι) (l := i))).on w305671.ge
    simpa [w080701.w036615.w662836, w080701.w036615.v114596] using this
  have top : S.w966821 (w868153 U) lam ι (v657442 (v663444 i : w617383 p m)) = S.G (w868153 U) (m + 1) (m + 1) (w357546 ι (v663444 i : w617383 p m)) :=
    (congrArg _ (w103036 _).symm).trans (line _ le_rfl)
  rw [top, line k hk] at h
  let n₁ : w816164 W.M := ⟨_, o₁, w542027⟩
  let n₂ : w816164 W.M := ⟨_, o₂, w373843⟩
  obtain ⟨x₁, y₁⟩ := w990904 n₁ (w345646 _ le_rfl) w123209
  obtain ⟨x₂, y₂⟩ := w990904 n₂ (w345646 _ hk) w442274
  have base : w623087 (x ⊞₂ S.G (w868153 U) (m + 1) k (w357546 ι (v663444 i : w617383 p m)) ⊞₂ S.G (w868153 U) (m + 1) (m + 1) (w357546 ι (v663444 i)))
      (y ⊞₂ S.G (w868153 U) (m + 1) k (w357546 ι (v663444 i : w617383 p m)) ⊞₂ S.G (w868153 U) (m + 1) (m + 1) (w357546 ι (v663444 i))) 0 := by
    rw [h]
    exact w623087.v419109 _ le_rfl
  have w575121 := w623087.v193183 w542027 (w542027.w867545 x₁ (w166791 k hk)) (w542027.w867545 y₁ (w166791 k hk)) base
  exact w820635.w517104 (w575121.v193183 w373843 x₂ y₂)

end w920300.w296662.w565755.v084879

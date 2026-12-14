import Mathlib
import P.M41451

set_option autoImplicit false

namespace w228282.K.w745139

open w810138

section Gen
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)}

theorem w368519 {W : Set A} (h : F.v556251 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

theorem w643226 {Y Z : Set A} (hY : F.v556251 X 𝓕 Y) (w512847 : F.v556251 X 𝓕 Z) : F.v556251 X 𝓕 (Y ∩ Z) := by
  obtain ⟨T1, h1, rfl⟩ := hY
  obtain ⟨w074002, h2, rfl⟩ := w512847
  refine ⟨T1 ∪ w074002, Set.union_subset h1 h2, ?_⟩
  ext τ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨⟨hx, ha⟩, -, hb⟩
    exact ⟨hx, fun f hf => hf.elim (ha f) (hb f)⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, fun f hf => h f (Or.inl hf)⟩, hx, fun f hf => h f (Or.inr hf)⟩

theorem w161232 {W₁ W₂ : Set A} (h : W₁ ⊆ W₂) : F.v043199 X 𝓕 W₁ ⊆ F.v043199 X 𝓕 W₂ := by
  rintro n ⟨c, hc, hcs⟩
  exact ⟨c, hc, fun i => ⟨(hcs i).1, (hcs i).2.trans h⟩⟩

theorem v643380 {W : Set A} (hW : F.w989219 X 𝓕 W) : 0 ∈ F.v043199 X 𝓕 W :=
  ⟨fun _ => W, fun i j hij => absurd hij (by rw [Fin.lt_def]; have := i.2; have := j.2; omega), fun _ => ⟨hW, subset_rfl⟩⟩

theorem w554663 {W₁ W₂ : Set A} (hb : BddAbove (F.v043199 X 𝓕 W₂)) (hW₁ : F.w989219 X 𝓕 W₁) (h : W₁ ⊆ W₂) :
    F.dim X 𝓕 W₁ ≤ F.dim X 𝓕 W₂ :=
  csSup_le_csSup hb ⟨0, v643380 hW₁⟩ (w161232 h)

theorem w776991 {w060384 : Set A → Prop} (hb : BddAbove (F.v043199 X 𝓕 X)) (w401429 : ∀ S, w060384 S → F.w989219 X 𝓕 S)
    {W S0 : Set A} (h : IsLeast {S | w060384 S ∧ W ⊆ S} S0) :
    sInf {n | ∃ S, w060384 S ∧ W ⊆ S ∧ F.dim X 𝓕 S = n} = F.dim X 𝓕 S0 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨S0, h.1.1, h.1.2, rfl⟩
  · refine le_csInf ⟨F.dim X 𝓕 S0, S0, h.1.1, h.1.2, rfl⟩ ?_
    rintro n ⟨S, hS, w328628, rfl⟩
    exact w554663 (hb.mono (w161232 (w368519 (w401429 S hS).1))) (w401429 S0 h.1.1) (h.2 ⟨hS, w328628⟩)

end Gen

structure v724991 {A A' : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (X' : Set A') (𝓕' : Set (A' → ℂ)) (φ : Set A → Set A') :
    Prop where
  U : ∀ W W₁, φ (W ∪ W₁) = φ W ∪ φ W₁
  e : φ ∅ = ∅
  B : Set.BijOn φ {W | F.v556251 X 𝓕 W} {W' | F.v556251 X' 𝓕' W' ∧ W' ⊆ φ X}
  Uc : ∀ W W₁, F.v556251 X 𝓕 W → F.v556251 X 𝓕 W₁ → F.v556251 X 𝓕 (W ∪ W₁)
  c0 : F.v556251 X 𝓕 ∅
  w766565 : F.v556251 X 𝓕 X

section Iso
variable {A A' : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {X' : Set A'} {𝓕' : Set (A' → ℂ)} {φ : Set A → Set A'}
  (h : v724991 X 𝓕 X' 𝓕' φ)
include h

theorem mono {W W₁ : Set A} (hs : W ⊆ W₁) : φ W ⊆ φ W₁ := by
  have e := h.U W W₁
  rw [Set.union_eq_right.2 hs] at e
  rw [e]
  exact Set.subset_union_left

theorem v419109 {W W₁ : Set A} (hW : F.v556251 X 𝓕 W) (hW₁ : F.v556251 X 𝓕 W₁) (hs : φ W ⊆ φ W₁) : W ⊆ W₁ := by
  have e : φ (W ∪ W₁) = φ W₁ := by rw [h.U, Set.union_eq_right.2 hs]
  have e2 : W ∪ W₁ = W₁ := h.B.injOn (h.Uc W W₁ hW hW₁) hW₁ e
  rw [← e2]
  exact Set.subset_union_left

theorem w953415 {W W₁ : Set A} (hW : F.v556251 X 𝓕 W) (hW₁ : F.v556251 X 𝓕 W₁) : W ⊂ W₁ ↔ φ W ⊂ φ W₁ := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mono h h1, fun h3 => h2 (v419109 h hW₁ hW h3)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨v419109 h hW hW₁ h1, fun h3 => h2 (mono h h3)⟩

theorem w373349 {W : Set A} (hW : F.v556251 X 𝓕 W) : F.v556251 X' 𝓕' (φ W) ∧ φ W ⊆ φ X := h.B.mapsTo hW

theorem v403300 {W' : Set A'} (hW' : F.v556251 X' 𝓕' W') (hs : W' ⊆ φ X) : ∃ W, F.v556251 X 𝓕 W ∧ φ W = W' := by
  obtain ⟨W, hW, e⟩ := h.B.surjOn ⟨hW', hs⟩
  exact ⟨W, hW, e⟩

theorem v050325 {W : Set A} (hW : F.v556251 X 𝓕 W) : W.Nonempty ↔ (φ W).Nonempty := by
  rw [Set.nonempty_iff_ne_empty, Set.nonempty_iff_ne_empty, not_iff_not]
  constructor
  · rintro rfl
    exact h.e
  · intro e
    rw [← h.e] at e
    exact h.B.injOn hW h.c0 e

theorem v313736 {W : Set A} (hW : F.v556251 X 𝓕 W) : F.w989219 X 𝓕 W ↔ F.w989219 X' 𝓕' (φ W) := by
  constructor
  · rintro ⟨-, w713276, hirr⟩
    refine ⟨(w373349 h hW).1, (v050325 h hW).1 w713276, fun Y' Z' hY' hZ' hs => ?_⟩
    have w769764 := (w373349 h h.w766565).1
    obtain ⟨Y, hY, w356727⟩ := v403300 h (w643226 hY' w769764) Set.inter_subset_right
    obtain ⟨Z, w512847, w886162⟩ := v403300 h (w643226 hZ' w769764) Set.inter_subset_right
    have w894875 : φ W ⊆ φ X := (w373349 h hW).2
    have h1 : φ W ⊆ φ (Y ∪ Z) := by
      rw [h.U, w356727, w886162]
      intro a ha
      rcases hs ha with h' | h'
      · exact Or.inl ⟨h', w894875 ha⟩
      · exact Or.inr ⟨h', w894875 ha⟩
    rcases hirr Y Z hY w512847 (v419109 h hW (h.Uc Y Z hY w512847) h1) with h3 | h3
    · left
      exact (mono h h3).trans (w356727 ▸ Set.inter_subset_left)
    · right
      exact (mono h h3).trans (w886162 ▸ Set.inter_subset_left)
  · rintro ⟨-, w713276, hirr⟩
    refine ⟨hW, (v050325 h hW).2 w713276, fun Y Z hY w512847 hs => ?_⟩
    have h1 := mono h hs
    rw [h.U] at h1
    rcases hirr (φ Y) (φ Z) (w373349 h hY).1 (w373349 h w512847).1 h1 with h3 | h3
    · exact Or.inl (v419109 h hW hY h3)
    · exact Or.inr (v419109 h hW w512847 h3)

theorem w357818 {W : Set A} (hW : F.v556251 X 𝓕 W) : F.v043199 X 𝓕 W = F.v043199 X' 𝓕' (φ W) := by
  ext n
  constructor
  · rintro ⟨c, hc, hcs⟩
    refine ⟨φ ∘ c, fun i j hij => ?_, fun i => ⟨(v313736 h (hcs i).1.1).1 (hcs i).1, mono h (hcs i).2⟩⟩
    exact (w953415 h (hcs i).1.1 (hcs j).1.1).1 (hc hij)
  · rintro ⟨c', hc', hcs'⟩
    have hd : ∀ i, ∃ D, F.v556251 X 𝓕 D ∧ φ D = c' i := fun i =>
      v403300 h (hcs' i).1.1 ((hcs' i).2.trans (w373349 h hW).2)
    choose d hdc hde using hd
    refine ⟨d, fun i j hij => (w953415 h (hdc i) (hdc j)).2 (by rw [hde, hde]; exact hc' hij), fun i =>
      ⟨(v313736 h (hdc i)).2 (by rw [hde]; exact (hcs' i).1), v419109 h (hdc i) hW (by rw [hde]; exact (hcs' i).2)⟩⟩

theorem v896824 {W : Set A} (hW : F.v556251 X 𝓕 W) : F.dim X 𝓕 W = F.dim X' 𝓕' (φ W) := by
  unfold F.dim
  rw [w357818 h hW]

end Iso

theorem w902978 : w228282.w925875 := by
  intro A A' X 𝓕 w060384 X' 𝓕' w203621 φ hN' hS' w681511 hU h0 hB hUc w501297 w280606
  classical
  have w327966 : F.v556251 X 𝓕 X := ((w280606 X).1 w681511).1
  have h : v724991 X 𝓕 X' 𝓕' φ := ⟨hU, h0, hB, hUc, w501297, w327966⟩
  have w213754 : w203621 (φ X) := ((w280606 X).1 w681511).2
  have w401429 : ∀ S, w060384 S → F.w989219 X 𝓕 S := fun S hS =>
    (v313736 h ((w280606 S).1 hS).1).2 (hS'.1 _ ((w280606 S).1 hS).2)
  have w464930 : ∀ W, F.w989219 X 𝓕 W → ∃ S0, IsLeast {S | w060384 S ∧ W ⊆ S} S0 ∧
      IsLeast {S' | w203621 S' ∧ φ W ⊆ S'} (φ S0) ∧ F.v556251 X 𝓕 S0 := by
    intro W hW
    obtain ⟨S', w148070⟩ := hS'.2 (φ W) ((v313736 h hW.1).1 hW)
    have w069753 : S' ⊆ φ X := w148070.2 ⟨w213754, mono h (w368519 hW.1)⟩
    obtain ⟨S0, w331513, w901616⟩ := v403300 h (hS'.1 S' w148070.1.1).1 w069753
    have hS0 : w060384 S0 := (w280606 S0).2 ⟨w331513, w901616 ▸ w148070.1.1⟩
    refine ⟨S0, ⟨⟨hS0, v419109 h hW.1 w331513 (w901616 ▸ w148070.1.2)⟩, ?_⟩, w901616 ▸ w148070, w331513⟩
    rintro S ⟨hS, w328628⟩
    have hSc := ((w280606 S).1 hS).1
    exact v419109 h w331513 hSc (w901616 ▸ w148070.2 ⟨((w280606 S).1 hS).2, mono h w328628⟩)
  have hbdd : BddAbove (F.v043199 X 𝓕 X) := by
    rw [w357818 h w327966]
    exact hN'.bdd.mono (w161232 (w368519 (w373349 h w327966).1))
  have hN : F.w937705 X 𝓕 := by
    refine ⟨w501297, hUc, fun 𝒞 w713276 w005232 => ?_, hbdd⟩
    obtain ⟨Y', hY'⟩ := hN'.wf (φ '' 𝒞) (w713276.image φ) (by rintro _ ⟨Y, hY, rfl⟩; exact (w373349 h (w005232 Y hY)).1)
    obtain ⟨⟨Y, hY, rfl⟩, w159613⟩ := hY'
    exact ⟨Y, hY, fun Z w512847 w655231 => v419109 h (w005232 Y hY) (w005232 Z w512847) (w159613 ⟨Z, w512847, rfl⟩ (mono h w655231))⟩
  have w799057 : ∀ W, F.w989219 X 𝓕 W → F.w316019 X 𝓕 w060384 W = F.w316019 X' 𝓕' w203621 (φ W) := by
    intro W hW
    obtain ⟨S0, hl, hl', w331513⟩ := w464930 W hW
    unfold F.w316019
    rw [w776991 hbdd w401429 hl, w776991 hN'.bdd hS'.1 hl', v896824 h w331513, v896824 h hW.1]
  refine ⟨hN, ⟨w401429, fun W hW => (w464930 W hW).elim fun S0 hS0 => ⟨S0, hS0.1⟩⟩, w357818 h w327966, fun w808703 V hV => ?_⟩
  have w538563 : ∀ W, F.w061664 X 𝓕 w060384 V W → F.w061664 X' 𝓕' w203621 (φ V) (φ W) := by
    rintro W ⟨hW, hWV, hmax⟩
    refine ⟨(v313736 h hW.1).1 hW, mono h hWV, fun W'' w641503 hlt hle => ?_⟩
    obtain ⟨W₂, w917973, rfl⟩ := v403300 h w641503.1 (hle.trans (w373349 h hV.1).2)
    have hW₂ := (v313736 h w917973).2 w641503
    have := hmax W₂ hW₂ ((w953415 h hW.1 w917973).2 hlt) (v419109 h w917973 hV.1 hle)
    rwa [w799057 W hW, w799057 W₂ hW₂] at this
  refine Set.Finite.of_finite_image (f := φ) ((w808703 (φ V) ((v313736 h hV.1).1 hV) (w373349 h hV.1).2).subset ?_) ?_
  · rintro _ ⟨W, hW, rfl⟩
    exact w538563 W hW
  · intro W hW W₁ hW₁ e
    exact h.B.injOn hW.1.1 hW₁.1.1 e

end w228282.K.w745139

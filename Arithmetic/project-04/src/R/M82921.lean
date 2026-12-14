import Mathlib
import R.M92452
import R.M09175
import R.M47406
import R.M43716
import R.M66304
import R.M53536
import R.M28711
import R.M58397
import R.M86799
import R.M97060
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w900389 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (V : X₁.Opens) (hV : V ≤ π ⁻¹ᵁ Z.support.compl) :
    Z.comap (V.ι ≫ π) = ⊤ := by
  refine w764008 _ Z fun x => ?_
  show π.base x.1 ∉ Z.support
  exact hV x.2

private theorem w586114 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (D : X.IdealSheafData) (W : X.Opens) :
    w360251 (D.comap π) (π ⁻¹ᵁ W) = (w360251 D W).comap (π ∣_ W) := by
  rw [w830706, w830706, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]

private theorem v187345 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (E.map (w138317 π Z) ++ [w642662 π Z]).length = E.length + 1 := by
  simp

private theorem w956168 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (i : ℕ) (hi : i < E.length)
    {h : i < (E.map (w138317 π Z) ++ [w642662 π Z]).length} :
    (E.map (w138317 π Z) ++ [w642662 π Z])[i]'h
      = w138317 π Z (E[i]'hi) := by
  rw [List.getElem_append_left (by simpa using hi)]
  simp

private theorem w887985 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData)
    {h : E.length < (E.map (w138317 π Z) ++ [w642662 π Z]).length} :
    (E.map (w138317 π Z) ++ [w642662 π Z])[E.length]'h
      = w642662 π Z := by
  rw [List.getElem_append_right (by simp)]
  simp

theorem w810514 {X X₁ : Scheme.{u}} {π : X₁ ⟶ X}
    {Z : X.IdealSheafData} (hπ : w718279 π Z) (W : X.Opens)
    (hW : ∀ x : X, x ∈ W → x ∉ Z.support) :
    IsIso (π ∣_ W) := by
  have h1 := hπ.v243971 W
  have h2 : Z.comap (Scheme.Opens.ι W) = ⊤ := by
    refine w764008 _ Z fun x => ?_
    show x.1 ∉ Z.support
    exact hW x.1 x.2
  rw [h2] at h1
  exact h1.w468931

theorem w719783 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (w547425 π Z D)]
    (V : X₁.Opens) (hV : V ≤ π ⁻¹ᵁ Z.support.compl) :
    w360251 (w138317 π Z D) V = w360251 (D.comap π) V := by
  have := w420422 π Z D V
  have w512847 : Z.comap (V.ι ≫ π) = ⊤ := w900389 π Z V hV
  rw [w446271 π Z D V, w830706, ← Scheme.IdealSheafData.comap_comp]
  refine Scheme.IdealSheafData.ext ?_
  funext W
  exact w585140 (V.ι ≫ π) Z D W 1 (by simp [w512847]) isUnit_one

theorem w034412 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (w547425 π Z D)]
    (V : X₁.Opens) (hV : ∀ x : X₁, x ∈ V → π.base x ∉ Z.support) :
    w360251 (w138317 π Z D) V = w360251 (D.comap π) V := by
  refine w719783 π Z D V ?_
  intro x hx
  exact hV x hx

theorem w955913 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (V : X₁.Opens) (hV : V ≤ π ⁻¹ᵁ Z.support.compl) :
    w360251 (w642662 π Z) V = ⊤ := by
  rw [w830706, w319826, ← Scheme.IdealSheafData.comap_comp]
  exact w900389 π Z V hV

theorem w423153 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (V : X₁.Opens)
    (hV : ∀ x : X₁, x ∈ V → π.base x ∉ Z.support) :
    w360251 (w642662 π Z) V = ⊤ := by
  refine w955913 π Z V ?_
  intro x hx
  exact hV x hx

theorem w304710 {X X₁ : Scheme.{u}} {k : Type u}
    [Field k] [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hπ : w718279 π Z)
    (w459613 : w537593 p Z E) (x₁ : X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    w914489 (π ≫ p) (E.map (w138317 π Z) ++ [w642662 π Z]) x₁ := by
  classical
  have w529643 : ∀ D : X.IdealSheafData, QuasiCompact (w547425 π Z D) :=
    fun D => w167390 π Z D
  unfold w537593 at w459613
  obtain ⟨U, hxU, m, c, a, S, w350689, w158765, w773225, hZU⟩ := w459613 _ hx₁
  have w940419 : x₁ ∈ π ⁻¹ᵁ U := hxU
  obtain ⟨s, hs, w493077⟩ := w286857 π c S hπ hZU x₁ w940419
  set B := w966279 π c S hπ hZU s hs with w332491
  have hlen : (E.map (w138317 π Z) ++ [w642662 π Z]).length = E.length + 1 :=
    v187345 π Z E
  unfold w914489
  refine ⟨B.domain, w493077, m, B.w667821,
    fun i => if i = E.length then some s else if a i = some s then none else a i, ?_, ?_, ?_⟩
  · intro i hi j hj t hti w271128
    have w829122 : (if i = E.length then some s else if a i = some s then none else a i) = some t :=
      hti
    have w062661 : (if j = E.length then some s else if a j = some s then none else a j) = some t :=
      w271128
    rw [hlen] at hi hj
    by_cases w640915 : i = E.length
    · by_cases w618255 : j = E.length
      · rw [w640915, w618255]
      · exfalso
        rw [if_pos w640915] at w829122
        rw [if_neg w618255] at w062661
        have w082701 : s = t := Option.some.inj w829122
        by_cases haj : a j = some s
        · rw [if_pos haj] at w062661
          simp at w062661
        · rw [if_neg haj] at w062661
          exact haj (by rw [w062661, ← w082701])
    · by_cases w618255 : j = E.length
      · exfalso
        rw [if_pos w618255] at w062661
        rw [if_neg w640915] at w829122
        have w082701 : s = t := Option.some.inj w062661
        by_cases hai : a i = some s
        · rw [if_pos hai] at w829122
          simp at w829122
        · rw [if_neg hai] at w829122
          exact hai (by rw [w829122, ← w082701])
      · rw [if_neg w640915] at w829122
        rw [if_neg w618255] at w062661
        by_cases hai : a i = some s
        · rw [if_pos hai] at w829122
          simp at w829122
        · rw [if_neg hai] at w829122
          by_cases haj : a j = some s
          · rw [if_pos haj] at w062661
            simp at w062661
          · rw [if_neg haj] at w062661
            exact w350689 i (by omega) j (by omega) t w829122 w062661
  · intro i h hnone
    have w743262 : (if i = E.length then some s else if a i = some s then none else a i) = none :=
      hnone
    have w725415 : i < E.length + 1 := by rw [hlen] at h; exact h
    by_cases w640915 : i = E.length
    · rw [if_pos w640915] at w743262
      simp at w743262
    · have hi : i < E.length := by omega
      rw [w956168 π Z E             i hi]
      rw [if_neg w640915] at w743262
      by_cases hai : a i = some s
      · have hD := w773225 i hi s hai
        have hres := w248731.w841122 B Z (E[i]'hi) hs hZU s hD
        simpa using hres
      · rw [if_neg hai] at w743262
        exact w248731.w931185       B Z (E[i]'hi) (w158765 i hi w743262)
  · intro i h t hti
    have w829122 : (if i = E.length then some s else if a i = some s then none else a i) = some t :=
      hti
    have w725415 : i < E.length + 1 := by rw [hlen] at h; exact h
    by_cases w640915 : i = E.length
    · subst w640915
      rw [w887985 π Z E]
      have w082701 : s = t := by simpa using w829122
      rw [← w082701]
      exact w248731.w040769 B Z hs hZU
    · have hi : i < E.length := by omega
      rw [w956168 π Z E             i hi]
      rw [if_neg w640915] at w829122
      by_cases hai : a i = some s
      · rw [if_pos hai] at w829122
        simp at w829122
      · rw [if_neg hai] at w829122
        have hD := w773225 i hi t w829122
        have w082701 : t ≠ s := by
          intro hh
          exact hai (by rw [w829122, hh])
        rw [w248731.w841122         B Z (E[i]'hi) hs hZU t hD,
          if_neg w082701]

theorem w920882 {X X₁ : Scheme.{u}} {k : Type u}
    [Field k] [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hπ : w718279 π Z)
    (hE : w059955 p E) (x₁ : X₁) (hx₁ : π.base x₁ ∉ Z.support) :
    w914489 (π ≫ p) (E.map (w138317 π Z) ++ [w642662 π Z]) x₁ := by
  classical
  have w529643 : ∀ D : X.IdealSheafData, QuasiCompact (w547425 π Z D) :=
    fun D => w167390 π Z D
  rw [w992416] at hE
  obtain ⟨w832721, hEpos⟩ := hE
  have hpos := hEpos (π.base x₁)
  unfold w914489 at hpos
  obtain ⟨U, hxU, m, c, a, w350689, w158765, w773225⟩ := hpos
  have hWU : U ⊓ Z.support.compl ≤ U := inf_le_left
  have hiso : IsIso (π ∣_ (U ⊓ Z.support.compl)) :=
    w810514 hπ (U ⊓ Z.support.compl) (fun x hx => hx.2)
  have hxW : π.base x₁ ∈ U ⊓ Z.support.compl := ⟨hxU, hx₁⟩
  have w525143 : (π ⁻¹ᵁ (U ⊓ Z.support.compl)) ≤ π ⁻¹ᵁ Z.support.compl := fun x hx => hx.2
  have hcs : ((π ∣_ (U ⊓ Z.support.compl)) ≫ (c.v243971 hWU).map) ≫ w382548 k m
      = (π ⁻¹ᵁ (U ⊓ Z.support.compl)).ι ≫ (π ≫ p) := by
    rw [Category.assoc, (c.v243971 hWU).w876678, ← Category.assoc, morphismRestrict_ι,
      Category.assoc]
  have het : Etale ((π ∣_ (U ⊓ Z.support.compl)) ≫ (c.v243971 hWU).map) := by
    have : IsIso (π ∣_ (U ⊓ Z.support.compl)) := hiso
    have : Etale (c.v243971 hWU).map := (c.v243971 hWU).w790410
    infer_instance
  have hlen : (E.map (w138317 π Z) ++ [w642662 π Z]).length = E.length + 1 :=
    v187345 π Z E
  unfold w914489
  refine ⟨π ⁻¹ᵁ (U ⊓ Z.support.compl), hxW, m,
    ⟨(π ∣_ (U ⊓ Z.support.compl)) ≫ (c.v243971 hWU).map, hcs, het⟩,
    fun i => if i = E.length then none else a i, ?_, ?_, ?_⟩
  · intro i hi j hj t hti w271128
    have w829122 : (if i = E.length then none else a i) = some t := hti
    have w062661 : (if j = E.length then none else a j) = some t := w271128
    rw [hlen] at hi hj
    have w640915 : i ≠ E.length := by
      intro hh
      rw [if_pos hh] at w829122
      simp at w829122
    have w618255 : j ≠ E.length := by
      intro hh
      rw [if_pos hh] at w062661
      simp at w062661
    rw [if_neg w640915] at w829122
    rw [if_neg w618255] at w062661
    exact w350689 i (by omega) j (by omega) t w829122 w062661
  · intro i h hnone
    have w725415 : i < E.length + 1 := by rw [hlen] at h; exact h
    by_cases w640915 : i = E.length
    · subst w640915
      rw [w887985 π Z E]
      exact w955913 π Z _ w525143
    · have hi : i < E.length := by omega
      have w743262 : (if i = E.length then none else a i) = none := hnone
      rw [if_neg w640915] at w743262
      rw [w956168 π Z E             i hi,
        w719783                     π Z (E[i]'hi) _ w525143,
        w586114                     π (E[i]'hi) (U ⊓ Z.support.compl),
        w723250 (E[i]'hi)           hWU (w158765 i hi w743262)]
      exact Scheme.IdealSheafData.comap_top _
  · intro i h t hti
    have w829122 : (if i = E.length then none else a i) = some t := hti
    have w725415 : i < E.length + 1 := by rw [hlen] at h; exact h
    have w640915 : i ≠ E.length := by
      intro hh
      rw [if_pos hh] at w829122
      simp at w829122
    have hi : i < E.length := by omega
    rw [if_neg w640915] at w829122
    rw [w956168 π Z E i hi,
      w719783 π Z (E[i]'hi) _ w525143,
      w586114 π (E[i]'hi) (U ⊓ Z.support.compl),
      w575961 hWU c (E[i]'hi) {t} (w773225 i hi t w829122)]
    simp only [w624375.w165618]
    exact (Scheme.IdealSheafData.comap_comp ..).symm

theorem w183168 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (hπ : w718279 π Z) (hE : w059955 p E)
    (w459613 : w537593 p Z E) :
    w059955 (π ≫ p) (E.map (w138317 π Z) ++ [w642662 π Z]) := by
  classical
  have hat : ∀ x₁ : X₁,
      w914489 (π ≫ p) (E.map (w138317 π Z) ++ [w642662 π Z]) x₁ := by
    intro x₁
    by_cases hx : π.base x₁ ∈ Z.support
    · exact w304710 p π Z E hπ w459613 x₁ hx
    · exact w920882 p π Z E hπ hE x₁ hx
  rw [w992416]
  refine ⟨?_, hat⟩
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
  refine w426211 _ fun x₁ => ?_
  have hx := hat x₁
  unfold w914489 at hx
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hx
  refine ⟨U, hxU, m, c, ?_⟩
  cases hai : a i with
  | none => exact Or.inl (h2 i hi hai)
  | some t => exact Or.inr ⟨t, h3 i hi t hai⟩

theorem w523390 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (H : X.IdealSheafData) (E : List X.IdealSheafData) (hπ : w718279 π Z)
    (hE : w059955 p (H :: E)) (w459613 : w537593 p Z (H :: E)) :
    w059955 (π ≫ p)
      (w138317 π Z H :: (E.map (w138317 π Z) ++ [w642662 π Z])) :=
  w183168 p π Z (H :: E) hπ hE w459613

end w947660

end

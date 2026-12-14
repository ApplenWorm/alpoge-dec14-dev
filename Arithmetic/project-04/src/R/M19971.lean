import Mathlib
import R.M94334
import R.M25534
import R.M36833
import R.M86799
import R.M97060
import R.M90391
import R.M29553
import R.M91027
import R.M30102
import R.M37445
import R.M42939
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace w947660

namespace w311695

theorem w540987 (X : Scheme.{u}) (x : ↥X) (n : ℕ)
    (hn : (n : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x))
    (hfin : topologicalKrullDim ↥X ≠ ⊤) : n < w217395 X := by
  have hn' : ((n : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := hn
  have hle : ((n : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim ↥X :=
    le_trans hn' (w423255 X x)
  rw [w778006]
  by_cases hb : topologicalKrullDim ↥X = ⊥
  · rw [hb] at hle
    exact absurd (le_bot_iff.mp hle) WithBot.coe_ne_bot
  · obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hb
    rw [← he] at hle hfin ⊢
    have w681963 : e ≠ ⊤ := by
      intro hcon
      apply hfin
      rw [hcon]
      simp
    lift e to ℕ using w681963 with m
    rw [w472781]
    have hmm : ((m : ℕ∞)).toNat = m := by simp
    rw [hmm]
    have hnm : n ≤ m := by exact_mod_cast hle
    omega

theorem w394912 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      C ∈ v932612 T.boundary J → J.card < w217395 T.scheme := by
  classical
  intro T hT J C hC
  have hC' : IsIrreducible C ∧ C ⊆ (↑(w265349 T.boundary J).support : Set ↥T.scheme) ∧
      ∀ C' : Set ↥T.scheme, IsIrreducible C' → C ⊆ C' →
        C' ⊆ (↑(w265349 T.boundary J).support : Set ↥T.scheme) → C' = C :=
    (w050688 T.boundary J C).mp hC
  obtain ⟨hirr, hsub, -⟩ := hC'
  obtain ⟨x, hxC⟩ := hirr.nonempty
  have w431031 : x ∈ (w265349 T.boundary J).support := hsub hxC
  have hxj : ∀ j ∈ J, x ∈ (T.boundary.get j).support := by
    intro j hj
    rw [w784718]
    intro htop
    rw [w784718] at w431031
    have hle : T.boundary.get j ≤ w265349 T.boundary J := by
      rw [w303932]
      exact le_iSup₂ (f := fun (i : Fin T.boundary.length) (_ : i ∈ J) => T.boundary.get i) j hj
    have h1 := w249284 hle x
    rw [htop] at h1
    exact w431031 (top_le_iff.mp h1)
  obtain ⟨-, w937731⟩ := (w992416 T.w011900 T.boundary).mp hT.w240350
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := (w937731 x).w196662
  obtain ⟨V, w221249, hxV, hVU⟩ :=
    Opens.isBasis_iff_nbhd.mp T.scheme.isBasis_affineOpens hxU
  have hV : IsAffineOpen V := w221249
  have hex : ∀ j : Fin T.boundary.length, j ∈ J → ∃ t : Fin m, a (j : ℕ) = some t := by
    intro j hj
    have w713276 : a (j : ℕ) ≠ none := by
      intro hj'
      have htop := hnone (j : ℕ) j.isLt hj'
      have hx' := hxj j hj
      rw [List.get_eq_getElem] at hx'
      exact Scheme.IdealSheafData.w640278 _ htop hxU hx'
    exact Option.ne_none_iff_exists'.mp w713276
  choose F w633061 using hex
  have w688041 : Function.Injective
      (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2) := by
    intro p q h
    have h1 : a (q.1 : ℕ) = some (F p.1 p.2) := by
      rw [w633061 q.1 q.2]
      exact congrArg Option.some h.symm
    have h2 := hinj (p.1 : ℕ) p.1.isLt (q.1 : ℕ) q.1.isLt (F p.1 p.2) (w633061 p.1 p.2) h1
    exact Subtype.ext (Fin.val_injective h2)
  have hcard : (J.attach.image
      (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2)).card = J.card := by
    rw [Finset.card_image_of_injective _ w688041, Finset.card_attach]
  have hmem : ∀ t ∈ J.attach.image
      (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2),
      (c.v243971 hVU).v724479 t ∈ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := by
    intro t ht
    obtain ⟨p, -, w167635⟩ := Finset.mem_image.mp ht
    have hat : a (p.1 : ℕ) = some t := by
      rw [w633061 p.1 p.2]
      exact congrArg Option.some w167635
    have hU' := hsome (p.1 : ℕ) p.1.isLt t hat
    have hV' := w575961 hVU c _ {t} hU'
    have hx' := hxj p.1 p.2
    rw [List.get_eq_getElem] at hx'
    exact w996027 hV
      (c.v243971 hVU) t _ hV' x hxV hx'
  have w400025 := w772087 hV (c.v243971 hVU) x hxV
    (J.attach.image (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2)) hmem
  have hfin : topologicalKrullDim ↥T.scheme ≠ ⊤ := ne_of_lt hT.w658591
  have hlt := w540987 T.scheme x _ w400025 hfin
  rwa [hcard] at hlt

theorem w366998 (T : w933046.{u}) (hT : T.v225906)
    (J : Finset (Fin T.boundary.length)) (w513829 : (v932612 T.boundary J).Nonempty) :
    J.card < w217395 T.scheme := by
  obtain ⟨C, hC⟩ := w513829
  exact w394912 T hT J C hC

end w311695

end w947660

import Mathlib
import R.M61719
import R.M66304
import R.M80447
import R.M38357
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w974216

private theorem w673613 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Scheme.Hom.ker (f ≫ g) = Scheme.Hom.ker ((Scheme.Hom.ker f).subschemeι ≫ g) :=
  (w099550 f g).trans (w630929 g f.ker)

theorem comp {Y H X : Scheme.{u}} (σ : Y ⟶ H) [IsClosedImmersion σ]
    (ρ : H ⟶ X) [IsClosedImmersion ρ]
    {s : w129261 Y} {t : w129261 H} {u : w129261 X}
    (w744165 : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.v482225 i))
    (w070485 : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsNoetherian (u.v482225 i))
    (hst : w974216 σ s t) (htu : w974216 ρ t u) :
    w974216 (σ ≫ ρ) s u := by
  obtain ⟨w239942, a, w773709, ha0, hasq, hac, hak⟩ := hst
  obtain ⟨w667311, b, w810804, w055743, w651462, hbc, w051119⟩ := htu
  refine ⟨w239942.trans w667311, fun i hi => a i hi ≫ b i (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have w571671 : i ≤ t.length := by omega
    have := w773709 i hi
    have := w810804 i w571671
    show IsClosedImmersion (a i hi ≫ b i w571671)
    infer_instance
  · show (a 0 (Nat.zero_le _) ≫ b 0 (Nat.zero_le _)) ≫ u.isoZero.hom
      = s.isoZero.hom ≫ (σ ≫ ρ)
    rw [Category.assoc, w055743, ← Category.assoc, ha0, Category.assoc]
  · intro i hi
    have w571671 : i < t.length := by omega
    show (a (i + 1) hi ≫ b (i + 1) w571671) ≫ u.w058096 i
      = s.w058096 i ≫ (a i hi.le ≫ b i w571671.le)
    rw [Category.assoc, w651462 i w571671, ← Category.assoc, hasq i hi, Category.assoc]
  · intro i hi
    have w571671 : i < t.length := by omega
    have := w773709 i hi.le
    have := w810804 i w571671.le
    show u.center i = w896909 (a i hi.le ≫ b i w571671.le) (s.center i)
    rw [hbc i w571671, hac i hi, w725760]
  · intro i hi
    have w571671 : i < t.length := by omega
    have hiu : i < u.length := by omega
    have := w810804 i w571671.le
    have := w810804 (i + 1) w571671
    have := w773709 i hi.le
    have := w773709 (i + 1) hi
    have := w744165 (i + 1) w571671
    have := w070485 (i + 1) hiu
    have w441061 : Scheme.Hom.ker (b (i + 1) w571671)
        = w138317 (u.w058096 i)
            (Scheme.Hom.ker ((t.center i).subschemeι ≫ b i w571671.le))
            (Scheme.Hom.ker (b i w571671.le)) := by
      rw [w051119 i w571671, hbc i w571671, w630929]
    have key := w507550 (b i w571671.le) (t.center i)
      (Scheme.Hom.ker (a i hi.le)) (t.w058096 i) (u.w058096 i) (b (i + 1) w571671)
      (w651462 i w571671) w441061
    have hL : Scheme.Hom.ker (a (i + 1) hi ≫ b (i + 1) w571671)
        = Scheme.Hom.ker ((w138317 (t.w058096 i) (t.center i)
            (Scheme.Hom.ker (a i hi.le))).subschemeι ≫ b (i + 1) w571671) := by
      rw [w673613, hak i hi]
    have hD : Scheme.Hom.ker (a i hi.le ≫ b i w571671.le)
        = Scheme.Hom.ker ((Scheme.Hom.ker (a i hi.le)).subschemeι ≫ b i w571671.le) :=
      w673613 _ _
    have hC : u.center i = Scheme.Hom.ker ((t.center i).subschemeι ≫ b i w571671.le) := by
      rw [hbc i w571671, w630929]
    show Scheme.Hom.ker (a (i + 1) hi ≫ b (i + 1) w571671)
      = w138317 (u.w058096 i) (u.center i)
          (Scheme.Hom.ker (a i hi.le ≫ b i w571671.le))
    rw [hL, key, hC, hD]

theorem w198772 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {s s' : w129261 S} {t : w129261 X}
    (hs : s.v472058 s') (h : w974216 j s t) :
    w974216 j s' t := by
  obtain ⟨hlen, e, h0, w740053, hce⟩ := hs
  have hpb : w095652 (𝟙 S) s' s := by
    refine ⟨hlen.symm, fun i hi => (e i (by omega)).inv, ?_, ?_, ?_⟩
    · show (e 0 (Nat.zero_le _)).inv ≫ s.isoZero.hom = s'.isoZero.hom ≫ 𝟙 S
      rw [Category.comp_id, ← h0, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    · intro i hi
      have hi' : i < s.length := by omega
      have hsq : (e (i + 1) hi').inv ≫ s.w058096 i
          = s'.w058096 i ≫ (e i hi'.le).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, w740053 i hi', Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      show IsPullback ((e (i + 1) hi').inv) (s'.w058096 i) (s.w058096 i)
        ((e i hi'.le).inv)
      exact IsPullback.of_horiz_isIso ⟨hsq⟩
    · intro i hi
      have hi' : i < s.length := by omega
      have h1 : w896909 (e i hi'.le).hom ((s'.center i).comap (e i hi'.le).hom)
          = w896909 (e i hi'.le).hom (s.center i) := by rw [hce i hi']
      rw [w045207] at h1
      have h2 : inv (e i hi'.le).hom = (e i hi'.le).inv :=
        IsIso.inv_eq_of_hom_inv_id (Iso.hom_inv_id (e i hi'.le))
      show s'.center i = (s.center i).comap ((e i hi'.le).inv)
      rw [h1, w719630, h2]
  exact w974216.w361433 (𝟙 S) j j (Category.id_comp j).symm hpb h

theorem w476908 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {s s' : w129261 S} {t t' : w129261 X}
    (hs : s.v472058 s') (ht : t.v472058 t') (h : w974216 j s t) :
    w974216 j s' t' :=
  w974216.v230986 j (w198772 j hs h) ht

end w974216

end w947660

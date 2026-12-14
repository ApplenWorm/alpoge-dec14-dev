import Mathlib
import R.M92452
import R.M25534
import R.M61719
import R.M98547
import R.M80447
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

structure w505513 {S X : Scheme.{u}} (j : S ⟶ X) (w175482 : w129261 S) (B : w129261 X) where
  w474677 : w175482.length = B.length
  σ : ∀ i : ℕ, i ≤ B.length → (w175482.v482225 i ⟶ B.v482225 i)
  w054240 : ∀ (i : ℕ) (hi : i ≤ B.length), IsClosedImmersion (σ i hi)
  zero : σ 0 (Nat.zero_le B.length) ≫ B.isoZero.hom = w175482.isoZero.hom ≫ j
  square : ∀ (i : ℕ) (hi : i < B.length),
    σ (i + 1) hi ≫ B.w058096 i = w175482.w058096 i ≫ σ i hi.le
  center : ∀ (i : ℕ) (hi : i < B.length),
    B.center i = w896909 (σ i hi.le) (w175482.center i)

private theorem w099550 {W A B : Scheme.{u}} (g : W ⟶ A) (w : A ⟶ B) :
    (g ≫ w).ker = w896909 w g.ker :=
  Scheme.Hom.ker_comp g w

private theorem w989217 {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (J : A.IdealSheafData) :
    (w896909 f J).comap f = J := by
  rw [show w896909 f J = J.map f from w244024 ..]
  exact w711317 f J

private theorem w573011 {X : Scheme.{u}} (B B' : w129261 X) (i : ℕ)
    (hi : i < B.length) (hi' : i < B'.length) (f : B.v482225 i ≅ B'.v482225 i)
    (hf : (B'.center i).comap f.hom = B.center i) :
    ∃ g : B.v482225 (i + 1) ≅ B'.v482225 (i + 1),
      g.hom ≫ B'.w058096 i = B.w058096 i ≫ f.hom := by
  have hB := B.w836267 i hi
  have hB' := B'.w836267 i hi'
  have w010438 : w700544 ((B.center i).comap (B.w058096 i)) := hB.1
  have w187691 : w700544 ((B'.center i).comap (B'.w058096 i)) := hB'.1
  have hinv : (B.center i).comap f.inv = B'.center i := by
    rw [← hf, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  have c1 : w700544 ((B'.center i).comap (B.w058096 i ≫ f.hom)) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hf]
    exact w010438
  have c2 : w700544 ((B.center i).comap (B'.w058096 i ≫ f.inv)) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hinv]
    exact w187691
  obtain ⟨a, ha⟩ := (hB'.2 _ (B.w058096 i ≫ f.hom) c1).exists
  obtain ⟨b, hb⟩ := (hB.2 _ (B'.w058096 i ≫ f.inv) c2).exists
  have hab : a ≫ b = 𝟙 _ := by
    refine (hB.2 _ (B.w058096 i) w010438).unique ?_ ?_
    · rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    · rw [Category.id_comp]
  have hba : b ≫ a = 𝟙 _ := by
    refine (hB'.2 _ (B'.w058096 i) w187691).unique ?_ ?_
    · rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    · rw [Category.id_comp]
  exact ⟨⟨a, b, hab, hba⟩, ha⟩

private theorem w358685 {S X : Scheme.{u}} {j : S ⟶ X}
    {w175482 : w129261 S} {B B' : w129261 X}
    (d : w505513 j w175482 B) (d' : w505513 j w175482 B')
    (i : ℕ) (hi : i < B.length) (hi' : i < B'.length)
    (f : B.v482225 i ≅ B'.v482225 i) (hf : d.σ i hi.le ≫ f.hom = d'.σ i hi'.le) :
    (B'.center i).comap f.hom = B.center i := by
  rw [d'.center i hi', ← hf, w725760, w989217, d.center i hi]

namespace w505513

theorem v221347 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {w175482 : w129261 S} {B : w129261 X} (h : w974216 j w175482 B) :
    Nonempty (w505513 j w175482 B) := by
  obtain ⟨hlen, σ, hci, h0, w424931, w951016, w441061⟩ := h
  refine ⟨⟨hlen, fun i hi => σ i (by omega), fun i hi => hci i _, ?_, ?_, ?_⟩⟩
  · exact h0
  · intro i hi
    exact w424931 i (by omega)
  · intro i hi
    exact w951016 i (by omega)

theorem w290287 {S X : Scheme.{u}} {j : S ⟶ X}
    {w175482 : w129261 S} {B B' : w129261 X}
    (d : w505513 j w175482 B) (d' : w505513 j w175482 B') :
    B.length = B'.length :=
  d.w474677 ▸ d'.w474677

theorem v831783 {S X : Scheme.{u}} {j : S ⟶ X} [IsClosedImmersion j]
    {w175482 : w129261 S} {B B' : w129261 X}
    (d : w505513 j w175482 B) (d' : w505513 j w175482 B') :
    B.v472058 B' := by
  have w257914 : B.length = B'.length := w290287 d d'
  have w862524 : w175482.length = B.length := d.w474677
  have key : ∀ n : ℕ, n ≤ B.length →
      ∃ e : ∀ i : ℕ, i ≤ n → (B.v482225 i ≅ B'.v482225 i),
        (∀ (i : ℕ) (hi : i ≤ n) (h1 : i ≤ B.length) (h2 : i ≤ B'.length),
            d.σ i h1 ≫ (e i hi).hom = d'.σ i h2) ∧
        ((e 0 (Nat.zero_le n)).hom ≫ B'.isoZero.hom = B.isoZero.hom) ∧
        (∀ (i : ℕ) (hi : i + 1 ≤ n),
            (e (i + 1) hi).hom ≫ B'.w058096 i
              = B.w058096 i ≫ (e i (Nat.le_of_succ_le hi)).hom) := by
    intro n
    induction n with
    | zero =>
        intro _
        refine ⟨fun i hi => eqToIso (congrArg B.v482225 (Nat.le_zero.mp hi)) ≪≫
          (B.isoZero ≪≫ B'.isoZero.symm) ≪≫
          eqToIso (congrArg B'.v482225 (Nat.le_zero.mp hi).symm), ?_, ?_, ?_⟩
        · intro i hi h1 h2
          obtain rfl : i = 0 := Nat.le_zero.mp hi
          have hz : d.σ 0 h1 ≫ B.isoZero.hom = d'.σ 0 h2 ≫ B'.isoZero.hom :=
            d.zero.trans d'.zero.symm
          have hgoal : d.σ 0 h1 ≫ B.isoZero.hom ≫ B'.isoZero.inv = d'.σ 0 h2 := by
            rw [← Category.assoc, hz, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          simpa using hgoal
        · simp
        · intro i hi
          exact absurd hi (Nat.not_succ_le_zero i)
    | succ n ih =>
        intro hn1
        obtain ⟨e, hσ, h0, hsq⟩ := ih (by omega)
        have hnB : n < B.length := by omega
        have w116156 : n < B'.length := by omega
        have hnS : n < w175482.length := by omega
        have w362383 : (B'.center n).comap (e n le_rfl).hom = B.center n :=
          w358685 d d' n hnB w116156 (e n le_rfl)
            (hσ n le_rfl hnB.le w116156.le)
        obtain ⟨g, hg⟩ := w573011 B B' n hnB w116156 (e n le_rfl) w362383
        refine ⟨fun i hi => if w660186 : i ≤ n then e i w660186 else
            eqToIso (congrArg B.v482225 (by omega : i = n + 1)) ≪≫ g ≪≫
              eqToIso (congrArg B'.v482225 (by omega : n + 1 = i)), ?_, ?_, ?_⟩
        · intro i hi h1 h2
          by_cases w660186 : i ≤ n
          · simp only [dif_pos w660186]
            exact hσ i w660186 h1 h2
          · have w278394 : i = n + 1 := by omega
            subst w278394
            simp only [dif_neg w660186, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
              Category.id_comp, Category.comp_id]
            have w228867 : (B'.center n).comap (d'.σ n w116156.le) = w175482.center n := by
              have := d'.w054240            n w116156.le
              rw [d'.center n w116156, show w896909 (d'.σ n w116156.le) (w175482.center n)
                  = (w175482.center n).map (d'.σ n w116156.le) from w244024 ..,
                w711317]
            have w846563 : w700544
                ((B'.center n).comap (w175482.w058096 n ≫ d'.σ n w116156.le)) := by
              rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, w228867]
              exact (w175482.w836267        n hnS).1
            have w424931 : (d.σ (n + 1) hnB ≫ g.hom) ≫ B'.w058096 n
                = w175482.w058096 n ≫ d'.σ  n w116156.le := by
              rw [Category.assoc, hg, ←     Category.assoc, d.square n hnB, Category.assoc,
                hσ n le_rfl hnB.le w116156.le]
            exact ((B'.w836267              n w116156).2 _
              (w175482.w058096 n ≫ d'.σ n w116156.le) w846563).unique w424931 (d'.square n w116156)
        · have w808970 : (0 : ℕ) ≤ n := Nat.zero_le n
          simp only [dif_pos w808970]
          exact h0
        · intro i hi
          by_cases w660186 : i + 1 ≤ n
          · have w012825 : i ≤ n := Nat.le_of_succ_le w660186
            simp only [dif_pos w660186, dif_pos w012825]
            exact hsq i w660186
          · have w749045 : i = n := by omega
            have w986051 : i ≤ n := le_of_eq w749045
            subst w749045
            simp only [dif_neg w660186, dif_pos w986051, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
              Category.id_comp, Category.comp_id]
            exact hg
  obtain ⟨e, hσ, h0, hsq⟩ := key B.length le_rfl
  refine ⟨w257914, e, h0, ?_, ?_⟩
  · intro i hi
    exact hsq i hi
  · intro i hi
    exact w358685 d d' i hi (by omega) (e i hi.le)
      (hσ i hi.le hi.le (by omega))

end w505513

theorem w974216.w318296 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {w175482 : w129261 S} {B B' : w129261 X}
    (h : w974216 j w175482 B) (h' : w974216 j w175482 B') :
    B.v472058 B' := by
  obtain ⟨d⟩ := w505513.v221347 j h
  obtain ⟨d'⟩ := w505513.v221347 j h'
  exact d.v831783 d'

end w947660

import Mathlib
import R.M61719
import R.M98547
import R.M19847
import R.M95276
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

private theorem w483205 {X : Scheme.{u}} (u : w129261 X) {a : ℕ}
    (h : a ≤ a) : u.v105279 h = 𝟙 (u.v482225 a) := by
  have h0 : (CategoryTheory.homOfLE h).op = 𝟙 (Opposite.op a) := rfl
  rw [u.w699918, h0, CategoryTheory.Functor.map_id]

theorem w129261.w974842 {X : Scheme.{u}} (s t : w129261 X) (L : ℕ)
    (e : ∀ i : ℕ, i ≤ L → (s.v482225 i ≅ t.v482225 i))
    (w424931 : ∀ i : ℕ, ∀ hi : i < L,
      (e (i + 1) hi).hom ≫ t.w058096 i = s.w058096 i ≫ (e i hi.le).hom) :
    ∀ a b : ℕ, ∀ hab : a ≤ b, ∀ hb : b ≤ L,
      (e b hb).hom ≫ t.v105279 hab = s.v105279 hab ≫ (e a (hab.trans hb)).hom := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base =>
      intro hb
      have ht : t.v105279 (le_refl a) = 𝟙 (t.v482225 a) := w483205 t (le_refl a)
      have hs : s.v105279 (le_refl a) = 𝟙 (s.v482225 a) := w483205 s (le_refl a)
      rw [ht, hs, Category.comp_id, Category.id_comp]
  | succ n hn ih =>
      intro hb
      have hn' : n ≤ L := Nat.le_of_succ_le hb
      have h1 : n ≤ n + 1 := Nat.le_succ n
      rw [← t.w579160 hn h1, ← s.w579160 hn h1, ← t.w576399 n,
        ← s.w576399 n, ← Category.assoc, w424931 n hb, Category.assoc, ih hn']
      simp

theorem w129261.w278859 {X : Scheme.{u}} (s t : w129261 X) (L : ℕ)
    (e : ∀ i : ℕ, i ≤ L → (s.v482225 i ≅ t.v482225 i))
    (w424931 : ∀ i : ℕ, ∀ hi : i < L,
      (e (i + 1) hi).hom ≫ t.w058096 i = s.w058096 i ≫ (e i hi.le).hom)
    (w579418 : (e 0 (Nat.zero_le _)).hom ≫ t.isoZero.hom = s.isoZero.hom) :
    ∀ b : ℕ, ∀ hb : b ≤ L, (e b hb).hom ≫ t.w011900 b = s.w011900 b := by
  intro b hb
  have hd := w947660.w129261.w974842 s t L e w424931 0 b (Nat.zero_le b) hb
  have h0 : (e 0 ((Nat.zero_le b).trans hb)).hom ≫ t.isoZero.hom = s.isoZero.hom := w579418
  rw [w947660.w129261.w521459, w947660.w129261.w521459, ← Category.assoc,
    hd, Category.assoc, h0]

theorem w677716 {X' X : Scheme.{u}}
    (t : w129261 X') (s : w129261 X) (L : ℕ)
    (σ : ∀ i : ℕ, i ≤ L → (t.v482225 i ⟶ s.v482225 i))
    (w424931 : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (σ (i + 1) hi) (t.w058096 i) (s.w058096 i) (σ i hi.le)) :
    ∀ a b : ℕ, ∀ hab : a ≤ b, ∀ hb : b ≤ L,
      IsPullback (σ b hb) (t.v105279 hab) (s.v105279 hab) (σ a (hab.trans hb)) := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base =>
      intro hb
      rw [w483205, w483205]
      exact (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  | succ b hab ih =>
      intro hb
      have hlt : b < L := hb
      have key := (w424931 b hlt).paste_vert (ih hlt.le)
      have e₁ : t.w058096 b ≫ t.v105279 hab = t.v105279 (hab.trans (Nat.le_succ b)) := by
        rw [w129261.w576399, w129261.w579160]
      have e₂ : s.w058096 b ≫ s.v105279 hab = s.v105279 (hab.trans (Nat.le_succ b)) := by
        rw [w129261.w576399, w129261.w579160]
      rw [e₁, e₂] at key
      exact key

theorem w232367 {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : w129261 X') (s : w129261 X) (L : ℕ)
    (σ : ∀ i : ℕ, i ≤ L → (t.v482225 i ⟶ s.v482225 i))
    (w579418 : σ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (w424931 : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (σ (i + 1) hi) (t.w058096 i) (s.w058096 i) (σ i hi.le)) :
    ∀ b : ℕ, ∀ hb : b ≤ L,
      IsPullback (σ b hb) (t.w011900 b) (s.w011900 b) g := by
  intro b hb
  have hA := w677716 t s L σ w424931 0 b (Nat.zero_le b) hb
  have hsq : CommSq t.isoZero.hom (σ 0 ((Nat.zero_le b).trans hb)) g s.isoZero.hom :=
    ⟨w579418.symm⟩
  have hB : IsPullback (σ 0 ((Nat.zero_le b).trans hb)) t.isoZero.hom s.isoZero.hom g :=
    (IsPullback.of_horiz_isIso hsq).flip
  rw [t.w521459 b, s.w521459 b]
  exact hA.paste_vert hB

theorem w626638 {X' X : Scheme.{u}} (g : X' ⟶ X)
    [AlgebraicGeometry.Surjective g]
    (t : w129261 X') (s : w129261 X) (L : ℕ)
    (σ : ∀ i : ℕ, i ≤ L → (t.v482225 i ⟶ s.v482225 i))
    (w579418 : σ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (w424931 : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (σ (i + 1) hi) (t.w058096 i) (s.w058096 i) (σ i hi.le)) :
    ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Surjective (σ i hi) := by
  intro i hi
  have hsq : IsPullback (σ i hi) (t.w011900 i) (s.w011900 i) g :=
    w232367 g t s L σ w579418 w424931 i hi
  have hg : AlgebraicGeometry.Surjective g := inferInstance
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) hsq.flip hg

namespace w095652

theorem comp {X'' X' X : Scheme.{u}} {ψ : X'' ⟶ X'} {φ : X' ⟶ X}
    {u : w129261 X''} {t : w129261 X'} {s : w129261 X}
    (hu : w095652 ψ u t) (ht : w095652 φ t s) :
    w095652 (ψ ≫ φ) u s := by
  obtain ⟨w239942, σ, w922698, hp1, hc1⟩ := hu
  obtain ⟨w667311, τ, hz2, hp2, w009678⟩ := ht
  have hle : ∀ i : ℕ, i ≤ u.length → i ≤ t.length := fun i hi => by omega
  have hlt : ∀ i : ℕ, i < u.length → i < t.length := fun i hi => by omega
  refine ⟨w239942.trans w667311, fun i hi => σ i hi ≫ τ i (hle i hi), ?_, ?_, ?_⟩
  · rw [Category.assoc, hz2, ← Category.assoc, w922698, Category.assoc]
  · intro i hi
    exact (hp1 i hi).paste_horiz (hp2 i (hlt i hi))
  · intro i hi
    rw [hc1 i hi, w009678 i (hlt i hi)]
    simp [Scheme.IdealSheafData.comap_comp]

theorem w548173 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : w129261 X'} {s : w129261 X}
    (h : w095652 g t s) (he : t.v472058 t') :
    w095652 g t' s := by
  have hlen : t.length = s.length := h.1
  obtain ⟨σ, w579418, hpb, w362383⟩ := h.2
  have hlen' : t.length = t'.length := he.1
  obtain ⟨e, w443011, w118027, w710443⟩ := he.2
  have hconv : ∀ i : ℕ, i ≤ t'.length → i ≤ t.length := fun i hi => by omega
  refine ⟨hlen'.symm.trans hlen,
    fun i hi => (e i (hconv i hi)).inv ≫ σ i (hconv i hi), ?_, ?_, ?_⟩
  · have key : ((e 0 (hconv 0 (Nat.zero_le t'.length))).inv ≫
        σ 0 (hconv 0 (Nat.zero_le t'.length))) ≫ s.isoZero.hom = t'.isoZero.hom ≫ g := by
      rw [Category.assoc, w579418, Iso.inv_comp_eq, ← Category.assoc, w443011]
    exact key
  · intro i hi
    have hi' : i < t.length := by omega
    have hsq : CommSq (e (i + 1) hi').inv (t'.w058096 i) (t.w058096 i) (e i hi'.le).inv := by
      refine ⟨?_⟩
      rw [Iso.inv_comp_eq, ← Category.assoc, w118027 i hi', Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    exact (IsPullback.of_horiz_isIso hsq).paste_horiz (hpb i hi')
  · intro i hi
    have hi' : i < t.length := by omega
    have key : t'.center i = (s.center i).comap ((e i hi'.le).inv ≫ σ i hi'.le) := by
      rw [Scheme.IdealSheafData.comap_comp, ← w362383 i hi', ← w710443 i hi',
        ← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
    exact key

theorem w661406 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : w129261 X'} {s s' : w129261 X}
    (h : w095652 g t s) (he : s.v472058 s') :
    w095652 g t s' := by
  obtain ⟨w239942, σ, w922698, hp1, hc1⟩ := h
  obtain ⟨w667311, e, hz2, hp2, w009678⟩ := he
  have hle : ∀ i : ℕ, i ≤ t.length → i ≤ s.length := fun i hi => by omega
  have hlt : ∀ i : ℕ, i < t.length → i < s.length := fun i hi => by omega
  refine ⟨w239942.trans w667311, fun i hi => σ i hi ≫ (e i (hle i hi)).hom, ?_, ?_, ?_⟩
  · rw [Category.assoc, hz2]
    exact w922698
  · intro i hi
    refine (hp1 i hi).paste_horiz ?_
    exact IsPullback.of_horiz_isIso ⟨hp2 i (hlt i hi)⟩
  · intro i hi
    have h2 := w009678 i (hlt i hi)
    rw [hc1 i hi, ← h2]
    simp [Scheme.IdealSheafData.comap_comp]

private theorem w321977 {X : Scheme.{u}} (s : w129261 X) :
    s.w011900 0 = s.isoZero.hom := by
  rw [w129261.w521459, w483205 s (le_refl 0), Category.id_comp]

private theorem w629135 {X : Scheme.{u}} (s : w129261 X) (i : ℕ) :
    s.w058096 i ≫ s.w011900 i = s.w011900 (i + 1) := by
  rw [w129261.w576399, w129261.w258410]

theorem v633342 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : w129261 X'} {s : w129261 X}
    (h : w095652 g t s) (h' : w095652 g t' s) :
    t.v472058 t' := by
  obtain ⟨hl, σ, hz, hp, hc⟩ := h
  obtain ⟨hl', τ, hz', hp', hc'⟩ := h'
  have hlen : t.length ≤ t'.length := le_of_eq (hl.trans hl'.symm)
  have hA : ∀ i : ℕ, ∀ hi : i ≤ t.length,
      IsPullback (σ i hi) (t.w011900 i) (s.w011900 i) g :=
    w232367 g t s t.length σ hz hp
  have hB : ∀ i : ℕ, ∀ hi : i ≤ t'.length,
      IsPullback (τ i hi) (t'.w011900 i) (s.w011900 i) g :=
    w232367 g t' s t'.length τ hz' hp'
  have key : ∀ i : ℕ, ∀ hi : i ≤ t.length, ∃ e : t.v482225 i ≅ t'.v482225 i,
      e.hom ≫ τ i (hi.trans hlen) = σ i hi ∧ e.hom ≫ t'.w011900 i = t.w011900 i :=
    fun i hi =>
      ⟨(hA i hi).isoIsPullback _ _ (hB i (hi.trans hlen)),
        (hA i hi).isoIsPullback_hom_fst _ _ (hB i (hi.trans hlen)),
        (hA i hi).isoIsPullback_hom_snd _ _ (hB i (hi.trans hlen))⟩
  choose e he1 w441559 using key
  refine ⟨hl.trans hl'.symm, e, ?_, ?_, ?_⟩
  · have h0 := w441559 0 (Nat.zero_le t.length)
    rwa [w321977 t', w321977 t] at h0
  · intro i hi
    have w264240 : i < t'.length := lt_of_lt_of_le hi hlen
    refine (hB i (hi.le.trans hlen)).hom_ext ?_ ?_
    · have w247127 : τ (i + 1) w264240 ≫ s.w058096 i = t'.w058096 i ≫ τ i w264240.le :=
        (hp' i w264240).w
      have w187560 : σ (i + 1) hi ≫ s.w058096 i = t.w058096 i ≫ σ i hi.le := (hp i hi).w
      rw [Category.assoc, Category.assoc, ← w247127, he1 i hi.le, ← Category.assoc,
        he1 (i + 1) hi]
      exact w187560
    · rw [Category.assoc, Category.assoc, w629135 t' i,
        w441559 (i + 1) hi, w441559 i hi.le, w629135 t i]
  · intro i hi
    have w264240 : i < t'.length := lt_of_lt_of_le hi hlen
    rw [hc' i w264240, hc i hi, ← he1 i hi.le]
    simp [Scheme.IdealSheafData.comap_comp]

theorem w775449 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : w129261 X'} {s : w129261 X}
    (h : w095652 g t s) (i : ℕ) (hi : i < s.length)
    (hs : s.center i = ⊤) : t.center i = ⊤ := by
  obtain ⟨hlen, σ, -, -, w362383⟩ := h
  have hi' : i < t.length := by omega
  rw [w362383 i hi', hs, Scheme.IdealSheafData.comap_top]

theorem w602709 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : w129261 X'} {s : w129261 X}
    (h : w095652 g t s)
    (ht : ∀ i : ℕ, i < t.length → t.center i ≠ ⊤) :
    ∀ i : ℕ, i < s.length → s.center i ≠ ⊤ := by
  obtain ⟨hlen, _, _, _, w362383⟩ := h
  intro i hi htop
  have hi' : i < t.length := by omega
  refine ht i hi' ?_
  rw [w362383 i hi', htop]
  simp

private theorem w782391 {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    [AlgebraicGeometry.Surjective f] (I : Z.IdealSheafData)
    (h : I.comap f = ⊤) : I = ⊤ := by
  refine (Scheme.IdealSheafData.support_eq_bot_iff I).mp ?_
  have hsup := Scheme.IdealSheafData.support_comap I f
  rw [h, Scheme.IdealSheafData.support_top] at hsup
  refine TopologicalSpace.Closeds.coe_eq_empty.mp (Set.eq_empty_of_forall_notMem ?_)
  intro z hz
  obtain ⟨y, hy⟩ := f.surjective z
  rw [← hy] at hz
  have h2 : y ∈ (⊥ : TopologicalSpace.Closeds ↥Y) := by
    rw [hsup]
    exact hz
  exact h2

theorem v173391 {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Surjective g]
    {t : w129261 X'} {s : w129261 X}
    (h : w095652 g t s) (i : ℕ) (hi : i < s.length) :
    t.center i = ⊤ ↔ s.center i = ⊤ := by
  refine ⟨?_, fun hs => w775449 h i hi hs⟩
  intro ht
  obtain ⟨hlen, σ, w579418, hpb, w362383⟩ := h
  have hi' : i < t.length := by omega
  have hsurj : AlgebraicGeometry.Surjective (σ i hi'.le) :=
    w626638 g t s t.length σ w579418 hpb i hi'.le
  have hc := w362383 i hi'
  rw [ht] at hc
  exact w782391 (σ i hi'.le) (s.center i) hc.symm

end w095652

end w947660

import Mathlib
import R.M92452
import R.M94334
import R.M61719
import R.M98547
import R.M66304
import R.M40628
import R.M19847
import R.M95276
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w376900 {X Y Z : Scheme.{u}} (e : X ≅ Y) (g : Y ⟶ Z) :
    Set.range (e.hom ≫ g).base = Set.range g.base := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨e.hom.base x, rfl⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨e.inv.base y, ?_⟩
    show g.base (e.hom.base (e.inv.base y)) = g.base y
    rw [Scheme.inv_hom_apply]

private theorem w750718 {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]

private theorem w258001 {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J) (x : ↥X)
    (hx : x ∈ J.support) : x ∈ I.support :=
  Scheme.IdealSheafData.support_antitone h hx

private theorem w458478 {X : Scheme.{u}} (I : X.IdealSheafData) (x : ↥X)
    (hx : x ∈ I.support) : ∃ z, I.subschemeι.base z = x := by
  have h := Scheme.IdealSheafData.range_subschemeι I
  have hmem : x ∈ Set.range ⇑I.subschemeι := by
    rw [h]
    exact hx
  obtain ⟨z, hz⟩ := hmem
  exact ⟨z, hz⟩

private theorem w098841 {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (x : ↥X)
    (hx : f.base x ∈ Set.range g.base) : ∃ z, (Limits.pullback.fst f g).base z = x := by
  have h := Scheme.Pullback.range_fst f g
  rw [Set.ext_iff] at h
  exact (h x).mpr hx

private theorem v880321 {X' X S : Scheme.{u}} {g : X' ⟶ X} {s : S ⟶ X}
    {Q : Scheme.{u}} {p : Q ⟶ S} {q : Q ⟶ X'} (h : IsPullback p q s g) (x : ↥S)
    (hx : s.base x ∈ Set.range g.base) : ∃ y : ↥Q, p.base y = x := by
  have h1 : Set.range p.base = Set.range (Limits.pullback.fst s g).base := by
    rw [← h.isoPullback_hom_fst]
    exact w376900 h.isoPullback _
  obtain ⟨z, hz⟩ := w098841 s g x hx
  have hmem : x ∈ Set.range p.base := by
    rw [h1]
    exact ⟨z, hz⟩
  exact hmem

def w654021 : Prop :=
  ∀ (X Y S T : Scheme.{u}) (π : Y ⟶ X) (Z : X.IdealSheafData), w718279 π Z →
    ∀ f g : S ⟶ X, Z.comap f = Z.comap g →
      ∀ ρ : T ⟶ S, w718279 ρ (Z.comap f) →
        ∀ f' g' : T ⟶ Y, f' ≫ π = ρ ≫ f → g' ≫ π = ρ ≫ g →
          ∀ a : S.IdealSheafData, a.subschemeι ≫ f = a.subschemeι ≫ g →
            ∀ c : T.IdealSheafData,
              w642662 ρ (Z.comap f) * c = a.comap ρ →
              c.subschemeι ≫ f' = c.subschemeι ≫ g'

variable {V P : Scheme.{u}}

structure w410976 (C : w129261 V) (B₁ B₂ : w129261 P) (L : ℕ)
    (σ₁ : ∀ i : ℕ, i ≤ L → (C.v482225 i ⟶ B₁.v482225 i))
    (σ₂ : ∀ i : ℕ, i ≤ L → (C.v482225 i ⟶ B₂.v482225 i))
    (a : ∀ i : ℕ, (C.v482225 i).IdealSheafData) (i : ℕ) where
  iso : B₁.v482225 i ≅ B₂.v482225 i
  compat : ∀ hi : i ≤ L,
    (a i).subschemeι ≫ σ₁ i hi = (a i).subschemeι ≫ σ₂ i hi ≫ iso.inv

structure w441920 (f g : V ⟶ P) (C : w129261 V) (B₁ B₂ : w129261 P) (L : ℕ)
    (σ₁ : ∀ i : ℕ, i ≤ L → (C.v482225 i ⟶ B₁.v482225 i))
    (σ₂ : ∀ i : ℕ, i ≤ L → (C.v482225 i ⟶ B₂.v482225 i))
    (a : ∀ i : ℕ, (C.v482225 i).IdealSheafData) : Prop where
  w609025 :
    (a 0).subschemeι ≫ C.isoZero.hom ≫ f = (a 0).subschemeι ≫ C.isoZero.hom ≫ g
  w382064 : ∀ i : ℕ, i < L → w718279 (B₁.w058096 i) (B₁.center i)
  w563505 : ∀ i : ℕ, i < L → w718279 (B₂.w058096 i) (B₂.center i)
  w393476 : ∀ i : ℕ, i < L → w718279 (C.w058096 i) (C.center i)
  w723795 : ∀ i : ℕ, i < L →
    w642662 (C.w058096 i) (C.center i) * a (i + 1) = (a i).comap (C.w058096 i)
  w919574 : ∀ i : ℕ, i < L → a i ≤ C.center i
  w980087 : ∀ i : ℕ, ∀ hi : i < L, C.center i = (B₁.center i).comap (σ₁ i hi.le)
  w760625 : ∀ i : ℕ, ∀ hi : i < L, C.center i = (B₂.center i).comap (σ₂ i hi.le)
  w332379 : ∀ i : ℕ, i < L → ∀ x ∈ (B₁.center i).support,
    (B₁.w011900 i).base x ∈ Set.range f.base
  w200550 : ∀ i : ℕ, i < L → ∀ x ∈ (B₂.center i).support,
    (B₂.w011900 i).base x ∈ Set.range g.base
  w669950 : w654021.{u}
  w653262 : ∀ i : ℕ, i < L → ∀ J : (B₁.v482225 i).IdealSheafData,
    (B₁.center i).support ≤ J.support → J ≤ B₁.center i
  w537769 : ∀ i : ℕ, i < L → ∀ J : (B₂.v482225 i).IdealSheafData,
    (B₂.center i).support ≤ J.support → J ≤ B₂.center i
  pullback₁ : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (σ₁ (i + 1) hi) (C.w058096 i) (B₁.w058096 i) (σ₁ i hi.le)
  pullback₂ : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (σ₂ (i + 1) hi) (C.w058096 i) (B₂.w058096 i) (σ₂ i hi.le)
  zero₁ : σ₁ 0 (Nat.zero_le _) ≫ B₁.isoZero.hom = C.isoZero.hom ≫ f
  zero₂ : σ₂ 0 (Nat.zero_le _) ≫ B₂.isoZero.hom = C.isoZero.hom ≫ g

variable {f g : V ⟶ P} {C : w129261 V} {B₁ B₂ : w129261 P} {L : ℕ}
  {σ₁ : ∀ i : ℕ, i ≤ L → (C.v482225 i ⟶ B₁.v482225 i)}
  {σ₂ : ∀ i : ℕ, i ≤ L → (C.v482225 i ⟶ B₂.v482225 i)}
  {a : ∀ i : ℕ, (C.v482225 i).IdealSheafData}

theorem w441920.w388204 (hd : w441920 f g C B₁ B₂ L σ₁ σ₂ a)
    (i : ℕ) (hi : i < L) (x : ↥(B₁.v482225 i)) (hx : x ∈ (B₁.center i).support) :
    ∃ y : ↥(C.v482225 i), (σ₁ i hi.le).base y = x := by
  have hsq : IsPullback (σ₁ i hi.le) (C.w011900 i) (B₁.w011900 i) f :=
    w232367 f C B₁ L σ₁ hd.zero₁ hd.pullback₁ i hi.le
  exact v880321 hsq x (hd.w332379 i hi x hx)

theorem w441920.w610245 (hd : w441920 f g C B₁ B₂ L σ₁ σ₂ a)
    (i : ℕ) (hi : i < L) (x : ↥(B₂.v482225 i)) (hx : x ∈ (B₂.center i).support) :
    ∃ y : ↥(C.v482225 i), (σ₂ i hi.le).base y = x := by
  have hsq : IsPullback (σ₂ i hi.le) (C.w011900 i) (B₂.w011900 i) g :=
    w232367 g C B₂ L σ₂ hd.zero₂ hd.pullback₂ i hi.le
  exact v880321 hsq x (hd.w200550 i hi x hx)

theorem w550947 (hd : w441920 f g C B₁ B₂ L σ₁ σ₂ a) :
    ∀ hi : (0 : ℕ) ≤ L,
      (a 0).subschemeι ≫ σ₁ 0 hi =
        (a 0).subschemeι ≫ σ₂ 0 hi ≫ (B₁.isoZero ≪≫ B₂.isoZero.symm).inv := by
  intro hi
  have h1 : σ₁ 0 hi ≫ B₁.isoZero.hom = C.isoZero.hom ≫ f := hd.zero₁
  have h2 : σ₂ 0 hi ≫ B₂.isoZero.hom = C.isoZero.hom ≫ g := hd.zero₂
  have h0 := hd.w609025
  rw [← cancel_mono B₁.isoZero.hom]
  simp only [Category.assoc, Iso.trans_inv, Iso.symm_inv, Iso.inv_hom_id, Category.comp_id]
  rw [h1, h2]
  exact h0

def w257600 (hd : w441920 f g C B₁ B₂ L σ₁ σ₂ a) :
    w410976 C B₁ B₂ L σ₁ σ₂ a 0 where
  iso := B₁.isoZero ≪≫ B₂.isoZero.symm
  compat := w550947 hd

theorem w975126 (hd : w441920 f g C B₁ B₂ L σ₁ σ₂ a) :
    (w257600 hd).iso.hom ≫ B₂.isoZero.hom = B₁.isoZero.hom := by
  show (B₁.isoZero ≪≫ B₂.isoZero.symm).hom ≫ B₂.isoZero.hom = B₁.isoZero.hom
  simp

theorem w410976.w516976 (hd : w441920 f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : w410976 C B₁ B₂ L σ₁ σ₂ a i) :
    (B₂.center i).comap st.iso.hom = B₁.center i := by
  have w036682 : ∀ y : ↥(C.v482225 i), y ∈ (C.center i).support →
      (σ₁ i hi.le).base y = st.iso.inv.base ((σ₂ i hi.le).base y) := by
    intro y hy
    have hy2 : y ∈ (a i).support := w258001 (hd.w919574 i hi) y hy
    obtain ⟨z, hz⟩ := w458478 (a i) y hy2
    have e1 : ((a i).subschemeι ≫ σ₁ i hi.le).base z
        = ((a i).subschemeι ≫ σ₂ i hi.le ≫ st.iso.inv).base z := by
      rw [st.compat hi.le]
    have e2 : (σ₁ i hi.le).base ((a i).subschemeι.base z)
        = st.iso.inv.base ((σ₂ i hi.le).base ((a i).subschemeι.base z)) := e1
    rw [hz] at e2
    exact e2
  have h1 : (B₁.center i).support ≤ ((B₂.center i).comap st.iso.hom).support := by
    intro x hx
    obtain ⟨y, hy⟩ := hd.w388204 i hi x hx
    have hyc : y ∈ (C.center i).support := by
      rw [hd.w980087 i hi, Scheme.IdealSheafData.w987728, hy]
      exact hx
    have hy2 : (σ₂ i hi.le).base y ∈ (B₂.center i).support := by
      have := hyc
      rw [hd.w760625 i hi, Scheme.IdealSheafData.w987728] at this
      exact this
    rw [Scheme.IdealSheafData.w987728]
    have hx' : x = st.iso.inv.base ((σ₂ i hi.le).base y) := by
      rw [← hy]
      exact w036682 y hyc
    rw [hx', Scheme.inv_hom_apply]
    exact hy2
  have h2 : (B₂.center i).support ≤ ((B₁.center i).comap st.iso.inv).support := by
    intro x hx
    obtain ⟨y, hy⟩ := hd.w610245 i hi x hx
    have hyc : y ∈ (C.center i).support := by
      rw [hd.w760625 i hi, Scheme.IdealSheafData.w987728, hy]
      exact hx
    have hy1 : (σ₁ i hi.le).base y ∈ (B₁.center i).support := by
      have := hyc
      rw [hd.w980087 i hi, Scheme.IdealSheafData.w987728] at this
      exact this
    rw [Scheme.IdealSheafData.w987728, ← hy, ← w036682 y hyc]
    exact hy1
  have w399561 : (B₂.center i).comap st.iso.hom ≤ B₁.center i :=
    hd.w653262 i hi _ h1
  have w400025 : (B₁.center i).comap st.iso.inv ≤ B₂.center i :=
    hd.w537769 i hi _ h2
  have w689217 : B₁.center i ≤ (B₂.center i).comap st.iso.hom := by
    have hmono : ((B₁.center i).comap st.iso.inv).comap st.iso.hom
        ≤ (B₂.center i).comap st.iso.hom :=
      Scheme.IdealSheafData.comap_mono st.iso.hom w400025
    rwa [← Scheme.IdealSheafData.comap_comp, st.iso.hom_inv_id,
      Scheme.IdealSheafData.comap_id] at hmono
  exact le_antisymm w399561 w689217

theorem w410976.w872312 (hd : w441920 f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : w410976 C B₁ B₂ L σ₁ σ₂ a i) :
    ∃ e : B₁.v482225 (i + 1) ≅ B₂.v482225 (i + 1),
      e.hom ≫ B₂.w058096 i ≫ st.iso.inv = B₁.w058096 i := by
  have h2 : w718279 (B₂.w058096 i ≫ st.iso.symm.hom)
      ((B₂.center i).comap st.iso.symm.inv) :=
    (hd.w563505 i hi).w422895 st.iso.symm
  rw [Iso.symm_hom, Iso.symm_inv, w410976.w516976 hd hi st] at h2
  exact (hd.w382064 i hi).w332316 h2

theorem w410976.w504430 {i : ℕ} (st : w410976 C B₁ B₂ L σ₁ σ₂ a i)
    (e : B₁.v482225 (i + 1) ≅ B₂.v482225 (i + 1))
    (he : e.hom ≫ B₂.w058096 i ≫ st.iso.inv = B₁.w058096 i) :
    e.hom ≫ B₂.w058096 i = B₁.w058096 i ≫ st.iso.hom := by
  rw [← he]
  simp

def w410976.w774654 (hd : w441920 f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : w410976 C B₁ B₂ L σ₁ σ₂ a i) :
    B₁.v482225 (i + 1) ≅ B₂.v482225 (i + 1) :=
  (w410976.w872312 hd hi st).choose

theorem w410976.w647165 (hd : w441920 f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : w410976 C B₁ B₂ L σ₁ σ₂ a i) :
    (w410976.w774654 hd hi st).hom ≫ B₂.w058096 i ≫ st.iso.inv = B₁.w058096 i :=
  (w410976.w872312 hd hi st).choose_spec

theorem w410976.w041682 (hd : w441920 f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : w410976 C B₁ B₂ L σ₁ σ₂ a i) :
    ∀ hj : i + 1 ≤ L,
      (a (i + 1)).subschemeι ≫ σ₁ (i + 1) hj =
        (a (i + 1)).subschemeι ≫ σ₂ (i + 1) hj ≫ (w410976.w774654 hd hi st).inv := by
  intro hj
  have w196682 : C.center i = (B₁.center i).comap (σ₁ i hi.le) := hd.w980087 i hi
  have hinv : (B₁.center i).comap st.iso.inv = B₂.center i := by
    have h := w410976.w516976 hd hi st
    rw [← h, w750718]
  have w382819 : (B₁.center i).comap (σ₂ i hi.le ≫ st.iso.inv) = C.center i := by
    rw [Scheme.IdealSheafData.comap_comp, hinv, ← hd.w760625 i hi]
  have w025614 : (B₁.center i).comap (σ₁ i hi.le)
      = (B₁.center i).comap (σ₂ i hi.le ≫ st.iso.inv) := by
    rw [← w196682, w382819]
  have hρ : w718279 (C.w058096 i) ((B₁.center i).comap (σ₁ i hi.le)) := by
    rw [← w196682]
    exact hd.w393476 i hi
  have hf' : σ₁ (i + 1) hj ≫ B₁.w058096 i = C.w058096 i ≫ σ₁ i hi.le :=
    (hd.pullback₁ i hi).w
  have hspec := w410976.w647165 hd hi st
  have w503105 : σ₂ (i + 1) hj ≫ B₂.w058096 i = C.w058096 i ≫ σ₂ i hi.le :=
    (hd.pullback₂ i hi).w
  have hg' : (σ₂ (i + 1) hj ≫ (w410976.w774654 hd hi st).inv) ≫ B₁.w058096 i
      = C.w058096 i ≫ σ₂ i hi.le ≫ st.iso.inv := by
    calc (σ₂ (i + 1) hj ≫ (w410976.w774654 hd hi st).inv) ≫ B₁.w058096 i
        = σ₂ (i + 1) hj ≫ (w410976.w774654 hd hi st).inv ≫ B₁.w058096 i := by
          rw [Category.assoc]
      _ = σ₂ (i + 1) hj ≫ B₂.w058096 i ≫ st.iso.inv := by
          rw [← hspec]
          simp
      _ = (σ₂ (i + 1) hj ≫ B₂.w058096 i) ≫ st.iso.inv := by rw [Category.assoc]
      _ = C.w058096 i ≫ σ₂ i hi.le ≫ st.iso.inv := by rw [w503105, Category.assoc]
  have hc : w642662 (C.w058096 i) ((B₁.center i).comap (σ₁ i hi.le)) * a (i + 1)
      = (a i).comap (C.w058096 i) := by
    rw [← w196682]
    exact hd.w723795 i hi
  exact hd.w669950 (B₁.v482225 i) (B₁.v482225 (i + 1)) (C.v482225 i) (C.v482225 (i + 1)) (B₁.w058096 i)
    (B₁.center i) (hd.w382064 i hi) (σ₁ i hi.le) (σ₂ i hi.le ≫ st.iso.inv) w025614
    (C.w058096 i) hρ (σ₁ (i + 1) hj)
    (σ₂ (i + 1) hj ≫ (w410976.w774654 hd hi st).inv) hf' hg' (a i) (st.compat hi.le)
    (a (i + 1)) hc

def w410976.v639272 (hd : w441920 f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : w410976 C B₁ B₂ L σ₁ σ₂ a i) :
    w410976 C B₁ B₂ L σ₁ σ₂ a (i + 1) where
  iso := w410976.w774654 hd hi st
  compat := w410976.w041682 hd hi st

private def w584745 (hd : w441920 f g C B₁ B₂ L σ₁ σ₂ a) :
    ∀ i : ℕ, i ≤ L → w410976 C B₁ B₂ L σ₁ σ₂ a i
  | 0, _ => w257600 hd
  | (i + 1), h =>
      w410976.v639272 hd (Nat.lt_of_succ_le h) (w584745 hd i (Nat.le_of_succ_le h))

theorem w129261.w083375 (B B' : w129261 P)
    {φ ψ : V ⟶ P} {D : w129261 V}
    (hlift : w654021.{u})
    (h₁ : w095652 φ D B) (h₂ : w095652 ψ D B')
    (w345841 : ∀ i : ℕ, i < B.length → ∀ x ∈ (B.center i).support,
      (B.w011900 i).base x ∈ Set.range φ.base)
    (w574456 : ∀ i : ℕ, i < B'.length → ∀ x ∈ (B'.center i).support,
      (B'.w011900 i).base x ∈ Set.range ψ.base)
    (w800877 : ∀ i : ℕ, i < B.length → ∀ J : (B.v482225 i).IdealSheafData,
      (B.center i).support ≤ J.support → J ≤ B.center i)
    (w271065 : ∀ i : ℕ, i < B'.length → ∀ J : (B'.v482225 i).IdealSheafData,
      (B'.center i).support ≤ J.support → J ≤ B'.center i)
    (b : ∀ i : ℕ, (D.v482225 i).IdealSheafData)
    (w579418 : (b 0).subschemeι ≫ D.isoZero.hom ≫ φ = (b 0).subschemeι ≫ D.isoZero.hom ≫ ψ)
    (hsucc : ∀ i : ℕ, i < D.length →
      w642662 (D.w058096 i) (D.center i) * b (i + 1) = (b i).comap (D.w058096 i))
    (hle : ∀ i : ℕ, i < D.length → b i ≤ D.center i) :
    B.v472058 B' := by
  unfold w095652 at h₁ h₂
  obtain ⟨w034147, s₁, w922698, w111819, hc1⟩ := h₁
  obtain ⟨w369614, s₂, hz2, w526670, w009678⟩ := h₂
  have hd : w441920 φ ψ D B B' D.length s₁ s₂ b :=
    { w609025 := w579418
      w382064 := fun i hi => B.w836267 i (by rw [← w034147]; exact hi)
      w563505 := fun i hi => B'.w836267 i (by rw [← w369614]; exact hi)
      w393476 := fun i hi => D.w836267 i hi
      w723795 := hsucc
      w919574 := hle
      w980087 := fun i hi => hc1 i hi
      w760625 := fun i hi => w009678 i hi
      w332379 := fun i hi => w345841 i (by rw [← w034147]; exact hi)
      w200550 := fun i hi => w574456 i (by rw [← w369614]; exact hi)
      w669950 := hlift
      w653262 := fun i hi => w800877 i (by rw [← w034147]; exact hi)
      w537769 := fun i hi => w271065 i (by rw [← w369614]; exact hi)
      pullback₁ := w111819
      pullback₂ := w526670
      zero₁ := w922698
      zero₂ := hz2 }
  unfold w129261.v472058
  refine ⟨w034147.symm.trans w369614,
    fun i hi => (w584745 hd i (le_of_le_of_eq hi w034147.symm)).iso, ?_, ?_, ?_⟩
  · exact w975126 hd
  · intro i hi
    have w467582 : i < D.length := by rw [w034147]; exact hi
    exact w410976.w504430 (w584745 hd i w467582.le)
      (w410976.w774654 hd w467582 (w584745 hd i w467582.le))
      (w410976.w647165 hd w467582 (w584745 hd i w467582.le))
  · intro i hi
    have w467582 : i < D.length := by rw [w034147]; exact hi
    exact w410976.w516976 hd w467582 (w584745 hd i w467582.le)

end w947660

end

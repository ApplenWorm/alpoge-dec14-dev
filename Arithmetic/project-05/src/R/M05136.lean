import Mathlib
import R.M92452
import R.M09175
import R.M98547
import R.M19847
import R.M20159
import R.M31313
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace w947660

namespace w534533

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]

instance w620135 (S : w534533 k Y w864074) :
    AlgebraicGeometry.IsClosedImmersion (S.emb ≫ S.w481659.isoZero.inv) :=
  inferInstance

def w478268 (T : w534533 k Y w864074) (s : ℕ) :
    ∀ (i : ℕ), s < i → (T.w461403 s ⟶ T.w150375 i)
  | 0, h => absurd h (Nat.not_lt_zero s)
  | (i + 1), h =>
      if hs : s = i then
        eqToHom (congrArg T.w461403 hs) ≫
          (coprod.inr : T.w461403 i ⟶ T.w150375 i ⨿ T.w461403 i)
      else
        w478268 T s i (by omega) ≫
          (coprod.inl : T.w150375 i ⟶ T.w150375 i ⨿ T.w461403 i)

variable (S : w534533 k Y w864074)

def w346166 {a b : ℕ} (h : a ≤ b) : S.w917469 b ⟶ S.w917469 a :=
  Nat.leRec (motive := fun n _ => S.w917469 n ⟶ S.w917469 a)
    (𝟙 (S.w917469 a)) (fun n _ f => S.w630109 n ≫ f) h

@[simp] theorem w791984 (a : ℕ) :
    S.w346166 (le_refl a) = 𝟙 (S.w917469 a) := by
  exact Nat.leRec_self ..

private theorem w631968 (T : w534533 k Y w864074) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.w346166 h' = T.w630109 b ≫ T.w346166 h := by
  exact Nat.leRec_succ ..

theorem w956922 {a b : ℕ} (h : a ≤ b) :
    S.w346166 h ≫ S.w440371 a = S.w440371 b ≫ S.w481659.v105279 h := by
  induction b, h using Nat.le_induction with
  | base =>
      have e1 : S.w346166 (Nat.le_refl a) = 𝟙 (S.w917469 a) := by
        simp [w534533.w346166, Nat.leRec_self]
      have e2 : S.w481659.v105279 (Nat.le_refl a) = 𝟙 (S.w481659.v482225 a) := by
        simp [w129261.w699918]
      simp only [e1, e2, Category.id_comp, Category.comp_id]
  | succ b hb ih =>
      have e1 : S.w346166 (Nat.le_succ_of_le hb) = S.w630109 b ≫ S.w346166 hb :=
        w631968 S hb
      have e2 : S.w481659.v105279 (Nat.le_succ_of_le hb)
          = S.w481659.w058096 b ≫ S.w481659.v105279 hb := by
        rw [w129261.w576399]
        exact (w129261.w579160 S.w481659 hb (Nat.le_succ b)).symm
      have w694113 : S.w630109 b ≫ S.w440371 b
          = S.w440371 (b + 1) ≫ S.w481659.w058096 b := S.w744473 b
      rw [e1, e2, Category.assoc, ih, ← Category.assoc, w694113]
      simp only [Category.assoc]

theorem w018200 {a b : ℕ} (h : a ≤ b) :
    S.w346166 (h.trans (Nat.le_succ b)) = S.w630109 b ≫ S.w346166 h := by
  simp [w346166, Nat.leRec_succ, h]

theorem w740886 {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    S.w346166 hbc ≫ S.w346166 hab = S.w346166 (hab.trans hbc) := by
  induction c, hbc using Nat.le_induction with
  | base =>
      exact (congrArg
        (fun f : S.w917469 b ⟶ S.w917469 b => f ≫ S.w346166 hab)
        (S.w791984 b)).trans (Category.id_comp _)
  | succ n w872332 ih =>
      rw [w631968 S w872332, w631968 S (hab.trans w872332),
        Category.assoc, ih]

private theorem w374085 {A B : Scheme.{u}} (hB : IsInitial B) :
    ∃ u : A ≅ A ⨿ B, u.hom = (coprod.inl : A ⟶ A ⨿ B) := by
  refine ⟨⟨(coprod.inl : A ⟶ A ⨿ B), coprod.desc (𝟙 A) (hB.to A),
    coprod.inl_desc (𝟙 A) (hB.to A), ?_⟩, rfl⟩
  refine coprod.hom_ext ?_ (hB.hom_ext _ _)
  calc (coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc (𝟙 A) (hB.to A) ≫ (coprod.inl : A ⟶ A ⨿ B)
      = ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc (𝟙 A) (hB.to A)) ≫
          (coprod.inl : A ⟶ A ⨿ B) := (Category.assoc _ _ _).symm
    _ = 𝟙 A ≫ (coprod.inl : A ⟶ A ⨿ B) :=
        congrArg (fun t => t ≫ (coprod.inl : A ⟶ A ⨿ B)) (coprod.inl_desc (𝟙 A) (hB.to A))
    _ = (coprod.inl : A ⟶ A ⨿ B) := Category.id_comp _
    _ = (coprod.inl : A ⟶ A ⨿ B) ≫ 𝟙 (A ⨿ B) := (Category.comp_id _).symm

private theorem w954275 {A B Z : Scheme.{u}} (hB : IsInitial B)
    (w : A ⨿ B ≅ Z) :
    ∃ e : A ≅ Z, e.hom = (coprod.inl : A ⟶ A ⨿ B) ≫ w.hom := by
  obtain ⟨u, hu⟩ := w374085 (A := A) (B := B) hB
  refine ⟨u ≪≫ w, ?_⟩
  show u.hom ≫ w.hom = (coprod.inl : A ⟶ A ⨿ B) ≫ w.hom
  exact congrArg (fun t => t ≫ w.hom) hu

private theorem w937119 {A B C D E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (h : C ⟶ E) (i : D ≅ E) :
    (f ≫ g ≫ (h ≫ i.inv)) ≫ i.hom = (f ≫ g) ≫ h := by
  calc (f ≫ g ≫ (h ≫ i.inv)) ≫ i.hom
      = f ≫ ((g ≫ (h ≫ i.inv)) ≫ i.hom) := Category.assoc _ _ _
    _ = f ≫ (g ≫ ((h ≫ i.inv) ≫ i.hom)) :=
        congrArg (fun t => f ≫ t) (Category.assoc _ _ _)
    _ = f ≫ (g ≫ (h ≫ (i.inv ≫ i.hom))) :=
        congrArg (fun t => f ≫ g ≫ t) (Category.assoc _ _ _)
    _ = f ≫ (g ≫ (h ≫ 𝟙 E)) :=
        congrArg (fun t : E ⟶ E => f ≫ g ≫ h ≫ t) i.inv_hom_id
    _ = f ≫ (g ≫ h) := congrArg (fun t : C ⟶ E => f ≫ g ≫ t) (Category.comp_id h)
    _ = (f ≫ g) ≫ h := (Category.assoc _ _ _).symm

theorem w641187 :
    ∃ e : S.w917469 0 ≅ Y, e.hom ≫ S.emb = S.w440371 0 ≫ S.w481659.isoZero.hom := by
  obtain ⟨e, he⟩ := w954275 (A := S.w917469 0)
    (B := S.w150375 0) (Z := Y) initialIsInitial S.w674280
  refine ⟨e, ?_⟩
  calc e.hom ≫ S.emb
      = ((coprod.inl : S.w917469 0 ⟶ S.w755321 0) ≫ S.w674280.hom) ≫ S.emb :=
        congrArg (fun t => t ≫ S.emb) he
    _ = ((coprod.inl : S.w917469 0 ⟶ S.w755321 0) ≫ S.w674280.hom ≫
          (S.emb ≫ S.w481659.isoZero.inv)) ≫ S.w481659.isoZero.hom :=
        (w937119 (coprod.inl : S.w917469 0 ⟶ S.w755321 0)
          S.w674280.hom S.emb S.w481659.isoZero).symm
    _ = S.w440371 0 ≫ S.w481659.isoZero.hom :=
        congrArg (fun t => t ≫ S.w481659.isoZero.hom) S.w854631

def w817913 : S.w917469 0 ≅ Y := S.w641187.choose

theorem w258822 :
    S.w817913.hom ≫ S.emb = S.w440371 0 ≫ S.w481659.isoZero.hom :=
  S.w641187.choose_spec

theorem w156718 :
    S.w817913.inv ≫ S.w440371 0 = S.emb ≫ S.w481659.isoZero.inv := by
  have h : S.w817913.hom ≫ S.emb = S.w440371 0 ≫ S.w481659.isoZero.hom :=
    S.w258822
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem w278611 :
    S.w674280.inv =
      S.w817913.inv ≫ (coprod.inl : S.w917469 0 ⟶ S.w755321 0) := by
  have h2 : S.w817913.hom ≫ (S.emb ≫ S.w481659.isoZero.inv) = S.w440371 0 := by
    rw [← Category.assoc, S.w258822, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h3 : (coprod.inl : S.w917469 0 ⟶ S.w755321 0) ≫ S.w674280.hom =
      S.w817913.hom := by
    refine (cancel_mono (S.emb ≫ S.w481659.isoZero.inv)).mp ?_
    rw [Category.assoc, S.w854631, h2]
  refine (cancel_mono S.w674280.hom).mp ?_
  rw [Iso.inv_hom_id, Category.assoc, h3, Iso.inv_hom_id]

theorem w431184 :
    (coprod.inl : S.w917469 0 ⟶ S.w755321 0) ≫ S.w674280.hom =
      S.w817913.hom := by
  have h : S.w817913.hom ≫ S.w674280.inv =
      (coprod.inl : S.w917469 0 ⟶ S.w755321 0) := by
    rw [S.w278611, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

def w606796 (i : ℕ) : S.w917469 i ⟶ Y :=
  S.w346166 (Nat.zero_le i) ≫ S.w817913.hom

theorem w310671 (i : ℕ) :
    S.w606796 i ≫ S.emb = S.w440371 i ≫ S.w481659.w011900 i := by
  have h1 : S.w606796 i = S.w346166 (Nat.zero_le i) ≫ S.w817913.hom := rfl
  have h2 : S.w481659.w011900 i
      = S.w481659.v105279 (Nat.zero_le i) ≫ S.w481659.isoZero.hom :=
    w129261.w521459 S.w481659 i
  rw [h1, Category.assoc, S.w258822, ← Category.assoc,
    S.w956922 (Nat.zero_le i), Category.assoc, h2]

theorem w093972 : S.w606796 0 = S.w817913.hom := by
  have h : S.w346166 (Nat.zero_le 0) = 𝟙 (S.w917469 0) := S.w791984 0
  show S.w346166 (Nat.zero_le 0) ≫ S.w817913.hom = S.w817913.hom
  rw [h, Category.id_comp]

theorem w227410 (i : ℕ) :
    S.w606796 (i + 1) = S.w630109 i ≫ S.w606796 i := by
  have h : S.w346166 (Nat.zero_le (i + 1)) = S.w630109 i ≫ S.w346166 (Nat.zero_le i) :=
    w631968 S (Nat.zero_le i)
  show S.w346166 (Nat.zero_le (i + 1)) ≫ S.w817913.hom
      = S.w630109 i ≫ (S.w346166 (Nat.zero_le i) ≫ S.w817913.hom)
  rw [h, Category.assoc]

theorem w454541 {a b : ℕ} (h : a ≤ b) :
    S.w346166 h ≫ S.w606796 a = S.w606796 b := by
  calc S.w346166 h ≫ S.w606796 a
      = (S.w346166 h ≫ S.w346166 (Nat.zero_le a)) ≫ S.w817913.hom :=
        (Category.assoc _ _ _).symm
    _ = S.w346166 (Nat.zero_le b) ≫ S.w817913.hom :=
        congrArg (fun t : S.w917469 b ⟶ S.w917469 0 => t ≫ S.w817913.hom)
          (S.w740886 (Nat.zero_le a) h)
    _ = S.w606796 b := rfl

def w768930 (i : ℕ) : S.w150375 i ⟶ S.w150375 (i + 1) :=
  (coprod.inl : S.w150375 i ⟶ S.w150375 i ⨿ S.w461403 i)

theorem w642037 (i : ℕ) :
    S.w768930 i = (coprod.inl : S.w150375 i ⟶ S.w150375 i ⨿ S.w461403 i) :=
  rfl

theorem w143590 (i : ℕ) :
    S.w768930 i ≫ (coprod.inr : S.w150375 (i + 1) ⟶ S.w755321 (i + 1)) ≫
        S.v735209 i =
      (coprod.inr : S.w150375 i ⟶ S.w755321 i) :=
  S.w280722 i

theorem w894464 (i : ℕ) {T : Scheme.{u}}
    (g : S.w755321 i ⟶ T) :
    S.w768930 i ≫ (coprod.inr : S.w150375 (i + 1) ⟶ S.w755321 (i + 1)) ≫
        S.v735209 i ≫ g =
      (coprod.inr : S.w150375 i ⟶ S.w755321 i) ≫ g := by
  have h : S.w768930 i ≫ (coprod.inr : S.w150375 (i + 1) ⟶ S.w755321 (i + 1)) ≫
      S.v735209 i = (coprod.inr : S.w150375 i ⟶ S.w755321 i) :=
    S.w143590 i
  calc S.w768930 i ≫ (coprod.inr : S.w150375 (i + 1) ⟶ S.w755321 (i + 1)) ≫
        S.v735209 i ≫ g
      = (S.w768930 i ≫ (coprod.inr : S.w150375 (i + 1) ⟶ S.w755321 (i + 1)) ≫
          S.v735209 i) ≫ g := by simp only [Category.assoc]
    _ = (coprod.inr : S.w150375 i ⟶ S.w755321 i) ≫ g := by rw [h]

def w391911 (i : ℕ) : S.w461403 i ⟶ S.w150375 (i + 1) :=
  (coprod.inr : S.w461403 i ⟶ S.w150375 i ⨿ S.w461403 i)

theorem w513045 (i : ℕ) :
    S.w391911 i = (coprod.inr : S.w461403 i ⟶ S.w150375 i ⨿ S.w461403 i) :=
  rfl

theorem w410422 (i : ℕ) :
    S.w391911 i ≫ (coprod.inr : S.w150375 (i + 1) ⟶ S.w755321 (i + 1)) ≫
        S.v735209 i =
      S.w715223 i ≫ (coprod.inl : S.w917469 i ⟶ S.w755321 i) :=
  S.w344167 i

theorem w032925 (i : ℕ) {T : Scheme.{u}}
    (g : S.w755321 i ⟶ T) :
    S.w391911 i ≫ (coprod.inr : S.w150375 (i + 1) ⟶ S.w755321 (i + 1)) ≫
        S.v735209 i ≫ g =
      S.w715223 i ≫ (coprod.inl : S.w917469 i ⟶ S.w755321 i) ≫ g := by
  have h : S.w391911 i ≫ (coprod.inr : S.w150375 (i + 1) ⟶ S.w755321 (i + 1)) ≫
      S.v735209 i = S.w715223 i ≫ (coprod.inl : S.w917469 i ⟶ S.w755321 i) :=
    S.w410422 i
  calc S.w391911 i ≫ (coprod.inr : S.w150375 (i + 1) ⟶ S.w755321 (i + 1)) ≫
        S.v735209 i ≫ g
      = (S.w391911 i ≫ (coprod.inr : S.w150375 (i + 1) ⟶ S.w755321 (i + 1)) ≫
          S.v735209 i) ≫ g := by simp only [Category.assoc]
    _ = (S.w715223 i ≫ (coprod.inl : S.w917469 i ⟶ S.w755321 i)) ≫ g := by rw [h]
    _ = S.w715223 i ≫ (coprod.inl : S.w917469 i ⟶ S.w755321 i) ≫ g :=
        Category.assoc _ _ _

theorem w873324 (i : ℕ) {T : Scheme.{u}}
    {f g : S.w150375 (i + 1) ⟶ T}
    (hl : S.w768930 i ≫ f = S.w768930 i ≫ g)
    (hr : S.w391911 i ≫ f = S.w391911 i ≫ g) : f = g := by
  refine coprod.hom_ext ?_ ?_
  · exact hl
  · exact hr

theorem w832621 (s i : ℕ) (h : s < i) :
    S.w478268 s (i + 1) (Nat.lt_succ_of_lt h) = S.w478268 s i h ≫ S.w768930 i := by
  have w713276 : ¬ (s = i) := by omega
  exact dif_neg w713276

theorem w833599 (i : ℕ) :
    S.w478268 i (i + 1) (Nat.lt_succ_self i) = S.w391911 i := by
  rw [w478268]
  simp [w513045]

private theorem w033198 (W : w534533 k Y w864074) :
    ∀ (i : ℕ) (Z : Scheme.{u}) (f g : W.w150375 i ⟶ Z),
      (∀ s (hs : s < i), W.w478268 s i hs ≫ f = W.w478268 s i hs ≫ g) → f = g := by
  intro i
  induction i with
  | zero =>
      intro Z f g _
      have hI : IsInitial (W.w150375 0) := initialIsInitial
      exact hI.hom_ext f g
  | succ i ih =>
      intro Z f g hf
      refine W.w873324 i ?_ ?_
      · refine ih Z (W.w768930 i ≫ f) (W.w768930 i ≫ g) ?_
        intro s hs
        have h := hf s (Nat.lt_succ_of_lt hs)
        rw [W.w832621 s i hs] at h
        simp only [Category.assoc] at h
        exact h
      · have h := hf i (Nat.lt_succ_self i)
        rw [W.w833599 i] at h
        exact h

theorem w322912 (i : ℕ) {T : Scheme.{u}} {f g : S.w150375 i ⟶ T}
    (hf : ∀ s (hs : s < i), S.w478268 s i hs ≫ f = S.w478268 s i hs ≫ g) : f = g :=
  w033198 S i T f g hf

theorem w711537 (i : ℕ) :
    (coprod.inl : S.w917469 (i + 1) ⟶ S.w755321 (i + 1)) ≫ S.v735209 i =
      S.w630109 i ≫ (coprod.inl : S.w917469 i ⟶ S.w755321 i) :=
  S.w431206 i

theorem w830248 (i : ℕ) {T : Scheme.{u}} (g : S.w755321 i ⟶ T) :
    (coprod.inl : S.w917469 (i + 1) ⟶ S.w755321 (i + 1)) ≫ S.v735209 i ≫ g =
      S.w630109 i ≫ (coprod.inl : S.w917469 i ⟶ S.w755321 i) ≫ g := by
  rw [← Category.assoc, S.w431206 i, Category.assoc]

def w021518 {a b : ℕ} (h : a ≤ b) : S.w755321 b ⟶ S.w755321 a :=
  Nat.leRec (motive := fun n _ => S.w755321 n ⟶ S.w755321 a)
    (𝟙 (S.w755321 a)) (fun n _ f => S.v735209 n ≫ f) h

@[simp] theorem w693506 (a : ℕ) :
    S.w021518 (le_refl a) = 𝟙 (S.w755321 a) := by
  exact Nat.leRec_self ..

theorem w795827 {a b : ℕ} (h : a ≤ b) :
    S.w021518 (h.trans (Nat.le_succ b)) = S.v735209 b ≫ S.w021518 h := by
  simp [w021518, Nat.leRec_succ, h]

private theorem w068330 (T : w534533 k Y w864074) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.w021518 h' = T.v735209 b ≫ T.w021518 h := by
  exact Nat.leRec_succ ..

theorem w956069 {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    S.w021518 hbc ≫ S.w021518 hab = S.w021518 (hab.trans hbc) := by
  induction c, hbc using Nat.le_induction with
  | base =>
      exact (congrArg
        (fun f : S.w755321 b ⟶ S.w755321 b => f ≫ S.w021518 hab)
        (S.w693506 b)).trans (Category.id_comp _)
  | succ n w872332 ih =>
      rw [w068330 S w872332, w068330 S (hab.trans w872332),
        Category.assoc, ih]

theorem w178304 {a b : ℕ} (h : a ≤ b) :
    (coprod.inl : S.w917469 b ⟶ S.w755321 b) ≫ S.w021518 h =
      S.w346166 h ≫ (coprod.inl : S.w917469 a ⟶ S.w755321 a) := by
  induction b, h using Nat.le_induction with
  | base =>
      rw [S.w693506 a, S.w791984 a, Category.comp_id, Category.id_comp]
  | succ b hb ih =>
      rw [w068330 S hb, w631968 S hb,
        ← Category.assoc, S.w711537 b, Category.assoc, ih]
      simp only [Category.assoc]

private theorem w901814 (W : w534533 k Y w864074) :
    ∀ (b a s : ℕ) (hab : a ≤ b) (w994966 : a ≤ s) (w718680 : s < b),
      W.w478268 s b w718680 ≫ (coprod.inr : W.w150375 b ⟶ W.w755321 b) ≫ W.w021518 hab =
        W.w715223 s ≫ W.w346166 w994966 ≫ (coprod.inl : W.w917469 a ⟶ W.w755321 a) := by
  intro b
  induction b with
  | zero => exact fun a s _ _ w718680 => absurd w718680 (Nat.not_lt_zero s)
  | succ b ih =>
      intro a s hab w994966 w718680
      by_cases h : s = b
      · subst h
        have hd : W.w021518 hab = W.v735209 s ≫ W.w021518 w994966 := W.w795827 w994966
        have w596599 : W.w478268 s (s + 1) w718680 = W.w391911 s := W.w833599 s
        rw [w596599, hd, W.w032925 s (W.w021518 w994966),
          W.w178304 w994966]
      · have w267618 : s < b := lt_of_le_of_ne (Nat.lt_succ_iff.mp w718680) h
        have hab' : a ≤ b := w994966.trans w267618.le
        have hd : W.w021518 hab = W.v735209 b ≫ W.w021518 hab' := W.w795827 hab'
        have hf : W.w478268 s (b + 1) w718680 = W.w478268 s b w267618 ≫ W.w768930 b :=
          W.w832621 s b w267618
        rw [hf, hd, Category.assoc,
          W.w894464 b (W.w021518 hab')]
        exact ih a s hab' w994966 w267618

theorem w866113 {a b s : ℕ} (hab : a ≤ b) (w994966 : a ≤ s) (w718680 : s < b) :
    S.w478268 s b w718680 ≫ (coprod.inr : S.w150375 b ⟶ S.w755321 b) ≫ S.w021518 hab =
      S.w715223 s ≫ S.w346166 w994966 ≫ (coprod.inl : S.w917469 a ⟶ S.w755321 a) :=
  w901814 S b a s hab w994966 w718680

def w480309 {a b : ℕ} (h : a ≤ b) : S.w150375 a ⟶ S.w150375 b :=
  Nat.leRec (motive := fun n _ => S.w150375 a ⟶ S.w150375 n)
    (𝟙 (S.w150375 a)) (fun n _ f => f ≫ S.w768930 n) h

@[simp] theorem w741074 (a : ℕ) :
    S.w480309 (le_refl a) = 𝟙 (S.w150375 a) := by
  exact Nat.leRec_self ..

theorem w465338 {a b : ℕ} (h : a ≤ b) :
    S.w480309 (h.trans (Nat.le_succ b)) = S.w480309 h ≫ S.w768930 b := by
  exact Nat.leRec_succ ..

private theorem w974428 (T : w534533 k Y w864074) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.w480309 h' = T.w480309 h ≫ T.w768930 b := by
  exact Nat.leRec_succ ..

theorem w304156 {s a b : ℕ} (hsa : s < a) (hab : a ≤ b) :
    S.w478268 s a hsa ≫ S.w480309 hab = S.w478268 s b (lt_of_lt_of_le hsa hab) := by
  induction b, hab using Nat.le_induction with
  | base =>
      exact Eq.trans
        (congrArg (fun t : S.w150375 a ⟶ S.w150375 a => S.w478268 s a hsa ≫ t)
          (S.w741074 a))
        (Category.comp_id _)
  | succ b hb ih =>
      have h1 : S.w480309 (Nat.le_succ_of_le hb) = S.w480309 hb ≫ S.w768930 b :=
        w974428 S hb
      calc S.w478268 s a hsa ≫ S.w480309 (Nat.le_succ_of_le hb)
          = S.w478268 s a hsa ≫ (S.w480309 hb ≫ S.w768930 b) :=
            congrArg
              (fun t : S.w150375 a ⟶ S.w150375 (b + 1) => S.w478268 s a hsa ≫ t) h1
        _ = (S.w478268 s a hsa ≫ S.w480309 hb) ≫ S.w768930 b :=
            (Category.assoc _ _ _).symm
        _ = S.w478268 s b (lt_of_lt_of_le hsa hb) ≫ S.w768930 b :=
            congrArg (fun t : S.w461403 s ⟶ S.w150375 b => t ≫ S.w768930 b) ih
        _ = S.w478268 s (b + 1) (lt_of_lt_of_le hsa (Nat.le_succ_of_le hb)) :=
            (S.w832621 s b (lt_of_lt_of_le hsa hb)).symm

theorem w463744 {a b : ℕ} (hab : a ≤ b) :
    S.w480309 hab ≫ (coprod.inr : S.w150375 b ⟶ S.w755321 b) ≫ S.w021518 hab =
      (coprod.inr : S.w150375 a ⟶ S.w755321 a) := by
  induction b, hab using Nat.le_induction with
  | base =>
      rw [S.w741074 a, S.w693506 a, Category.id_comp, Category.comp_id]
  | succ b hb ih =>
      rw [w974428 S hb, w068330 S hb, Category.assoc,
        S.w894464 b (S.w021518 hb), ih]

theorem w745008 (i : ℕ) :
    S.w277288 i ≤ S.w531818 i := by
  have h : S.w531818 i =
      ((S.w277288 i).comap (S.w893339 i).ι).map (S.w893339 i).ι := rfl
  rw [h]
  exact Scheme.IdealSheafData.le_map_iff_comap_le.mpr le_rfl

private theorem w000865 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : ↥A) : ⇑(f ≫ g).base x = ⇑g.base (⇑f.base x) := rfl

theorem w400109 (i : ℕ) :
    ((S.w531818 i).support : Set ↥(S.w917469 i)) ⊆
      ⇑(S.w440371 i).base ⁻¹' ((S.w558126 i).support : Set ↥(S.v538031 i)) := by
  have h1 : (S.w558126 i).comap (S.w440371 i) ≤ S.w531818 i :=
    S.w745008 i
  have h2 : S.w558126 i ≤ (S.w531818 i).map (S.w440371 i) :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr h1
  have hu : (S.w531818 i).subschemeMap (S.w558126 i) (S.w440371 i) h2 ≫
        (S.w558126 i).subschemeι =
      (S.w531818 i).subschemeι ≫ S.w440371 i :=
    Scheme.IdealSheafData.subschemeMap_subschemeι ..
  intro x hx
  rw [← Scheme.IdealSheafData.range_subschemeι] at hx
  obtain ⟨z, rfl⟩ := hx
  have key : ⇑((S.w531818 i).subschemeMap (S.w558126 i) (S.w440371 i) h2 ≫
        (S.w558126 i).subschemeι).base z =
      ⇑((S.w531818 i).subschemeι ≫ S.w440371 i).base z := by
    rw [hu]
  rw [w000865, w000865] at key
  rw [← Scheme.IdealSheafData.range_subschemeι]
  exact ⟨_, key⟩

end w534533

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]

theorem w542214 (S : w534533 k Y w864074) (h : S.w336351) (i : ℕ) :
    (S.w344573 h).w058096 i = S.v735209 i := by
  have h1 : (S.w344573 h).w058096 i = (S.w344573 h).v105279 (Nat.le_succ i) :=
    w129261.w576399 (S.w344573 h) i
  have h2 : (S.w344573 h).v105279 (Nat.le_succ i)
      = (S.w344573 h).w719260.map (homOfLE (Nat.le_succ i)).op :=
    w129261.w699918 (S.w344573 h) (Nat.le_succ i)
  rw [h1, h2]
  exact S.w439709 i

theorem w643684 (S : w534533 k Y w864074) (h : S.w336351) {a b : ℕ}
    (hab : a ≤ b) : (S.w344573 h).v105279 hab = S.w021518 hab := by
  induction b, hab using Nat.le_induction with
  | base =>
      have h1 : (S.w344573 h).v105279 (Nat.le_refl a) = 𝟙 ((S.w344573 h).w719260.obj (op a)) :=
        (w129261.w699918 (S.w344573 h) (Nat.le_refl a)).trans
          ((S.w344573 h).w719260.map_id (op a))
      exact h1.trans (S.w693506 a).symm
  | succ b hb ih =>
      have e1 : (S.w344573 h).v105279 (hb.trans (Nat.le_succ b))
          = (S.w344573 h).v105279 (Nat.le_succ b) ≫ (S.w344573 h).v105279 hb :=
        (w129261.w579160 (S.w344573 h) hb (Nat.le_succ b)).symm
      have e2 : (S.w344573 h).v105279 (Nat.le_succ b) = S.v735209 b :=
        (w129261.w576399 (S.w344573 h) b).symm.trans (w542214 S h b)
      have w694113 : S.w021518 (hb.trans (Nat.le_succ b)) = S.v735209 b ≫ S.w021518 hb :=
        S.w795827 hb
      have w033666 : (S.w344573 h).v105279 (Nat.le_succ b) ≫ (S.w344573 h).v105279 hb
          = S.v735209 b ≫ S.w021518 hb := by
        rw [e2, ih]
        exact rfl
      exact (e1.trans w033666).trans w694113.symm

theorem w291868 (S : w534533 k Y w864074) (h : S.w336351)
    (s i : ℕ) (hs : s < i) :
    S.w478268 s i hs ≫ (coprod.inr : S.w150375 i ⟶ S.w755321 i) ≫
        (S.w344573 h).w011900 i =
      S.w715223 s ≫ S.w606796 s := by
  have w127870 : (S.w344573 h).v105279 (Nat.zero_le i) = S.w021518 (Nat.zero_le i) :=
    w643684 S h (Nat.zero_le i)
  have w173505 : (S.w344573 h).w011900 i
      = S.w021518 (Nat.zero_le i) ≫ S.w674280.hom :=
    Eq.trans (w129261.w521459 (S.w344573 h) i)
      (congrArg (fun t : S.w755321 i ⟶ S.w755321 0 => t ≫ S.w674280.hom) w127870)
  have w036682 := S.w866113 (Nat.zero_le i) (Nat.zero_le s) hs
  calc S.w478268 s i hs ≫ (coprod.inr : S.w150375 i ⟶ S.w755321 i) ≫
        (S.w344573 h).w011900 i
      = (S.w478268 s i hs ≫ (coprod.inr : S.w150375 i ⟶ S.w755321 i) ≫
          S.w021518 (Nat.zero_le i)) ≫ S.w674280.hom := by
        rw [w173505]; simp only [Category.assoc]
    _ = (S.w715223 s ≫ S.w346166 (Nat.zero_le s) ≫
          (coprod.inl : S.w917469 0 ⟶ S.w755321 0)) ≫ S.w674280.hom := by
        rw [w036682]
    _ = S.w715223 s ≫ S.w346166 (Nat.zero_le s) ≫
          ((coprod.inl : S.w917469 0 ⟶ S.w755321 0) ≫ S.w674280.hom) := by
        simp only [Category.assoc]
    _ = S.w715223 s ≫ S.w346166 (Nat.zero_le s) ≫ S.w817913.hom := by
        rw [S.w431184]
    _ = S.w715223 s ≫ S.w606796 s := rfl

theorem w209150 (S : w534533 k Y w864074) (h : S.w336351) (i : ℕ) :
    (coprod.inl : S.w917469 i ⟶ S.w755321 i) ≫ (S.w344573 h).w011900 i =
      S.w606796 i := by
  have w127870 : (S.w344573 h).v105279 (Nat.zero_le i) = S.w021518 (Nat.zero_le i) :=
    w643684 S h (Nat.zero_le i)
  have w173505 : (S.w344573 h).w011900 i
      = S.w021518 (Nat.zero_le i) ≫ S.w674280.hom :=
    Eq.trans (w129261.w521459 (S.w344573 h) i)
      (congrArg (fun t : S.w755321 i ⟶ S.w755321 0 => t ≫ S.w674280.hom) w127870)
  calc (coprod.inl : S.w917469 i ⟶ S.w755321 i) ≫ (S.w344573 h).w011900 i
      = ((coprod.inl : S.w917469 i ⟶ S.w755321 i) ≫ S.w021518 (Nat.zero_le i)) ≫
          S.w674280.hom := by
        rw [w173505]; simp only [Category.assoc]
    _ = (S.w346166 (Nat.zero_le i) ≫ (coprod.inl : S.w917469 0 ⟶ S.w755321 0)) ≫
          S.w674280.hom := by
        rw [S.w178304 (Nat.zero_le i)]
    _ = S.w346166 (Nat.zero_le i) ≫
          ((coprod.inl : S.w917469 0 ⟶ S.w755321 0) ≫ S.w674280.hom) :=
        Category.assoc _ _ _
    _ = S.w346166 (Nat.zero_le i) ≫ S.w817913.hom := by
        rw [S.w431184]
    _ = S.w606796 i := rfl

end w947660

end

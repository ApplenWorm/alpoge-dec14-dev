import Mathlib
import R.M92452
import R.M94334
import R.M98547
import R.M04576
import R.M19847
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace w947660

namespace w129261

variable {X : Scheme.{u}}

theorem w823490 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i : ℕ} (h : i ≤ i) :
    s.v890150 φ h = 𝟙 (pullback φ (s.w011900 i)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.v705613, Category.id_comp]
  · rw [s.v605790, s.w841421, Category.comp_id, Category.id_comp]

theorem w204511 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i j l : ℕ}
    (hij : i ≤ j) (hjl : j ≤ l) :
    s.v890150 φ hjl ≫ s.v890150 φ hij = s.v890150 φ (hij.trans hjl) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, s.v705613, s.v705613, s.v705613]
  · rw [Category.assoc, s.v605790, ← Category.assoc, s.v605790, Category.assoc,
      s.w579160, s.v605790]

private theorem w371284 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X) (n : ℕ) :
    ∀ (k : ℕ) (h : n ≤ n + k),
      (∀ m, n ≤ m → m < n + k → IsIso (s.v890150 φ (Nat.le_succ m))) →
      IsIso (s.v890150 φ h) := by
  intro k
  induction k with
  | zero =>
      intro h _
      have w759487 : s.v890150 φ h = 𝟙 (pullback φ (s.w011900 n)) := s.w823490 φ h
      rw [w759487]
      infer_instance
  | succ k ih =>
      intro h w424931
      have h1 : IsIso (s.v890150 φ (Nat.le_add_right n k)) :=
        ih (Nat.le_add_right n k) (fun m hm w062960 => w424931 m hm (by omega))
      have h2 : IsIso (s.v890150 φ (Nat.le_succ (n + k))) :=
        w424931 (n + k) (Nat.le_add_right n k) (by omega)
      have key : IsIso (s.v890150 φ (Nat.le_succ (n + k)) ≫
          s.v890150 φ (Nat.le_add_right n k)) := inferInstance
      rw [s.w204511 φ (Nat.le_add_right n k) (Nat.le_succ (n + k))] at key
      exact key

theorem w083724 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {n n' : ℕ}
    (h : n ≤ n') (w424931 : ∀ m, n ≤ m → m < n' → IsIso (s.v890150 φ (Nat.le_succ m))) :
    IsIso (s.v890150 φ h) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact w371284 s φ n k h w424931

end w129261

private theorem w808316 {X : Scheme.{u}} (I : X.IdealSheafData)
    (h : ∀ x : X, x ∉ I.support) : I = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  ext x
  simp [h x]

private theorem w106435 {P Z A A' : Scheme.{u}} (f : A' ⟶ A) (h : Z ⟶ A)
    (ε : P ≅ pullback f h) {a : P ⟶ Z} {b : P ⟶ A'}
    (ha : ε.hom ≫ pullback.snd f h = a) (hb : ε.hom ≫ pullback.fst f h = b) :
    IsPullback a b h f := by
  refine (IsPullback.of_iso_pullback ⟨?_⟩ ε hb ha).flip
  rw [← ha, ← hb, Category.assoc, Category.assoc, pullback.condition]

theorem w543961.w289363 {A A' : Scheme.{u}} (f : A' ⟶ A)
    [AlgebraicGeometry.Flat f] {t' : w129261 A'} {t : w129261 A}
    (hpb : w543961 f t' t) :
    ∃ (σ : ℕ → ℕ) (g : ∀ j, j ≤ t'.length → (t'.v482225 j ⟶ t.v482225 (σ j))),
      (∀ j, j < t'.length → σ j < t.length) ∧
      (∀ j, j < t'.length → σ j < σ (j + 1)) ∧
      σ t'.length = t.length ∧
      (∀ (j : ℕ) (hj : j ≤ t'.length),
        IsPullback (g j hj) (t'.w011900 j) (t.w011900 (σ j)) f) ∧
      (∀ (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i ≤ σ j),
        (∀ m, i ≤ m → m < σ j → ∀ j', j' < t'.length → σ j' ≠ m) →
        IsPullback (g j hj ≫ t.v105279 hi) (t'.w011900 j) (t.w011900 i) f) ∧
      (∀ (j : ℕ) (hj : j < t'.length) (hσ : σ j + 1 ≤ σ (j + 1)),
        IsPullback (g (j + 1) (Nat.succ_le_of_lt hj) ≫ t.v105279 hσ) (t'.w058096 j)
          (t.w058096 (σ j)) (g j (Nat.le_of_lt hj))) ∧
      (∀ (j : ℕ) (hj : j < t'.length),
        t'.center j = (t.center (σ j)).comap (g j (Nat.le_of_lt hj))) ∧
      (∀ i, i < t.length → (∀ j, j < t'.length → σ j ≠ i) →
        ∀ (P : Scheme.{u}) (q : P ⟶ t.v482225 i) (p : P ⟶ A'),
          IsPullback q p (t.w011900 i) f → (t.center i).comap q = ⊤) := by
  obtain ⟨r, e, w581739, w095506, w588959, hsupp, hfst, w289653, w362383⟩ := hpb
  have hmono : ∀ i j : ℕ, j ≤ t'.length → i ≤ j → r i ≤ r j := by
    intro i j hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (w095506 i j hj hlt).le
  have w858070 : ∀ j : ℕ, j ≤ t'.length → r j ≤ t.length := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact le_of_eq w588959
    · exact (w581739 j hlt).le
  have htop : ∀ m : ℕ, m < t.length → (∀ j', j' < t'.length → r j' ≠ m) →
      (t.center m).comap (pullback.snd f (t.w011900 m)) = ⊤ := by
    intro m hm w585681
    refine w808316 _ ?_
    intro x hx
    obtain ⟨j', hj', w698142⟩ := (hsupp m hm).mp ⟨x, hx⟩
    exact w585681 j' hj' w698142
  have hiso : ∀ m : ℕ, m < t.length → (∀ j', j' < t'.length → r j' ≠ m) →
      IsIso (t.v890150 f (Nat.le_succ m)) := by
    intro m hm w585681
    have hb := (t.w254409 f).w836267 m hm
    rw [w129261.w196058, w129261.w417397,
      htop m hm w585681] at hb
    exact hb.w468931
  have hD : ∀ (j : ℕ) (hj : j ≤ t'.length),
      IsPullback ((e j hj).hom ≫ pullback.snd f (t.w011900 (r j))) (t'.w011900 j)
        (t.w011900 (r j)) f := fun j hj =>
    w106435 f (t.w011900 (r j)) (e j hj) rfl (hfst j hj)
  have hE : ∀ (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i ≤ r j),
      (∀ m, i ≤ m → m < r j → ∀ j', j' < t'.length → r j' ≠ m) →
      IsPullback (((e j hj).hom ≫ pullback.snd f (t.w011900 (r j))) ≫ t.v105279 hi)
        (t'.w011900 j) (t.w011900 i) f := by
    intro j hj i hi w585681
    have w752827 : IsIso (t.v890150 f hi) := by
      refine w129261.w083724 t f hi ?_
      intro m w588651 w843451
      exact hiso m (lt_of_lt_of_le w843451 (w858070 j hj)) (fun j' hj' => w585681 m w588651 w843451 j' hj')
    refine w106435 f (t.w011900 i) ((e j hj) ≪≫ asIso (t.v890150 f hi)) ?_ ?_
    · show ((e j hj).hom ≫ t.v890150 f hi) ≫ pullback.snd f (t.w011900 i) = _
      rw [Category.assoc, t.v605790, ← Category.assoc]
    · show ((e j hj).hom ≫ t.v890150 f hi) ≫ pullback.fst f (t.w011900 i) = _
      rw [Category.assoc, t.v705613]
      exact hfst j hj
  have hF : ∀ (j : ℕ) (hj : j < t'.length) (w131380 : r j + 1 ≤ r (j + 1)),
      IsPullback
        (((e (j + 1) (Nat.succ_le_of_lt hj)).hom ≫ pullback.snd f (t.w011900 (r (j + 1))))
          ≫ t.v105279 w131380)
        (t'.w058096 j) (t.w058096 (r j))
        ((e j (Nat.le_of_lt hj)).hom ≫ pullback.snd f (t.w011900 (r j))) := by
    intro j hj w131380
    have w585681 : ∀ m, r j + 1 ≤ m → m < r (j + 1) → ∀ j', j' < t'.length → r j' ≠ m := by
      intro m hm1 w304552 j' hj' w698142
      rcases Nat.lt_or_ge j j' with hlt | hle
      · have h1 := hmono (j + 1) j' (le_of_lt hj') (Nat.succ_le_of_lt hlt)
        omega
      · have h1 := hmono j' j (le_of_lt hj) hle
        omega
    have s0 := hE (j + 1) (Nat.succ_le_of_lt hj) (r j + 1) w131380 w585681
    rw [t'.w877406 j, t.w877406 (r j)] at s0
    have w127870 : t.v105279 w131380 ≫ t.w058096 (r j) = t.v105279 ((Nat.le_succ (r j)).trans w131380) :=
      t.w579160 (Nat.le_succ (r j)) w131380
    have hp : (((e (j + 1) (Nat.succ_le_of_lt hj)).hom ≫
          pullback.snd f (t.w011900 (r (j + 1)))) ≫ t.v105279 w131380) ≫ t.w058096 (r j)
        = t'.w058096 j ≫ ((e j (Nat.le_of_lt hj)).hom ≫
          pullback.snd f (t.w011900 (r j))) := by
      simp only [Category.assoc]
      rw [w127870, ← Category.assoc (t'.w058096 j),
        w289653 j hj ((Nat.le_succ (r j)).trans w131380), Category.assoc, t.v605790]
    exact IsPullback.of_bot s0 hp (hD j (Nat.le_of_lt hj))
  have hH : ∀ i, i < t.length → (∀ j, j < t'.length → r j ≠ i) →
      ∀ (P : Scheme.{u}) (q : P ⟶ t.v482225 i) (p : P ⟶ A'),
        IsPullback q p (t.w011900 i) f → (t.center i).comap q = ⊤ := by
    intro i hi w585681 P q p hsq
    have hw : p ≫ f = q ≫ t.w011900 i := hsq.w.symm
    let u : P ⟶ pullback f (t.w011900 i) := pullback.lift p q hw
    have hu2 : u ≫ pullback.snd f (t.w011900 i) = q := pullback.lift_snd _ _ _
    have hcomp : (t.center i).comap q
        = ((t.center i).comap (pullback.snd f (t.w011900 i))).comap u := by
      rw [← hu2]
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hcomp, htop i hi w585681]
    exact Scheme.IdealSheafData.comap_top u
  exact ⟨r, fun j hj => (e j hj).hom ≫ pullback.snd f (t.w011900 (r j)),
    w581739, fun j hj => w095506 j (j + 1) hj (Nat.lt_succ_self j), w588959, hD, hE, hF, w362383, hH⟩

end w947660

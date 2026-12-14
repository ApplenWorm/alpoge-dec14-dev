import Mathlib
import R.M92452
import R.M94334
import R.M25534
import R.M43716
import R.M08729
import R.M59985
import R.M20984
import R.M97060
import R.M88821
import R.M25199
import R.M24582
import R.M43004
import R.M30912
import R.M91250
import R.M40628
import R.M83389
import R.M91027
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

def w755357 {X : Scheme.{u}} (k : Type u) [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) : k →+* ↑(X.presheaf.obj (Opposite.op ⊤)) :=
  RingHom.comp (Scheme.Hom.appTop p).hom (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

private theorem w995821 (k : Type u) [Field k] (M : ℕ) (a : k) :
    ∃ f : w881759 k M ⟶ w881759 k M,
      f ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
        (∀ b : Fin M, w317148 f (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) ∧
        (ConcreteCategory.hom (Scheme.Hom.appTop f)) (w813101 k M) =
          w813101 k M +
            w755357 k (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) a := by
  refine ⟨AffineSpace.homOfVector (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
        Sum.elim
          (fun b : Fin M =>
            AffineSpace.coord (Spec (CommRingCat.of k))
              (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
          (fun j : Fin 1 =>
            AffineSpace.coord (Spec (CommRingCat.of k))
                (⟨Sum.inr j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) +
              w755357 k (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) a)
          i.down),
    ?_, ?_, ?_⟩
  · simp
  · intro b
    simp [w817222]
  · simp

def w656014 (k : Type u) [Field k] (M : ℕ) (a : k) : w881759 k M ⟶ w881759 k M :=
  (w995821 k M a).choose

@[simp]
theorem w756223 (k : Type u) [Field k] (M : ℕ) (a : k) :
    w656014 k M a ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (w995821 k M a).choose_spec.1

theorem w615365 (k : Type u) [Field k] (M : ℕ) (a : k) {Z : Scheme.{u}}
    (g : Spec (CommRingCat.of k) ⟶ Z) :
    w656014 k M a ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ≫ g =
      w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ≫ g := by
  rw [← Category.assoc, w756223]

theorem w091859 (k : Type u) [Field k] (M : ℕ) (a : k) (b : Fin M) :
    w317148 (w656014 k M a) (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (w995821 k M a).choose_spec.2.1 b

theorem w122669 (k : Type u) [Field k] (M : ℕ) (a : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (w656014 k M a))) (w813101 k M) =
      w813101 k M +
        w755357 k (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) a :=
  (w995821 k M a).choose_spec.2.2

private theorem w239257 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (a : k) :
    w755357 k p a =
      (ConcreteCategory.hom (Scheme.Hom.appTop p))
        ((ConcreteCategory.hom (Scheme.ΓSpecIso (CommRingCat.of k)).inv) a) :=
  rfl

private theorem w537773 (k : Type u) [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (p : Y ⟶ Spec (CommRingCat.of k)) (a : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop f)) (w755357 k p a) =
      w755357 k (f ≫ p) a := by
  rw [w239257, w239257, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply]

private theorem w290193 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (a : k) :
    w755357 k p (-a) = -w755357 k p a :=
  map_neg (w755357 k p) a

theorem w948370 (k : Type u) [Field k] (M : ℕ) (a : k) :
    w656014 k M a ≫ w656014 k M (-a) = 𝟙 (w881759 k M) := by
  have w173505 : ∀ b : k,
      w656014 k M b ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := w756223 k M
  have hconst : ∀ b c : k,
      (ConcreteCategory.hom (Scheme.Hom.appTop (w656014 k M b)))
          (w755357 k (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) c) =
        w755357 k (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) c := by
    intro b c
    rw [w537773, w173505 b]
  have H0 : (w656014 k M a ≫ w656014 k M (-a)) ≫
      w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      𝟙 (w881759 k M) ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
    rw [Category.assoc, w173505, w173505, Category.id_comp]
  have H : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
      (ConcreteCategory.hom (Scheme.Hom.appTop (w656014 k M a ≫ w656014 k M (-a))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
        (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 (w881759 k M))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
    rintro ⟨b | j⟩
    · have h1 := w091859 k M a b
      have h2 := w091859 k M (-a) b
      rw [w817222] at h1 h2
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2, h1, Scheme.Hom.id_appTop,
        CommRingCat.id_apply]
    · have h1 := w122669 k M a
      have h2 := w122669 k M (-a)
      rw [← w096545 k M j, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2,
        map_add, h1, hconst, map_neg, Scheme.Hom.id_appTop, CommRingCat.id_apply,
        add_neg_cancel_right]
  apply AffineSpace.hom_ext
  · exact H0
  · exact H

theorem w033138 (k : Type u) [Field k] (M : ℕ) (a : k) :
    w656014 k M (-a) ≫ w656014 k M a = 𝟙 (w881759 k M) := by
  have h1 : (w656014 k M (-a) ≫ w656014 k M a) ≫
      w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      𝟙 (w881759 k M) ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
    rw [Category.assoc, w756223, w756223, Category.id_comp]
  have h2 : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
      (ConcreteCategory.hom (Scheme.Hom.appTop (w656014 k M (-a) ≫ w656014 k M a)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
        (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 (w881759 k M))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
    intro i
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.id_appTop,
      CommRingCat.id_apply]
    obtain ⟨i⟩ := i
    cases i with
    | inl b =>
      have hg : (ConcreteCategory.hom (Scheme.Hom.appTop (w656014 k M a)))
          (AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
          AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
        have h := w091859 k M a b
        rwa [w817222] at h
      have hf : (ConcreteCategory.hom (Scheme.Hom.appTop (w656014 k M (-a))))
          (AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
          AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
        have h := w091859 k M (-a) b
        rwa [w817222] at h
      rw [hg, hf]
    | inr j =>
      rw [← w096545 k M j, w122669, map_add,
        w122669, w537773, w756223,
        w290193]
      ring
  exact AffineSpace.hom_ext h1 h2

def w083089 (k : Type u) [Field k] (M : ℕ) (a : k) : w881759 k M ≅ w881759 k M where
  hom := w656014 k M a
  inv := w656014 k M (-a)
  hom_inv_id := w948370 k M a
  inv_hom_id := w033138 k M a

@[simp]
theorem w986537 (k : Type u) [Field k] (M : ℕ) (a : k) :
    (w083089 k M a).hom = w656014 k M a := rfl

@[simp]
theorem w921048 (k : Type u) [Field k] (M : ℕ) (a : k) :
    (w083089 k M a).inv = w656014 k M (-a) := rfl

private theorem w114325 (k : Type u) [Field k] (M : ℕ) (a : k) :
    ∃ f : w776099 k (ULift.{u, 0} (Fin M)) ⟶ w881759 k M,
      f ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          w643991 k (ULift.{u, 0} (Fin M)) ∧
        IsClosedImmersion f ∧
        f ≫ w211490 k M 1 = 𝟙 (w776099 k (ULift.{u, 0} (Fin M))) ∧
        (ConcreteCategory.hom (Scheme.Hom.appTop f)) (w813101 k M) =
          w755357 k (w643991 k (ULift.{u, 0} (Fin M))) a := by
  refine ⟨AffineSpace.homOfVector (w643991 k (ULift.{u, 0} (Fin M)))
      (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
        Sum.elim
          (fun b : Fin M =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (⟨b⟩ : ULift.{u, 0} (Fin M)))
          (fun _ : Fin 1 =>
            w755357 k (w643991 k (ULift.{u, 0} (Fin M))) a)
          i.down),
    ?_, ?_, ?_, ?_⟩
  · simp
  · refine w472332 _ ?_ ?_
    · simp
    · rintro ⟨b⟩
      exact ⟨AffineSpace.coord (Spec (CommRingCat.of k))
        (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)), by simp⟩
  · apply AffineSpace.hom_ext
    · rw [Category.assoc, w999847]
      simp
    · rintro ⟨b⟩
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, w559452]
      simp
  · simp

def w161481 (k : Type u) [Field k] (M : ℕ) (a : k) :
    w776099 k (ULift.{u, 0} (Fin M)) ⟶ w881759 k M :=
  (w114325 k M a).choose

@[simp]
theorem w743504 (k : Type u) [Field k] (M : ℕ) (a : k) :
    w161481 k M a ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      w643991 k (ULift.{u, 0} (Fin M)) :=
  (w114325 k M a).choose_spec.1

theorem w404204 (k : Type u) [Field k] (M : ℕ) (a : k) {Z : Scheme.{u}}
    (g : Spec (CommRingCat.of k) ⟶ Z) :
    w161481 k M a ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ≫ g =
      w643991 k (ULift.{u, 0} (Fin M)) ≫ g := by
  rw [← Category.assoc, w743504]

theorem w053509 (k : Type u) [Field k] (M : ℕ) (a : k) :
    IsClosedImmersion (w161481 k M a) :=
  (w114325 k M a).choose_spec.2.1

instance w962048 (k : Type u) [Field k] (M : ℕ) (a : k) :
    IsClosedImmersion (w161481 k M a) :=
  w053509 k M a

@[simp]
theorem w714089 (k : Type u) [Field k] (M : ℕ) (a : k) :
    w161481 k M a ≫ w211490 k M 1 = 𝟙 (w776099 k (ULift.{u, 0} (Fin M))) :=
  (w114325 k M a).choose_spec.2.2.1

@[simp]
theorem w576996 (k : Type u) [Field k] (M : ℕ) (a : k) {Z : Scheme.{u}}
    (g : w776099 k (ULift.{u, 0} (Fin M)) ⟶ Z) :
    w161481 k M a ≫ w211490 k M 1 ≫ g = g := by
  rw [← Category.assoc, w714089, Category.id_comp]

theorem w635469 (k : Type u) [Field k] (M : ℕ) (a : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (w161481 k M a))) (w813101 k M) =
      w755357 k (w643991 k (ULift.{u, 0} (Fin M))) a :=
  (w114325 k M a).choose_spec.2.2.2

def w283283 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (i : ι) : ↑((w881759 k M).presheaf.obj (Opposite.op ⊤)) :=
  ∏ j ∈ Finset.univ.erase i,
    (w813101 k M -
      w755357 k (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e j))

def w682188 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (i : ι) : (w881759 k M).Opens :=
  (w881759 k M).basicOpen (w283283 k M e i)

abbrev w617795 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) {A : ι → Scheme.{u}}
    (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M))) (i : ι) : A i ⟶ w881759 k M :=
  ρ i ≫ w161481 k M (e i)

def w877034 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M))) : (∐ A) ⟶ w881759 k M :=
  Sigma.desc fun i => ρ i ≫ w161481 k M (e i)

@[simp]
theorem w303672 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M))) (i : ι) :
    Sigma.ι A i ≫ w877034 k M e A ρ = ρ i ≫ w161481 k M (e i) := by
  simp [w877034]

@[simp]
theorem w748098 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M))) (i : ι)
    {Z : Scheme.{u}} (g : w881759 k M ⟶ Z) :
    Sigma.ι A i ≫ w877034 k M e A ρ ≫ g = ρ i ≫ w161481 k M (e i) ≫ g := by
  rw [← Category.assoc, w303672, Category.assoc]

private theorem w679628 (k : Type u) [Field k] (M : ℕ) (a : k)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (w161481 k M a))) (w411750 k M G) = G := by
  have hp : w411750 k M G =
      (ConcreteCategory.hom (Scheme.Hom.appTop (w211490 k M 1))) G := rfl
  rw [hp, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, w714089,
    Scheme.Hom.id_appTop, CommRingCat.id_apply]

private theorem w223981 (k : Type u) [Field k] (M : ℕ) (a x : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (w161481 k M a)))
        (w755357 k (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) x) =
      w755357 k (w643991 k (ULift.{u, 0} (Fin M))) x := by
  rw [w537773, w743504]

private def w939357 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (j : ι) : ↑((w881759 k M).presheaf.obj (Opposite.op ⊤)) :=
  w755357 k (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      ((∏ l ∈ Finset.univ.erase j, (e j - e l))⁻¹) *
    ∏ l ∈ Finset.univ.erase j,
      (w813101 k M -
        w755357 k (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e l))

private theorem w179070 (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (w161481 k M (e i))))
        (w939357 k M e j) = if j = i then 1 else 0 := by
  have w161219 : w939357 k M e j =
      w755357 k (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
          ((∏ l ∈ Finset.univ.erase j, (e j - e l))⁻¹) *
        ∏ l ∈ Finset.univ.erase j,
          (w813101 k M -
            w755357 k (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
              (e l)) := rfl
  rw [w161219, map_mul, map_prod]
  simp only [map_sub, w223981, w635469]
  have w728137 : (∏ l ∈ Finset.univ.erase j,
        (w755357 k (w643991 k (ULift.{u, 0} (Fin M))) (e i) -
          w755357 k (w643991 k (ULift.{u, 0} (Fin M))) (e l))) =
      w755357 k (w643991 k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase j, (e i - e l)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun l _ => (map_sub _ _ _).symm
  rw [w728137, ← map_mul]
  by_cases hji : j = i
  · rw [if_pos hji, ← hji]
    have w713276 : (∏ l ∈ Finset.univ.erase j, (e j - e l)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro l hl
      exact sub_ne_zero_of_ne fun hcon => (Finset.mem_erase.mp hl).1 (he hcon).symm
    rw [inv_mul_cancel₀ w713276, map_one]
  · have hz : (∏ l ∈ Finset.univ.erase j, (e i - e l)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun hc => hji hc.symm, Finset.mem_univ i⟩)
        (sub_self (e i))
    rw [if_neg hji, hz, mul_zero, map_zero]

private theorem w399429 (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (G : ι → ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) (i : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (w161481 k M (e i))))
        (∑ j : ι, w411750 k M (G j) * w939357 k M e j) = G i := by
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [map_mul, w679628,
      w179070 k M e he i i]
    simp
  · intro j _ hj
    simp only [map_mul, w179070 k M e he i j]
    rw [if_neg hj, mul_zero]

private theorem w121481 (k : Type u) [Field k] {ι : Type u} (A : ι → Scheme.{u})
    (q : (∐ A) ⟶ Spec (CommRingCat.of k))
    (s t : ↑((∐ A).presheaf.obj (Opposite.op ⊤)))
    (h : ∀ i : ι, (ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A i))) s =
      (ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A i))) t) : s = t := by
  have w573381 : ∀ (v : ↑((∐ A).presheaf.obj (Opposite.op ⊤))) (c : ULift.{u, 0} (Fin 1)),
      (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => v))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) c) = v := by
    intro v c
    simp
  have hfg : AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => s) =
      AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => t) := by
    refine Limits.Sigma.hom_ext _ _ fun i => ?_
    refine AffineSpace.hom_ext ?_ ?_
    · simp
    · intro c
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      rw [w573381 s c, w573381 t c]
      exact h i
  calc s = (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => s))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨0⟩ : ULift.{u, 0} (Fin 1))) :=
        (w573381 s ⟨0⟩).symm
    _ = (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => t))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨0⟩ : ULift.{u, 0} (Fin 1))) := by
        rw [hfg]
    _ = t := w573381 t ⟨0⟩

theorem w419455 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    [∀ i, IsAffine (A i)] (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M)))
    [∀ i, IsClosedImmersion (ρ i)] : IsClosedImmersion (w877034 k M e A ρ) := by
  have w776756 : IsAffine (∐ A) := inferInstance
  have hsurj : ∀ F : ↑((∐ A).presheaf.obj (Opposite.op ⊤)),
      ∃ H : ↑((w881759 k M).presheaf.obj (Opposite.op ⊤)),
        (ConcreteCategory.hom (Scheme.Hom.appTop (w877034 k M e A ρ))) H = F := by
    intro F
    refine ⟨∑ j : ι, w411750 k M (w827794 k M (ρ j)
        ((ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A j))) F)) *
          w939357 k M e j, ?_⟩
    refine w121481 k A
      (Sigma.desc fun j => ρ j ≫ w643991 k (ULift.{u, 0} (Fin M))) _ _ fun i => ?_
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, w303672, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply,
      w399429 k M e he
        (fun j => w827794 k M (ρ j)
          ((ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A j))) F)) i,
      w473714]
  exact IsClosedImmersion.of_surjective_of_isAffine (w877034 k M e A ρ) hsurj

theorem w373377 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M)))
    (q : (∐ A) ⟶ Spec (CommRingCat.of k))
    (hq : ∀ i, Sigma.ι A i ≫ q = ρ i ≫ w643991 k (ULift.{u, 0} (Fin M))) :
    w877034 k M e A ρ ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) = q := by
  refine CategoryTheory.Limits.Sigma.hom_ext _ _ fun i => ?_
  rw [w748098, w743504, hq i]

private theorem w494495 {ι : Type u} (A : ι → Scheme.{u}) (x : ↥(∐ A)) :
    ∃ (j : ι) (b : ↥(A j)), (Sigma.ι A j).base b = x := by
  obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk A).surjective x
  exact ⟨i, y, (sigmaMk_mk A i y).symm⟩

private theorem w674048 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M))) (j : ι)
    (b : ↥(A j)) :
    (w877034 k M e A ρ).base ((Sigma.ι A j).base b) =
      (ρ j ≫ w161481 k M (e j)).base b := by
  show (Sigma.ι A j ≫ w877034 k M e A ρ).base b = (ρ j ≫ w161481 k M (e j)).base b
  rw [w303672]

private theorem w235111 (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (w161481 k M (e j)))) (w283283 k M e i) =
      w755357 k (w643991 k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase i, (e j - e l)) := by
  have w799057 : w283283 k M e i =
      ∏ l ∈ Finset.univ.erase i,
        (w813101 k M -
          w755357 k (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e l)) := rfl
  rw [w799057, map_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_sub, map_sub, w635469, w537773,
    w743504]

private theorem w925558 (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M))) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (ρ j ≫ w161481 k M (e j))))
        (w283283 k M e i) =
      w755357 k (ρ j ≫ w643991 k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase i, (e j - e l)) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, w235111,
    w537773]

private theorem w502791 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M))) (i : ι) (b : ↥(A i)) :
    (ρ i ≫ w161481 k M (e i)).base b ∈ w682188 k M e i := by
  have w183632 : (∏ l ∈ Finset.univ.erase i, (e i - e l)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l hl
    exact sub_ne_zero.2 fun hx => (Finset.mem_erase.1 hl).1 (he hx).symm
  have hunit : IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (ρ i ≫ w161481 k M (e i))))
      (w283283 k M e i)) := by
    rw [w925558]
    exact IsUnit.map _ (isUnit_iff_ne_zero.2 w183632)
  have w572827 : (Opens.map (ρ i ≫ w161481 k M (e i)).base).obj (w682188 k M e i) =
      (A i).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (ρ i ≫ w161481 k M (e i)))) (w283283 k M e i)) :=
    Scheme.preimage_basicOpen _ _
  have hpre : (Opens.map (ρ i ≫ w161481 k M (e i)).base).obj (w682188 k M e i) = ⊤ := by
    rw [w572827]
    exact (A i).basicOpen_of_isUnit hunit
  have hmem : b ∈ (Opens.map (ρ i ≫ w161481 k M (e i)).base).obj (w682188 k M e i) := by
    rw [hpre]; trivial
  exact hmem

private theorem w019163 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M))) (i j : ι) (w713276 : j ≠ i)
    (b : ↥(A j)) :
    (ρ j ≫ w161481 k M (e j)).base b ∉ w682188 k M e i := by
  have w579418 : (∏ l ∈ Finset.univ.erase i, (e j - e l)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.2 ⟨w713276, Finset.mem_univ j⟩) (sub_self _)
  have w572827 : (Opens.map (ρ j ≫ w161481 k M (e j)).base).obj (w682188 k M e i) =
      (A j).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (ρ j ≫ w161481 k M (e j)))) (w283283 k M e i)) :=
    Scheme.preimage_basicOpen _ _
  have hpre : (Opens.map (ρ j ≫ w161481 k M (e j)).base).obj (w682188 k M e i) = ⊥ := by
    rw [w572827, w925558, w579418, map_zero, Scheme.basicOpen_zero]
  intro hmem
  have w455385 : b ∈ (Opens.map (ρ j ≫ w161481 k M (e j)).base).obj (w682188 k M e i) :=
    hmem
  rw [hpre] at w455385
  simp at w455385

private theorem w425160 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)] :
    QuasiCompact (w877034 k M e A ρ) := by
  have w916793 : ∀ j, QuasiCompact (ρ j ≫ w161481 k M (e j)) := fun j => inferInstance
  refine ⟨fun V hV1 hV2 => ?_⟩
  have w181343 : ⇑(w877034 k M e A ρ).base ⁻¹' V =
      ⋃ j, ⇑(Sigma.ι A j).base '' (⇑(ρ j ≫ w161481 k M (e j)).base ⁻¹' V) := by
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨j, b, rfl⟩ := w494495 A y
      refine Set.mem_iUnion.2 ⟨j, b, ?_, rfl⟩
      show (ρ j ≫ w161481 k M (e j)).base b ∈ V
      rw [← w674048 k M e A ρ j b]
      exact hy
    · intro y hy
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
      obtain ⟨b, hb, rfl⟩ := hj
      show (w877034 k M e A ρ).base ((Sigma.ι A j).base b) ∈ V
      rw [w674048]
      exact hb
  rw [w181343]
  refine isCompact_iUnion fun j => ?_
  exact (QuasiCompact.isCompact_preimage (f := ρ j ≫ w161481 k M (e j)) V hV1 hV2).image
    (Sigma.ι A j).continuous

private theorem w574917 (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)]
    (i : ι) (U : (w881759 k M).Opens) (hU : U ≤ w682188 k M e i) :
    (Scheme.Hom.ker (w877034 k M e A ρ)).comap U.ι =
      (Scheme.Hom.ker (ρ i ≫ w161481 k M (e i))).comap U.ι := by
  have : QuasiCompact (w877034 k M e A ρ) := w425160 k M e A ρ
  have : QuasiCompact (ρ i ≫ w161481 k M (e i)) := inferInstance
  have w990265 : ⇑(Scheme.Opens.ι (X := A i)
        ((Opens.map (ρ i ≫ w161481 k M (e i)).base).obj U) ≫ Sigma.ι A i).base =
      ⇑(Sigma.ι A i).base ∘
        ⇑(Scheme.Opens.ι (X := A i)
          ((Opens.map (ρ i ≫ w161481 k M (e i)).base).obj U)).base :=
    funext fun _ => rfl
  have hrange :
      Set.range ⇑(Scheme.Opens.ι (X := A i)
          ((Opens.map (ρ i ≫ w161481 k M (e i)).base).obj U) ≫ Sigma.ι A i).base =
        Set.range ⇑(Scheme.Opens.ι (X := ∐ A)
          ((Opens.map (w877034 k M e A ρ).base).obj U)).base := by
    rw [w990265, Set.range_comp, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    show ⇑(Sigma.ι A i).base '' (⇑(ρ i ≫ w161481 k M (e i)).base ⁻¹'
        (U : Set ↥(w881759 k M))) =
      ⇑(w877034 k M e A ρ).base ⁻¹' (U : Set ↥(w881759 k M))
    apply Set.Subset.antisymm
    · rintro _ ⟨b, hb, rfl⟩
      show (w877034 k M e A ρ).base ((Sigma.ι A i).base b) ∈ (U : Set ↥(w881759 k M))
      rw [w674048]
      exact hb
    · intro y hy
      obtain ⟨j, b, rfl⟩ := w494495 A y
      have hb : (ρ j ≫ w161481 k M (e j)).base b ∈ (U : Set ↥(w881759 k M)) := by
        have hy' : (w877034 k M e A ρ).base ((Sigma.ι A j).base b) ∈
            (U : Set ↥(w881759 k M)) := hy
        rwa [w674048] at hy'
      rcases eq_or_ne j i with rfl | w713276
      · exact ⟨b, hb, rfl⟩
      · exact absurd (hU hb) (w019163 k M e A ρ i j w713276 b)
  refine (w388856 (w877034 k M e A ρ) U
      ((ρ i ≫ w161481 k M (e i)) ∣_ U)
      (IsOpenImmersion.isoOfRangeEq _ _ hrange).hom ?_).trans
    (w639062 (ρ i ≫ w161481 k M (e i)) U).symm
  rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
    IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc, w303672, morphismRestrict_ι]

private theorem w015444 (k : Type u) [Field k] (M : ℕ) (a : k) :
    w161481 k M a = w918657 k M 1 ≫ w656014 k M a := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, w756223, w167544, w743504]
  · rintro ⟨b | j⟩
    · have h0 := w714089 k M a
      have h1 := congrArg
        (fun m : w776099 k (ULift.{u, 0} (Fin M)) ⟶
            w776099 k (ULift.{u, 0} (Fin M)) =>
          (ConcreteCategory.hom (Scheme.Hom.appTop m))
            (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨b⟩ : ULift.{u, 0} (Fin M)))) h0
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, w559452,
        Scheme.Hom.id_appTop, CommRingCat.id_apply] at h1
      rw [h1, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      have h2 := w091859 k M a b
      rw [w817222] at h2
      rw [h2]
      have h3 := w819400 k M 1 b
      rw [w817222] at h3
      rw [h3]
    · rw [← w096545 k M j, w635469, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, w122669, map_add, w537773,
        w167544]
      have h4 := w930754 k M 1 (0 : Fin 1)
      rw [w817222] at h4
      rw [w960543, h4, zero_add]

private theorem w377202 (w387345 : w650846.{u}) (k : Type u)
    [Field k] (M c : ℕ) (a : k) {B : Scheme.{u}}
    (σ : B ⟶ w776099 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion σ]
    (hσ : w368123 (w643991 k (ULift.{u, 0} (Fin M))) σ c) :
    w368123 (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (σ ≫ w161481 k M a) (c + 1) := by
  have h1 : w368123 (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (σ ≫ w918657 k M 1) (c + 1) := w368123.w048473 w387345 k σ 1 hσ
  have h2 := h1.w676922 (w083089 k M a)
      (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (by simp)
  rw [w015444, ← Category.assoc]
  exact h2

theorem w585746 (w387345 : w650846.{u}) (k : Type u) [Field k]
    (M c : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (A : ι → Scheme.{u}) [∀ i, IsAffine (A i)]
    (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)]
    (h : ∀ i, w368123 (w643991 k (ULift.{u, 0} (Fin M))) (ρ i) c) :
    w368123 (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (w877034 k M e A ρ) (c + 1) := by
  rw [w597691]
  intro x
  obtain ⟨i, a, rfl⟩ := w494495 A x
  have w347990 := w377202 w387345 k M c (e i) (ρ i) (h i)
  rw [w597691] at w347990
  obtain ⟨W, hW, q, w569101, w751392, w198963⟩ := w347990 a
  have : Smooth q := w569101
  refine ⟨W ⊓ w682188 k M e i, ?_,
    (w881759 k M).homOfLE (inf_le_left) ≫ q, inferInstance, ?_, ?_⟩
  · show (w877034 k M e A ρ).base ((Sigma.ι A i).base a) ∈ W ⊓ w682188 k M e i
    rw [w674048]
    exact ⟨hW, w502791 k M e he A ρ i a⟩
  · rw [Category.assoc, w751392, ← Category.assoc, Scheme.homOfLE_ι]
  · have w576991 := w574917 k M e A ρ i (W ⊓ w682188 k M e i)
      inf_le_right
    rw [Scheme.IdealSheafData.comap_comp, ← w198963, w830706, w830706,
      ← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    exact w576991

def w913711 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M)))
    (i : ι) : (∐ A).Opens :=
  (Opens.map (w877034 k M e A ρ).base).obj (w682188 k M e i)

private theorem w819376 (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M))) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A j ≫ w877034 k M e A ρ)))
        (w283283 k M e i) =
      w755357 k (ρ j ≫ w643991 k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase i, (e j - e l)) := by
  have w990265 : w283283 k M e i =
      ∏ l ∈ Finset.univ.erase i,
        (w813101 k M -
          w755357 k (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e l)) := rfl
  rw [w303672, w990265, map_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_sub, map_sub, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply,
    w635469, w537773, w537773,
    w537773, w743504]

private theorem w674711 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M))) (i : ι) :
    (Opens.map (Sigma.ι A i ≫ w877034 k M e A ρ).base).obj (w682188 k M e i) = ⊤ := by
  have hpre : (Opens.map (Sigma.ι A i ≫ w877034 k M e A ρ).base).obj (w682188 k M e i) =
      (A i).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (Sigma.ι A i ≫ w877034 k M e A ρ))) (w283283 k M e i)) :=
    Scheme.preimage_basicOpen _ _
  rw [hpre, w819376 k M e A ρ i i]
  have w713276 : (∏ l ∈ Finset.univ.erase i, (e i - e l)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
    exact sub_ne_zero_of_ne fun hcon => (Finset.mem_erase.mp hl).1 (he hcon).symm
  apply Scheme.basicOpen_of_isUnit
  exact IsUnit.map (w755357 k (ρ i ≫ w643991 k (ULift.{u, 0} (Fin M))))
    (isUnit_iff_ne_zero.mpr w713276)

private theorem w098853 (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M))) (i j : ι) (hij : j ≠ i) :
    (Opens.map (Sigma.ι A j ≫ w877034 k M e A ρ).base).obj (w682188 k M e i) = ⊥ := by
  have hpre : (Opens.map (Sigma.ι A j ≫ w877034 k M e A ρ).base).obj (w682188 k M e i) =
      (A j).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (Sigma.ι A j ≫ w877034 k M e A ρ))) (w283283 k M e i)) :=
    Scheme.preimage_basicOpen _ _
  have w579418 : (∏ l ∈ Finset.univ.erase i, (e j - e l)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩) (sub_self (e j))
  rw [hpre, w819376 k M e A ρ i j, w579418, map_zero]
  simp

private theorem w403484 (k : Type u) [Field k] (M : ℕ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M))) (i : ι) :
    Set.range (Sigma.ι A i).base = Set.range (w913711 k M e A ρ i).ι.base := by
  rw [Scheme.Opens.range_ι]
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨y, rfl⟩
    have hy : y ∈ (Opens.map (Sigma.ι A i ≫ w877034 k M e A ρ).base).obj
        (w682188 k M e i) := by
      rw [w674711 k M e he A ρ i]
      simp
    exact hy
  · intro x hx
    obtain ⟨j, y, rfl⟩ := w494495 A x
    by_cases hij : j = i
    · subst hij
      exact Set.mem_range_self y
    · exfalso
      have hy : y ∈ (Opens.map (Sigma.ι A j ≫ w877034 k M e A ρ).base).obj
          (w682188 k M e i) := hx
      rw [w098853 k M e A ρ i j hij] at hy
      have hy' : y ∈ ((⊥ : (A j).Opens) : Set ↥(A j)) := hy
      rw [TopologicalSpace.Opens.coe_bot] at hy'
      exact (Set.mem_empty_iff_false y).mp hy'

private theorem w343821 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M))) (i : ι) :
    ∃ φ : A i ≅ (↑(w913711 k M e A ρ i) : Scheme.{u}),
      φ.hom ≫ (w913711 k M e A ρ i).ι = Sigma.ι A i := by
  have hrange := w403484 k M e he A ρ i
  refine ⟨IsOpenImmersion.isoOfRangeEq (Sigma.ι A i) (w913711 k M e A ρ i).ι hrange, ?_⟩
  apply IsOpenImmersion.isoOfRangeEq_hom_fac

def w863095 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M))) (i : ι) :
    A i ≅ (↑(w913711 k M e A ρ i) : Scheme.{u}) :=
  (w343821 k M e he A ρ i).choose

@[simp]
theorem w183453 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M))) (i : ι) :
    (w863095 k M e he A ρ i).hom ≫ (w913711 k M e A ρ i).ι = Sigma.ι A i :=
  (w343821 k M e he A ρ i).choose_spec

@[simp]
theorem w733056 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M))) (i : ι) {Z : Scheme.{u}}
    (g : (∐ A) ⟶ Z) :
    (w863095 k M e he A ρ i).hom ≫ (w913711 k M e A ρ i).ι ≫ g =
      Sigma.ι A i ≫ g := by
  rw [← Category.assoc, w183453]

abbrev w742506 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M))) :
    (∐ A) ⟶ w776099 k (ULift.{u, 0} (Fin (M + 1))) :=
  w877034 k M e A ρ ≫
    (w128138 (w374198.{u} M 1) (Spec (CommRingCat.of k))).hom

theorem w297454 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M)))
    (q : (∐ A) ⟶ Spec (CommRingCat.of k))
    (hq : ∀ i, Sigma.ι A i ≫ q = ρ i ≫ w643991 k (ULift.{u, 0} (Fin M))) :
    w742506 k M e A ρ ≫ w643991 k (ULift.{u, 0} (Fin (M + 1))) = q := by
  rw [Category.assoc, w813007]
  exact w373377 k M e A ρ q hq

theorem w269253 (w387345 : w650846.{u}) (k : Type u) [Field k]
    (M c : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (A : ι → Scheme.{u}) [∀ i, IsAffine (A i)]
    (ρ : ∀ i, A i ⟶ w776099 k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)]
    (h : ∀ i, w368123 (w643991 k (ULift.{u, 0} (Fin M))) (ρ i) c) :
    w368123 (w643991 k (ULift.{u, 0} (Fin (M + 1))))
      (w742506 k M e A ρ) (c + 1) := by
  have : IsClosedImmersion (w877034 k M e A ρ) := w419455 k M e he A ρ
  exact (w585746 w387345 k M c e he A ρ h).w676922
    (w128138 (w374198.{u} M 1) (Spec (CommRingCat.of k)))
    (w643991 k (ULift.{u, 0} (Fin (M + 1))))
    (w813007 k (w374198.{u} M 1))

end w947660

end

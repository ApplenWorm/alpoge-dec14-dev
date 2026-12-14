import Mathlib
import R.M92452
import R.M98547
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace w947660

namespace w129261

variable {X : Scheme.{u}}

private theorem w529045 (s : w129261 X) {i : ℕ} (h : i ≤ i) :
    IsIso (s.v105279 h) := by
  have he : (homOfLE h : i ⟶ i).op = 𝟙 (Opposite.op i) := rfl
  have w759487 : s.v105279 h = 𝟙 (s.v482225 i) := by
    rw [w129261.w699918, he]
    exact s.w719260.map_id (Opposite.op i)
  rw [w759487]
  infer_instance

theorem w539392 (s : w129261 X) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ s.length) (h : ∀ i, a ≤ i → i < b → s.center i = ⊤) :
    IsIso (s.v105279 hab) := by
  revert hb h
  induction b, hab using Nat.le_induction with
  | base =>
    intro _ _
    exact w529045 s _
  | succ b hab ih =>
    intro hb h
    have hbl : b ≤ s.length := le_trans (Nat.le_succ b) hb
    have hlt : b < s.length := lt_of_lt_of_le (Nat.lt_succ_self b) hb
    have w362383 : s.center b = ⊤ := h b hab (Nat.lt_succ_self b)
    have : IsIso (s.v105279 hab) :=
      ih hbl fun i hi hib => h i hi (Nat.lt_succ_of_lt hib)
    have hB : w718279 (s.w058096 b) (s.center b) := s.w836267 b hlt
    rw [w362383] at hB
    have : IsIso (s.v105279 (Nat.le_succ b)) := by
      have h4 := hB.w468931
      rw [s.w576399 b] at h4
      exact h4
    have h3 : IsIso (s.v105279 (Nat.le_succ b) ≫ s.v105279 hab) := inferInstance
    rw [s.w579160 hab (Nat.le_succ b)] at h3
    exact h3

theorem w894146 (s : w129261 X) (a : ℕ) :
    ∃ i, a ≤ i ∧ (s.center i ≠ ⊤ ∨ s.length ≤ i) :=
  ⟨max a s.length, le_max_left _ _, Or.inr (le_max_right _ _)⟩

noncomputable def v819118 (s : w129261 X) (a : ℕ) : ℕ :=
  @Nat.find _ (fun _ => Classical.propDecidable _) (s.w894146 a)

theorem w236294 (s : w129261 X) (a : ℕ) :
    a ≤ s.v819118 a ∧ (s.center (s.v819118 a) ≠ ⊤ ∨ s.length ≤ s.v819118 a) :=
  @Nat.find_spec _ (fun _ => Classical.propDecidable _) (s.w894146 a)

theorem w604977 (s : w129261 X) (a : ℕ) : a ≤ s.v819118 a :=
  (s.w236294 a).1

theorem w411124 (s : w129261 X) (a : ℕ) :
    s.center (s.v819118 a) ≠ ⊤ ∨ s.length ≤ s.v819118 a :=
  (s.w236294 a).2

theorem w674453 (s : w129261 X) {a i : ℕ} (hi : a ≤ i)
    (h : s.center i ≠ ⊤ ∨ s.length ≤ i) : s.v819118 a ≤ i :=
  @Nat.find_min' _ (fun _ => Classical.propDecidable _) (s.w894146 a) i ⟨hi, h⟩

theorem w794426 (s : w129261 X) {a : ℕ} (h : a ≤ s.length) :
    s.v819118 a ≤ s.length :=
  s.w674453 h (Or.inr le_rfl)

theorem w288348 (s : w129261 X) {a i : ℕ} (hai : a ≤ i)
    (h : i < s.v819118 a) : s.center i = ⊤ := by
  by_contra hc
  exact absurd (s.w674453 hai (Or.inl hc)) (not_le.mpr h)

noncomputable def w728054 (s : w129261 X) (j : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (s.v819118 0) (fun _ ih => s.v819118 (ih + 1)) j

@[simp] theorem w253071 (s : w129261 X) : s.w728054 0 = s.v819118 0 := rfl

@[simp] theorem w424783 (s : w129261 X) (j : ℕ) :
    s.w728054 (j + 1) = s.v819118 (s.w728054 j + 1) := rfl

theorem w045674 (s : w129261 X) (j : ℕ) : s.w728054 j < s.w728054 (j + 1) := by
  have h := s.w604977 (s.w728054 j + 1)
  rw [w424783]
  exact h

theorem w646024 (s : w129261 X) (j : ℕ) :
    s.w728054 j + 1 ≤ s.w728054 (j + 1) :=
  s.w045674 j

theorem w318040 (s : w129261 X) : StrictMono s.w728054 :=
  strictMono_nat_of_lt_succ s.w045674

theorem w568717 (s : w129261 X) : Monotone s.w728054 :=
  s.w318040.monotone

theorem w080514 (s : w129261 X) (j : ℕ) : j ≤ s.w728054 j :=
  s.w318040.le_apply

theorem w307036 (s : w129261 X) (j : ℕ) :
    s.center (s.w728054 j) ≠ ⊤ ∨ s.length ≤ s.w728054 j := by
  cases j with
  | zero => exact s.w411124 0
  | succ j => exact s.w411124 (s.w728054 j + 1)

theorem w321472 (s : w129261 X) {i : ℕ} (h : i < s.w728054 0) :
    s.center i = ⊤ :=
  s.w288348 (Nat.zero_le i) h

theorem w443915 (s : w129261 X) {i j : ℕ} (h1 : s.w728054 j < i)
    (h2 : i < s.w728054 (j + 1)) : s.center i = ⊤ :=
  s.w288348 h1 h2

theorem w037860 (s : w129261 X) : ∃ j, s.length ≤ s.w728054 j :=
  ⟨s.length, s.w080514 s.length⟩

noncomputable def w935166 (s : w129261 X) : ℕ :=
  @Nat.find _ (fun _ => Classical.propDecidable _) s.w037860

theorem w415073 (s : w129261 X) :
    s.length ≤ s.w728054 s.w935166 :=
  @Nat.find_spec _ (fun _ => Classical.propDecidable _) s.w037860

private theorem w802051 (s : w129261 X) (j : ℕ)
    (h : ∀ i, i < j → s.w728054 i < s.length) : s.w728054 j ≤ s.length := by
  cases j with
  | zero =>
      show s.v819118 0 ≤ s.length
      exact s.w794426 (Nat.zero_le _)
  | succ j =>
      have hj : s.w728054 j < s.length := h j (Nat.lt_succ_self j)
      show s.v819118 (s.w728054 j + 1) ≤ s.length
      exact s.w794426 hj

theorem w273661 (s : w129261 X) : s.w728054 s.w935166 = s.length := by
  refine le_antisymm (w802051 s s.w935166 ?_)
    s.w415073
  intro i hi
  have w159613 := @Nat.find_min _ (fun _ => Classical.propDecidable _)
    s.w037860 i hi
  exact not_le.mp w159613

theorem w530093 (s : w129261 X) {j : ℕ} (h : j < s.w935166) :
    s.w728054 j < s.length := by
  have h' : ¬ (s.length ≤ s.w728054 j) :=
    @Nat.find_min _ (fun _ => Classical.propDecidable _) s.w037860 j h
  exact not_le.mp h'

theorem w048164 (s : w129261 X) {j : ℕ} (h : j ≤ s.w935166) :
    s.w728054 j ≤ s.length := by
  cases j with
  | zero => exact s.w794426 (Nat.zero_le _)
  | succ i =>
    have hi : i < s.w935166 := lt_of_lt_of_le (Nat.lt_succ_self i) h
    have hlt : s.w728054 i + 1 ≤ s.length := s.w530093 hi
    exact s.w794426 hlt

theorem w060257 (s : w129261 X) {j : ℕ} (h : j < s.w935166) :
    s.center (s.w728054 j) ≠ ⊤ := by
  rcases s.w307036 j with hc | hc
  · exact hc
  · exact absurd hc (not_le.mpr (s.w530093 h))

theorem w654796 (s : w129261 X) :
    IsIso (s.v105279 (Nat.zero_le (s.w728054 0))) := by
  refine s.w539392 (Nat.zero_le (s.w728054 0)) ?_ ?_
  · exact s.w794426 (Nat.zero_le _)
  · intro i _ hi
    exact s.w321472 hi

theorem w065538 (s : w129261 X) {j : ℕ} (h : j < s.w935166) :
    IsIso (s.v105279 (s.w646024 j)) := by
  refine s.w539392 (s.w646024 j)
    (s.w048164 (Nat.succ_le_of_lt h)) ?_
  intro i hi hib
  exact s.w443915 (Nat.lt_of_succ_le hi) hib

noncomputable def w948586 (s : w129261 X) : s.v482225 (s.w728054 0) ≅ X :=
  haveI : IsIso (s.v105279 (Nat.zero_le (s.w728054 0))) := s.w654796
  (asIso (s.v105279 (Nat.zero_le (s.w728054 0)))).trans s.isoZero

theorem w147530 (s : w129261 X) :
    s.w948586.hom = s.w011900 (s.w728054 0) := by
  rw [w521459]
  rfl

noncomputable def w269168 (s : w129261 X) : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Monotone.functor s.w568717).op ⋙ s.w719260

private theorem w228328 (s : w129261 X) (i : ℕ) (hi : i < s.w935166) :
    w718279 (s.w269168.map (homOfLE (Nat.le_succ i)).op) (s.center (s.w728054 i)) := by
  have : IsIso (s.v105279 (s.w646024 i)) := s.w065538 hi
  have hB : w718279 (s.w058096 (s.w728054 i)) (s.center (s.w728054 i)) :=
    s.w836267 (s.w728054 i) (s.w530093 hi)
  have hcomp := hB.w361433 (asIso (s.v105279 (s.w646024 i)))
  have heq : (asIso (s.v105279 (s.w646024 i))).hom ≫ s.w058096 (s.w728054 i)
      = s.v105279 (s.w568717 (Nat.le_succ i)) := by
    rw [w129261.w576399]
    exact s.w579160 (Nat.le_succ (s.w728054 i)) (s.w646024 i)
  rw [heq] at hcomp
  show w718279 (s.v105279 (s.w568717 (Nat.le_succ i))) (s.center (s.w728054 i))
  exact hcomp

noncomputable def w284677 (s : w129261 X) : w129261 X where
  length := s.w935166
  w719260 := s.w269168
  isoZero := s.w948586
  center := fun j => s.center (s.w728054 j)
  w422292 := s.w228328

@[simp] theorem w141650 (s : w129261 X) : s.w284677.length = s.w935166 := rfl

@[simp] theorem w396799 (s : w129261 X) (j : ℕ) :
    s.w284677.v482225 j = s.v482225 (s.w728054 j) := rfl

@[simp] theorem w513062 (s : w129261 X) (j : ℕ) :
    s.w284677.center j = s.center (s.w728054 j) := rfl

theorem w484648 (s : w129261 X) : s.w284677.isoZero = s.w948586 := rfl

theorem w511506 (s : w129261 X) {j j' : ℕ} (h : j ≤ j') :
    s.w284677.v105279 h = s.v105279 (s.w568717 h) := by
  rw [w129261.w699918, w129261.w699918]
  rfl

theorem w402886 (s : w129261 X) (j : ℕ) :
    s.w284677.w058096 j = s.v105279 (s.w568717 (Nat.le_succ j)) := by
  rw [w129261.w576399, w511506]

theorem w604245 (s : w129261 X) {j : ℕ} (h : j < s.w284677.length) :
    s.w284677.center j ≠ ⊤ := by
  exact s.w060257 h

theorem w599029 (s : w129261 X) : s.w284677.top = s.top :=
  congrArg s.v482225 s.w273661

private theorem w279369 (s : w129261 X) {a b : ℕ} (h : a = b) :
    s.w011900 a = eqToHom (congrArg s.v482225 h) ≫ s.w011900 b := by
  subst h
  simp

theorem w967018 (s : w129261 X) (j : ℕ) :
    s.w284677.w011900 j = s.w011900 (s.w728054 j) := by
  have h0 : s.w284677.isoZero.hom = s.w011900 (s.w728054 0) := s.w147530
  rw [w521459, w511506, h0]
  exact s.w258410 _

theorem w285565 (s : w129261 X) :
    s.w284677.v387898 = eqToHom s.w599029 ≫ s.v387898 := by
  have h0 : s.w284677.isoZero.hom = s.w011900 (s.w728054 0) := s.w147530
  have h1 : s.w284677.v387898 = s.w011900 (s.w728054 s.w284677.length) := by
    rw [w440137, w521459, w511506, h0]
    exact s.w258410 _
  rw [h1, w440137]
  exact w279369 s s.w273661

theorem w862312 (s : w129261 X) :
    s.w284677.v387898 = s.w011900 (s.w728054 s.w935166) := by
  rw [w440137]
  exact s.w967018 _

theorem w714074 (s : w129261 X) :
    eqToHom s.w599029.symm ≫ s.w284677.v387898 = s.v387898 := by
  rw [w285565, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

theorem w942974 (s : w129261 X) {S : Set X} (h : s.w602982 S) :
    s.w284677.w602982 S := by
  intro j hj x hx
  have hx' : x ∈ (s.center (s.w728054 j)).support := hx
  have h2 := h (s.w728054 j) (s.w530093 hj) x hx'
  rw [w967018]
  exact h2

end w129261

end w947660

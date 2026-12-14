module

public import P.M53795

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

private theorem w613374 {α : Type*} [Lattice α] [IsModularLattice α] {S T a b : α} (hba : b ≤ a)
    (ha : a ≤ T ∨ T ≤ a) (hb : b ≤ T ∨ T ≤ b) : S ⊓ T ⊓ a ⊔ b = (S ⊓ a ⊔ b) ⊓ (T ⊓ a ⊔ b) := by
  rcases ha with ha | ha
  · simp [inf_assoc, ha, hba]
  rcases hb with hb | hb
  · rw [inf_eq_left.2 ha, inf_eq_left.2 (inf_le_right.trans ha), sup_eq_left.2 hb, sup_comm (S ⊓ a),
      sup_inf_assoc_of_le _ hb, inf_assoc, inf_eq_right.2 ha, sup_comm]
  · simp [(inf_le_left.trans inf_le_right).trans hb, inf_le_left.trans hb]

namespace v747052.Sub
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι J : Type} [Fintype ι] [Fintype J]

theorem w515184 (U : M.Sub Unit) : U.pow Unit = U := by
  ext x
  exact ⟨fun h => Sub.v998217.1 h (), fun h => Sub.v998217.2 fun _ => h⟩

def w683382 (T : J → M.Sub ι) : M.Sub (ι × Unit × J) :=
  (Sub.v361912 T).v663963 (w996693 R fun p : ι × J => (p.1, (), p.2))

private theorem w414343 (T : J → M.Sub ι) :
    w683382 T = (Sub.v361912 T).map (w996693 R fun q : ι × Unit × J => (q.1, q.2.2)) := by
  classical
  exact (Sub.w922803 (by rw [w970506]; exact w382120) (by rw [w970506]; exact w382120)
    _).symm

theorem w552810 {T : J → M.Sub ι} {x} : x ∈ (w683382 T).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (T j).1 := by
  rw [w683382, Sub.w336600, Sub.v089462]
  rfl

theorem w297559 (S T : J → M.Sub ι) : w683382 S ⊓ w683382 T = w683382 fun j => S j ⊓ T j := by
  ext x
  simp only [Sub.v105341, Submodule.mem_inf, w552810, forall_and]

theorem w915278 {S T : J → M.Sub ι} (h : ∀ j, S j ≤ T j) : w683382 S ≤ w683382 T :=
  Sub.v186788.2 fun _ hx => w552810.2 fun j => Sub.v186788.1 (h j) (w552810.1 hx j)

theorem w437535 (S T : J → M.Sub ι) : w683382 S ⊔ w683382 T = w683382 fun j => S j ⊔ T j := by
  rw [w414343, w414343, w414343, ← Sub.v732127, Sub.w875400]

theorem w876908 (U : J → M.Sub Unit) : (Sub.v361912 U).w581994 ι = w683382 fun j => (U j).pow ι := by
  ext x
  simp only [Sub.w538399, Sub.v089462, w552810, Sub.v998217]
  exact forall_comm

theorem _root_.w357961.v747052.Hom.w156407 {N : v747052.{u} R} (φ : M.Hom N) (T : J → M.Sub ι) :
    φ.app _ (w683382 T) = w683382 fun j => φ.app ι (T j) := by
  rw [w414343, w414343, φ.w169061, φ.w683917]
end v747052.Sub

namespace w961244
variable {R : Type} [CommRing R] {M : w961244.{u} R} {κ : Type} [Fintype κ] {A B : M.tov747052.Sub κ}
  {hBA : B ≤ A}
  {h : M.rel A B ≠ ∞} {ι : Type} [Fintype ι]
theorem w411166 (U : (M.v728589 A B hBA h).Sub Unit) (x : ι × κ → M.W) :
    x ∈ (lift (U.pow ι : (M.v728589 A B hBA h).Sub ι)).1 ↔
      ∀ i, (fun p : Unit × κ => x (i, p.2)) ∈ (lift U).1 :=
  ⟨fun ⟨hx, hU⟩ i => ⟨fun _ => hx i, v747052.Sub.v998217.1 hU i⟩,
    fun H => ⟨fun i => (H i).1 (), v747052.Sub.v998217.2 fun i => (H i).2⟩⟩
end w961244

namespace w322504.w392143
variable {R : Type} [CommRing R] {M : w322504.{u} R} (C : M.w392143) {ι : Type} [Fintype ι]
open v747052.Sub w903466

def v834982 (S : C.w779923.Sub ι) : M.Sub (ι × Unit × Fin C.n) := w961244.lift S
theorem w015933 {S T : C.w779923.Sub ι} : C.v834982 S ≤ C.v834982 T ↔ S ≤ T := w961244.v391976
theorem w000457 : Function.Injective (C.v834982 (ι := ι)) := w961244.v503235
theorem w754683 (S T : C.w779923.Sub ι) : C.v834982 (S ⊓ T) = C.v834982 S ⊓ C.v834982 T := w961244.v451103 S T
theorem w819697 (S T : C.w779923.Sub ι) : C.v834982 (S ⊔ T) = C.v834982 S ⊔ C.v834982 T := w961244.v496914 S T

theorem w660016 (S : M.Sub ι) :
    C.v834982 (C.w911254 ι S) = w683382 fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι := by
  ext x
  exact (C.w463369 S x).trans w552810.symm

theorem w894834 (j : Fin C.n) : (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι :=
  w671133 (C.w405602 j)

theorem w147591 {S T : M.Sub ι} (h : ∀ j, (C.c j).pow ι ≤ T ∨ T ≤ (C.c j).pow ι) :
    C.w911254 ι (S ⊓ T) = C.w911254 ι S ⊓ C.w911254 ι T := by
  apply C.w000457
  rw [w754683, w660016, w660016, w660016, w297559]
  congr 1
  funext j
  exact w613374 (C.w894834 j) (h j.castSucc) (h j.succ)

theorem w743739 (x : M.F) {y : M.F}
    (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    w560912.w663959 (C.w267956 x) (C.w267956 y) = w560912.w663959 x y := by
  refine (w560912.w562734 _ _ fun a b => ?_).symm
  rw [w560912.w076839]
  show val (C.w911254 Unit (x.step a) ⊓ C.w911254 Unit (y.step b)) = _
  rw [← C.w147591 fun j => by rw [w515184]; exact h j b]
  exact (C.w473766 Unit).choose_spec.1 _

theorem w513112 (x : M.F) {y : M.F}
    (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    w530770 (C.w267956 x) (C.w267956 y) = w530770 x y := by
  rw [w560912.w360990, w560912.w360990, C.w743739 x h]

open Classical in
def w381873 (p : Fin C.n → Prop) (j : Fin C.n) : M.Sub Unit :=
  if p j then C.c j.castSucc else C.c j.succ

theorem w544688 (p) (j : Fin C.n) : C.c j.succ ≤ C.w381873 p j := by
  unfold w381873; split_ifs <;> simp [C.w405602 j]
theorem w689314 (p) (j : Fin C.n) : C.w381873 p j ≤ C.c j.castSucc := by
  unfold w381873; split_ifs <;> simp [C.w405602 j]
theorem w955558 {p} {j : Fin C.n} (h : p j) : C.w381873 p j = C.c j.castSucc := by
  simp [w381873, h]
theorem w771568 {p} {j : Fin C.n} (h : ¬p j) : C.w381873 p j = C.c j.succ := by
  simp [w381873, h]

def v804236 (ι : Type) [Fintype ι] (p : Fin C.n → Prop) : C.w779923.Sub ι :=
  w961244.v163401 C.w249132 (w306537 _ _) (w683382 fun j => (C.w381873 p j).pow ι)

private theorem w257741 {p q : Fin C.n → Prop} (h : ∀ j, p j ↔ q j) :
    C.v804236 ι p = C.v804236 ι q := by
  obtain rfl : p = q := funext fun j => propext (h j)
  rfl

theorem w433408 : C.v834982 (⊤ : C.w779923.Sub ι) = w683382 fun j => (C.c j.castSucc).pow ι :=
  w961244.v377980.trans (w876908 _)
theorem w535105 : C.v834982 (⊥ : C.w779923.Sub ι) = w683382 fun j => (C.c j.succ).pow ι :=
  w961244.v693254.trans (w876908 _)

theorem w853812 (p : Fin C.n → Prop) :
    C.v834982 (C.v804236 ι p) = w683382 fun j => (C.w381873 p j).pow ι := by
  rw [v834982, v804236, w961244.w245937, w876908, w876908, w297559, w437535]
  congr 1
  funext j
  rw [inf_eq_left.2 (w671133 (C.w689314 p j)), sup_eq_left.2 (w671133 (C.w544688 p j))]

theorem w999858 (p : Fin C.n → Prop) : (C.v804236 Unit p).pow ι = C.v804236 ι p := by
  apply C.w000457
  ext x
  rw [C.w853812, w552810]
  refine (w961244.w411166 (C.v804236 Unit p) x).trans ?_
  simp only [show w961244.lift (C.v804236 Unit p) = _ from C.w853812 p, w552810, w515184, v998217]
  exact forall_comm

theorem w934507 (p q : Fin C.n → Prop) :
    C.v804236 ι p ⊔ C.v804236 ι q = C.v804236 ι fun j => p j ∨ q j := by
  apply C.w000457
  rw [w819697, w853812, w853812, w853812, w437535]
  congr 1
  funext j
  rw [← w890520]
  congr 1
  by_cases hp : p j <;> by_cases hq : q j <;>
    simp [w381873, hp, hq, C.w405602 j]

theorem w448159 (p q : Fin C.n → Prop) :
    C.v804236 ι p ⊓ C.v804236 ι q = C.v804236 ι fun j => p j ∧ q j := by
  apply C.w000457
  rw [w754683, w853812, w853812, w853812, w297559]
  congr 1
  funext j
  rw [← w620820]
  congr 1
  by_cases hp : p j <;> by_cases hq : q j <;>
    simp [w381873, hp, hq, C.w405602 j]

theorem w494519 {p : Fin C.n → Prop} (h : ∀ j, p j) : C.v804236 ι p = ⊤ := by
  apply C.w000457
  rw [w853812, w433408]
  simp [w381873, h]
theorem w943830 {p : Fin C.n → Prop} (h : ∀ j, ¬p j) : C.v804236 ι p = ⊥ := by
  apply C.w000457
  rw [w853812, w535105]
  simp [w381873, h]

theorem w016614 (s : Finset (Fin C.n)) (p : Fin C.n → Prop) :
    ⨆ j ∈ s, ⨆ _ : p j, C.v804236 ι (· = j) = C.v804236 ι fun j => j ∈ s ∧ p j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [C.w943830 fun j h => by simp at h]
    simp
  | @insert a s ha ih =>
    rw [Finset.iSup_insert, ih]
    by_cases hp : p a <;>
      simp only [hp, iSup_pos, iSup_neg, not_false_eq_true, w934507, bot_sup_eq] <;>
      exact C.w257741 fun j => by aesop

theorem w085439 (S : M.Sub ι) {p q : Fin C.n → Prop} (h : ∀ j, p j ∨ q j) :
    C.w911254 ι S = C.w911254 ι S ⊓ C.v804236 ι p ⊔ C.w911254 ι S ⊓ C.v804236 ι q := by
  apply C.w000457
  rw [w819697, w754683, w754683, w660016, w853812, w853812, w297559, w297559,
    w437535]
  congr 1
  funext j
  rcases h j with h | h <;> simp [C.w955558 h, C.w894834 j]

def w216017 (v : Fin C.n → ℝ) : C.w779923.F := w560912.v769418 Finset.univ (fun j => C.v804236 Unit (· = j)) v (by
  simpa using (C.w016614 (ι := Unit) Finset.univ fun _ => True).trans
    (C.w494519 fun j => ⟨Finset.mem_univ j, trivial⟩))

theorem w951395 (v : Fin C.n → ℝ) (a : ℝ) :
    (C.w216017 v).step a = C.v804236 Unit fun j => a ≤ v j := by
  rw [w216017, w560912.w795048, w016614]
  exact C.w257741 fun j => by simp

theorem w125833 (v : Fin C.n → ℝ) (a : ℝ) :
    (w860461 ι (C.w216017 v)).step a = C.v804236 ι fun j => a ≤ v j := by
  rw [w518136, w951395, w999858]

theorem w604322 {v : Fin C.n → ℝ} {a : ℝ} (ha : a ∉ Set.range v) :
    IsCompl (C.v804236 ι fun j => a ≤ v j) (C.v804236 ι fun j => -a ≤ -v j) := by
  have e : ∀ j, -a ≤ -v j ↔ ¬a ≤ v j := fun j => by
    rw [neg_le_neg_iff, not_le]
    exact ⟨fun h => lt_of_le_of_ne h fun e => ha ⟨j, e⟩, le_of_lt⟩
  refine IsCompl.of_eq ?_ ?_
  · rw [w448159]
    exact C.w943830 fun j h => (e j).1 h.2 h.1
  · rw [w934507]
    exact C.w494519 fun j => (em _).imp id fun h => (e j).2 h

theorem w223236 (v : Fin C.n → ℝ) : w560912.w880964 (C.w216017 v) (C.w216017 fun j => -v j) :=
  w560912.w750518 ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [w951395, w951395]
    exact C.w604322 ha

theorem w784818 (v : Fin C.n → ℝ) :
    w560912.w880964 (w860461 ι (C.w216017 v)) (w860461 ι (C.w216017 fun j => -v j)) :=
  w560912.w750518 ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [w125833, w125833]
    exact C.w604322 ha

theorem w447195 (v : Fin C.n → ℝ) (S : M.Sub ι) :
    w560912.w911999 (w860461 ι (C.w216017 v)) (w860461 ι (C.w216017 fun j => -v j)) (C.w911254 ι S) := by
  rw [w560912.w880964.w023243 (C.w784818 v)]
  intro a _
  rw [w125833, w125833]
  exact C.w085439 S fun j => (le_total a (v j)).imp id neg_le_neg

theorem w187323 (v : Fin C.n → ℝ) (S : M.Sub Unit) :
    w560912.w911999 (C.w216017 v) (C.w216017 fun j => -v j) (C.w911254 Unit S) := by
  rw [w560912.w880964.w023243 (C.w223236 v)]
  intro a _
  rw [w951395, w951395]
  exact C.w085439 S fun j => (le_total a (v j)).imp id neg_le_neg

theorem w939571 {V : M.F} {v : Fin C.n → ℝ} (h₁ : ∀ j, C.c j.castSucc ≤ V.step (v j))
    (h₂ : ∀ j a, v j < a → V.step a ≤ C.c j.succ) : C.w267956 V = C.w216017 v := by
  refine w560912.ext (funext fun a => ?_)
  rw [w951395]
  show C.w911254 Unit (V.step a) = _
  apply C.w000457
  rw [w660016, w853812]
  congr 1
  funext j
  simp only [w515184]
  by_cases hj : a ≤ v j
  · simp [w381873, hj, (h₁ j).trans (V.anti hj), C.w405602 j]
  · simpa [w381873, hj] using inf_le_left.trans (h₂ j a (not_le.1 hj))

theorem w963828 {G : Type} [Group G] {a : w696799 G M} {b : w696799 G C.w779923}
    (ha : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j)
    (hb : ∀ g ι [Fintype ι] S, w961244.lift ((b.hom g).app ι S) = (a.hom g).app _ (w961244.lift S)) (g : G)
    (v : Fin C.n → ℝ) : b.w392085 g (C.w216017 v) = C.w216017 v := by
  refine w560912.ext (funext fun c => ?_)
  rw [w696799.w120855, w951395]
  apply C.w000457
  rw [w853812, v834982, hb, show w961244.lift (C.v804236 Unit _) = _ from C.w853812 _, v747052.Hom.w156407]
  congr 1
  funext j
  rw [v747052.Hom.w048967]
  congr 1
  unfold w381873
  split_ifs <;> exact ha g _
end w322504.w392143

end w357961

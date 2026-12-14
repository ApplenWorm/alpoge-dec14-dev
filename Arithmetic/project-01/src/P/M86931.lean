module

public import P.M53795

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace v747052.Sub
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι J : Type} [Fintype ι] [Fintype J]

theorem w515184 (U : M.Sub Unit) : U.pow Unit = U :=
  Sub.ext fun _ => v998217.trans ⟨fun h => h (), fun h _ => h⟩

def w683382 (T : J → M.Sub ι) : M.Sub (ι × Unit × J) := (Sub.v361912 T).v663963 (w996693 R fun p : ι × J => (p.1, (), p.2))

theorem w552810 {T : J → M.Sub ι} {x} : x ∈ (w683382 T).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (T j).1 :=
  w336600.trans v089462

theorem w297559 (S T : J → M.Sub ι) : w683382 S ⊓ w683382 T = w683382 fun j => S j ⊓ T j :=
  Sub.ext fun x => by simp only [v105341, Submodule.mem_inf, w552810, forall_and]

theorem w915278 {S T : J → M.Sub ι} (h : ∀ j, S j ≤ T j) : w683382 S ≤ w683382 T := v698166 _ (v571246 h)

theorem w437535 (S T : J → M.Sub ι) : w683382 S ⊔ w683382 T = w683382 fun j => S j ⊔ T j := by
  refine le_antisymm (sup_le (w915278 fun _ => le_sup_left) (w915278 fun _ => le_sup_right)) fun x hx => ?_
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (w552810.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2.2 p.1, w552810.2 ha, fun p => b p.2.2 p.1, w552810.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩

theorem w876908 (U : J → M.Sub Unit) : (Sub.v361912 U).w581994 ι = w683382 fun j => (U j).pow ι :=
  Sub.ext fun x => by
    simp only [w538399, v089462, w552810, v998217]
    exact forall_comm

theorem _root_.w357961.v747052.Hom.w156407 {N : v747052.{u} R} (φ : M.Hom N) (T : J → M.Sub ι) :
    φ.app _ (w683382 T) = w683382 fun j => φ.app ι (T j) := by
  rw [w683382, φ.w884161, φ.w683917, w683382]
end v747052.Sub

namespace w961244
variable {R : Type} [CommRing R] {M : w961244.{u} R} {κ : Type} [Fintype κ] {A B : M.tov747052.Sub κ} {hBA : B ≤ A}
  {h : M.rel A B ≠ ∞} {ι : Type} [Fintype ι]
theorem w411166 (U : (M.v728589 A B hBA h).Sub Unit) (x : ι × κ → M.W) :
    x ∈ (lift (U.pow ι : (M.v728589 A B hBA h).Sub ι)).1 ↔ ∀ i, (fun p : Unit × κ => x (i, p.2)) ∈ (lift U).1 :=
  ⟨fun ⟨e, hx⟩ i => ⟨fun _ => e i, v747052.Sub.v998217.1 hx i⟩,
    fun hx => ⟨fun i => (hx i).1 (), v747052.Sub.v998217.2 fun i => (hx i).2⟩⟩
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
    C.v834982 (C.w911254 ι S) = w683382 fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι :=
  v747052.Sub.ext fun x => (C.w463369 S x).trans w552810.symm

theorem w894834 (j : Fin C.n) : (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι := w671133 (C.w405602 j)

theorem w147591 {S T : M.Sub ι} (h : ∀ j, (C.c j).pow ι ≤ T ∨ T ≤ (C.c j).pow ι) :
    C.w911254 ι (S ⊓ T) = C.w911254 ι S ⊓ C.w911254 ι T := by
  refine C.w000457 ?_
  rw [w754683, w660016, w660016, w660016, w297559]
  refine congrArg w683382 (funext fun j => ?_)
  have l := C.w894834 (ι := ι) j
  rcases h j.succ with e | e
  · rw [sup_eq_left.2 (le_inf e l), sup_comm (S ⊓ _), sup_inf_assoc_of_le _ (le_inf e l), sup_comm]
    congr 1; ac_rfl
  · rw [sup_eq_right.2 ((inf_le_left.trans inf_le_right).trans e), sup_eq_right.2 (inf_le_left.trans e),
      inf_eq_right.2 le_sup_right]

theorem w743739 (x : M.F) {y : M.F} (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    w560912.w663959 (C.w267956 x) (C.w267956 y) = w560912.w663959 x y :=
  w560912.w562734 _ _ fun a b => by
    rw [w560912.w076839]
    exact (C.w954380.w554937 Unit _).symm.trans
      (congrArg w553964 (C.w147591 fun j => by rw [w515184]; exact h j b))

theorem w513112 (x : M.F) {y : M.F} (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    w530770 (C.w267956 x) (C.w267956 y) = w530770 x y := by rw [w560912.w360990, w560912.w360990, C.w743739 x h]

open Classical in
def w381873 (p : Fin C.n → Prop) (j : Fin C.n) : M.Sub Unit := if p j then C.c j.castSucc else C.c j.succ

theorem w544688 (p) (j : Fin C.n) : C.c j.succ ≤ C.w381873 p j := by
  rw [w381873]; split_ifs; exacts [C.w405602 j, le_rfl]
theorem w689314 (p) (j : Fin C.n) : C.w381873 p j ≤ C.c j.castSucc := by
  rw [w381873]; split_ifs; exacts [le_rfl, C.w405602 j]
theorem w955558 {p} {j : Fin C.n} (h : p j) : C.w381873 p j = C.c j.castSucc := ite_eq_left h
theorem w771568 {p} {j : Fin C.n} (h : ¬p j) : C.w381873 p j = C.c j.succ := ite_eq_right h

def v804236 (ι : Type) [Fintype ι] (p : Fin C.n → Prop) : C.w779923.Sub ι :=
  w961244.v163401 C.w249132 (w306537 _ _) (w683382 fun j => (C.w381873 p j).pow ι)

theorem w433408 : C.v834982 (⊤ : C.w779923.Sub ι) = w683382 fun j => (C.c j.castSucc).pow ι :=
  w961244.v377980.trans (w876908 _)
theorem w535105 : C.v834982 (⊥ : C.w779923.Sub ι) = w683382 fun j => (C.c j.succ).pow ι :=
  w961244.v693254.trans (w876908 _)

theorem w853812 (p : Fin C.n → Prop) : C.v834982 (C.v804236 ι p) = w683382 fun j => (C.w381873 p j).pow ι := by
  refine (w961244.w245937 _).trans ?_
  rw [w876908, w876908, inf_eq_left.2 (w915278 fun j => w671133 (C.w689314 p j)),
    sup_eq_left.2 (w915278 fun j => w671133 (C.w544688 p j))]

theorem w999858 (p : Fin C.n → Prop) : (C.v804236 Unit p).pow ι = C.v804236 ι p := by
  refine C.w000457 (v747052.Sub.ext fun x => (w961244.w411166 _ x).trans ?_)
  change (∀ i, _ ∈ (C.v834982 (C.v804236 Unit p)).1) ↔ _
  simp only [w853812, w552810, v998217, forall_const]
  exact forall_comm

theorem w934507 (p q : Fin C.n → Prop) : C.v804236 ι p ⊔ C.v804236 ι q = C.v804236 ι fun j => p j ∨ q j := by
  refine C.w000457 ?_
  rw [w819697, w853812, w853812, w853812, w437535]
  refine congrArg w683382 (funext fun j => ?_)
  rw [← w890520]
  by_cases hp : p j <;> by_cases hq : q j <;> simp [w381873, hp, hq, C.w405602 j]

theorem w448159 (p q : Fin C.n → Prop) : C.v804236 ι p ⊓ C.v804236 ι q = C.v804236 ι fun j => p j ∧ q j := by
  refine C.w000457 ?_
  rw [w754683, w853812, w853812, w853812, w297559]
  refine congrArg w683382 (funext fun j => ?_)
  rw [← w620820]
  by_cases hp : p j <;> by_cases hq : q j <;> simp [w381873, hp, hq, C.w405602 j]

theorem w494519 {p : Fin C.n → Prop} (h : ∀ j, p j) : C.v804236 ι p = ⊤ :=
  C.w000457 (by simp only [w853812, w433408, C.w955558 (h _)])
theorem w943830 {p : Fin C.n → Prop} (h : ∀ j, ¬p j) : C.v804236 ι p = ⊥ :=
  C.w000457 (by simp only [w853812, w535105, C.w771568 (h _)])

theorem w016614 (s : Finset (Fin C.n)) (p : Fin C.n → Prop) :
    ⨆ j ∈ s, ⨆ _ : p j, C.v804236 ι (· = j) = C.v804236 ι fun j => j ∈ s ∧ p j := by
  induction s using Finset.induction_on with
  | empty => simp [C.w943830]
  | insert k s _ ih =>
    rw [Finset.iSup_insert, ih]
    by_cases h : p k
    · rw [iSup_pos h, w934507]
      congr 1; ext j; simp only [Finset.mem_insert]; grind
    · rw [iSup_neg h, bot_sup_eq]
      congr 1; ext j; simp only [Finset.mem_insert]; grind

theorem w085439 (S : M.Sub ι) {p q : Fin C.n → Prop} (h : ∀ j, p j ∨ q j) :
    C.w911254 ι S = C.w911254 ι S ⊓ C.v804236 ι p ⊔ C.w911254 ι S ⊓ C.v804236 ι q := by
  refine le_antisymm (C.w015933.1 ?_) (sup_le inf_le_left inf_le_left)
  rw [w819697, w754683, w754683, w660016, w853812, w853812, w297559, w297559, w437535]
  refine w915278 fun j => ?_
  have l : S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι :=
    sup_le inf_le_right (C.w894834 j)
  rcases h j with e | e
  · exact le_sup_of_le_left (le_inf le_rfl (by rwa [C.w955558 e]))
  · exact le_sup_of_le_right (le_inf le_rfl (by rwa [C.w955558 e]))

def w216017 (v : Fin C.n → ℝ) : C.w779923.F := w560912.v769418 Finset.univ (fun j => C.v804236 Unit (· = j)) v (by
  simpa [C.w494519] using C.w016614 (ι := Unit) Finset.univ fun _ => True)

theorem w951395 (v : Fin C.n → ℝ) (a : ℝ) : (C.w216017 v).step a = C.v804236 Unit fun j => a ≤ v j := by
  rw [w216017, w560912.w795048, w016614]; simp

theorem w125833 (v : Fin C.n → ℝ) (a : ℝ) : (w860461 ι (C.w216017 v)).step a = C.v804236 ι fun j => a ≤ v j := by
  rw [w518136, w951395, w999858]

theorem w604322 {v : Fin C.n → ℝ} {a : ℝ} (ha : a ∉ Set.range v) :
    IsCompl (C.v804236 ι fun j => a ≤ v j) (C.v804236 ι fun j => -a ≤ -v j) := by
  constructor
  · rw [disjoint_iff, w448159]
    exact C.w943830 fun j h => ha ⟨j, le_antisymm (neg_le_neg_iff.1 h.2) h.1⟩
  · rw [codisjoint_iff, w934507]
    exact C.w494519 fun j => (le_total a (v j)).imp_right neg_le_neg

theorem w223236 (v : Fin C.n → ℝ) : w560912.w880964 (C.w216017 v) (C.w216017 fun j => -v j) :=
  w560912.w750518 ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [w951395, w951395]; exact C.w604322 ha

theorem w784818 (v : Fin C.n → ℝ) : w560912.w880964 (w860461 ι (C.w216017 v)) (w860461 ι (C.w216017 fun j => -v j)) :=
  w560912.w750518 ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [w125833, w125833]; exact C.w604322 ha

theorem w447195 (v : Fin C.n → ℝ) (S : M.Sub ι) :
    w560912.w911999 (w860461 ι (C.w216017 v)) (w860461 ι (C.w216017 fun j => -v j)) (C.w911254 ι S) :=
  ((C.w784818 v).w023243 _).2 fun a _ => by
    rw [w125833, w125833]
    exact C.w085439 S fun j => (le_total a (v j)).imp_right neg_le_neg

theorem w187323 (v : Fin C.n → ℝ) (S : M.Sub Unit) :
    w560912.w911999 (C.w216017 v) (C.w216017 fun j => -v j) (C.w911254 Unit S) :=
  ((C.w223236 v).w023243 _).2 fun a _ => by
    rw [w951395, w951395]
    exact C.w085439 S fun j => (le_total a (v j)).imp_right neg_le_neg

theorem w939571 {V : M.F} {v : Fin C.n → ℝ} (h₁ : ∀ j, C.c j.castSucc ≤ V.step (v j))
    (h₂ : ∀ j a, v j < a → V.step a ≤ C.c j.succ) : C.w267956 V = C.w216017 v := by
  refine w560912.ext (funext fun a => C.w000457 ?_)
  rw [w951395, w853812]
  refine (C.w660016 _).trans (congrArg w683382 (funext fun j => ?_))
  simp only [w515184]
  rcases le_or_gt a (v j) with e | e
  · rw [C.w955558 e, inf_eq_right.2 ((h₁ j).trans (V.anti e)), sup_eq_left.2 (C.w405602 j)]
  · rw [C.w771568 e.not_ge, sup_eq_right.2 (inf_le_left.trans (h₂ j a e))]

theorem w963828 {G : Type} [Group G] {a : w696799 G M} {b : w696799 G C.w779923}
    (ha : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j)
    (hb : ∀ g ι [Fintype ι] S, w961244.lift ((b.hom g).app ι S) = (a.hom g).app _ (w961244.lift S)) (g : G)
    (v : Fin C.n → ℝ) : b.w392085 g (C.w216017 v) = C.w216017 v := by
  refine w560912.ext (funext fun t => C.w000457 ?_)
  refine (hb g Unit _).trans ?_
  change (a.hom g).app _ (C.v834982 _) = C.v834982 _
  rw [w951395, w853812, v747052.Hom.w156407]
  refine congrArg w683382 (funext fun j => ?_)
  rw [v747052.Hom.w048967, w381873, apply_ite ((a.hom g).app Unit), ha, ha]
end w322504.w392143

end w357961

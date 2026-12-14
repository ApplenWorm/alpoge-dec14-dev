module
public import P.M84332
public import P.M85227
import P.M06497
import P.M46987

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {N : Type} [w855532 N] [DecidableEq N]

theorem w035656 (I : Finset N) (Y : v973332 N) :
    w536605 I Y = w932335.H fun a : (n : I) → Fin (w855532.size (n : N)) => Quotient.mk Y (v973109 I a) :=
  w253223.w035656 I Y
theorem w844830 (I : Finset N) : w536605 I (⊤ : v973332 N) = 0 := w253223.w844830 I
theorem w757052 (I : Finset N) {Y Y' : v973332 N} (h : Y ≤ Y') : w536605 I Y' ≤ w536605 I Y := w253223.w757052 I h
theorem w482438 (I : Finset N) (Y : v973332 N) : 0 ≤ w536605 I Y := (w844830 I).symm.le.trans (w757052 I le_top)
theorem w201594 {I : Finset N} {Y Y' : v973332 N} (hY : Y.w662836 I) (h : Y ≤ Y') (e : w536605 I Y ≤ w536605 I Y') :
    Y = Y' := w253223.w201594 hY h e
theorem w777642 {I I' : Finset N} (h : I ⊆ I') {Y : v973332 N} (hY : Y.w662836 I) : w536605 I' Y = w536605 I Y :=
  w253223.w777642 h hY
theorem w054016 {I I' : Finset N} (h : Disjoint I I') {Y Y' : v973332 N} (hY : Y.w662836 I)
    (hY' : Y'.w662836 I') : w536605 (I ∪ I') (Y ⊓ Y') = w536605 I Y + w536605 I' Y' := w253223.w054016 h hY hY'

namespace w142571
open w253223
variable {I I' : Finset N} {x x' y : w142571 N}
theorem w892331.v426630 (h : x.w892331 I) (le : I ⊆ I') : x.w892331 I' := w359708.w423538 h le
theorem w892331.v003453 (h : x.w892331 I) (h' : x.w892331 I') : x.w892331 (I ∩ I') := w876356 h h'
theorem w181075 {κ : Type} [Finite κ] (x : κ → w142571 N) (h : ∀ i, (x i).v818032) : ∃ I, ∀ i, (x i).w892331 I := by
  have := Fintype.ofFinite κ
  choose I hI using h
  exact ⟨Finset.univ.biUnion I, fun i => (hI i).v426630 (Finset.subset_biUnion_of_mem I (Finset.mem_univ i))⟩
theorem w861120 {Y : v973332 N} (h : Y.w662836 I) : (F Y).w892331 I := by
  rw [w753883 Y I]; exact (w597445 h 0 1 zero_le_one).w366008
theorem w566887 {Y : v973332 N} (h : Y.w662836 I) : (w747705 Y I).w892331 I := by
  rw [w892503 Y I]; exact (w597445 h (-1) 0 (by norm_num)).w366008
theorem w413883 : (v665726 : w142571 N).w892331 I := w359708.w413883.v426630 (Finset.empty_subset I)
theorem w687185 {Y : v973332 N} (h : Y.w662836 I) : (F Y).v887503 :=
  ⟨⟨I, w861120 h⟩, fun t ht => by simp [F, ht]⟩
theorem w892331.v563462 (h : x.w892331 I) {ξ : ℝ} (hξ : 0 < ξ) : (x.v563462 ξ).w892331 I := by
  rw [← w021210 h, w657641 hξ]
  exact ((w023586 h).comp (continuous_id.div_const ξ) (fun a b hab => div_le_div_of_nonneg_right hab hξ.le)
    fun t => ⟨t * ξ, by simp [hξ.ne']⟩).w366008
theorem w892331.add (h : x.w892331 I) (h' : x'.w892331 I') (hd : Disjoint I I') : (x.add x').w892331 (I ∪ I') := by
  rw [v987777 h h' hd]; exact ((w023586 h).v467638 (w023586 h')).w366008
theorem w892331.move (h : x.w892331 I) {g : Equiv.Perm (v257026 N)} (h₁ : (w253013 I).move g = w253013 I')
    (h₂ : (v187697 I).move g = v187697 I') : (x.move g).w892331 I' := by
  rw [← w021210 h, w161201 h₂]; exact ((w023586 h).move h₁).w366008
theorem v818032.move (h : x.v818032) {g : Equiv.Perm (v257026 N)} (hg : w663204 g) : (x.move g).v818032 := by
  obtain ⟨J, w513829⟩ := hg
  exact w359708.w857569 h ⟨J, w513829⟩ ⟨J, w513829.v308409⟩
theorem w892331.w258253 (h : x.w892331 I') {g : Equiv.Perm (v257026 N)} (hg : Renaming g I)
    (hd : Disjoint I I') : x.move g = x := by
  funext t
  show v973332.move g (x t) = x t
  rcases lt_or_ge 0 t with ht | ht
  · exact Renaming.w258253 hg hd (h.pos t ht)
  · rw [h.neg t ht, v973332.w005936, Renaming.w258253 hg hd (w245513 x I' t), w564245 hg hd]
theorem w892331.lift (h : x.w892331 I) {ϱ : ℝ} (w041845 : 0 ≤ ϱ) : (x.lift ϱ I).w892331 I := by
  rw [v456568]
  exact ((w023586 h).comp (continuous_id.sub continuous_const) (fun a b hab => sub_le_sub_right hab ϱ)
    fun t => ⟨t + ϱ, by simp⟩).w366008
theorem w892331.w284666 (h : x.w892331 I) : ∀ᶠ ϱ : ℝ in atTop, (x.lift ϱ I).v887503 := by
  obtain ⟨t₀, ht₀⟩ := h.low
  filter_upwards [eventually_ge_atTop (max 0 (-t₀))] with ϱ w041845
  refine ⟨⟨I, h.lift (le_of_max_le_left w041845)⟩, fun t ht => ?_⟩
  have hs : x (t - ϱ) = ⊥ := le_bot_iff.1 (ht₀ ▸ h.mono (by linarith [le_of_max_le_right w041845]))
  simp only [w142571.lift, ht, ↓reduceIte, w142571.v377247, hs, bot_sup_eq, w918819]
theorem add_comm' (x x' : w142571 N) : x.add x' = x'.add x := by
  funext t; simp only [w142571.add]; rw [sup_comm, inf_comm]
theorem w020905 (x : w142571 N) : x.add v665726 = x := by
  funext t; simp only [w142571.add, w359708.v036177]; split_ifs <;> simp
theorem w955736 (x : w142571 N) : x.v563462 1 = x := by funext t; simp [w142571.v563462]
theorem w429633 (ξ w005195 : ℝ) (x : w142571 N) : (x.v563462 w005195).v563462 ξ = x.v563462 (ξ * w005195) := by
  funext t; simp only [w142571.v563462, div_div]
theorem w729646 {ξ : ℝ} (hξ : 0 < ξ) : (v665726 : w142571 N).v563462 ξ = v665726 := by
  funext t; simp only [w142571.v563462, w359708.v036177, w412240 hξ]
theorem w264326 {ξ : ℝ} (hξ : 0 < ξ) (x x' : w142571 N) : (x.add x').v563462 ξ = (x.v563462 ξ).add (x'.v563462 ξ) := by
  funext t; simp only [w142571.v563462, w142571.add, w412240 hξ]
theorem w705097 (g : Equiv.Perm (v257026 N)) (ξ : ℝ) (x : w142571 N) :
    (x.v563462 ξ).move g = (x.move g).v563462 ξ := rfl
theorem move_add (g : Equiv.Perm (v257026 N)) (x x' : w142571 N) :
    (x.add x').move g = (x.move g).add (x'.move g) := by
  funext t; simp only [w142571.move, w142571.add]; split_ifs <;> simp only [v973332.w651894, v973332.w005936]
theorem w903153 (g : Equiv.Perm (v257026 N)) : (v665726 : w142571 N).move g = v665726 := by
  funext t; simp only [w142571.move, w359708.v036177]; split_ifs <;> simp only [w390046, w977452]
theorem w838187 (g : Equiv.Perm (v257026 N)) (Y : v973332 N) : (F Y).move g = F (Y.move g) := by
  funext t; simp only [w142571.move, w142571.F]; split_ifs <;> simp only [w390046, w977452]
theorem w892331.v038501 (h : x.w892331 I) : x.lift 0 I = x := by
  rw [v456568]; simp only [sub_zero]; exact w021210 h
theorem w892331.v737122 (h : x.w892331 I) (ϱ w457498 : ℝ) : (x.lift ϱ I).lift w457498 I = x.lift (ϱ + w457498) I := by
  rw [v456568 w457498 I, v456568 ϱ I x, v456568 (ϱ + w457498) I x, w654479 fun t => w245513 x I _]
  congr 1; funext t; simp only [sub_sub, add_comm w457498 ϱ]
theorem w892483 : (w747705 ⊤ I).lift 1 I = (v665726 : w142571 N) := by
  funext t
  simp only [w142571.lift, w142571.v377247, w142571.w747705, w359708.v036177]
  split_ifs <;> first | (exfalso; linarith) | (simp [w918819]; done) |
    simpa using w373396 (I := I) (Y := (⊤ : v973332 N)) le_top
theorem w326206 (h : x.w892331 I) (h' : x'.w892331 I') (hd : Disjoint I I') {ϱ : ℝ} (w041845 : 0 ≤ ϱ) :
    (x.add x').lift ϱ (I ∪ I') = (x.lift ϱ I).add (x'.lift ϱ I') := by
  rw [v987777 h h' hd, v456568 ϱ (I ∪ I'), w654479 fun t => w787083 (w245513 x I t) (w245513 x' I' t),
    v456568 ϱ I x, v456568 ϱ I' x', w895854 (fun t => w245513 x I _) (fun t => w245513 x' I' _) hd]
theorem w172223 {ξ : ℝ} (hξ : 0 < ξ) (ϱ : ℝ) (x : w142571 N) :
    (x.lift ϱ I).v563462 ξ = (x.v563462 ξ).lift (ξ * ϱ) I := by
  funext t
  have e : (t - ξ * ϱ) / ξ = t / ξ - ϱ := by field_simp
  simp only [w142571.v563462, w142571.lift, w142571.v377247, w412240 hξ, e]
theorem w659628 {g : Equiv.Perm (v257026 N)} (hg : Renaming g I) (ϱ : ℝ) (x : w142571 N) :
    (x.lift ϱ I).move g = (x.move g).lift ϱ I := by
  funext t
  simp only [w142571.move, w142571.lift, w142571.v377247]
  split_ifs <;> simp only [v973332.w005936, v973332.w651894, (Renaming.w901088 hg).1, (Renaming.w901088 hg).2]

def v078602 {J : Type} (s : Finset J) (x : J → w142571 N) : w142571 N :=
  fun t => if t ≤ 0 then s.sup fun j => x j t else s.inf fun j => x j t
theorem v022271 {J : Type} (x : J → w142571 N) : v078602 ∅ x = v665726 := by
  funext t; simp only [v078602, Finset.sup_empty, Finset.inf_empty, w359708.v036177]
theorem v801870 {J : Type} [DecidableEq J] (s : Finset J) (j : J) (x : J → w142571 N) :
    v078602 (insert j s) x = (x j).add (v078602 s x) := by
  funext t; simp only [v078602, w142571.add, Finset.sup_insert, Finset.inf_insert]; split_ifs <;> rfl
private theorem w944126 {J : Type} [DecidableEq J] {s : Finset J} {j : J} {A : J → Finset N}
    (hj : j ∉ s) (hd : ((insert j s : Finset J) : Set J).PairwiseDisjoint A) : Disjoint (A j) (s.biUnion A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun i hi =>
    hd (by simp) (by simp [hi]) fun e => hj (e ▸ hi)
theorem w534032 {J : Type} (s : Finset J) (x : J → w142571 N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).w892331 (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (v078602 s x).w892331 (s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [v022271]; exact w413883
  | insert j s hj ih =>
    rw [v801870, Finset.biUnion_insert]
    exact (h j (by simp)).add (ih (fun i hi => h i (by simp [hi]))
      (hd.subset (by simp))) (w944126 hj hd)
private theorem v487870 {J : Type} {s : Finset J} {x y : J → w142571 N} (h : ∀ j ∈ s, x j = y j) :
    v078602 s x = v078602 s y := by
  funext t; simp only [v078602]; rw [Finset.sup_congr rfl fun j hj => congrFun (h j hj) t,
    Finset.inf_congr rfl fun j hj => congrFun (h j hj) t]
private theorem v779542 {J : Type} (s : Finset J) : v078602 s (fun _ => (v665726 : w142571 N)) = v665726 := by
  funext t; simp only [v078602, w359708.v036177]; split_ifs <;> simp
private theorem w046745 {J : Type} (s : Finset J) (x : J → w142571 N) {ξ : ℝ} (hξ : 0 < ξ) :
    v078602 s (fun j => (x j).v563462 ξ) = (v078602 s x).v563462 ξ := by
  funext t; simp only [v078602, w142571.v563462, w412240 hξ]
private theorem v263154 {J : Type} (s : Finset J) (x y : J → w142571 N) :
    v078602 s (fun j => (x j).add (y j)) = (v078602 s x).add (v078602 s y) := by
  funext t; simp only [v078602, w142571.add]
  split_ifs
  · exact Finset.sup_sup
  · exact Finset.inf_inf
private theorem w805440 (ξ w005195 : ℝ) (x : w142571 N) : (x.v563462 w005195).v563462 ξ = (x.v563462 ξ).v563462 w005195 := by
  rw [w429633, w429633, mul_comm]
private theorem w089872 {J : Type} (s : Finset J) (A : J → Finset N)
    (hd : (s : Set J).PairwiseDisjoint A) (g : J → Equiv.Perm (v257026 N)) (hg : ∀ j ∈ s, Renaming (g j) (A j)) :
    ∃ g', Renaming g' (s.biUnion A) ∧ ∀ x : J → w142571 N, (∀ j ∈ s, (x j).w892331 (A j)) →
      v078602 s (fun j => (x j).move (g j)) = (v078602 s x).move g' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.v122109 _, fun x _ => by rw [v022271, v022271, w142571.w194015]⟩
  | insert j s hj ih =>
    obtain ⟨g'', w988809, e⟩ := ih (hd.subset (by simp)) fun i hi => hg i (by simp [hi])
    have hdj := w944126 hj hd
    have w163131 := hg j (by simp)
    rw [Finset.biUnion_insert]
    refine ⟨g j * g'', (w163131.mono Finset.subset_union_left).mul (w988809.mono Finset.subset_union_right),
      fun x hx => ?_⟩
    have hS := w534032 s x A (fun i hi => hx i (by simp [hi])) (hd.subset (by simp))
    have hxj := hx j (by simp)
    rw [v801870, v801870, e x fun i hi => hx i (by simp [hi]), w142571.move_mul, move_add,
      hxj.w258253 w988809 hdj.symm, move_add,
      (hS.move (Renaming.w901088 w988809).1 (Renaming.w901088 w988809).2).w258253 w163131 hdj]

end w142571

structure w518198 (Q : w142571 N → Prop) : Prop where
  plus : ∀ {x}, Q x → x.v818032
  zero : Q w142571.v665726
  scale : ∀ {x} {ξ : ℝ}, Q x → 0 < ξ → Q (x.v563462 ξ)
  add : ∀ {x x' I I'}, Q x → Q x' → x.w892331 I → x'.w892331 I' → Disjoint I I' → Q (x.add x')
  move : ∀ {x g}, Q x → w663204 g → Q (x.move g)
theorem w348829 : w518198 (w142571.v887503 : w142571 N → Prop) where
  plus h := h.1
  zero := w142571.w687185 (I := ∅) le_top
  scale {x ξ} h hξ := ⟨h.1.elim fun I hI => ⟨I, hI.v563462 hξ⟩, fun t ht =>
    h.2 _ ((w253223.w412240 hξ).2 ht)⟩
  add h h' hI hI' hd := ⟨⟨_, hI.add hI' hd⟩, fun t ht => by simp [w142571.add, ht, h.2 t ht, h'.2 t ht]⟩
  move h hg := ⟨h.1.move hg, fun t ht => by simp [w142571.move, h.2 t ht, w253223.w390046]⟩
theorem w982588 : w518198 (w142571.v818032 : w142571 N → Prop) where
  plus h := h
  zero := ⟨∅, w142571.w413883⟩
  scale h hξ := h.elim fun I hI => ⟨I, hI.v563462 hξ⟩
  add _ _ hI hI' hd := ⟨_, hI.add hI' hd⟩
  move h hg := h.move hg

namespace w142571
variable {I : Finset v642603} {x x' : w142571 v642603}
def w849374 (l : List (w142571 v642603)) : w142571 v642603 := l.foldr w142571.add w142571.v665726
theorem w110504 {n : ℕ} (x : Fin n → w142571 v642603) : w849374 (List.ofFn x) = v078602 Finset.univ x := by
  induction n with
  | zero => simp [w849374, v022271]
  | succ n ih =>
    rw [List.ofFn_succ]
    show (x 0).add (w849374 (List.ofFn fun i => x i.succ)) = _
    rw [ih, Fin.univ_succ, Finset.cons_eq_insert, v801870]
    congr 1; funext t; simp only [v078602, Finset.sup_map, Finset.inf_map]; rfl
theorem w892331.v003468 (h : x.w892331 I) (c : ℕ) : (x.v003468 c).w892331 (I.image (v642603.v602423 c)) := by
  obtain ⟨g, h₁, h₂, h₃⟩ := w828516 c I
  rw [h₃ x h]; exact h.move h₁ h₂
theorem w271684 (c : ℕ) : (v665726 : w142571 v642603).v003468 c = v665726 := by
  obtain ⟨g, -, -, h₃⟩ := w828516 c ∅
  rw [h₃ _ w359708.w413883, w903153]
theorem w826242 (c : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (x : w142571 v642603) : (x.v563462 ξ).v003468 c = (x.v003468 c).v563462 ξ := by
  funext t; simp only [w142571.v003468, w142571.v563462, w253223.w412240 hξ]
theorem w614547 (c : ℕ) {I' : Finset v642603} (h : x.w892331 I) (h' : x'.w892331 I') (hd : Disjoint I I') :
    (x.add x').v003468 c = (x.v003468 c).add (x'.v003468 c) := by
  obtain ⟨g, -, -, h₃⟩ := w828516 c (I ∪ I')
  rw [h₃ _ (h.add h' hd), h₃ _ (h.v426630 Finset.subset_union_left),
    h₃ _ (h'.v426630 Finset.subset_union_right), move_add]
end w142571

structure w895936 (m : ℕ) where
  I : Fin m → Finset v642603
  w821279 : Pairwise fun j j' => Disjoint (I j) (I j')
  q : Fin m → ℕ
  pos : ∀ j, 0 < q j
  g : ∀ j, Fin (q j) → w354531 v642603
  I' : ∀ j, Fin (q j) → Finset v642603
  w727026 : ∀ j k, v973332.move (g j k).1 (w253013 (I j)) = w253013 (I' j k)
  w249021 : ∀ j k, v973332.move (g j k).1 (v187697 (I j)) = v187697 (I' j k)
  w038914 : Pairwise fun a b : Σ j, Fin (q j) => Disjoint (I' a.1 a.2) (I' b.1 b.2)

def w895936.pow {m : ℕ} (c : w895936 m) (x : Fin m → w142571 v642603) : w142571 v642603 :=
  w142571.w849374 (List.ofFn fun j =>
    (w142571.w849374 (List.ofFn fun k => (x j).move (c.g j k).1)).v563462 (1 / √(c.q j)))

namespace w895936
open w142571
variable {m : ℕ} (c : w895936 m) {x : Fin m → w142571 v642603}
private theorem v195959 (j : Fin m) : 0 < 1 / √(c.q j : ℝ) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))
theorem w908295 (h : ∀ j, (x j).w892331 (c.I j)) : (c.pow x).v818032 ∧ (w142571.w849374 (List.ofFn x)).v818032 := by
  refine ⟨⟨Finset.univ.biUnion fun j => Finset.univ.biUnion (c.I' j), ?_⟩, ⟨Finset.univ.biUnion c.I, ?_⟩⟩
  · rw [w895936.pow, w110504]
    refine w534032 _ _ (fun j => Finset.univ.biUnion (c.I' j)) (fun j _ => ?_) ?_
    · rw [w110504]
      exact (w534032 _ _ _ (fun k _ => (h j).move (c.w727026 j k) (c.w249021 j k))
        fun k _ k' _ hk => @c.w038914 ⟨j, k⟩ ⟨j, k'⟩ fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)).v563462
          (c.v195959 j)
    · intro j _ j' _ hj
      simp only [Function.onFun, Finset.disjoint_biUnion_left, Finset.disjoint_biUnion_right]
      exact fun k _ k' _ => @c.w038914 ⟨j, k'⟩ ⟨j', k⟩ fun e => hj (congrArg Sigma.fst e)
  · rw [w110504]; exact w534032 _ _ c.I (fun j _ => h j) fun j _ j' _ hj => c.w821279 hj
theorem w266082 {ξ : ℝ} (hξ : 0 < ξ) (x : Fin m → w142571 v642603) :
    c.pow (fun j => (x j).v563462 ξ) = (c.pow x).v563462 ξ ∧
      w142571.w849374 (List.ofFn fun j => (x j).v563462 ξ) = (w142571.w849374 (List.ofFn x)).v563462 ξ := by
  refine ⟨?_, by rw [w110504, w110504, w046745 _ _ hξ]⟩
  simp only [w895936.pow, w110504]
  rw [← w046745 _ _ hξ]
  refine v487870 fun j _ => ?_
  rw [w805440 ξ, ← w046745 _ _ hξ]; rfl
theorem v538153 : c.pow (fun _ => w142571.v665726) = w142571.v665726 ∧
    w142571.w849374 (List.ofFn fun _ : Fin m => w142571.v665726) = w142571.v665726 := by
  refine ⟨?_, by rw [w110504, v779542]⟩
  simp only [w895936.pow, w110504, w903153, v779542]
  rw [v487870 fun j _ => w729646 (c.v195959 j), v779542]
end w895936

structure w816265 where
  s : Finset ℕ
  w : ℕ → ℝ
  pos : ∀ c ∈ s, 0 < w c
  sq : ∑ c ∈ s, w c ^ 2 = 1

namespace w816265
open w142571
variable (W : w816265) {I I' : Finset v642603} {x x' : w142571 v642603}
def v644959 (x : w142571 v642603) : w142571 v642603 := w142571.v078602 W.s fun c => (x.v003468 c).v563462 (W.w c)
def v114596 (I : Finset v642603) : Finset v642603 := W.s.biUnion fun c => I.image (v642603.v602423 c)
private theorem w840193 (I : Finset v642603) :
    (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (v642603.v602423 c) := by
  intro c _ c' _ hc
  simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
  exact hc (v642603.w613597 e).1.symm
theorem w744055 (h : x.w892331 I) : (W.v644959 x).w892331 (W.v114596 I) :=
  w534032 _ _ _ (fun c hc => (h.v003468 c).v563462 (W.pos c hc)) (W.w840193 I)
theorem w436868 (h : Disjoint I I') : Disjoint (W.v114596 I) (W.v114596 I') := by
  simp only [v114596, Finset.disjoint_left, Finset.mem_biUnion, Finset.mem_image]
  rintro _ ⟨c, -, n, hn, rfl⟩ ⟨c', -, n', hn', e⟩
  exact Finset.disjoint_left.1 h hn ((v642603.w613597 e).2 ▸ hn')
theorem w846534 : W.v644959 w142571.v665726 = w142571.v665726 := by
  rw [v644959, v487870 fun c hc => by rw [w271684, w729646 (W.pos c hc)], v779542]
theorem w596933 {ξ : ℝ} (hξ : 0 < ξ) (x : w142571 v642603) : W.v644959 (x.v563462 ξ) = (W.v644959 x).v563462 ξ := by
  rw [v644959, v644959, ← w046745 _ _ hξ]
  exact v487870 fun c _ => by rw [w826242 c hξ, w805440]
theorem w869188 (h : x.w892331 I) (h' : x'.w892331 I') (hd : Disjoint I I') :
    W.v644959 (x.add x') = (W.v644959 x).add (W.v644959 x') := by
  rw [v644959, v644959, v644959, ← v263154]
  exact v487870 fun c hc => by rw [w614547 c h h' hd, w264326 (W.pos c hc)]
theorem w484661 {g : Equiv.Perm (v257026 v642603)} (hg : Renaming g I) :
    ∃ g', w663204 g' ∧ ∀ x : w142571 v642603, x.w892331 I → W.v644959 (x.move g) = (W.v644959 x).move g' := by
  choose e h₁ h₂ h₃ using fun c => w828516 c I
  obtain ⟨g', hg', he⟩ := w089872 W.s _ (W.w840193 I) (fun c => (e c).1 * g * (e c).1⁻¹)
    fun c _ => w253223.w959297 hg (h₁ c) (h₂ c)
  refine ⟨g', ⟨_, hg'⟩, fun x hx => ?_⟩
  have hxg := hx.move (Renaming.w901088 hg).1 (Renaming.w901088 hg).2
  rw [v644959, v644959, ← he _ fun c hc => (hx.v003468 c).v563462 (W.pos c hc)]
  refine v487870 fun c _ => ?_
  rw [h₃ c _ hxg, h₃ c _ hx, w705097, ← w142571.move_mul, ← w142571.move_mul, inv_mul_cancel_right]
end w816265

end w357961

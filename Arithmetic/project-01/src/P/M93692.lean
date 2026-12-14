module

public import P.M58792

@[expose] public section

open Finset
noncomputable section
namespace w357961.w561779
set_option warn.classDefReducibility false

section Sum
variable {A A' : Type} (s : Finset A) (y : A → w142571 v642603)

theorem w046745 {ξ : ℝ} (hξ : 0 < ξ) : (w142571.v078602 s y).v563462 ξ = w142571.v078602 s fun a => (y a).v563462 ξ := by
  funext t
  simp only [w142571.v563462, w142571.v078602, div_le_iff₀ hξ, zero_mul]

theorem w735400 (g : Equiv.Perm (v257026 v642603)) : (w142571.v078602 s y).move g = w142571.v078602 s fun a => (y a).move g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [w142571.v022271, w142571.v022271, w142571.w903153]
  | insert a s _ ih => rw [w142571.v801870, w142571.v801870, w142571.move_add, ih]

theorem v487870 {s : Finset A} {y y' : A → w142571 v642603} (h : ∀ a ∈ s, y a = y' a) :
    w142571.v078602 s y = w142571.v078602 s y' := by
  funext t
  rw [w142571.v078602, w142571.v078602, sup_congr rfl fun a ha => congrFun (h a ha) t,
    inf_congr rfl fun a ha => congrFun (h a ha) t]

theorem v412758 [DecidableEq A] (s' : Finset A) :
    w142571.v078602 (s ∪ s') y = (w142571.v078602 s y).add (w142571.v078602 s' y) := by
  funext t
  by_cases ht : t ≤ 0 <;> simp only [w142571.v078602, w142571.add, ht, ite_true, ite_false, sup_union, inf_union]

theorem v690999 [DecidableEq A'] (e : A → A') (y : A' → w142571 v642603) :
    w142571.v078602 (s.image e) y = w142571.v078602 s fun a => y (e a) := by
  funext t
  simp only [w142571.v078602, sup_image, inf_image, Function.comp_def]

theorem v723173 {T : A → Type} (t : ∀ a, Finset (T a)) (y : Sigma T → w142571 v642603) :
    w142571.v078602 (s.sigma t) y = w142571.v078602 s fun a => w142571.v078602 (t a) fun b => y ⟨a, b⟩ := by
  funext r
  by_cases hr : r ≤ 0 <;> simp only [w142571.v078602, hr, ite_true, ite_false, sup_sigma, inf_sigma]

theorem v337094 (t : Finset A') (y : A × A' → w142571 v642603) :
    w142571.v078602 (s ×ˢ t) y = w142571.v078602 s fun a => w142571.v078602 t fun b => y (a, b) := by
  funext r
  by_cases hr : r ≤ 0 <;> simp only [w142571.v078602, hr, ite_true, ite_false, sup_product_left, inf_product_left]

variable {s y} {B : A → Finset v642603}

private theorem v620980 [DecidableEq A] (h : ∀ a ∈ s, (y a).w892331 (B a)) (hd : (s : Set A).PairwiseDisjoint B)
    {p : Finset A → Prop} (empty : p ∅) (step : ∀ a s I I', a ∉ s → (y a).w892331 I → (w142571.v078602 s y).w892331 I' →
      Disjoint I I' → p s → p (insert a s)) : p s := by
  induction s using Finset.induction_on with
  | empty => exact empty
  | insert a s ha ih =>
    have h' := fun b hb => h b (mem_insert_of_mem hb)
    have hd' : (s : Set A).PairwiseDisjoint B := hd.subset (by simp)
    exact step a s _ _ ha (h a (mem_insert_self _ _)) (w142571.w534032 s y B h' hd')
      ((disjoint_biUnion_right _ _ _).2 fun b hb => hd (by simp) (by simp [hb]) fun e => ha (e ▸ hb)) (ih h' hd')

theorem w103648 (h : ∀ a ∈ s, (y a).w892331 (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    (w142571.v078602 s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2 := by
  classical
  refine v620980 h hd (p := fun s => (w142571.v078602 s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2) ?_ ?_
  · rw [w142571.v022271, (w142571.v818032.v627964 ⟨∅, w142571.w413883⟩).2 rfl]
    simp
  · intro a s I I' ha on w937026 hd ih
    rw [w142571.v801870, w142571.v057921 on w937026 hd, ih, sum_insert ha]

theorem w070248 (W : w816265) (h : ∀ a ∈ s, (y a).w892331 (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    W.v644959 (w142571.v078602 s y) = w142571.v078602 s fun a => W.v644959 (y a) := by
  classical
  refine v620980 h hd (p := fun s => W.v644959 (w142571.v078602 s y) = w142571.v078602 s fun a => W.v644959 (y a)) ?_ ?_
  · rw [w142571.v022271, w142571.v022271, W.w846534]
  · intro a s I I' _ on w937026 hd ih
    rw [w142571.v801870, w142571.v801870, W.w869188 on w937026 hd, ih]
end Sum

variable {m : ℕ}

structure v861911 (I : Fin m → Finset v642603) (A : Type) where
  s : Finset A
  j : A → Fin m
  w : A → ℝ
  φ : A → w142571 v642603 → w142571 v642603
  B : A → Finset v642603
  pos : ∀ a ∈ s, 0 < w a
  copy : ∀ a ∈ s, w248916 (φ a) (I (j a)) (B a)
  w821279 : (s : Set A).PairwiseDisjoint B

namespace v861911
variable {I : Fin m → Finset v642603} {A A' : Type} (𝓕 : v861911 I A) {t : Finset A} {x : Fin m → w142571 v642603}

def v644959 (t : Finset A) (x : Fin m → w142571 v642603) : w142571 v642603 :=
  w142571.v078602 t fun a => (𝓕.φ a (x (𝓕.j a))).v563462 (𝓕.w a)

private theorem w792811 (hx : ∀ j, (x j).w892331 (I j)) {a : A} (ha : a ∈ 𝓕.s) :
    ((𝓕.φ a (x (𝓕.j a))).v563462 (𝓕.w a)).w892331 (𝓕.B a) := ((𝓕.copy a ha).w366008 (hx _)).v563462 (𝓕.pos a ha)

theorem w744055 (hx : ∀ j, (x j).w892331 (I j)) (ht : t ⊆ 𝓕.s) : (𝓕.v644959 t x).w892331 (t.biUnion 𝓕.B) :=
  w142571.w534032 t _ _ (fun _ ha => 𝓕.w792811 hx (ht ha)) (𝓕.w821279.subset ht)

theorem w851348 (hx : ∀ j, (x j).w892331 (I j)) (ht : t ⊆ 𝓕.s) :
    (𝓕.v644959 t x).norm ^ 2 = ∑ a ∈ t, 𝓕.w a ^ 2 * (x (𝓕.j a)).norm ^ 2 := by
  rw [v644959, w103648 (fun _ ha => 𝓕.w792811 hx (ht ha)) (𝓕.w821279.subset ht)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [w142571.v818032.w946668 ⟨_, (𝓕.copy a (ht ha)).w366008 (hx _)⟩ (𝓕.pos a (ht ha)), (𝓕.copy a (ht ha)).norm (hx _),
    mul_pow]

theorem w195871 [DecidableEq A] (ht : t ⊆ 𝓕.s) (x : Fin m → w142571 v642603) :
    𝓕.v644959 𝓕.s x = (𝓕.v644959 t x).add (𝓕.v644959 (𝓕.s \ t) x) := by
  rw [v644959, v644959, v644959, ← v412758, union_sdiff_of_subset ht]

theorem w537018 [DecidableEq A] (ht : t ⊆ 𝓕.s) : Disjoint (t.biUnion 𝓕.B) ((𝓕.s \ t).biUnion 𝓕.B) :=
  (disjoint_biUnion_left _ _ _).2 fun _ ha => (disjoint_biUnion_right _ _ _).2 fun _ hb =>
    𝓕.w821279 (ht ha) (mem_sdiff.1 hb).1 fun e => (mem_sdiff.1 hb).2 (e ▸ ha)

theorem w707871 [DecidableEq A'] (𝓖 : v861911 I A') (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a) :
    ∃ g, w663204 g ∧ ∀ x : Fin m → w142571 v642603, (∀ j, (x j).w892331 (I j)) →
      (𝓕.v644959 t x).move g = 𝓖.v644959 (t.image e) x := by
  have mem' : ∀ a ∈ t, e a ∈ 𝓖.s := fun a ha => mem (mem_image_of_mem e ha)
  obtain ⟨g, w876644, hg⟩ := w467031 (I := fun a => I (𝓕.j a)) (φ' := fun a => 𝓖.φ (e a))
    (B' := fun a => 𝓖.B (e a)) (fun a ha => 𝓕.copy a (ht ha)) (fun a ha => hj a ha ▸ 𝓖.copy _ (mem' a ha))
    (𝓕.w821279.subset ht) fun a ha b hb ne => 𝓖.w821279 (mem' a ha) (mem' b hb) (inj.ne ne)
  refine ⟨g, w876644, fun x hx => ?_⟩
  rw [v644959, v644959, w735400, v690999]
  exact v487870 fun a ha => by rw [w142571.w705097, hg a ha _ (hx _), hj a ha, hw a ha]
end v861911

private theorem w677492 {I I' : Finset v642603} {c c' : ℕ} (h : Disjoint I I' ∨ c ≠ c') :
    Disjoint (I.image (v642603.v602423 c)) (I'.image (v642603.v602423 c')) := by
  simp only [disjoint_left, mem_image]
  rintro _ ⟨n, hn, rfl⟩ ⟨n', hn', e⟩
  obtain ⟨rfl, rfl⟩ := v642603.w613597 e
  exact h.elim (fun h => disjoint_left.1 h hn hn') fun h => h rfl

variable (W : w816265) (c : w895936 m) {x : Fin m → w142571 v642603}

theorem w625008 : ((univ ×ˢ W.s : Finset (Fin m × ℕ)) : Set (Fin m × ℕ)).PairwiseDisjoint
    fun a => (c.I a.1).image (v642603.v602423 a.2) := by
  rintro ⟨j, n⟩ - ⟨j', n'⟩ - ne
  exact w677492 (or_iff_not_imp_right.2 fun e => c.w821279 fun e' => ne (Prod.ext e' (not_not.1 e)))

def v425603 : v861911 c.I (Fin m × ℕ) where
  s := univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2
  φ a := w142571.v003468 a.2
  B a := (c.I a.1).image (v642603.v602423 a.2)
  pos _ ha := W.pos _ (mem_product.1 ha).2
  copy _ _ := w268868 _ _
  w821279 := w625008 W c

theorem w652019 (hx : ∀ j, (x j).w892331 (c.I j)) :
    W.v644959 (w142571.w849374 (List.ofFn x)) = (v425603 W c).v644959 (v425603 W c).s x := by
  rw [w142571.w110504, w070248 W (fun j _ => hx j) fun _ _ _ _ ne => c.w821279 ne]
  exact (v337094 univ W.s fun a => ((x a.1).v003468 a.2).v563462 (W.w a.2)).symm

theorem w921691 (s : Set (Σ j, Fin (c.q j) × ℕ)) :
    s.PairwiseDisjoint fun a => (c.I' a.1 a.2.1).image (v642603.v602423 a.2.2) := by
  rintro ⟨j, k, n⟩ - ⟨j', k', n'⟩ - ne
  refine w677492 (or_iff_not_imp_right.2 fun e => c.w038914 (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e' => ne ?_)
  cases e'
  cases not_not.1 e
  rfl

theorem w171912 (j : Fin m) : 0 < 1 / √(c.q j) := one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))

def v440608 : v861911 c.I (Σ j, Fin (c.q j) × ℕ) where
  s := univ.sigma fun _ => univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2.2 * (1 / √(c.q a.1))
  φ a x := (x.move (c.g a.1 a.2.1).1).v003468 a.2.2
  B a := (c.I' a.1 a.2.1).image (v642603.v602423 a.2.2)
  pos _ ha := mul_pos (W.pos _ (mem_product.1 (mem_sigma.1 ha).2).2) (w171912 c _)
  copy _ _ := (w268868 _ _).comp (w621901 c _ _)
  w821279 := w921691 c _

theorem w548866 (hx : ∀ j, (x j).w892331 (c.I j)) : W.v644959 (c.pow x) = (v440608 W c).v644959 (v440608 W c).s x := by
  have on : ∀ j k, ((x j).move (c.g j k).1).w892331 (c.I' j k) := fun j k => (w621901 c j k).w366008 (hx j)
  have w821279 : ∀ j, ((univ : Finset (Fin (c.q j))) : Set (Fin (c.q j))).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => c.w038914 (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by cases e; rfl)
  have w038914 : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fun j => univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (disjoint_biUnion_left _ _ _).2 fun k _ => (disjoint_biUnion_right _ _ _).2 fun k' _ =>
      c.w038914 (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e => ne (congrArg Sigma.fst e)
  simp only [w895936.pow, w142571.w110504]
  rw [w070248 W (fun j _ => (w142571.w534032 _ _ _ (fun k _ => on j k) (w821279 j)).v563462 (w171912 c j)) w038914]
  refine Eq.trans (v487870 fun j _ => ?_) (v723173 _ _ _).symm
  rw [W.w596933 (w171912 c j), w070248 W (fun k _ => on j k) (w821279 j), w046745 _ _ (w171912 c j),
    v337094]
  refine v487870 fun k _ => ?_
  rw [w816265.v644959, w046745 _ _ (w171912 c j)]
  exact v487870 fun n _ => by rw [w142571.w429633, mul_comm]; rfl

end w357961.w561779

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
  classical
  induction s using Finset.induction_on with
  | empty => rw [w142571.v022271, w142571.v022271, w142571.w729646 hξ]
  | @insert a s ha ih => rw [w142571.v801870, w142571.v801870, w142571.w264326 hξ, ih]

theorem w735400 (g : Equiv.Perm (v257026 v642603)) : (w142571.v078602 s y).move g = w142571.v078602 s fun a => (y a).move g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [w142571.v022271, w142571.v022271, w142571.w903153]
  | @insert a s ha ih => rw [w142571.v801870, w142571.v801870, w142571.move_add, ih]

theorem v487870 {s : Finset A} {y y' : A → w142571 v642603} (h : ∀ a ∈ s, y a = y' a) :
    w142571.v078602 s y = w142571.v078602 s y' := by
  funext τ
  simp only [w142571.v078602]
  rw [Finset.sup_congr rfl fun a ha => congrFun (h a ha) τ, Finset.inf_congr rfl fun a ha => congrFun (h a ha) τ]

theorem v412758 [DecidableEq A] (s' : Finset A) :
    w142571.v078602 (s ∪ s') y = (w142571.v078602 s y).add (w142571.v078602 s' y) := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [w142571.v078602, w142571.add, hτ, Finset.sup_union, Finset.inf_union]

theorem v690999 [DecidableEq A'] (e : A → A') (y : A' → w142571 v642603) :
    w142571.v078602 (s.image e) y = w142571.v078602 s fun a => y (e a) := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [w142571.v078602, hτ, Finset.sup_image, Finset.inf_image, Function.comp_def]

theorem v723173 {T : A → Type} (t : ∀ a, Finset (T a)) (y : Sigma T → w142571 v642603) :
    w142571.v078602 (s.sigma t) y = w142571.v078602 s fun a => w142571.v078602 (t a) fun b => y ⟨a, b⟩ := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [w142571.v078602, hτ, Finset.sup_sigma, Finset.inf_sigma]

theorem v337094 (t : Finset A') (y : A × A' → w142571 v642603) :
    w142571.v078602 (s ×ˢ t) y = w142571.v078602 s fun a => w142571.v078602 t fun b => y (a, b) := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [w142571.v078602, hτ, Finset.sup_product_left, Finset.inf_product_left]

variable {s y} {B : A → Finset v642603}

theorem w103648 (h : ∀ a ∈ s, (y a).w892331 (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    (w142571.v078602 s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2 := w142571.w103648 s y B h hd

theorem w070248 (W : w816265) (h : ∀ a ∈ s, (y a).w892331 (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    W.v644959 (w142571.v078602 s y) = w142571.v078602 s fun a => W.v644959 (y a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [w142571.v022271, w142571.v022271, W.w846534]
  | @insert a s ha ih =>
    have h' : ∀ b ∈ s, (y b).w892331 (B b) := fun b hb => h b (mem_insert_of_mem hb)
    have hd' : (s : Set A).PairwiseDisjoint B := hd.subset (by simp)
    have hdis : Disjoint (B a) (s.biUnion B) := (disjoint_biUnion_right _ _ _).2 fun b hb =>
      hd (by simp) (by simp [hb]) fun hab => ha (hab ▸ hb)
    rw [w142571.v801870, w142571.v801870, W.w869188 (h a (mem_insert_self a s)) (w142571.w534032 s y B h' hd') hdis,
      ih h' hd']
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
    ((𝓕.φ a (x (𝓕.j a))).v563462 (𝓕.w a)).w892331 (𝓕.B a) :=
  ((𝓕.copy a ha).w366008 (hx _)).v563462 (𝓕.pos a ha)

theorem w744055 (hx : ∀ j, (x j).w892331 (I j)) (ht : t ⊆ 𝓕.s) : (𝓕.v644959 t x).w892331 (t.biUnion 𝓕.B) :=
  w142571.w534032 t _ 𝓕.B (fun _ ha => 𝓕.w792811 hx (ht ha)) (𝓕.w821279.subset (coe_subset.2 ht))

theorem w851348 (hx : ∀ j, (x j).w892331 (I j)) (ht : t ⊆ 𝓕.s) :
    (𝓕.v644959 t x).norm ^ 2 = ∑ a ∈ t, 𝓕.w a ^ 2 * (x (𝓕.j a)).norm ^ 2 := by
  unfold v644959
  rw [w103648 (fun _ ha => 𝓕.w792811 hx (ht ha)) (𝓕.w821279.subset (coe_subset.2 ht))]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hc := 𝓕.copy a (ht ha)
  rw [w142571.v818032.w946668 ⟨_, hc.w366008 (hx _)⟩ (𝓕.pos a (ht ha)), hc.norm (hx _), mul_pow]

theorem w195871 [DecidableEq A] (ht : t ⊆ 𝓕.s) (x : Fin m → w142571 v642603) :
    𝓕.v644959 𝓕.s x = (𝓕.v644959 t x).add (𝓕.v644959 (𝓕.s \ t) x) := by
  unfold v644959
  rw [← w561779.v412758, union_sdiff_of_subset ht]

theorem w537018 [DecidableEq A] (ht : t ⊆ 𝓕.s) : Disjoint (t.biUnion 𝓕.B) ((𝓕.s \ t).biUnion 𝓕.B) := by
  refine (disjoint_biUnion_left _ _ _).2 fun a ha => (disjoint_biUnion_right _ _ _).2 fun b hb => ?_
  have hb' := mem_sdiff.1 hb
  exact 𝓕.w821279 (ht ha) hb'.1 fun hab => hb'.2 (hab ▸ ha)

theorem w707871 [DecidableEq A'] (𝓖 : v861911 I A') (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a) :
    ∃ g, w663204 g ∧ ∀ x : Fin m → w142571 v642603, (∀ j, (x j).w892331 (I j)) →
      (𝓕.v644959 t x).move g = 𝓖.v644959 (t.image e) x := by
  have he : ∀ a ∈ t, e a ∈ 𝓖.s := fun a ha => mem (mem_image_of_mem e ha)
  obtain ⟨g, hg, hφ⟩ := w467031 (s := t) (I := fun a => I (𝓕.j a)) (φ := 𝓕.φ)
    (φ' := fun a => 𝓖.φ (e a)) (B := 𝓕.B) (B' := fun a => 𝓖.B (e a))
    (fun a ha => 𝓕.copy a (ht ha))
    (fun a ha => by rw [← hj a ha]; exact 𝓖.copy (e a) (he a ha))
    (𝓕.w821279.subset (coe_subset.2 ht))
    (fun a ha b hb hab => 𝓖.w821279 (he a ha) (he b hb) (inj.ne hab))
  refine ⟨g, hg, fun x hx => ?_⟩
  unfold v644959
  rw [w735400, w561779.v690999]
  refine w561779.v487870 fun a ha => ?_
  rw [w142571.w705097, hφ a ha _ (hx _), hj a ha, hw a ha]
end v861911

private theorem w677492 {I I' : Finset v642603} {c c' : ℕ} (h : Disjoint I I' ∨ c ≠ c') :
    Disjoint (I.image (v642603.v602423 c)) (I'.image (v642603.v602423 c')) := by
  rw [disjoint_left]
  rintro _ hz hz'
  obtain ⟨n, hn, rfl⟩ := mem_image.1 hz
  obtain ⟨n', hn', he⟩ := mem_image.1 hz'
  have w681963 : ((n'.1, Nat.pair c' n'.2) : ℕ × ℕ) = (n.1, Nat.pair c n.2) := he
  obtain ⟨h1, h2⟩ := Prod.mk.inj w681963
  obtain ⟨rfl, h3⟩ := Nat.pair_eq_pair.1 h2
  obtain rfl : n' = n := @Prod.ext ℕ ℕ n' n h1 h3
  rcases h with h | h
  · exact disjoint_left.1 h hn hn'
  · exact h rfl

variable (W : w816265) (c : w895936 m) {x : Fin m → w142571 v642603}

theorem w625008 : ((univ ×ˢ W.s : Finset (Fin m × ℕ)) : Set (Fin m × ℕ)).PairwiseDisjoint
    fun a => (c.I a.1).image (v642603.v602423 a.2) := by
  intro a _ b _ hab
  by_cases h : a.2 = b.2
  · exact w677492 (Or.inl (c.w821279 fun h1 => hab (Prod.ext h1 h)))
  · exact w677492 (Or.inr h)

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
  rw [w142571.w110504, w070248 W (B := c.I) (fun j _ => hx j) (fun _ _ _ _ hab => c.w821279 hab)]
  unfold v861911.v644959
  rw [show (v425603 W c).s = univ ×ˢ W.s from rfl, w561779.v337094]
  rfl

theorem w921691 (s : Set (Σ j, Fin (c.q j) × ℕ)) :
    s.PairwiseDisjoint fun a => (c.I' a.1 a.2.1).image (v642603.v602423 a.2.2) := by
  rintro ⟨j, k, n⟩ _ ⟨j', k', n'⟩ _ hab
  by_cases hn : n = n'
  · subst hn
    refine w677492 (Or.inl (@c.w038914 ⟨j, k⟩ ⟨j', k'⟩ ?_))
    rintro ⟨⟩
    exact hab rfl
  · exact w677492 (Or.inr hn)

theorem w171912 (j : Fin m) : 0 < 1 / √(c.q j) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))

def v440608 : v861911 c.I (Σ j, Fin (c.q j) × ℕ) where
  s := univ.sigma fun _ => univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2.2 * (1 / √(c.q a.1))
  φ a x := (x.move (c.g a.1 a.2.1).1).v003468 a.2.2
  B a := (c.I' a.1 a.2.1).image (v642603.v602423 a.2.2)
  pos _ ha := mul_pos (W.pos _ (mem_product.1 (mem_sigma.1 ha).2).2) (w171912 c _)
  copy a _ := (w268868 a.2.2 _).comp (w621901 c a.1 a.2.1)
  w821279 := w921691 c _

theorem w548866 (hx : ∀ j, (x j).w892331 (c.I j)) : W.v644959 (c.pow x) = (v440608 W c).v644959 (v440608 W c).s x := by
  have hy : ∀ a ∈ (univ : Finset (Σ j, Fin (c.q j))),
      (((x a.1).move (c.g a.1 a.2).1).v563462 (1 / √(c.q a.1))).w892331 (c.I' a.1 a.2) :=
    fun a _ => ((w621901 c a.1 a.2).w366008 (hx a.1)).v563462 (w171912 c a.1)
  have w462571 : c.pow x = w142571.v078602 univ fun a : Σ j, Fin (c.q j) =>
      ((x a.1).move (c.g a.1 a.2).1).v563462 (1 / √(c.q a.1)) := by
    unfold w895936.pow
    rw [w142571.w110504, ← univ_sigma_univ, w561779.v723173]
    refine w561779.v487870 fun j _ => ?_
    rw [w142571.w110504, w046745 _ _ (w171912 c j)]
  rw [w462571, w070248 W hy fun _ _ _ _ hab => c.w038914 hab]
  unfold v861911.v644959
  rw [show (v440608 W c).s = univ.sigma fun _ => univ ×ˢ W.s from rfl, w561779.v723173, ← univ_sigma_univ,
    w561779.v723173]
  refine w561779.v487870 fun j _ => ?_
  rw [w561779.v337094]
  refine w561779.v487870 fun k _ => ?_
  rw [W.w596933 (w171912 c j), w816265.v644959, w046745 _ _ (w171912 c j)]
  refine w561779.v487870 fun n _ => ?_
  rw [w142571.w429633, mul_comm]
  rfl

end w357961.w561779

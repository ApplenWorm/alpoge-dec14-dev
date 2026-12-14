import Mathlib
import P.M81519
import P.M05344
import P.M72940

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace w733392.V.w209449

open Polynomial WeierstrassCurve.Affine NumberField Height

noncomputable section

section Basic

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma w117503 (l x : F) : (f l).eval x = x * (x - 1) * (x - l) := by
  simp [f]

lemma w946487 (l x : F) : (derivative (f l)).eval x = 3 * x ^ 2 + 2 * v150566 l * x + l := by
  simp [f, v150566, derivative_mul]
  ring

lemma w998435 (l : F) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] :
    (w571884 l C).ncard ≤ v121985 l C := by
  unfold v121985
  calc (w571884 l C).ncard ≤ (C : Set (w651222 l).toAffine.Point).ncard :=
        Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)
    _ = Nat.card C := (Nat.card_coe_set_eq _).symm

lemma w713356 (l : F) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] :
    (w571884 l C).Finite :=
  (Set.toFinite (C : Set (w651222 l).toAffine.Point)).sdiff

lemma v456744 (l : F) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] : 0 < v121985 l C :=
  Nat.card_pos

lemma w428246 (l : F) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C]
    {T : (w651222 l).toAffine.Point} (hT : T ∈ C) : v121985 l C • T = 0 := by
  have h := congrArg Subtype.val (card_nsmul_eq_zero' (G := C) (x := ⟨T, hT⟩))
  rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h
  exact h

end Basic

section Sums

variable {F : Type} [Field F]

lemma w097342 (w : AbsoluteValue F ℝ) {α : Type*} {s : Set α} (hs : s.Finite) (g : α → F)
    (B : ℝ) (hB : ∀ i ∈ s, w (g i) ≤ B) : w (∑ᶠ i ∈ s, g i) ≤ s.ncard * B := by
  rw [finsum_mem_eq_finite_toFinset_sum g hs, Set.ncard_eq_toFinset_card s hs]
  calc w (∑ i ∈ hs.toFinset, g i) ≤ ∑ i ∈ hs.toFinset, w (g i) := w.sum_le _ _
    _ ≤ ∑ i ∈ hs.toFinset, B := Finset.sum_le_sum (fun i hi => hB i (hs.mem_toFinset.mp hi))
    _ = hs.toFinset.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

lemma w201258 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    {α : Type*} {s : Set α} (hs : s.Finite) (g : α → F) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i ∈ s, w (g i) ≤ B) : w (∑ᶠ i ∈ s, g i) ≤ B := by
  rw [finsum_mem_eq_finite_toFinset_sum g hs]
  exact Finset.sum_induction _ (fun z => w z ≤ B)
    (fun a b ha hb => (hna a b).trans (max_le ha hb)) (by simpa using hB0)
    (fun i hi => hB i (hs.mem_toFinset.mp hi))

lemma w991294 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {a b : F}
    {B : ℝ} (ha : w a ≤ B) (hb : w b ≤ B) : w (a + b) ≤ B :=
  (hna a b).trans (max_le ha hb)

lemma w272712 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {a b : F}
    {B : ℝ} (ha : w a ≤ B) (hb : w b ≤ B) : w (a - b) ≤ B := by
  rw [sub_eq_add_neg]
  exact w991294 w hna ha (by rwa [AbsoluteValue.map_neg])

lemma w695997 (w : AbsoluteValue F ℝ) {a b : F} {A B : ℝ} (ha : w a ≤ A) (hb : w b ≤ B)
    (hA : 0 ≤ A) : w (a * b) ≤ A * B := by
  rw [map_mul]
  exact mul_le_mul ha hb (w.nonneg _) hA

lemma w823450 (w : AbsoluteValue F ℝ) {a : F} {A : ℝ} (ha : w a ≤ A) (k : ℕ) :
    w (a ^ k) ≤ A ^ k := by
  rw [map_pow]
  exact pow_le_pow_left₀ (w.nonneg _) ha k

lemma w591241 (w : AbsoluteValue F ℝ) (hint : ∀ k : ℕ, w (k : F) ≤ 1) (k : ℕ) [k.AtLeastTwo]
    {a : F} {B : ℝ} (ha : w a ≤ B) : w ((OfNat.ofNat k : F) * a) ≤ B := by
  have h : w ((k : F) * a) ≤ B := by
    rw [map_mul]
    calc w (k : F) * w a ≤ 1 * B := mul_le_mul (hint k) ha (w.nonneg _) zero_le_one
      _ = B := one_mul B
  exact h

lemma w737829 (w : AbsoluteValue F ℝ) (hint : ∀ k : ℕ, w (k : F) ≤ 1) (k : ℕ) {a : F} {B : ℝ}
    (ha : w a ≤ B) : w ((k : F) * a) ≤ B := by
  rw [map_mul]
  calc w (k : F) * w a ≤ 1 * B := mul_le_mul (hint k) ha (w.nonneg _) zero_le_one
    _ = B := one_mul B

end Sums

def w037853 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (Γ₀ : Type)
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation w131897 Γ₀) (l : w131897), l ≠ 0 → l ≠ 1 →
    ∀ (T : (w651222 l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      v (w972207 T) * v (n : w131897) ^ 2 ≤ max 1 (v l)

def w137240 : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (w651222 l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖w972207 T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

section w262670

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

def v181686 (w : FinitePlace F) : Valuation F NNReal where
  toFun x := ⟨w x, w.val.nonneg x⟩
  map_zero' := NNReal.eq (map_zero w)
  map_one' := NNReal.eq (map_one w)
  map_mul' x y := NNReal.eq (map_mul w x y)
  map_add_le_max' x y := by
    have h : w (x + y) ≤ max (w x) (w y) := w.add_le x y
    rcases le_total (w x) (w y) with hxy | hxy
    · have h2 : w (x + y) ≤ w y := h.trans (max_eq_right hxy).le
      exact le_max_of_le_right (NNReal.coe_le_coe.mp h2)
    · have h2 : w (x + y) ≤ w x := h.trans (max_eq_left hxy).le
      exact le_max_of_le_left (NNReal.coe_le_coe.mp h2)

lemma w872478 (w : FinitePlace F) (x : F) : ((v181686 w x : NNReal) : ℝ) = w x := rfl

lemma w006674 (hC : w037853) (w : FinitePlace F) {l : F} (w308160 : l ≠ 0) (w239942 : l ≠ 1)
    {T : (w651222 l).toAffine.Point} {n : ℕ} (hn : 0 < n) (w517172 : n • T = 0) (hT : T ≠ 0) :
    w (w972207 T) * w (n : F) ^ 2 ≤ max 1 (w l) := by
  have h := NNReal.coe_le_coe.mpr (hC F NNReal (v181686 w) l w308160 w239942 T n hn w517172 hT)
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_max, NNReal.coe_one, w872478] at h
  exact h

lemma v412612 {K : Type} [Field K] [DecidableEq K] {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂)
    (T : W₁.toAffine.Point) (n : ℕ) :
    ∃ T' : W₂.toAffine.Point, w972207 T' = w972207 T ∧ (n • T = 0 → n • T' = 0) ∧ (T ≠ 0 → T' ≠ 0) := by
  subst h
  exact ⟨T, rfl, id, id⟩

lemma w291975 (l : F) (L : Type) [Field L] [Algebra F L] [DecidableEq L]
    (T : (w651222 l).toAffine.Point) : w972207 (w910061 l L T) = algebraMap F L (w972207 T) := by
  cases T with
  | zero => simp [w972207, w910061]; rfl
  | some x y h => rfl

lemma w769322 (l : F) (L : Type) [Field L] [Algebra F L] [DecidableEq L]
    {T : (w651222 l).toAffine.Point} (hT : T ≠ 0) : w910061 l L T ≠ 0 := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h => exact Point.some_ne_zero _

lemma w001207 (hC : w137240) (w : InfinitePlace F) {l : F} (w308160 : l ≠ 0) (w239942 : l ≠ 1)
    {T : (w651222 l).toAffine.Point} {n : ℕ} (hn : 0 < n) (w517172 : n • T = 0) (hT : T ≠ 0) :
    w (w972207 T) ≤ 15 * (n : ℝ) ^ 2 * max 1 (w l) := by
  let _ : Algebra F ℂ := w.embedding.toAlgebra
  have hE : (w651222 l).baseChange ℂ = w651222 (w.embedding l) := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, w651222, v150566,
      RingHom.algebraMap_toAlgebra, map_zero, map_neg, map_add, map_one]
  obtain ⟨T', hx', hn', hT'⟩ := v412612 hE (w910061 l ℂ T) n
  have h0 : w.embedding l ≠ 0 := (_root_.map_ne_zero _).mpr w308160
  have h1 : w.embedding l ≠ 1 := by
    intro h
    apply w239942
    apply w.embedding.injective
    rw [h, map_one]
  have hnb : n • w910061 l ℂ T = 0 := by rw [← map_nsmul, w517172, map_zero]
  have hc := hC (w.embedding l) h0 h1 T' n hn (hn' hnb) (hT' (w769322 l ℂ hT))
  rw [hx', w291975, RingHom.algebraMap_toAlgebra, w.norm_embedding_eq, w.norm_embedding_eq] at hc
  exact hc

end w262670

section w067722

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]
  (l : F) (C : AddSubgroup (w651222 l).toAffine.Point)

lemma w451127 (hn : (v121985 l C : F) ≠ 0) :
    P l C = (v150566 l - 3 * w986635 l C) * (3 * (v121985 l C : F))⁻¹ + l := by
  unfold P p
  field_simp

lemma w274201 (hn : (v121985 l C : F) ≠ 0) :
    Q l C = (v150566 l ^ 2 - 3 * (l - 5 * v379739 l C)) * ((3 * (v121985 l C : F))⁻¹) ^ 2 := by
  unfold Q
  field_simp
  ring

lemma w282092 (hn : (v121985 l C : F) ≠ 0) :
    R l C = (2 * v150566 l ^ 3 - 9 * (v150566 l * (l - 5 * v379739 l C)) -
        27 * (4 * (v150566 l * v379739 l C) + 7 * v405800 l C)) * (6 * (v121985 l C : F))⁻¹ *
        ((3 * (v121985 l C : F))⁻¹) ^ 2 := by
  unfold R
  field_simp
  ring

end w067722

section w781350

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma w115044 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) (l : F) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C]
    (X ι : ℝ) (hX : 1 ≤ X) (hι : 1 ≤ ι) (hl : w l ≤ X) (hx : ∀ T ∈ w571884 l C, w (w972207 T) ≤ X)
    (w492195 : w ((3 * (v121985 l C : F))⁻¹) ≤ ι) (w223888 : w ((6 * (v121985 l C : F))⁻¹) ≤ ι)
    (w143865 : (v121985 l C : F) ≠ 0) :
    w (P l C) ≤ X * ι ∧ w (Q l C) ≤ X ^ 2 * ι ^ 2 ∧ w (R l C) ≤ X ^ 3 * ι ^ 3 := by
  have w966046 : 0 ≤ X := by linarith
  have w247127 : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have w158765 : w (v150566 l) ≤ X := by
    unfold v150566
    rw [AbsoluteValue.map_neg]
    exact w991294 w hna w247127 hl
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hf' : ∀ T ∈ w571884 l C, w ((derivative (f l)).eval (w972207 T)) ≤ X ^ 2 := by
    intro T hT
    have w254762 := hx T hT
    rw [w946487]
    refine w991294 w hna (w991294 w hna ?_ ?_) (hl.trans hX2)
    · exact w591241 w hint 3 (w823450 w w254762 2)
    · exact (w695997 w (w591241 w hint 2 w158765) w254762 w966046).trans_eq (by ring)
  have hf : ∀ T ∈ w571884 l C, w ((f l).eval (w972207 T)) ≤ X ^ 3 := by
    intro T hT
    have w254762 := hx T hT
    rw [w117503]
    exact (w695997 w (w695997 w w254762 (w272712 w hna w254762 w247127) w966046) (w272712 w hna w254762 hl)
      (by positivity)).trans_eq (by ring)
  have ht : ∀ T ∈ w571884 l C,
      w (2 * (f l).eval (w972207 T) + w972207 T * (derivative (f l)).eval (w972207 T)) ≤ X ^ 3 := by
    intro T hT
    refine w991294 w hna (w591241 w hint 2 (hf T hT)) ?_
    exact (w695997 w (hx T hT) (hf' T hT) w966046).trans_eq (by ring)
  have hsx : w (w986635 l C) ≤ X := w201258 w hna (w713356 l C) _ X w966046 hx
  have w038255 : w (v379739 l C) ≤ X ^ 2 :=
    w201258 w hna (w713356 l C) _ _ (by positivity) hf'
  have w342257 : w (v405800 l C) ≤ X ^ 3 :=
    w201258 w hna (w713356 l C) _ _ (by positivity) ht
  have w356582 : w (l - 5 * v379739 l C) ≤ X ^ 2 := w272712 w hna (hl.trans hX2) (w591241 w hint 5 w038255)
  refine ⟨?_, ?_, ?_⟩
  · rw [w451127 l C w143865]
    refine w991294 w hna (w695997 w (w272712 w hna w158765 (w591241 w hint 3 hsx)) w492195 w966046) ?_
    exact hl.trans (le_mul_of_one_le_right w966046 hι)
  · rw [w274201 l C w143865]
    exact w695997 w (w272712 w hna (w823450 w w158765 2) (w591241 w hint 3 w356582))
      (w823450 w w492195 2) (by positivity)
  · rw [w282092 l C w143865]
    have e1 : w (2 * v150566 l ^ 3) ≤ X ^ 3 := w591241 w hint 2 (w823450 w w158765 3)
    have e2 : w (9 * (v150566 l * (l - 5 * v379739 l C))) ≤ X ^ 3 :=
      w591241 w hint 9 ((w695997 w w158765 w356582 w966046).trans_eq (by ring))
    have w694113 : w (27 * (4 * (v150566 l * v379739 l C) + 7 * v405800 l C)) ≤ X ^ 3 :=
      w591241 w hint 27 (w991294 w hna (w591241 w hint 4
        ((w695997 w w158765 w038255 w966046).trans_eq (by ring))) (w591241 w hint 7 w342257))
    have hA := w272712 w hna (w272712 w hna e1 e2) w694113
    exact (w695997 w (w695997 w hA w223888 (by positivity)) (w823450 w w492195 2)
      (by positivity)).trans_eq (by ring)

end w781350

section w586572

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma w142949 (w : AbsoluteValue F ℝ) (w083233 : ∀ k : ℕ, w (k : F) = k) (k : ℕ) [k.AtLeastTwo]
    (a : F) : w ((OfNat.ofNat k : F) * a) = (OfNat.ofNat k : ℝ) * w a := by
  show w ((k : F) * a) = (k : ℝ) * w a
  rw [map_mul, w083233]

lemma w827686 (w : AbsoluteValue F ℝ) (a b : F) : w (a - b) ≤ w a + w b := by
  rw [sub_eq_add_neg]
  exact (w.add_le _ _).trans_eq (by rw [AbsoluteValue.map_neg])

lemma w069918 (w : AbsoluteValue F ℝ) (w083233 : ∀ k : ℕ, w (k : F) = k) (l : F)
    (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X)
    (hx : ∀ T ∈ w571884 l C, w (w972207 T) ≤ X) (w143865 : (v121985 l C : F) ≠ 0) :
    w (P l C) ≤ 3 * X ∧ w (Q l C) ≤ 15 * X ^ 2 ∧ w (R l C) ≤ 110 * X ^ 3 := by
  set N : ℝ := (v121985 l C : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_cast.mpr (v456744 l C)
  have w966046 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have w555566 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have w879789 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN1
  have w539632 : X ^ 3 ≤ N * X ^ 3 := le_mul_of_one_le_left (by positivity) hN1
  have w627839 : w (v121985 l C : F) = N := w083233 _
  have hcard : ((w571884 l C).ncard : ℝ) ≤ N := by rw [hN]; exact_mod_cast w998435 l C
  have hsum : ∀ (g : (w651222 l).toAffine.Point → F) (B : ℝ), 0 ≤ B → (∀ T ∈ w571884 l C, w (g T) ≤ B) →
      w (∑ᶠ T ∈ w571884 l C, g T) ≤ N * B := fun g B hB h =>
    (w097342 w (w713356 l C) g B h).trans (mul_le_mul_of_nonneg_right hcard hB)
  have w158765 : w (v150566 l) ≤ 2 * X := by
    unfold v150566
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have hf' : ∀ T ∈ w571884 l C, w ((derivative (f l)).eval (w972207 T)) ≤ 8 * X ^ 2 := by
    intro T hT
    have w254762 := hx T hT
    rw [w946487]
    have e1 := w.add_le (3 * w972207 T ^ 2 + 2 * v150566 l * w972207 T) l
    have e2 := w.add_le (3 * w972207 T ^ 2) (2 * v150566 l * w972207 T)
    rw [w142949 w w083233 3, map_mul, w142949 w w083233 2, map_pow] at e2
    have p1 : w (w972207 T) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (w.nonneg _) w254762 2
    have p2 : w (v150566 l) * w (w972207 T) ≤ (2 * X) * X := mul_le_mul w158765 w254762 (w.nonneg _) (by linarith)
    nlinarith
  have hf : ∀ T ∈ w571884 l C, w ((f l).eval (w972207 T)) ≤ 4 * X ^ 3 := by
    intro T hT
    have w254762 := hx T hT
    rw [w117503]
    have w087246 : w (w972207 T - 1) ≤ 2 * X := by
      have := w827686 w (w972207 T) 1
      rw [map_one] at this
      linarith
    have w105579 : w (w972207 T - l) ≤ 2 * X := by
      have := w827686 w (w972207 T) l
      linarith
    exact (w695997 w (w695997 w w254762 w087246 w966046) w105579 (by positivity)).trans_eq (by ring)
  have ht : ∀ T ∈ w571884 l C,
      w (2 * (f l).eval (w972207 T) + w972207 T * (derivative (f l)).eval (w972207 T)) ≤ 16 * X ^ 3 := by
    intro T hT
    have e := w.add_le (2 * (f l).eval (w972207 T)) (w972207 T * (derivative (f l)).eval (w972207 T))
    rw [w142949 w w083233 2, map_mul] at e
    have p := mul_le_mul (hx T hT) (hf' T hT) (w.nonneg _) w966046
    have := hf T hT
    nlinarith
  have hsx : w (w986635 l C) ≤ N * X := hsum _ X w966046 hx
  have w038255 : w (v379739 l C) ≤ N * (8 * X ^ 2) := hsum _ _ (by positivity) hf'
  have w342257 : w (v405800 l C) ≤ N * (16 * X ^ 3) := hsum _ _ (by positivity) ht
  have h3 : w ((3 * (v121985 l C : F))⁻¹) = (3 * N)⁻¹ := by
    rw [map_inv₀, w142949 w w083233 3, w627839]
  have w911673 : w ((6 * (v121985 l C : F))⁻¹) = (6 * N)⁻¹ := by
    rw [map_inv₀, w142949 w w083233 6, w627839]
  have w356582 : w (l - 5 * v379739 l C) ≤ X + 40 * N * X ^ 2 := by
    have := w827686 w l (5 * v379739 l C)
    rw [w142949 w w083233 5] at this
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [w451127 l C w143865]
    have e1 := w.add_le ((v150566 l - 3 * w986635 l C) * (3 * (v121985 l C : F))⁻¹) l
    rw [map_mul, h3] at e1
    have e2 := w827686 w (v150566 l) (3 * w986635 l C)
    rw [w142949 w w083233 3] at e2
    have w694113 : w (v150566 l - 3 * w986635 l C) * (3 * N)⁻¹ ≤ 2 * X := by
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · rw [w274201 l C w143865, map_mul, map_pow, h3]
    have e1 := w827686 w (v150566 l ^ 2) (3 * (l - 5 * v379739 l C))
    rw [w142949 w w083233 3, map_pow] at e1
    have p1 : w (v150566 l) ^ 2 ≤ (2 * X) ^ 2 := pow_le_pow_left₀ (w.nonneg _) w158765 2
    have e2 : w (v150566 l ^ 2 - 3 * (l - 5 * v379739 l C)) ≤ 127 * N * X ^ 2 := by nlinarith
    have w694113 : 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 ≤ 15 * X ^ 2 := by
      rw [show 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 = 127 / 9 * X ^ 2 * N⁻¹ by field_simp; norm_num]
      have : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
      have : 0 ≤ N⁻¹ := by positivity
      nlinarith
    calc _ ≤ 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ _ := w694113
  · rw [w282092 l C w143865, map_mul, map_mul, map_pow, h3, w911673]
    have e1 := w827686 w (2 * v150566 l ^ 3 - 9 * (v150566 l * (l - 5 * v379739 l C)))
      (27 * (4 * (v150566 l * v379739 l C) + 7 * v405800 l C))
    have e2 := w827686 w (2 * v150566 l ^ 3) (9 * (v150566 l * (l - 5 * v379739 l C)))
    have w694113 := w.add_le (4 * (v150566 l * v379739 l C)) (7 * v405800 l C)
    rw [w142949 w w083233 27] at e1
    rw [w142949 w w083233 2, w142949 w w083233 9, map_pow, map_mul] at e2
    rw [w142949 w w083233 4, w142949 w w083233 7, map_mul] at w694113
    have p1 : w (v150566 l) ^ 3 ≤ (2 * X) ^ 3 := pow_le_pow_left₀ (w.nonneg _) w158765 3
    have p2 : w (v150566 l) * w (l - 5 * v379739 l C) ≤ (2 * X) * (X + 40 * N * X ^ 2) :=
      mul_le_mul w158765 w356582 (w.nonneg _) (by positivity)
    have w042049 : w (v150566 l) * w (v379739 l C) ≤ (2 * X) * (N * (8 * X ^ 2)) :=
      mul_le_mul w158765 w038255 (w.nonneg _) (by positivity)
    have w033666 : w (2 * v150566 l ^ 3 - 9 * (v150566 l * (l - 5 * v379739 l C)) -
        27 * (4 * (v150566 l * v379739 l C) + 7 * v405800 l C)) ≤ 5506 * N * X ^ 3 := by nlinarith
    have w574061 : 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 ≤ 110 * X ^ 3 := by
      rw [show 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 = 5506 / 54 * X ^ 3 * (N ^ 2)⁻¹ by
        field_simp; norm_num]
      have : (N ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN1)
      have : 0 ≤ (N ^ 2)⁻¹ := by positivity
      have : 0 ≤ X ^ 3 := by positivity
      nlinarith
    calc _ ≤ 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 := by
          gcongr
      _ ≤ _ := w574061

end w586572

section w141603

lemma w155355 (n : ℕ) (hn : 0 < n) (K : ℝ) (hK : 0 < K) (w594884 : K ≤ 6 ^ 16) (e : ℕ) (he : e ≤ 16) :
    Real.log (K * (n : ℝ) ^ e) ≤ 16 * Real.log (6 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have w306891 : (16 : ℝ) * Real.log (6 * (n : ℝ)) = Real.log ((6 * (n : ℝ)) ^ 16) := by
    rw [Real.log_pow]; norm_num
  rw [w306891]
  apply Real.log_le_log (by positivity)
  rw [mul_pow]
  exact mul_le_mul w594884 (pow_le_pow_right₀ hn1 he) (by positivity) (by positivity)

lemma w561121 (n : ℕ) (hn : 0 < n) (K : ℝ) (hK : 0 < K) (w594884 : K ≤ 2 ^ 16) (e : ℕ) (he : e ≤ 16) :
    Real.log (K * (n : ℝ) ^ e) ≤ 16 * Real.log (2 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have w306891 : (16 : ℝ) * Real.log (2 * (n : ℝ)) = Real.log ((2 * (n : ℝ)) ^ 16) := by
    rw [Real.log_pow]; norm_num
  rw [w306891]
  apply Real.log_le_log (by positivity)
  rw [mul_pow]
  exact mul_le_mul w594884 (pow_le_pow_right₀ hn1 he) (by positivity) (by positivity)

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

lemma w654919 (v : FinitePlace F) (k : ℕ) : v (k : F) ≤ 1 := by
  simpa using w733392.G.w771213.w487885 v (k : ℤ)

lemma w435009 (l : F) :
    logHeight₁ (a l) ≤ 2 * logHeight₁ l + (Module.finrank ℚ F : ℝ) * Real.log 4 := by
  have e0 : a l = (2 * l * (l - 1))⁻¹ := by unfold a; rw [one_div]
  rw [e0, logHeight₁_inv]
  have h1 := logHeight₁_mul_le (2 * l) (l - 1)
  have h2 := logHeight₁_mul_le (2 : F) l
  have h3 := logHeight₁_sub_le l (1 : F)
  have h4 := logHeight₁_add_le (1 : F) 1
  rw [logHeight₁_one] at h3 h4
  rw [one_add_one_eq_two] at h4
  rw [totalWeight_eq_finrank] at h3 h4
  have w360717 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [w360717]
  linarith

theorem w478976 (w553929 : w037853) (w190810 : w137240) : w468040 := by
  intro F _ _ _ l w308160 w239942 C _
  have hn : 0 < v121985 l C := v456744 l C
  have w143865 : (v121985 l C : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hN1 : (1 : ℝ) ≤ (v121985 l C : ℝ) := Nat.one_le_cast.mpr hn
  set y : Fin 5 → F := ![l, 1, P l C, Q l C, R l C] with hy
  set c : ℝ := 400000 * (v121985 l C : ℝ) ^ 6 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (v121985 l C : ℝ) ^ 6 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have hfin : ∀ (v : FinitePlace F) (i : Fin 5),
      v (y i) ≤ max 1 (v l) ^ 3 * ((v ((6 * v121985 l C : ℕ) : F))⁻¹) ^ 9 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    have hcast : ((6 * v121985 l C : ℕ) : F) = 6 * (v121985 l C : F) := by push_cast; ring
    rw [hcast]
    set ι := (v (6 * (v121985 l C : F)))⁻¹ with hι
    have hpos : 0 < v (6 * (v121985 l C : F)) :=
      FinitePlace.pos_iff.mpr (mul_ne_zero (by norm_num) w143865)
    have hnpos : 0 < v (v121985 l C : F) := FinitePlace.pos_iff.mpr w143865
    have w543890 : 0 < v (3 * (v121985 l C : F)) :=
      FinitePlace.pos_iff.mpr (mul_ne_zero (by norm_num) w143865)
    have w637900 : 1 ≤ ι := by
      rw [hι, one_le_inv₀ hpos]
      have := w654919 v (6 * v121985 l C)
      push_cast at this
      exact this
    have w211758 : v (6 * (v121985 l C : F)) ≤ v (3 * (v121985 l C : F)) := by
      rw [show (6 : F) * (v121985 l C : F) = 2 * (3 * (v121985 l C : F)) by ring, map_mul]
      have := w654919 v 2
      push_cast at this
      nlinarith [v.val.nonneg (3 * (v121985 l C : F))]
    have w053024 : v (6 * (v121985 l C : F)) ≤ v (v121985 l C : F) := by
      rw [map_mul]
      have := w654919 v 6
      push_cast at this
      nlinarith [v.val.nonneg (v121985 l C : F)]
    have w492195 : v ((3 * (v121985 l C : F))⁻¹) ≤ ι := by
      rw [map_inv₀, hι]; exact inv_anti₀ hpos w211758
    have w223888 : v ((6 * (v121985 l C : F))⁻¹) ≤ ι := by rw [map_inv₀]
    have w893269 : (v (v121985 l C : F))⁻¹ ≤ ι := by rw [hι]; exact inv_anti₀ hpos w053024
    have hx : ∀ T ∈ w571884 l C, v (w972207 T) ≤ m * ι ^ 2 := by
      intro T hT
      have h := w006674 w553929 v w308160 w239942 hn (w428246 l C hT.1) hT.2
      have h2 : v (w972207 T) ≤ m * ((v (v121985 l C : F))⁻¹) ^ 2 := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact h
      exact h2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) w893269 2) (by positivity))
    have hX : 1 ≤ m * ι ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ w637900)
    obtain ⟨hP, hQ, hR⟩ := w115044 v.val (fun x y => v.add_le x y) (w654919 v) l C (m * ι ^ 2) ι
      hX w637900 (hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w637900))) hx w492195 w223888 w143865
    have mon : ∀ a b : ℕ, a ≤ 3 → b ≤ 9 → m ^ a * ι ^ b ≤ m ^ 3 * ι ^ 9 := fun a b ha hb =>
      mul_le_mul (pow_le_pow_right₀ hm1 ha) (pow_le_pow_right₀ w637900 hb) (by positivity)
        (by positivity)
    fin_cases i
    · show v l ≤ _
      exact (show v l ≤ m ^ 1 * ι ^ 0 by simpa using hlm).trans (mon 1 0 (by norm_num) (by norm_num))
    · show v (1 : F) ≤ _
      simpa using mon 0 0 (by norm_num) (by norm_num)
    · show v (P l C) ≤ _
      exact (show v (P l C) ≤ m ^ 1 * ι ^ 3 by
        refine hP.trans_eq ?_; ring).trans (mon 1 3 (by norm_num) (by norm_num))
    · show v (Q l C) ≤ _
      exact (show v (Q l C) ≤ m ^ 2 * ι ^ 6 by
        refine hQ.trans_eq ?_; ring).trans (mon 2 6 (by norm_num) (by norm_num))
    · show v (R l C) ≤ _
      exact (show v (R l C) ≤ m ^ 3 * ι ^ 9 by
        refine hR.trans_eq ?_; ring)
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 5), v (y i) ≤ c * max 1 (v l) ^ 3 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set N : ℝ := (v121985 l C : ℝ) with hN
    set X : ℝ := 15 * N ^ 2 * m with w660390
    have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [w660390]; nlinarith
    have hx : ∀ T ∈ w571884 l C, v (w972207 T) ≤ X := fun T hT =>
      w001207 w190810 v w308160 w239942 hn (w428246 l C hT.1) hT.2
    obtain ⟨hP, hQ, hR⟩ := w069918 v.val (fun k => InfinitePlace.map_natCast v k) l C X hX
      (hlm.trans (by rw [w660390]; nlinarith)) hx w143865
    have w579747 : ∀ e : ℕ, e ≤ 6 → N ^ e ≤ N ^ 6 := fun e he => pow_le_pow_right₀ hN1 he
    have w078760 : ∀ e : ℕ, e ≤ 3 → m ^ e ≤ m ^ 3 := fun e he => pow_le_pow_right₀ hm1 he
    have w672386 : ∀ (K : ℝ) (a b : ℕ), 0 ≤ K → K ≤ 400000 → a ≤ 6 → b ≤ 3 →
        K * N ^ a * m ^ b ≤ c * m ^ 3 := by
      intro K a b hK0 hK hab w917417
      rw [hc]
      have h1 := w579747 a hab
      have h2 := w078760 b w917417
      have : 0 ≤ N ^ a := by positivity
      have : 0 ≤ m ^ b := by positivity
      calc K * N ^ a * m ^ b ≤ 400000 * N ^ 6 * m ^ 3 := by gcongr
        _ = _ := rfl
    fin_cases i
    · show v l ≤ _
      exact (show v l ≤ 1 * N ^ 0 * m ^ 1 by simpa using hlm).trans
        (w672386 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (1 : F) ≤ _
      exact (show v (1 : F) ≤ 1 * N ^ 0 * m ^ 0 by simp).trans
        (w672386 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (P l C) ≤ _
      exact (show v (P l C) ≤ 45 * N ^ 2 * m ^ 1 by
        refine hP.trans_eq ?_; rw [w660390]; ring).trans
        (w672386 45 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (Q l C) ≤ _
      exact (show v (Q l C) ≤ 3375 * N ^ 4 * m ^ 2 by
        refine hQ.trans_eq ?_; rw [w660390]; ring).trans
        (w672386 3375 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (R l C) ≤ _
      exact (show v (R l C) ≤ 371250 * N ^ 6 * m ^ 3 by
        refine hR.trans_eq ?_; rw [w660390]; ring).trans
        (w672386 371250 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hG := w733392.G.w008918 F (Fin 5) y l 3 9 (6 * v121985 l C) c (by omega) hc1 hfin hinf
  set u : Fin 6 → F := ![1, 1, a l, 1, 1, 1] with hu
  set w231367 : Fin 6 → F := ![1, l, 1, P l C, Q l C, R l C] with w596092
  have e1 : w966916 l C = u * w231367 := by
    funext i; fin_cases i <;> simp [w966916, hu, w596092]
  have e2 : w231367 = w733392.G.w403893 y ∘ finSuccEquiv 5 := by
    funext i; fin_cases i <;> simp [w596092, hy, w733392.G.w403893, finSuccEquiv] <;> rfl
  have w694113 : u = ![a l, 1] ∘ (![1, 1, 0, 1, 1, 1] : Fin 6 → Fin 2) := by
    funext i; fin_cases i <;> rfl
  have hsplit : logHeight (w966916 l C) ≤ logHeight₁ (a l) + logHeight (w733392.G.w403893 y) := by
    rw [e1]
    refine (logHeight_mul_le u w231367).trans (add_le_add ?_ (le_of_eq ?_))
    · rw [w694113, logHeight₁_eq_logHeight]
      exact logHeight_comp_le _ _
    · rw [e2, logHeight_comp_equiv]
  have hA := w435009 l
  have hb1 := w733392.G.w373690 F l
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have w579870 : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hL : Real.log 4 + Real.log c ≤ 16 * Real.log (6 * (v121985 l C : ℝ)) := by
    rw [← Real.log_mul (by norm_num) (by positivity), hc, ← mul_assoc]
    exact w155355 (v121985 l C) hn _ (by norm_num) (by norm_num) 6 (by norm_num)
  have hcast : (((6 * v121985 l C : ℕ) : ℝ)) = 6 * (v121985 l C : ℝ) := by push_cast; ring
  rw [hcast] at hG
  rw [div_le_iff₀ w579870]
  have hm := mul_le_mul_of_nonneg_left hL w579870.le
  rw [hb1] at hA hG
  push_cast at hG
  nlinarith [hsplit, hA, hG, hm]

end w141603

def w708639 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [CharZero w131897] [DecidableEq w131897] (l : w131897) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C], v994369 l hl ∉ C →
      w868153 l C = (v121985 l C : w131897) * l +
        ∑ᶠ T ∈ w571884 l C, (2 * v150566 l * w972207 (T + v994369 l hl) + 3 * w972207 (T + v994369 l hl) ^ 2)

section w672983

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

lemma w489355 (l : F) (hl : l ≠ 0) : v994369 l hl + v994369 l hl = 0 := by
  unfold v994369
  exact Point.add_of_Y_eq rfl (by simp [WeierstrassCurve.Affine.negY, w651222])

theorem w984080 (w553929 : w037853) (w190810 : w137240) (w312752 : w708639) : w474257 := by
  intro F _ _ _ l hl w239942 C _ he0
  have hn : 0 < v121985 l C := v456744 l C
  have w143865 : (v121985 l C : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hN1 : (1 : ℝ) ≤ (v121985 l C : ℝ) := Nat.one_le_cast.mpr hn
  have w004449 := w489355 l hl
  have w458407 : -v994369 l hl = v994369 l hl := neg_eq_of_add_eq_zero_right w004449
  have hS : ∀ T ∈ w571884 l C, (2 * v121985 l C) • (T + v994369 l hl) = 0 ∧ T + v994369 l hl ≠ 0 := by
    intro T hT
    refine ⟨?_, ?_⟩
    · rw [nsmul_add, mul_nsmul' T, w428246 l C hT.1, nsmul_zero, zero_add, mul_nsmul,
        two_nsmul, w004449, nsmul_zero]
    · intro h
      apply he0
      have h2 := eq_neg_of_add_eq_zero_left h
      rw [w458407] at h2
      rw [← h2]
      exact hT.1
  have h2n : 0 < 2 * v121985 l C := by omega
  have w152636 := w312752 F l hl w239942 C he0
  set y : Fin 1 → F := ![w868153 l C] with hy
  set c : ℝ := 28800 * (v121985 l C : ℝ) ^ 5 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (v121985 l C : ℝ) ^ 5 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have hfin : ∀ (v : FinitePlace F) (i : Fin 1),
      v (y i) ≤ max 1 (v l) ^ 2 * ((v ((2 * v121985 l C : ℕ) : F))⁻¹) ^ 4 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set ι := (v ((2 * v121985 l C : ℕ) : F))⁻¹ with hι
    have hpos : 0 < v ((2 * v121985 l C : ℕ) : F) :=
      FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr h2n.ne')
    have w637900 : 1 ≤ ι := by
      rw [hι, one_le_inv₀ hpos]
      exact w654919 v _
    have w966046 : 0 ≤ m * ι ^ 2 := by positivity
    have hX : 1 ≤ m * ι ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ w637900)
    have hX2 : m * ι ^ 2 ≤ (m * ι ^ 2) ^ 2 := by nlinarith
    have w764872 : v l ≤ m * ι ^ 2 := hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w637900))
    have hx : ∀ T ∈ w571884 l C, v (w972207 (T + v994369 l hl)) ≤ m * ι ^ 2 := by
      intro T hT
      have h := w006674 w553929 v hl w239942 h2n (hS T hT).1 (hS T hT).2
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h
    have hna : ∀ x y : F, v.val (x + y) ≤ max (v.val x) (v.val y) := fun x y => v.add_le x y
    have w247127 : v.val 1 ≤ m * ι ^ 2 := by rw [map_one]; exact hX
    have w158765 : v.val (v150566 l) ≤ m * ι ^ 2 := by
      unfold v150566
      rw [AbsoluteValue.map_neg]
      exact w991294 v.val hna w247127 w764872
    fin_cases i
    show v (w868153 l C) ≤ _
    rw [w152636]
    refine (w991294 v.val hna (w737829 v.val (w654919 v) _ (w764872.trans hX2))
      (w201258 v.val hna (w713356 l C) _ _ (by positivity) ?_)).trans_eq (by ring)
    intro T hT
    exact w991294 v.val hna ((w695997 v.val (w591241 v.val (w654919 v) 2 w158765) (hx T hT)
      w966046).trans_eq (by ring)) (w591241 v.val (w654919 v) 3 (w823450 v.val (hx T hT) 2))
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 1), v (y i) ≤ c * max 1 (v l) ^ 2 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set N : ℝ := (v121985 l C : ℝ) with hN
    set X : ℝ := 60 * N ^ 2 * m with w660390
    have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [w660390]; nlinarith
    have w966046 : 0 ≤ X := by linarith
    have w764872 : v l ≤ X := hlm.trans (by rw [w660390]; nlinarith)
    have hx : ∀ T ∈ w571884 l C, v (w972207 (T + v994369 l hl)) ≤ X := by
      intro T hT
      have h := w001207 w190810 v hl w239942 h2n (hS T hT).1 (hS T hT).2
      rw [w660390, hN]
      push_cast at h
      linarith
    have w083233 : ∀ k : ℕ, v.val (k : F) = k := fun k => InfinitePlace.map_natCast v k
    have w158765 : v.val (v150566 l) ≤ 2 * X := by
      unfold v150566
      rw [AbsoluteValue.map_neg]
      have := v.val.add_le 1 l
      rw [map_one] at this
      have : v.val l ≤ X := w764872
      linarith
    have w220495 : ∀ T ∈ w571884 l C,
        v.val (2 * v150566 l * w972207 (T + v994369 l hl) + 3 * w972207 (T + v994369 l hl) ^ 2) ≤ 7 * X ^ 2 := by
      intro T hT
      have e := v.val.add_le (2 * v150566 l * w972207 (T + v994369 l hl)) (3 * w972207 (T + v994369 l hl) ^ 2)
      rw [map_mul, w142949 v.val w083233 2, w142949 v.val w083233 3, map_pow] at e
      have w254762 : v.val (w972207 (T + v994369 l hl)) ≤ X := hx T hT
      have p1 : v.val (w972207 (T + v994369 l hl)) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (v.val.nonneg _) w254762 2
      have p2 : v.val (v150566 l) * v.val (w972207 (T + v994369 l hl)) ≤ 2 * X * X :=
        mul_le_mul w158765 w254762 (v.val.nonneg _) (by positivity)
      nlinarith
    have hcard : ((w571884 l C).ncard : ℝ) ≤ N := by rw [hN]; exact_mod_cast w998435 l C
    have hsum := (w097342 v.val (w713356 l C) _ _ w220495).trans
      (mul_le_mul_of_nonneg_right hcard (by positivity))
    fin_cases i
    show v (w868153 l C) ≤ _
    rw [w152636]
    have e := v.val.add_le ((v121985 l C : F) * l)
      (∑ᶠ T ∈ w571884 l C, (2 * v150566 l * w972207 (T + v994369 l hl) + 3 * w972207 (T + v994369 l hl) ^ 2))
    rw [map_mul, w083233] at e
    have p1 : N * v.val l ≤ N * X := mul_le_mul_of_nonneg_left w764872 (by positivity)
    have p2 : N * X ≤ N * X ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have w042049 : 8 * N * X ^ 2 = c * m ^ 2 := by rw [w660390, hc]; ring
    show v.val _ ≤ _
    nlinarith
  have hG := w733392.G.w008918 F (Fin 1) y l 2 4 (2 * v121985 l C) c (by omega) hc1 hfin hinf
  have h1 : logHeight₁ (w868153 l C) ≤ logHeight (w733392.G.w403893 y) := by
    rw [logHeight₁_eq_logHeight]
    have : ![w868153 l C, 1] = w733392.G.w403893 y ∘ (![some 0, none] : Fin 2 → Option (Fin 1)) := by
      funext i; fin_cases i <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  have hbg := w733392.G.w373690 F (w868153 l C)
  have hbl := w733392.G.w373690 F l
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have w579870 : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hL : Real.log c ≤ 16 * Real.log (2 * (v121985 l C : ℝ)) := by
    rw [hc]
    exact w561121 (v121985 l C) hn _ (by norm_num) (by norm_num) 5 (by norm_num)
  have hcast : (((2 * v121985 l C : ℕ) : ℝ)) = 2 * (v121985 l C : ℝ) := by push_cast; ring
  rw [hcast, hbl] at hG
  rw [hbg] at h1
  push_cast at hG
  have hm := mul_le_mul_of_nonneg_left hL w579870.le
  apply le_of_mul_le_mul_left _ w579870
  nlinarith [h1, hG, hm]

end w672983

end

end w733392.V.w209449

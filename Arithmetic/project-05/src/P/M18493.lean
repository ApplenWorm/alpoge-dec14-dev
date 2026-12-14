module

public import P.M02841

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open Fintype (card)
noncomputable section

section
variable {S A B J C C' : Type} [Fintype S] [Fintype A] [Fintype B] [Fintype J]

def w014297 (c : S → C) (v : S → w654877) (n : A → C) (v' : A → w654877) : Prop :=
  ∀ k, ∑ s, v777704 (c s = k) * v s = ∑ a, v777704 (n a = k) * v' a

namespace w014297
variable {c : S → C} {v : S → w654877} {n : A → C} {v' : A → w654877}

private lemma w793750 (G : C → w654877) {T : Finset C} (hT : ∀ s, c s ∈ T) :
    ∑ s, G (c s) * v s = ∑ k ∈ T, G k * ∑ s, v777704 (c s = k) * v s := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem (c s) (hT s) fun k _ hk => by rw [w689352 hk.symm, zero_mul, mul_zero], w147641 rfl,
    one_mul]

lemma v668546 (h : w014297 c v n v') (G : C → w654877) : ∑ s, G (c s) * v s = ∑ a, G (n a) * v' a := by
  rw [w793750 G (T := univ.image c ∪ univ.image n) (by simp),
    w793750 G (T := univ.image c ∪ univ.image n) (by simp)]
  exact sum_congr rfl fun k _ => by rw [h k]

lemma v361912 {S : J → Type} [∀ j, Fintype (S j)] {c : ∀ j, S j → C} {v : ∀ j, S j → w654877} {n : J → A → C}
    {v' : J → A → w654877} (h : ∀ j, w014297 (c j) (v j) (n j) (v' j)) :
    w014297 (fun (s : ∀ j, S j) j => c j (s j)) (fun s => ∏ j, v j (s j)) (fun (a : J → A) j => n j (a j))
      fun a => ∏ j, v' j (a j) := by
  intro k
  simp only [funext_iff, ← w781523, ← prod_mul_distrib]
  rw [w763400 fun j s => v777704 (c j s = k j) * v j s, w763400 fun j a => v777704 (n j a = k j) * v' j a]
  exact prod_congr rfl fun j _ => h j (k j)
end w014297
end

def w869110 {U : Type} [Fintype U] (st : U → w599270) (c : Bool) : ℕ := #{v | st v = some c}

def w644181 (D i : ℕ) (p : w049791) (U : Type) [Fintype U] (m : ℕ) {A : Type} [Fintype A] (w : w654877) (w' : A → w654877)
    (n : A → Bool → ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (L : Y → w654877) (I : Y → U → Prop) (g : Y → U → w599270 → w654877),
    (∀ y, w988864 0 i (L y)) ∧ ∑ y, w225675 D (L y) ≤ 2 ^ m ∧ (∀ y v, w279396 D i p (I y v) (g y v)) ∧
    w = ∑ y, L y * ∏ v, v777704 (I y v) ∧
    ∀ G : (Bool → ℕ) → w654877, ∑ y, L y * ∑ st : U → w599270, G (w869110 st) * ∏ v, g y v (st v) = ∑ a, G (n a) * w' a

section
variable {U U' J Y : Type} [Fintype U] [Fintype U'] [Fintype J] [Fintype Y]
lemma w238592 (e : U' ≃ U) (st : U → w599270) : w869110 (fun v => st (e v)) = w869110 st := by
  funext c
  simp only [w869110, card_filter]
  exact e.sum_comp fun v => if st v = some c then 1 else 0
lemma w146721 (st : U → w599270) : w869110 (Sum.elim st fun _ : U' => none) = w869110 st := by
  funext c
  simp only [w869110, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false,
    sum_const_zero, add_zero]
  rfl
lemma w966745 (st : J × U → w599270) : w869110 st = ∑ j, w869110 fun v => st (j, v) := by
  funext c
  simp only [w869110, card_filter, Fintype.sum_prod_type, Finset.sum_apply]

lemma w853694 (L : Y → w654877) (g : Y → U → w599270 → w654877) (G : (Bool → ℕ) → w654877) :
    ∑ y, L y * ∑ st : U → w599270, G (w869110 st) * ∏ v, g y v (st v) =
      ∑ t : Y × (U → w599270), G (w869110 t.2) * (L t.1 * ∏ v, g t.1 v (t.2 v)) := by
  simp only [Fintype.sum_prod_type, mul_sum, mul_left_comm]
end

namespace w644181
variable {D i u m m' : ℕ} {p : w049791} {U U' A B J : Type} [Fintype U] [Fintype U'] [Fintype A] [Fintype B]
  [Fintype J] {w : w654877} {w' : A → w654877} {n : A → Bool → ℕ}

lemma rename (h : w644181 D i p U m w w' n) (e : U' ≃ U) : w644181 D i p U' m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y v => I y (e v), fun y v => g y (e v), hL, hn, fun y v => hg y (e v), ?_, fun G => ?_⟩
  · rw [hw]
    exact sum_congr rfl fun y _ => by rw [e.prod_comp fun v => v777704 (I y v)]
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ (Fintype.sum_equiv (e.arrowCongr (.refl _)) _ _ fun st => ?_)
    rw [← w238592 e, ← e.prod_comp]
    simp

lemma v758983 (h : w644181 D i p U m w w' n) (U' : Type) [Fintype U'] : w644181 D i p (U ⊕ U') m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y => Sum.elim (I y) fun _ => True, fun y => Sum.elim (g y) fun _ s => v777704 (s = none), hL, hn,
    ?_, ?_, fun G => ?_⟩
  · rintro y (v | v)
    exacts [hg y v, w279396.v125779 p]
  · simpa [Fintype.prod_sum_type] using hw
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ ?_
    rw [w968454]
    refine sum_congr rfl fun st _ => ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, w781523, ← funext_iff, ← mul_assoc,
      mul_comm _ (v777704 _)]
    simp only [mul_assoc]
    rw [w967944 (fun _ => none) fun st' : U' → w599270 => G (w869110 (Sum.elim st st')) * ∏ v, g y v (st v),
      w146721]

lemma fin (h : w644181 D i p U m w w' n) (hu : card U ≤ u) : w644181 D i p (Fin u) m w w' n :=
  (h.v758983 (Fin (u - card U))).rename (Fintype.equivOfCardEq (by simp; omega))

lemma v227210 {w : J → w654877} {w' : J → A → w654877} {n : J → A → Bool → ℕ} (h : ∀ j, w644181 D i p U m (w j) (w' j) (n j)) :
    w644181 D i p (J × U) (card J * m) (∏ j, w j) (fun a : J → A => ∏ j, w' j (a j)) fun a => ∑ j, n j (a j) := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨∀ j, Y j, inferInstance, fun y => ∏ j, L j (y j), fun y v => I v.1 (y v.1) v.2,
    fun y v => g v.1 (y v.1) v.2, fun y => w988864.v227210 fun j _ => hL j _, ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y : ∀ j, Y j, ∏ j, w225675 D (L j (y j)) := sum_le_sum fun y _ => w493967 _ _
      _ = ∏ j, ∑ y, w225675 D (L j y) := w763400 fun j y => w225675 D (L j y)
      _ ≤ ∏ _j : J, (2 : ℝ) ^ m := prod_le_prod₀ (fun j _ => sum_nonneg fun y _ => w603083 _ _) fun j _ => hn j
      _ = _ := by rw [prod_const, card_univ, ← pow_mul, mul_comm]
  · simp only [hw, ← w763400, prod_mul_distrib, Fintype.prod_prod_type]
  · have w134979 j : w014297 (fun t : Y j × (U → w599270) => w869110 t.2) (fun t => L j t.1 * ∏ v, g j t.1 v (t.2 v))
        (n j) (w' j) :=
      fun k => (w853694 (L j) (g j) fun c => v777704 (c = k)).symm.trans (hG j fun c => v777704 (c = k))
    rw [← (w014297.v361912 w134979).v668546 fun k => G (∑ j, k j), w853694]
    refine Fintype.sum_equiv ⟨fun t j => (t.1 j, fun v => t.2 (j, v)),
      fun t => (fun j => (t j).1, fun v => (t v.1).2 v.2), fun _ => rfl, fun _ => rfl⟩ _ _ fun t => ?_
    simp only [Equiv.coe_fn_mk, w966745 t.2, Fintype.prod_prod_type, prod_mul_distrib]

lemma v586620 {w : B → w654877} {w' : B → A → w654877} {n : B → A → Bool → ℕ} (h : ∀ b, w644181 D i p U m (w b) (w' b) (n b))
    (M : B → w654877) (he : ∀ b, w988864 0 i (M b)) (hM : ∑ b, w225675 D (M b) ≤ 2 ^ m') :
    w644181 D i p U (m' + m) (∑ b, M b * w b) (fun a : B × A => M a.1 * w' a.1 a.2) fun a => n a.1 a.2 := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨Σ b, Y b, inferInstance, fun y => M y.1 * L y.1 y.2, fun y => I y.1 y.2, fun y => g y.1 y.2,
    fun y => (he _).mul (hL _ _), ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y : Σ b, Y b, w225675 D (M y.1) * w225675 D (L y.1 y.2) := sum_le_sum fun y _ => w162205
      _ = ∑ b, w225675 D (M b) * ∑ y, w225675 D (L b y) := by simp only [Fintype.sum_sigma, mul_sum]
      _ ≤ ∑ b, w225675 D (M b) * 2 ^ m := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hn b) (w603083 _ _)
      _ ≤ _ := by
          rw [← sum_mul, pow_add]
          exact mul_le_mul_of_nonneg_right hM (by positivity)
  · simp only [hw, Fintype.sum_sigma, mul_sum, mul_assoc]
  · simp only [Fintype.sum_sigma, Fintype.sum_prod_type, mul_assoc, mul_left_comm _ (M _), ← mul_sum, hG]
end w644181

end
end w357961.v810778

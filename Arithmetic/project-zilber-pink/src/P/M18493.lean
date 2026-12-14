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
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem (c s) (hT s)]
  · rw [w147641 rfl, one_mul]
  · intro k _ hk
    rw [w689352 (Ne.symm hk), zero_mul, mul_zero]

lemma v668546 (h : w014297 c v n v') (G : C → w654877) : ∑ s, G (c s) * v s = ∑ a, G (n a) * v' a := by
  rw [w793750 G (T := univ.image c ∪ univ.image n) fun s => mem_union_left _ (mem_image_of_mem _ (mem_univ _)),
    w793750 (c := n) (v := v') G fun a => mem_union_right _ (mem_image_of_mem _ (mem_univ _))]
  exact sum_congr rfl fun k _ => by rw [h k]

lemma v361912 {S : J → Type} [∀ j, Fintype (S j)] {c : ∀ j, S j → C} {v : ∀ j, S j → w654877} {n : J → A → C}
    {v' : J → A → w654877} (h : ∀ j, w014297 (c j) (v j) (n j) (v' j)) :
    w014297 (fun (s : ∀ j, S j) j => c j (s j)) (fun s => ∏ j, v j (s j)) (fun (a : J → A) j => n j (a j))
      fun a => ∏ j, v' j (a j) := by
  intro k
  have e1 : ∀ s : ∀ j, S j, (v777704 ((fun j => c j (s j)) = k) : w654877) * ∏ j, v j (s j) =
      ∏ j, v777704 (c j (s j) = k j) * v j (s j) := fun s => by
    rw [prod_mul_distrib, w781523, w279204 funext_iff]
  have e2 : ∀ a : J → A, (v777704 ((fun j => n j (a j)) = k) : w654877) * ∏ j, v' j (a j) =
      ∏ j, v777704 (n j (a j) = k j) * v' j (a j) := fun a => by
    rw [prod_mul_distrib, w781523, w279204 funext_iff]
  rw [sum_congr rfl fun s _ => e1 s, sum_congr rfl fun a _ => e2 a,
    w763400 (fun j x => (v777704 (c j x = k j) : w654877) * v j x),
    w763400 (X := fun _ => A) (fun j x => (v777704 (n j x = k j) : w654877) * v' j x)]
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
  funext b
  simp only [w869110, card_filter]
  exact e.sum_comp fun v => if st v = some b then 1 else 0
lemma w146721 (st : U → w599270) : w869110 (Sum.elim st fun _ : U' => none) = w869110 st := by
  funext b
  simp only [w869110, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte,
    sum_const_zero, add_zero]
  exact sum_congr rfl fun a _ => by congr
lemma w966745 (st : J × U → w599270) : w869110 st = ∑ j, w869110 fun v => st (j, v) := by
  funext b
  simp only [w869110, card_filter, Finset.sum_apply, Fintype.sum_prod_type]

lemma w853694 (L : Y → w654877) (g : Y → U → w599270 → w654877) (G : (Bool → ℕ) → w654877) :
    ∑ y, L y * ∑ st : U → w599270, G (w869110 st) * ∏ v, g y v (st v) =
      ∑ t : Y × (U → w599270), G (w869110 t.2) * (L t.1 * ∏ v, g t.1 v (t.2 v)) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun y _ => by rw [mul_sum]; exact sum_congr rfl fun st _ => mul_left_comm _ _ _
end

namespace w644181
variable {D i u m m' : ℕ} {p : w049791} {U U' A B J : Type} [Fintype U] [Fintype U'] [Fintype A] [Fintype B]
  [Fintype J] {w : w654877} {w' : A → w654877} {n : A → Bool → ℕ}

lemma rename (h : w644181 D i p U m w w' n) (e : U' ≃ U) : w644181 D i p U' m w w' n := by
  obtain ⟨Y, _, L, I, g, hL, hN, hT, hw, hG⟩ := h
  refine ⟨Y, inferInstance, L, fun y v => I y (e v), fun y v => g y (e v), hL, hN, fun y v => hT y (e v), ?_, ?_⟩
  · rw [hw]
    exact sum_congr rfl fun y _ => by rw [e.prod_comp fun v => (v777704 (I y v) : w654877)]
  · intro G
    rw [← hG G]
    refine sum_congr rfl fun y _ => congrArg (L y * ·) ?_
    refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl w599270)) _ _ fun st => ?_
    show _ = G (w869110 fun v => st (e.symm v)) * ∏ v, g y v (st (e.symm v))
    rw [w238592 e.symm st, ← e.prod_comp fun v => g y v (st (e.symm v))]
    simp

lemma v758983 (h : w644181 D i p U m w w' n) (U' : Type) [Fintype U'] : w644181 D i p (U ⊕ U') m w w' n := by
  obtain ⟨Y, _, L, I, g, hL, hN, hT, hw, hG⟩ := h
  refine ⟨Y, inferInstance, L, fun y => Sum.elim (I y) fun _ => True,
    fun y => Sum.elim (g y) fun _ s => v777704 (s = none), hL, hN, fun y v => ?_, ?_, ?_⟩
  · cases v with
    | inl u => exact hT y u
    | inr _ => exact w279396.v125779 p
  · rw [hw]
    refine sum_congr rfl fun y _ => ?_
    rw [Fintype.prod_sum_type]
    simp
  · intro G
    rw [← hG G]
    refine sum_congr rfl fun y _ => congrArg (L y * ·) ?_
    rw [w968454]
    refine sum_congr rfl fun s _ => ?_
    have key : ∀ t : U' → w599270,
        G (w869110 (Sum.elim s t)) * ∏ v, Sum.elim (g y) (fun _ (x : w599270) => (v777704 (x = none) : w654877)) v (Sum.elim s t v)
          = v777704 (t = fun _ => none) * (G (w869110 (Sum.elim s t)) * ∏ u, g y u (s u)) := fun t => by
      rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [w781523, w279204 (p := ∀ x, t x = none) (q := t = fun _ => none)
        ⟨fun h => funext h, fun h x => by rw [h]⟩]
      ring
    refine (sum_congr rfl fun t _ => key t).trans ?_
    rw [w967944, w146721]

lemma fin (h : w644181 D i p U m w w' n) (hu : card U ≤ u) : w644181 D i p (Fin u) m w w' n := by
  exact (h.v758983 (Fin (u - card U))).rename
    (Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_sum]; omega))

lemma v227210 {w : J → w654877} {w' : J → A → w654877} {n : J → A → Bool → ℕ} (h : ∀ j, w644181 D i p U m (w j) (w' j) (n j)) :
    w644181 D i p (J × U) (card J * m) (∏ j, w j) (fun a : J → A => ∏ j, w' j (a j)) fun a => ∑ j, n j (a j) := by
  choose Y hY L I g hL hN hT hw hG using h
  let _ : ∀ j, Fintype (Y j) := hY
  refine ⟨∀ j, Y j, inferInstance, fun y => ∏ j, L j (y j), fun y v => I v.1 (y v.1) v.2,
    fun y v => g v.1 (y v.1) v.2, fun y => w988864.v227210 fun j _ => hL j (y j), ?_, fun y v => hT v.1 (y v.1) v.2, ?_, ?_⟩
  · calc ∑ y : (∀ j, Y j), w225675 D (∏ j, L j (y j)) ≤ ∑ y : (∀ j, Y j), ∏ j, w225675 D (L j (y j)) :=
          sum_le_sum fun y _ => w493967 _ _
      _ = ∏ j, ∑ y, w225675 D (L j y) := w763400 fun j y => w225675 D (L j y)
      _ ≤ ∏ _j : J, (2 : ℝ) ^ m := prod_le_prod₀ (fun j _ => sum_nonneg fun y _ => w603083 _ _) fun j _ => hN j
      _ = 2 ^ (card J * m) := by rw [prod_const, card_univ, ← pow_mul, mul_comm m]
  · rw [prod_congr rfl fun j _ => hw j, ← w763400 fun j y => L j y * ∏ v, (v777704 (I j y v) : w654877)]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, Fintype.prod_prod_type]
  · intro G
    have ht : ∀ j, w014297 (fun t : Y j × (U → w599270) => w869110 t.2) (fun t => L j t.1 * ∏ u, g j t.1 u (t.2 u))
        (n j) (w' j) := fun j k => by
      have hk := hG j fun x => v777704 (x = k)
      rw [w853694 (L j) (g j) fun x => v777704 (x = k)] at hk
      exact hk
    have w503105 := (w014297.v361912 ht).v668546 fun f => G (∑ j, f j)
    let e : (∀ j, Y j × (U → w599270)) ≃ (∀ j, Y j) × (J × U → w599270) :=
      { toFun := fun s => (fun j => (s j).1, fun v => (s v.1).2 v.2)
        invFun := fun t j => (t.1 j, fun u => t.2 (j, u))
        left_inv := fun s => rfl
        right_inv := fun t => rfl }
    rw [w853694]
    refine (Fintype.sum_equiv e _ _ fun s => ?_).symm.trans w503105
    show _ = G (w869110 fun v : J × U => (s v.1).2 v.2) *
      ((∏ j, L j (s j).1) * ∏ v : J × U, g v.1 (s v.1).1 v.2 ((s v.1).2 v.2))
    rw [w966745, prod_mul_distrib, Fintype.prod_prod_type]

lemma v586620 {w : B → w654877} {w' : B → A → w654877} {n : B → A → Bool → ℕ} (h : ∀ b, w644181 D i p U m (w b) (w' b) (n b))
    (M : B → w654877) (he : ∀ b, w988864 0 i (M b)) (hM : ∑ b, w225675 D (M b) ≤ 2 ^ m') :
    w644181 D i p U (m' + m) (∑ b, M b * w b) (fun a : B × A => M a.1 * w' a.1 a.2) fun a => n a.1 a.2 := by
  choose Y hY L I g hL hN hT hw hG using h
  let _ : ∀ b, Fintype (Y b) := hY
  refine ⟨Σ b, Y b, inferInstance, fun x => M x.1 * L x.1 x.2, fun x => I x.1 x.2, fun x => g x.1 x.2,
    fun x => (he x.1).mul (hL x.1 x.2), ?_, fun x => hT x.1 x.2, ?_, ?_⟩
  · calc ∑ x : (Σ b, Y b), w225675 D (M x.1 * L x.1 x.2) ≤ ∑ x : (Σ b, Y b), w225675 D (M x.1) * w225675 D (L x.1 x.2) :=
          sum_le_sum fun x _ => w162205
      _ = ∑ b, w225675 D (M b) * ∑ y, w225675 D (L b y) := by rw [Fintype.sum_sigma]; simp_rw [mul_sum]
      _ ≤ ∑ b, w225675 D (M b) * 2 ^ m := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hN b) (w603083 _ _)
      _ = (∑ b, w225675 D (M b)) * 2 ^ m := (sum_mul ..).symm
      _ ≤ 2 ^ m' * 2 ^ m := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 2 ^ (m' + m) := (pow_add ..).symm
  · rw [Fintype.sum_sigma]
    refine sum_congr rfl fun b _ => ?_
    rw [hw b, mul_sum]
    simp only [mul_assoc]
  · intro G
    rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    calc ∑ y, M b * L b y * ∑ st : U → w599270, G (w869110 st) * ∏ v, g b y v (st v)
        = M b * ∑ y, L b y * ∑ st : U → w599270, G (w869110 st) * ∏ v, g b y v (st v) := by
          rw [mul_sum]; simp only [mul_assoc]
      _ = ∑ a, G (n b a) * (M b * w' b a) := by
          rw [hG b G, mul_sum]; exact sum_congr rfl fun a _ => mul_left_comm _ _ _
end w644181

end
end w357961.v810778

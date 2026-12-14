module

public import P.M61141

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace w260015
variable {D X Λ C w435135 W : Type} {z : ℕ} (π : D → Equiv.Perm X) (cl : D → Bool → Fin z → Λ)
  (m : D → X → ℕ)
  (st : X → Λ → Option (Option w435135)) (op : X → C → (Λ → W) → w654877)

def w613618 (k : D) (b : Bool) : Equiv.Perm X := cond b (π k)⁻¹ 1
lemma w723230 (k : D) (b : Bool) (o : X) : w613618 π k b (w855738 π k b o) = o := by
  cases b <;> simp [w613618, w855738]
lemma w153916 (k : D) (b : Bool) (v : X) : w855738 π k b (w613618 π k b v) = v := by
  cases b <;> simp [w613618, w855738]

def w356679 (w435135 : Type) (v : X) (i : D × Bool × Fin z) (t : ℕ) :
    Option (Option (w435135 ⊕ (D × X × Fin z) × Bool)) :=
  if i.2.2 < t then some (some (.inr ((i.1, w613618 π i.1 i.2.1 v, i.2.2), i.2.1))) else none
def w769869 (W : Type) (i : D × Bool × Fin z) (t : ℕ) : (Λ ⊕ D × Bool × Fin z → W) → w654877 :=
  if i.2.2 < t then fun w => v777704 (w (.inl (cl i.1 i.2.1 i.2.2)) = w (.inr i)) else 1
def w263702 (v : X) : Λ ⊕ D × Bool × Fin z → Option (Option (w435135 ⊕ (D × X × Fin z) × Bool)) :=
  Sum.elim (fun i => (st v i).map (·.map .inl)) fun i => w356679 π w435135 v i (m i.1 (w613618 π i.1 i.2.1 v))
def w676997 (v : X) : C ⊕ D × Bool × Fin z → (Λ ⊕ D × Bool × Fin z → W) → w654877 :=
  Sum.elim (fun j w => op v j fun i => w (.inl i)) fun i => w769869 cl W i (m i.1 (w613618 π i.1 i.2.1 v))

lemma w446122 (v i) (t : D × X × Fin z) (b : Bool) : w263702 π m st v i = some (some (.inr (t, b))) ↔
    t.2.2 < m t.1 t.2.1 ∧ (v, i) = (w855738 π t.1 b t.2.1, .inr (t.1, b, t.2.2)) := by
  obtain ⟨k', o, j'⟩ := t
  rcases i with i | ⟨k, c, j⟩ <;> simp [w263702, w356679]
  constructor
  · rintro ⟨h, ⟨rfl, rfl, rfl⟩, rfl⟩
    simp [w153916, h]
  · rintro ⟨h, rfl, rfl, rfl, rfl⟩
    simp [w723230, h]

lemma w254652 (t : D × X × Fin z) :
    (∀ b v i, w263702 π m st v i ≠ some (some (.inr (t, b)))) ↔ ¬ t.2.2 < m t.1 t.2.1 := by
  simp only [ne_eq, w446122, not_and]
  exact ⟨fun h hp => h true _ _ hp rfl, fun h _ _ _ hp _ => h hp⟩

lemma w776079 (t : D × X × Fin z) :
    (∀ b, ∃! p : X × (Λ ⊕ D × Bool × Fin z), w263702 π m st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, w263702 π m st v i ≠ some (some (.inr (t, b))) := by
  by_cases h : t.2.2 < m t.1 t.2.1 <;> simp [ExistsUnique, w446122, h]

lemma w975831 {o : w435135} (h : ∃! p : X × Λ, st p.1 p.2 = some (some o)) :
    ∃! p : X × (Λ ⊕ D × Bool × Fin z), w263702 π m st p.1 p.2 = some (some (.inl o)) := by
  obtain ⟨⟨v, i⟩, hp, hu⟩ := h
  refine ⟨(v, .inl i), by simp [w263702, hp], ?_⟩
  rintro ⟨v', i' | i'⟩ h' <;> simp [w263702, w356679] at h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu (v', i') h')
  rfl

variable [Fintype D] [Fintype X] [Fintype Λ] [Fintype C]
lemma w611957 :
    ∑ v, o097893 (fun i : D × Bool × Fin z => i.2.2 < m i.1 (w613618 π i.1 i.2.1 v)) ≤
      2 * ∑ k, ∑ o, m k o := by
  simp only [w388438]
  simp only [w831099, Fin.card_filter_val_lt]
  refine (sum_le_sum fun v _ => sum_le_sum fun k _ => sum_le_sum fun b _ =>
    Nat.min_le_right _ _).trans_eq ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm, Fintype.sum_bool, Equiv.sum_comp (w613618 π k true) (m k),
    Equiv.sum_comp (w613618 π k false) (m k), two_mul]

private lemma v107087 {A : Type} [Fintype A] {p : X × (A ⊕ D × Bool × Fin z) → Prop} {q : X → A → Prop}
    (h1 : ∀ v a, p (v, .inl a) → q v a)
    (h2 : ∀ v i, p (v, .inr i) → i.2.2 < m i.1 (w613618 π i.1 i.2.1 v)) :
    o097893 p ≤ ∑ v, o097893 (q v) + 2 * ∑ k, ∑ o, m k o :=
  (w388438 p).trans_le ((sum_le_sum fun v _ => (w795530 _).trans_le
    (add_le_add (w623061 (h1 v)) (w623061 (h2 v)))).trans
      (by rw [sum_add_distrib]; exact Nat.add_le_add_left (w611957 π m) _))

lemma v708517 : o097893 (fun p : X × _ => w263702 (z := z) π m st p.1 p.2 ≠ none) +
    o097893 (fun p : X × _ => w676997 π cl m op p.1 p.2 ≠ 1) ≤
      ∑ v, (o097893 (st v · ≠ none) + o097893 (op v · ≠ 1)) + 4 * ∑ k, ∑ o, m k o := by
  refine le_trans (add_le_add (v107087 π m (q := fun v => (st v · ≠ none)) ?_ ?_)
    (v107087 π m (q := fun v => (op v · ≠ 1)) ?_ ?_)) (by rw [sum_add_distrib]; omega)
  all_goals (intro v a h; contrapose h; simp_all [w263702, w676997, w356679, w769869, funext_iff])

lemma w319125 :
    o097893 (fun p : X × _ => ∃ t, w263702 (z := z) π m st p.1 p.2 = some (some (.inr t))) ≤
    2 * ∑ k, ∑ o, m k o := by
  refine le_trans (v107087 π m (q := fun _ (_ : Λ) => False) ?_ ?_) (by simp)
  all_goals (rintro v a ⟨t, h⟩; by_contra h'; simp_all [w263702, w356679])

variable [Fintype W] [Zero W]
lemma w189907 (x : w435135 → W) (y : D × X × Fin z → W) (v : X) :
    ∑ w, v777704 (∀ i, v795985 (Sum.elim x fun t => y t.1) (w263702 π m st v i) (w i)) *
      ∏ c, w676997 π cl m op v c w =
      ∑ w, v777704 (∀ i, v795985 x (st v i) (w i)) * (∏ c, op v c w) *
        v777704 (∀ k b (j : Fin z), j < m k (w613618 π k b v) → w (cl k b j) = y (k, w613618 π k b v, j)) := by
  simp only [w968454]
  refine sum_congr rfl fun u _ => ?_
  have hS : ∀ u', (∀ i, v795985 (Sum.elim x fun t => y t.1) (w263702 π m st v i) (Sum.elim u u' i)) ↔
      (u' = fun n => if n.2.2 < m n.1 (w613618 π n.1 n.2.1 v) then y (n.1, w613618 π n.1 n.2.1 v, n.2.2)
        else 0) ∧ ∀ i, v795985 x (st v i) (u i) := by
    intro u'
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, w263702, funext_iff]
    rw [and_comm]
    refine and_congr (forall_congr' fun n => ?_) (forall_congr' fun i => ?_)
    · simp only [w356679]
      split_ifs <;> simp [v795985]
    · rcases st v i with _ | _ | o <;> simp [v795985]
  simp only [hS, ← w123454, mul_assoc, w967944, Fintype.prod_sum_type]
  simp only [w676997, Sum.elim_inl, Sum.elim_inr, w769869, ite_apply, Pi.one_apply, ← w781523,
    Fintype.prod_prod_type]
  congr! with k b j
  split_ifs with h <;> simp [h]

lemma w598821 (a : X → Λ → W) :
    ∑ y : D × X × Fin z → W, (v777704 ((∀ t : D × X × Fin z, ¬ t.2.2 < m t.1 t.2.1 → y t = 0) ∧
      ∀ v k b (j : Fin z), j < m k (w613618 π k b v) → a v (cl k b j) = y (k, w613618 π k b v, j)) : w654877) =
      v777704 (∀ k o (j : Fin z), j < m k o →
        a (w855738 π k false o) (cl k false j) = a (w855738 π k true o) (cl k true j)) := by
  refine w828571 (fun y ⟨_, hy⟩ k o j hj => ?_) fun h =>
    ⟨fun t => if t.2.2 < m t.1 t.2.1 then a (w855738 π t.1 false t.2.1) (cl t.1 false t.2.2) else 0,
      ⟨fun t ht => if_neg ht, fun v k b j hj => ?_⟩, fun y' ⟨h0, hy'⟩ => funext fun ⟨k, o, j⟩ => ?_⟩
  · rw [hy _ k false j, hy _ k true j, w723230, w723230] <;> rwa [w723230]
  · cases b <;> simp only [if_pos hj, w153916, h k _ j hj]
  · dsimp only
    split_ifs with hj
    · rw [hy' _ k false j, w723230]
      rwa [w723230]
    · exact h0 _ hj

lemma v080867 (x : w435135 → W) :
    ∑ a : X → Λ → W, (∏ v, v777704 (∀ i, v795985 x (st v i) (a v i)) * ∏ j, op v j (a v)) *
      v777704 (∀ k o (j : Fin z), j < m k o →
        a (w855738 π k false o) (cl k false j) = a (w855738 π k true o) (cl k true j)) =
    ∑ y : D × X × Fin z → W,
      v777704 (∀ t, (∀ b v i, w263702 π m st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w, v777704 (∀ i, v795985 (Sum.elim x fun t => y t.1) (w263702 π m st v i) (w i)) *
        ∏ c, w676997 π cl m op v c w := by
  simp only [w189907, w254652, ← w763400, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [prod_mul_distrib, w781523]
  rw [← w598821 π cl m a, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← w123454]
  ring

end w260015

lemma w917065 {D X : Type} [Fintype D] [Fintype X] {m : D → X → ℕ} {Ψ : ℝ} {B I : ℕ}
    (h : ∑ k, ∑ o, (m k o : ℝ) ^ 2 ≤ Ψ) (h' : card X * card D * Ψ ≤ (B / 2 ^ I) ^ 2) :
    2 ^ I * ∑ k, ∑ o, m k o ≤ B := by
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (D × X))) (f := fun p => (m p.1 p.2 : ℝ))
  simp only [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.cast_mul] at this
  have := le_of_sq_le_sq ((this.trans (by rw [mul_comm (card D : ℝ)]; gcongr)).trans h')
    (by positivity)
  rw [le_div_iff₀' (by positivity)] at this
  exact_mod_cast this

lemma v129527.w619834 {R N : Type} {ν : (R → F) → N} {m S e : ℕ} (h : v129527 m S ν) (h1 : m ≤ 2 ^ e)
    (h2 : S ≤ 2 ^ e) :
    w603024 e (2 ^ e) ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  exact ⟨I, _, μ, d, (Nat.pow_le_pow_iff_right one_lt_two).1 (a.trans h1), b,
    w550935 (V₀ := Val.v509967) c h2⟩

end
end w357961.v810778.v900361

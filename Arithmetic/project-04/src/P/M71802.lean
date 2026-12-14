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
variable {D X Λ C w435135 W : Type} {z : ℕ} (π : D → Equiv.Perm X) (cl : D → Bool → Fin z → Λ) (m : D → X → ℕ)
  (st : X → Λ → Option (Option w435135)) (op : X → C → (Λ → W) → w654877)

def w613618 (k : D) (b : Bool) : Equiv.Perm X := cond b (π k)⁻¹ 1
lemma w723230 (k : D) (b : Bool) (o : X) : w613618 π k b (w855738 π k b o) = o := by cases b <;> simp [w613618, w855738]
lemma w153916 (k : D) (b : Bool) (v : X) : w855738 π k b (w613618 π k b v) = v := by cases b <;> simp [w613618, w855738]

def w356679 (w435135 : Type) (v : X) (i : D × Bool × Fin z) (t : ℕ) : Option (Option (w435135 ⊕ (D × X × Fin z) × Bool)) :=
  if i.2.2 < t then some (some (.inr ((i.1, w613618 π i.1 i.2.1 v, i.2.2), i.2.1))) else none
def w769869 (W : Type) (i : D × Bool × Fin z) (t : ℕ) : (Λ ⊕ D × Bool × Fin z → W) → w654877 :=
  if i.2.2 < t then fun w => v777704 (w (.inl (cl i.1 i.2.1 i.2.2)) = w (.inr i)) else 1
def w263702 (v : X) : Λ ⊕ D × Bool × Fin z → Option (Option (w435135 ⊕ (D × X × Fin z) × Bool)) :=
  Sum.elim (fun i => (st v i).map (·.map .inl)) fun i => w356679 π w435135 v i (m i.1 (w613618 π i.1 i.2.1 v))
def w676997 (v : X) : C ⊕ D × Bool × Fin z → (Λ ⊕ D × Bool × Fin z → W) → w654877 :=
  Sum.elim (fun j w => op v j fun i => w (.inl i)) fun i => w769869 cl W i (m i.1 (w613618 π i.1 i.2.1 v))

lemma w446122 (v i) (t : D × X × Fin z) (b : Bool) : w263702 π m st v i = some (some (.inr (t, b))) ↔
    t.2.2 < m t.1 t.2.1 ∧ (v, i) = (w855738 π t.1 b t.2.1, .inr (t.1, b, t.2.2)) := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => by cases e; simp [w263702, w356679, w723230, h]⟩
  rcases i with i | i
  · simp [w263702] at h
  · simp only [w263702, w356679, Sum.elim_inr] at h
    split_ifs at h with e
    cases h
    exact ⟨e, by simp [w153916]⟩

lemma w254652 (t : D × X × Fin z) :
    (∀ b v i, w263702 π m st v i ≠ some (some (.inr (t, b)))) ↔ ¬ t.2.2 < m t.1 t.2.1 :=
  ⟨fun h e => h false _ _ ((w446122 ..).2 ⟨e, rfl⟩), fun h _ _ _ e => h ((w446122 ..).1 e).1⟩

lemma w776079 (t : D × X × Fin z) :
    (∀ b, ∃! p : X × (Λ ⊕ D × Bool × Fin z), w263702 π m st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, w263702 π m st v i ≠ some (some (.inr (t, b))) := by
  rw [w254652]
  exact (Classical.em _).imp_left fun h b => ⟨(_, _), (w446122 ..).2 ⟨h, rfl⟩, fun p hp => ((w446122 ..).1 hp).2⟩

lemma w975831 {o : w435135} (h : ∃! p : X × Λ, st p.1 p.2 = some (some o)) :
    ∃! p : X × (Λ ⊕ D × Bool × Fin z), w263702 π m st p.1 p.2 = some (some (.inl o)) := by
  obtain ⟨p, a, b⟩ := h
  refine ⟨(p.1, .inl p.2), by simpa [w263702] using a, ?_⟩
  rintro ⟨v, i | i⟩ hq
  · cases b (v, i) (by simpa [w263702] using hq)
    rfl
  · simp [w263702, w356679] at hq

variable [Fintype D] [Fintype X] [Fintype Λ] [Fintype C]
lemma w611957 : ∑ v, o097893 (fun i : D × Bool × Fin z => i.2.2 < m i.1 (w613618 π i.1 i.2.1 v)) ≤ 2 * ∑ k, ∑ o, m k o := by
  simp only [w388438]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun k _ => sum_comm.trans_le (sum_le_card_nsmul _ _ _ fun b _ => ?_)
  rw [← Equiv.sum_comp (w613618 π k b) fun o => m k o]
  exact sum_le_sum fun v _ => by rw [w831099, Fin.card_filter_val_lt]; exact min_le_right ..

lemma v708517 : o097893 (fun p : X × _ => w263702 (z := z) π m st p.1 p.2 ≠ none) +
    o097893 (fun p : X × _ => w676997 π cl m op p.1 p.2 ≠ 1) ≤
      ∑ v, (o097893 (st v · ≠ none) + o097893 (op v · ≠ 1)) + 4 * ∑ k, ∑ o, m k o := by
  have := w611957 (z := z) π m
  refine le_trans ?_ ((Nat.add_le_add_left (add_le_add this this)
    (∑ v, (o097893 (st v · ≠ none) + o097893 (op v · ≠ 1)))).trans (by omega))
  simp only [w388438 (α := X), w795530, ← sum_add_distrib]
  refine sum_le_sum fun v _ => (add_add_add_comm ..).trans_le (add_le_add (add_le_add (w623061 (by simp [w263702]))
    (w623061 fun j => mt fun e => ?_)) (add_le_add (w623061 (by simp [w263702, w356679])) (w623061 fun i h =>
      by_contra fun e => h (ite_eq_right e))))
  simp only [w676997, Sum.elim_inl, e]
  rfl

lemma w319125 : o097893 (fun p : X × _ => ∃ t, w263702 (z := z) π m st p.1 p.2 = some (some (.inr t))) ≤
    2 * ∑ k, ∑ o, m k o := by
  refine le_trans ?_ (w611957 (z := z) π m)
  simp only [w388438 (α := X), w795530]
  exact sum_le_sum fun v _ => (add_le_add ((w623061 (by simp [w263702])).trans_eq w700236) le_rfl).trans
    ((zero_add _).trans_le (w623061 (by simp +contextual [w263702, w356679])))

variable [Fintype W] [Zero W]
lemma w189907 (x : w435135 → W) (y : D × X × Fin z → W) (v : X) :
    ∑ w, v777704 (∀ i, v795985 (Sum.elim x fun t => y t.1) (w263702 π m st v i) (w i)) * ∏ c, w676997 π cl m op v c w =
      ∑ w, v777704 (∀ i, v795985 x (st v i) (w i)) * (∏ c, op v c w) *
        v777704 (∀ k b (j : Fin z), j < m k (w613618 π k b v) → w (cl k b j) = y (k, w613618 π k b v, j)) := by
  have e1 : ∀ s w, v795985 (Sum.elim x fun t : _ × Bool => y t.1) (Option.map (·.map .inl) s) w ↔ v795985 x s w := by
    rintro (_ | _ | t) w <;> rfl
  have e2 : ∀ i t w, v795985 (Sum.elim x fun t : _ × Bool => y t.1) (w356679 π w435135 v i t) w ↔
      w = if i.2.2 < t then y (i.1, w613618 π i.1 i.2.1 v, i.2.2) else 0 := by
    intro i t w
    unfold w356679
    split_ifs <;> rfl
  rw [w968454]
  refine sum_congr rfl fun w _ => ?_
  have w694113 : ∀ (g : D × Bool × Fin z → W) (f : _ → w654877), ∑ u : _ → W, v777704 (∀ i, u i = g i) * f u = f g :=
    fun g f => by simp only [← funext_iff, w967944]
  simp only [Sum.forall, w263702, w676997, Sum.elim_inl, Sum.elim_inr, e1, e2, ← w123454, Fintype.prod_sum_type,
    mul_assoc, ← mul_sum, w694113]
  refine congrArg _ (congrArg _ ?_)
  rw [w279204 (q := ∀ i : D × Bool × Fin z, i.2.2 < m i.1 (w613618 π i.1 i.2.1 v) →
    w (cl i.1 i.2.1 i.2.2) = y (i.1, w613618 π i.1 i.2.1 v, i.2.2)) (by simp), ← w781523]
  refine prod_congr rfl fun i _ => ?_
  unfold w769869
  split_ifs with e <;> simp [e]

lemma w598821 (a : X → Λ → W) :
    ∑ y : D × X × Fin z → W, (v777704 ((∀ t : D × X × Fin z, ¬ t.2.2 < m t.1 t.2.1 → y t = 0) ∧
      ∀ v k b (j : Fin z), j < m k (w613618 π k b v) → a v (cl k b j) = y (k, w613618 π k b v, j)) : w654877) =
      v777704 (∀ k o (j : Fin z), j < m k o → a (w855738 π k false o) (cl k false j) = a (w855738 π k true o) (cl k true j)) := by
  refine w828571 (fun y h k o j hj => ?_) fun h =>
    ⟨fun t => if t.2.2 < m t.1 t.2.1 then a t.2.1 (cl t.1 false t.2.2) else 0, ⟨fun t ht => ite_eq_right ht, ?_⟩,
      fun y hy => funext fun t => ?_⟩
  · have k := fun b => h.2 (w855738 π k b o) k b j (by rwa [w723230])
    rw [k, k, w723230, w723230]
  · rintro v k (_ | _) j hj
    · exact (ite_eq_left hj).symm
    · have := h k _ j hj
      rw [w153916] at this
      exact ((ite_eq_left hj).trans this).symm
  · split_ifs with e
    exacts [(hy.2 t.2.1 t.1 false t.2.2 e).symm, hy.1 t e]

lemma v080867 (x : w435135 → W) :
    ∑ a : X → Λ → W, (∏ v, v777704 (∀ i, v795985 x (st v i) (a v i)) * ∏ j, op v j (a v)) *
      v777704 (∀ k o (j : Fin z), j < m k o → a (w855738 π k false o) (cl k false j) = a (w855738 π k true o) (cl k true j)) =
    ∑ y : D × X × Fin z → W, v777704 (∀ t, (∀ b v i, w263702 π m st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w, v777704 (∀ i, v795985 (Sum.elim x fun t => y t.1) (w263702 π m st v i) (w i)) *
        ∏ c, w676997 π cl m op v c w := by
  simp only [w189907, w254652, ← w763400, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← w598821, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib (g := fun v => v777704 _), w781523, mul_left_comm, w123454]

end w260015

lemma w917065 {D X : Type} [Fintype D] [Fintype X] {m : D → X → ℕ} {Ψ : ℝ} {B I : ℕ}
    (h : ∑ k, ∑ o, (m k o : ℝ) ^ 2 ≤ Ψ) (h' : card X * card D * Ψ ≤ (B / 2 ^ I) ^ 2) :
    2 ^ I * ∑ k, ∑ o, m k o ≤ B := by
  have w456038 : ((∑ p : D × X, m p.1 p.2 : ℕ) : ℝ) ≤ B / 2 ^ I := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Nat.cast_sum]
    refine sq_sum_le_card_mul_sum_sq.trans (le_trans ?_ h')
    rw [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.cast_mul, mul_comm (card D : ℝ)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [le_div_iff₀' (by positivity), Fintype.sum_prod_type] at w456038
  exact_mod_cast w456038

lemma v129527.w619834 {R N : Type} {ν : (R → F) → N} {m S e : ℕ} (h : v129527 m S ν) (h1 : m ≤ 2 ^ e) (h2 : S ≤ 2 ^ e) :
    w603024 e (2 ^ e) ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  exact ⟨I, _, μ, d, (Nat.pow_le_pow_iff_right one_lt_two).1 (a.trans h1), b, @w550935 Val.v509967 _ _ _ _ c h2⟩

end
end w357961.v810778.v900361

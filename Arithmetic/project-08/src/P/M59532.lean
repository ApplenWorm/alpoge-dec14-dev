module

public import P.M27888

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace w261637

def w722579 : Bool ⊕ Unit → w599270 := Sum.elim some fun _ => none
def w751010 (b : Bool ⊕ Unit → F) : Prop := ∃ s, ∀ t, b t = 1 ↔ t = s
def v775217 (act : Prop) (g : w599270 → w654877) (b : Bool ⊕ Unit → F) : w654877 :=
  v777704 ((act → w751010 b) ∧ (¬ act → ∀ t, b t ≠ 1)) * ∏ t, if act ∧ b t = 1 then g (w722579 t) else 1

lemma w986312 (act : Prop) (g : w599270 → w654877) {b : Bool ⊕ Unit → F} (h0 : b (.inl false) = 1)
    (h1 : b (.inl true) = 1) : v775217 act g b = 0 := by
  rw [v775217, w689352, zero_mul]
  rintro ⟨h, h'⟩
  by_cases ha : act
  · obtain ⟨s, hs⟩ := h ha
    simpa using ((hs _).1 h0).trans ((hs _).1 h1).symm
  · exact h' ha _ h0

lemma w521990 (act : Prop) (g : w599270 → w654877) (s : w599270) : (if act then g s else v777704 (s = none)) =
    ∑ b : Bool ⊕ Unit → F, v777704 (∀ c, b (.inl c) = v777704 (s = some c)) * v775217 act g b := by
  have two : ∀ Φ : (Unit → F) → w654877, ∑ v, Φ v = Φ (fun _ => 0) + Φ fun _ => 1 := fun Φ => by
    rw [← (Equiv.funUnique Unit F).symm.sum_comp]
    exact Fin.sum_univ_two fun a : F => Φ fun _ => a
  rw [w968454]
  simp only [Sum.elim_inl, ← funext_iff, ← mul_sum, w967944]
  rw [two]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [v775217, w751010, ha, w722579, Fintype.prod_sum_type, w077934]

variable {H G Λ : Type} [Fintype H] [Fintype G] {z β ld r : ℕ} {𝓦 : w614186}

abbrev w803620 (z : ℕ) (H : Type) := (Fin z × H) × (Bool ⊕ Unit)
def w405013 (β ld r : ℕ) (b : w803620 z H → F) (i : w803620 z H) : ℕ :=
  if i.1.1 < r ∧ b i = 1 then w469127 (card H) β ld (w722579 i.2) else 0
def w797592 (r : ℕ) (b : w803620 z H → F) : ℕ := o097893 fun p : (Fin z × H) × Bool => p.1.1 < r ∧ b (p.1, .inl p.2) = 1

lemma w467416 (T : Type) [Fintype T] : o097893 (fun p : (Fin z × H) × T => p.1.1 < r) ≤ r * card H * card T := by
  have : o097893 (fun i : Fin z => i < r) ≤ r := by simp [w831099, Fin.card_filter_val_lt]
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
  simp only [w088442, Fintype.sum_prod_type, sum_mul]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

lemma w633090 (b : w803620 z H → F) : w797592 r b ≤ r * card H * 2 :=
  (w623061 fun _ h => h.1).trans ((w467416 Bool).trans_eq (by simp))

lemma w289836 (b : w803620 z H → F) :
    ∑ i, w405013 β ld r b i ≤ r * card H * (ld + 1) + 2 * β * card H * w797592 r b := by
  have e : ∑ i, w405013 β ld r b i = ∑ p : (Fin z × H) × Bool, w405013 β ld r b (p.1, .inl p.2) +
      ∑ p : (Fin z × H) × Unit, w405013 β ld r b (p.1, .inr p.2) := by
    simp only [Fintype.sum_prod_type (α₁ := Fin z × H), Fintype.sum_sum_type, sum_add_distrib]
  rw [e, add_comm]
  refine add_le_add (le_trans ?_ (Nat.mul_le_mul_right _
    ((w467416 (z := z) (H := H) (r := r) Unit).trans_eq (by simp)))) (le_of_eq ?_)
  · rw [w088442, sum_mul]
    refine sum_le_sum fun p _ => ?_
    rw [w405013]
    split_ifs with h h'
    exacts [(one_mul _).ge, absurd h.1 h', zero_le, zero_le]
  · rw [w797592, w088442, mul_sum]
    exact sum_congr rfl fun p _ => by simp [w405013, w722579, w469127]

lemma w307268 (b : w803620 z H → F) : ∑ i, w405013 β ld r b i ≤ card H * (ld + 1 + 4 * β * card H) * r :=
  (w289836 b).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (w633090 b)) _).trans_eq (by ring))

def v859438 (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : H × G := (cond q.1 ((fl q.2)⁻¹ v) v, q.2)
lemma w131986 (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : ∃ b, w372381 fl (v859438 fl v q) b = v := by
  rcases q with ⟨_ | _, g⟩
  exacts [⟨false, rfl⟩, ⟨true, by simp [w372381, v859438]⟩]

def w065218 (fl : G → Equiv.Perm H) (A : w767177 𝓦.W H G β ld) (x : H → Bool × Fin β → 𝓦.W) (s : w599270) : w654877 :=
  ∑ θ : H × G → Fin (w469127 (card H) β ld s) → 𝓦.W, ∏ v, A s v (Sum.elim (x v) fun q => θ (v859438 fl v q.1) q.2)

def w757149 (r : ℕ) (b : w803620 z H → F) : Option (Fin z × H) → Prop
  | none => #{i : w803620 z H | ¬ i.1.1 < r ∧ b i = 1} ≠ 0
  | some j => j.1 < r ∧ ¬ w751010 fun t => b (j, t)

lemma w352158 (b : w803620 z H → F) : o097893 (w757149 r b) ≤ 1 + r * card H := by
  rw [w088442, Fintype.sum_option]
  refine add_le_add (by split_ifs <;> simp) ?_
  rw [← w088442 fun j => w757149 r b (some j)]
  refine (w280887 (q := fun p : (Fin z × H) × Unit => p.1.1 < r) Prod.fst fun j h => ⟨(j, ()), h.1, rfl⟩).trans ?_
  simpa using w467416 (z := z) (H := H) (r := r) Unit

lemma w193457 (b : w803620 z H → F) : (∀ i, ¬ w757149 r b i) ↔
    ∀ j : Fin z × H, (j.1 < r → w751010 fun t => b (j, t)) ∧ (¬ j.1 < r → ∀ t, b (j, t) ≠ 1) := by
  simp only [Option.forall, w757149, not_not, card_eq_zero, filter_eq_empty_iff, mem_univ, forall_const, not_and,
    forall_and]
  exact ⟨fun h => ⟨h.2, fun j hj t => h.1 (x := (j, t)) hj⟩, fun h => ⟨fun i hi => h.2 i.1 hi i.2, h.1⟩⟩

variable [Fact (2 ≤ z)]
def w747886 (fl : G → Equiv.Perm H) (A : H → w767177 𝓦.W H G β ld) (w144888 : H → Fin z × H → Bool × Fin β → Λ)
    (r : ℕ) (b : w803620 z H → F) (v : H) (c : w803620 z H ⊕ Option (Fin z × H)) : (Λ ⊕ (H × G) × Fin z → 𝓦.W) → w654877 :=
  c.elim (fun i => w166318 (v859438 fl) (fun v w => A i.1.2 (w722579 i.2) v fun l => w (l.map (w144888 v i.1) id))
    (i.1.1 < r ∧ b i = 1) (v187697 (w405013 β ld r b) i) v) fun i _ => v777704 (¬ w757149 r b i)

lemma w420536 [Nonempty H] (fl : G → Equiv.Perm H) (A : H → w767177 𝓦.W H G β ld) (hA : ∀ q s v, 𝓦.w588642 _ (A q s v))
    (w144888 : H → Fin z × H → Bool × Fin β → Λ) (b : w803620 z H → F) (hz : ∑ i, w405013 β ld r b i ≤ z) :
    w197049 (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) * (r + 1)) (w372381 fl)
      (fun _ => ∑ i, w405013 β ld r b i)
      (fun x => ∏ j : Fin z × H, v775217 (j.1 < r) (w065218 fl (A j.2) fun v t => x v (w144888 v j t)) fun t => b (j, t))
      (id : (H × G) × Fin z → _) (fun v s => (∃ c, w372381 fl s.1 c = v) ∧ s.2 < ∑ i, w405013 β ld r b i)
      (w747886 fl A w144888 r b) := by
  obtain ⟨h1, h2, h3⟩ := w197049.guard (w331252 (Λ := Λ) (v859438 fl) (w131986 fl) (fun i : w803620 z H => i.1.1 < r ∧ b i = 1)
    (fun i => w469127 (card H) β ld (w722579 i.2)) (fun i v w => A i.1.2 (w722579 i.2) v fun l => w (l.map (w144888 v i.1) id))
    (fun i v => w614186.comp (hA ..) _) (wd := w405013 β ld r b) (fun i => by rw [w405013]; congr) rfl hz) (w757149 r b)
  refine ⟨h1, h2.trans ?_, fun x => Eq.trans ?_ (h3 x)⟩
  · have w456038 : o097893 (fun i : w803620 z H => i.1.1 < r ∧ b i = 1) ≤ r * card H * 3 :=
      (w623061 fun _ h => h.1).trans ((w467416 _).trans_eq (by simp))
    have w475049 := Nat.mul_le_mul_left (card H * card G) (w307268 (β := β) (ld := ld) (r := r) b)
    have w303567 := w352158 (r := r) b
    rw [← mul_add, mul_assoc, Fintype.card_prod]
    refine Nat.mul_le_mul_left _ ?_
    generalize card H * (ld + 1 + 4 * β * card H) = L at *
    nlinarith [Nat.zero_le (card H * card G * L)]
  · have e : ∀ (j : Fin z × H) (v : H) (m : ℕ) (θ : (Bool × G) × Fin m → 𝓦.W),
        (fun l => Sum.elim (x v) θ (Sum.map (w144888 v j) id l)) = Sum.elim (fun t => x v (w144888 v j t)) θ :=
      fun j v m θ => by ext (l | l) <;> rfl
    simp only [v775217, prod_mul_distrib, w781523, w193457, e, w065218, Fintype.prod_prod_type (α₁ := Fin z × H)]
    congr!

end w261637

end
end w357961.v810778.v900361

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

private lemma w953034 {act : Prop} (ha : act) (g : w599270 → w654877) {b : Bool ⊕ Unit → F} (s : Bool ⊕ Unit)
    (hb : ∀ t, b t = 1 ↔ t = s) : v775217 act g b = g (w722579 s) := by
  unfold v775217
  rw [w147641 ⟨fun _ => ⟨s, hb⟩, fun h => absurd ha h⟩, one_mul,
    prod_eq_single s (fun t _ ht => by simp [(hb t).not.2 ht]) (by simp)]
  simp [ha, (hb s).2 rfl]

private lemma w376892 {act : Prop} (ha : act) (g : w599270 → w654877) {b : Bool ⊕ Unit → F}
    (hb : ∀ t, b t ≠ 1) : v775217 act g b = 0 := by
  unfold v775217
  rw [w689352, zero_mul]
  rintro ⟨h, -⟩
  obtain ⟨s, hs⟩ := h ha
  exact hb s ((hs s).2 rfl)

private lemma w407571 {act : Prop} (ha : ¬ act) (g : w599270 → w654877) {b : Bool ⊕ Unit → F}
    (hb : ∀ t, b t ≠ 1) : v775217 act g b = 1 := by
  unfold v775217
  rw [w147641 ⟨fun h => absurd h ha, fun _ => hb⟩, one_mul]
  simp [ha]

private lemma w856253 {act : Prop} (ha : ¬ act) (g : w599270 → w654877) {b : Bool ⊕ Unit → F} (t : Bool ⊕ Unit)
    (hb : b t = 1) : v775217 act g b = 0 := by
  unfold v775217
  rw [w689352 fun h => h.2 ha t hb, zero_mul]

private lemma w411877 (act : Prop) (g : w599270 → w654877) {b : Bool ⊕ Unit → F} {t t' : Bool ⊕ Unit} (ht : t ≠ t')
    (h : b t = 1) (h' : b t' = 1) : v775217 act g b = 0 := by
  unfold v775217
  rw [w689352, zero_mul]
  rintro ⟨h2, h3⟩
  by_cases ha : act
  · obtain ⟨s, hs⟩ := h2 ha
    exact ht (((hs _).1 h).trans ((hs _).1 h').symm)
  · exact h3 ha _ h

lemma w986312 (act : Prop) (g : w599270 → w654877) {b : Bool ⊕ Unit → F} (h0 : b (.inl false) = 1)
    (h1 : b (.inl true) = 1) : v775217 act g b = 0 := by
  exact w411877 act g (by simp) h0 h1

lemma w521990 (act : Prop) (g : w599270 → w654877) (s : w599270) : (if act then g s else v777704 (s = none)) =
    ∑ b : Bool ⊕ Unit → F, v777704 (∀ c, b (.inl c) = v777704 (s = some c)) * v775217 act g b := by
  rw [w968454]
  simp only [Sum.elim_inl]
  simp_rw [show ∀ u : Bool → F, (v777704 (∀ c, u c = v777704 (s = some c)) : w654877) = v777704 (u = fun c => v777704 (s = some c))
    from fun u => w279204 funext_iff.symm, ← mul_sum, w967944]
  have w254759 : (fun _ => 0 : Unit → F) ≠ fun _ => 1 := fun h => by simpa using congrFun h ()
  rw [Fintype.sum_eq_add _ _ w254759 fun v w573381 => by
    exfalso
    have : v () = 0 ∨ v () = 1 := by generalize v () = y; fin_cases y; exacts [Or.inl rfl, Or.inr rfl]
    rcases this with h | h
    · exact w573381.1 (funext fun u => by cases u; exact h)
    · exact w573381.2 (funext fun u => by cases u; exact h)]
  by_cases ha : act <;> rcases s with _ | c
  · rw [w376892 ha g (by rintro ((_ | _) | _) <;> simp [v777704]),
      w953034 ha g (.inr ()) (by rintro ((_ | _) | _) <;> simp [v777704]), zero_add]
    simp [ha, w722579]
  · rw [w953034 ha g (.inl c) (by rintro ((_ | _) | _) <;> cases c <;> simp [v777704]),
      w411877 act g (t := .inl c) (t' := .inr ()) (by simp) (by simp [v777704]) (by simp), add_zero]
    simp [ha, w722579]
  · rw [w407571 ha g (by rintro ((_ | _) | _) <;> simp [v777704]),
      w856253 ha g (.inr ()) (by simp), add_zero]
    simp [ha, v777704]
  · rw [w856253 ha g (.inl c) (by simp [v777704]), w856253 ha g (.inl c) (by simp [v777704]), add_zero]
    simp [ha, v777704]

variable {H G Λ : Type} [Fintype H] [Fintype G] {z β ld r : ℕ} {𝓦 : w614186}

abbrev w803620 (z : ℕ) (H : Type) := (Fin z × H) × (Bool ⊕ Unit)
def w405013 (β ld r : ℕ) (b : w803620 z H → F) (i : w803620 z H) : ℕ :=
  if i.1.1 < r ∧ b i = 1 then w469127 (card H) β ld (w722579 i.2) else 0
def w797592 (r : ℕ) (b : w803620 z H → F) : ℕ := o097893 fun p : (Fin z × H) × Bool => p.1.1 < r ∧ b (p.1, .inl p.2) = 1

private lemma w652059 : #{i : Fin z | (i : ℕ) < r} ≤ r := by
  calc #{i : Fin z | (i : ℕ) < r} ≤ #(range r) :=
        card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => by simp at hi ⊢; exact hi)
          fun a _ b _ h => Fin.ext h
    _ = r := card_range r

lemma w467416 (T : Type) [Fintype T] : o097893 (fun p : (Fin z × H) × T => p.1.1 < r) ≤ r * card H * card T := by
  unfold o097893
  refine (congrArg card (?_ : _ = ((univ.filter fun i : Fin z => (i : ℕ) < r) ×ˢ (univ : Finset H)) ×ˢ
    (univ : Finset T))).le.trans ?_
  · ext p; simp
  rw [card_product, card_product, card_univ, card_univ]
  gcongr
  exact w652059

lemma w633090 (b : w803620 z H → F) : w797592 r b ≤ r * card H * 2 := by
  refine le_trans ?_ ((w467416 (z := z) (H := H) (r := r) Bool).trans (by simp))
  exact card_le_card fun p hp => by simp at hp ⊢; exact hp.1

lemma w289836 (b : w803620 z H → F) :
    ∑ i, w405013 β ld r b i ≤ r * card H * (ld + 1) + 2 * β * card H * w797592 r b := by
  have hA : ∑ j : Fin z × H, ∑ c : Bool, w405013 β ld r b (j, .inl c) = 2 * β * card H * w797592 r b := by
    rw [← Fintype.sum_prod_type', w797592, o097893, card_filter, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    unfold w405013
    split_ifs <;> simp [w722579, w469127]
  have hB : ∑ j : Fin z × H, w405013 β ld r b (j, .inr ()) ≤ r * card H * (ld + 1) := by
    calc _ ≤ ∑ j : Fin z × H, if (j.1 : ℕ) < r then ld + 1 else 0 := sum_le_sum fun j _ => by
            unfold w405013; split_ifs <;> simp_all [w722579, w469127]
      _ = #{j : Fin z × H | (j.1 : ℕ) < r} * (ld + 1) := by rw [card_filter, sum_mul]; simp
      _ ≤ _ := by
        gcongr
        refine (congrArg card (?_ : _ = (univ.filter fun i : Fin z => (i : ℕ) < r) ×ˢ (univ : Finset H))).le.trans ?_
        · ext p; simp
        rw [card_product, card_univ]; gcongr; exact w652059
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, sum_add_distrib]
  rw [hA, add_comm]
  exact Nat.add_le_add_right hB _

lemma w307268 (b : w803620 z H → F) : ∑ i, w405013 β ld r b i ≤ card H * (ld + 1 + 4 * β * card H) * r := by
  calc _ ≤ _ := w289836 b
    _ ≤ r * card H * (ld + 1) + 2 * β * card H * (r * card H * 2) := by gcongr; exact w633090 b
    _ = _ := by ring

def v859438 (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : H × G := (cond q.1 ((fl q.2)⁻¹ v) v, q.2)
lemma w131986 (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : ∃ b, w372381 fl (v859438 fl v q) b = v := by
  rcases q with ⟨_ | _, g⟩
  · exact ⟨false, rfl⟩
  · exact ⟨true, by simp [w372381, v859438]⟩

def w065218 (fl : G → Equiv.Perm H) (A : w767177 𝓦.W H G β ld) (x : H → Bool × Fin β → 𝓦.W) (s : w599270) : w654877 :=
  ∑ θ : H × G → Fin (w469127 (card H) β ld s) → 𝓦.W, ∏ v, A s v (Sum.elim (x v) fun q => θ (v859438 fl v q.1) q.2)

def w757149 (r : ℕ) (b : w803620 z H → F) : Option (Fin z × H) → Prop
  | none => #{i : w803620 z H | ¬ i.1.1 < r ∧ b i = 1} ≠ 0
  | some j => j.1 < r ∧ ¬ w751010 fun t => b (j, t)

lemma w352158 (b : w803620 z H → F) : o097893 (w757149 r b) ≤ 1 + r * card H := by
  unfold o097893
  rw [card_filter, Fintype.sum_option]
  have h2 : ∑ a : Fin z × H, (if w757149 r b (some a) then 1 else 0) ≤ r * card H := by
    rw [← card_filter]
    calc _ ≤ #((univ.filter fun i : Fin z => (i : ℕ) < r) ×ˢ (univ : Finset H)) :=
          card_le_card (by
            intro a ha
            rw [mem_filter] at ha
            simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
            exact ha.2.1)
      _ ≤ _ := by rw [card_product, card_univ]; gcongr; exact w652059
  have h1 : (if w757149 r b none then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

lemma w193457 (b : w803620 z H → F) : (∀ i, ¬ w757149 r b i) ↔
    ∀ j : Fin z × H, (j.1 < r → w751010 fun t => b (j, t)) ∧ (¬ j.1 < r → ∀ t, b (j, t) ≠ 1) := by
  rw [Option.forall]
  simp only [w757149, not_not, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, not_and]
  constructor
  · rintro ⟨h0, h1⟩ j
    exact ⟨h1 j, fun hj t => h0 (x := (j, t)) hj⟩
  · intro h
    exact ⟨fun i hi => (h i.1).2 hi i.2, fun j hj => (h j).1 hj⟩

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
  obtain ⟨h1, h2, h3⟩ := w197049.guard (w331252 (v859438 fl) (w131986 fl) (fun i : w803620 z H => i.1.1 < r ∧ b i = 1)
    (fun i => w469127 (card H) β ld (w722579 i.2)) (fun i v w => A i.1.2 (w722579 i.2) v fun l => w (l.map (w144888 v i.1) id))
    (fun i v => w614186.comp (hA _ _ v) _) (wd := w405013 β ld r b) (fun i => by unfold w405013; split_ifs <;> rfl) rfl hz) (w757149 r b)
  refine ⟨h1, h2.trans ?_, fun x => (?_ : _ = _).trans (h3 x)⟩
  · have e1 := w307268 (β := β) (ld := ld) (r := r) b
    have e2 : o097893 (fun i : w803620 z H => i.1.1 < r ∧ b i = 1) ≤ r * card H * 3 := by
      refine le_trans ?_ ((w467416 (z := z) (H := H) (r := r) (Bool ⊕ Unit)).trans (by simp))
      unfold o097893
      exact card_le_card (by intro p hp; simp at hp ⊢; exact hp.1)
    have w694113 := w352158 (r := r) b
    rw [Fintype.card_prod]
    calc _ ≤ card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H) * r) + r * card H * 3) +
          card H * (1 + r * card H) := by gcongr
      _ ≤ _ := le_of_le_of_eq (Nat.le_add_right _ (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H))) +
          4 * card H * card H + card H * r)) (by ring)
  · simp only [v775217, prod_mul_distrib, w781523]
    rw [← w193457, ← Fintype.prod_prod_type']
    congr 1
    refine prod_congr rfl fun i _ => ?_
    split_ifs
    · unfold w065218
      refine sum_congr rfl fun θ _ => prod_congr rfl fun v _ => ?_
      congr 1
      funext l
      rcases l with _ | _ <;> rfl
    · rfl

end w261637

end
end w357961.v810778.v900361

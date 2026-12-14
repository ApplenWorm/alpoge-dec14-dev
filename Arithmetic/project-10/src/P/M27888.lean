module

public import P.M61141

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

section w650810
variable {I : Type} [Fintype I] {w : I → ℕ} {i i' : I} {k k' s : ℕ}

def v187697 (w : I → ℕ) (i : I) : ℕ := ∑ i', if Fintype.equivFin I i' < Fintype.equivFin I i then w i' else 0

lemma w352471 (w : I → ℕ) (i : I) :
    v187697 w i + w i = ∑ i', if Fintype.equivFin I i' ≤ Fintype.equivFin I i then w i' else 0 := by
  have : w i = ∑ i', if i' = i then w i' else 0 := by simp
  rw [this, v187697, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : j = i
  · simp [e]
  · have : Fintype.equivFin I j ≠ Fintype.equivFin I i := fun h => e ((Fintype.equivFin I).injective h)
    simp [e, le_iff_lt_or_eq, this]

lemma w005418 (h : Fintype.equivFin I i < Fintype.equivFin I i') : v187697 w i + w i ≤ v187697 w i' := by
  rw [w352471, v187697]
  refine sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  exacts [le_rfl, absurd (h1.trans_lt h) h2, zero_le, le_rfl]

lemma w521484 (w : I → ℕ) (i : I) : v187697 w i + w i ≤ ∑ i, w i := by
  rw [w352471]
  refine sum_le_sum fun j _ => ?_
  split_ifs
  exacts [le_rfl, zero_le]

lemma w095867 (hk : k < w i) (hk' : k' < w i') (h : v187697 w i + k = v187697 w i' + k') : i = i' := by
  rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I i') with e | e | e
  · have := w005418 (w := w) e; omega
  · exact (Fintype.equivFin I).injective e
  · have := w005418 (w := w) e; omega

lemma w315633 (hs : s < ∑ i, w i) : ∃ i k, k < w i ∧ v187697 w i + k = s := by
  let f : (Σ i, Fin (w i)) → Fin (∑ i, w i) := fun a =>
    ⟨v187697 w a.1 + a.2, (Nat.add_lt_add_left a.2.2 _).trans_le (w521484 w a.1)⟩
  have hf : f.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h : v187697 w i + k = v187697 w i' + k' := congrArg Fin.val h
    obtain rfl := w095867 k.2 k'.2 h
    rw [Fin.ext (Nat.add_left_cancel h)]
  obtain ⟨⟨i, k⟩, h⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩).2 ⟨s, hs⟩
  exact ⟨i, k, k.2, congrArg Fin.val h⟩
end w650810

variable {𝓦 : w614186} {V P E I S Λ U C : Type} [Fintype V] [Fintype P] [Fintype I] [Fintype S] [Fintype U] [Fintype C]
  {z M N : ℕ} {en : P → Bool → V}

def w946033 (en : P → Bool → V) (sl : S → Fin z) (θ : S → P → 𝓦.W) (v : V) (s : P × Fin z) : 𝓦.W :=
  if ∃ b, en s.1 b = v then Function.extend sl (fun a => θ a s.1) 0 s.2 else 0

lemma w047822 {sl : S → Fin z} (hi : sl.Injective) (θ : S → P → 𝓦.W) {v : V} {p : P} (h : ∃ b, en p b = v)
    (a : S) : w946033 en sl θ v (p, sl a) = θ a p := by
  simp only [w946033, ite_eq_left h, hi.extend_apply]

lemma w275146 {sl : S → Fin z} (hi : sl.Injective) (hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M)
    (Φ : (V → P × Fin z → 𝓦.W) → w654877) : ∑ θ : S → P → 𝓦.W, Φ (w946033 en sl θ) =
      ∑ y : V → P × Fin z → 𝓦.W, v777704 (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) * Φ y *
        v777704 (w265480 en (fun _ => M) y) := by
  refine Fintype.sum_of_injective (w946033 (𝓦 := 𝓦) en sl) (fun θ θ' h => funext₂ fun a p => ?_) _ _ (fun y hy => ?_)
    fun θ => ?_
  · rw [← w047822 (en := en) hi θ ⟨true, rfl⟩, h, w047822 hi θ' ⟨true, rfl⟩]
  · by_contra w713276
    have w747348 := w703454 (right_ne_zero_of_mul w713276)
    have w583709 := w703454 (left_ne_zero_of_mul (left_ne_zero_of_mul w713276))
    refine hy ⟨fun a p => y (en p true) (p, sl a), funext₂ fun v ⟨p, s⟩ => ?_⟩
    by_cases hQ : (∃ b, en p b = v) ∧ s < M
    · obtain ⟨a, rfl⟩ := (hr s).2 hQ.2
      rw [w047822 hi _ hQ.1]
      obtain ⟨_ | _, rfl⟩ := hQ.1
      exacts [(w747348 p _ hQ.2).symm, rfl]
    · rw [w583709 v (p, s) hQ, w946033]
      split_ifs with h
      · exact Function.extend_apply' _ _ _ fun e => hQ ⟨h, (hr s).1 e⟩
      · rfl
  · rw [w147641, w147641, one_mul, mul_one]
    · intro p s hs
      obtain ⟨a, rfl⟩ := (hr s).2 hs
      rw [w047822 hi _ ⟨false, rfl⟩, w047822 hi _ ⟨true, rfl⟩]
    · intro v s hQ
      rw [w946033]
      split_ifs with h
      · exact Function.extend_apply' _ _ _ fun e => hQ ⟨h, (hr _).1 e⟩
      · rfl

variable [hz : Fact (2 ≤ z)]
def w238639 (z : ℕ) [hz : Fact (2 ≤ z)] (n : ℕ) : Fin z := ⟨n % z, Nat.mod_lt _ (by have := hz.out; omega)⟩
lemma w547857 {n : ℕ} (h : n < z) : (w238639 z n : ℕ) = n := Nat.mod_eq_of_lt h

def w166318 (eg : V → E → P) {m : ℕ} (A : V → (Λ ⊕ E × Fin m → 𝓦.W) → w654877) (on : Prop) (o : ℕ) (v : V)
    (w : Λ ⊕ P × Fin z → 𝓦.W) : w654877 :=
  if on then A v fun l => w (l.map id fun q => (eg v q.1, w238639 z (o + q.2))) else 1

lemma w483321 (eg : V → E → P) {m : ℕ} {A : V → (Λ ⊕ E × Fin m → 𝓦.W) → w654877} (hA : ∀ v, 𝓦.w588642 _ (A v)) (on : Prop)
    (o : ℕ) (v : V) : 𝓦.w588642 (Λ ⊕ P × Fin z) (w166318 eg A on o v) := by
  unfold w166318
  by_cases h : on
  · simpa only [h, ite_true] using w614186.comp (hA v) _
  · simpa only [h, ite_false] using 𝓦.w220534 1 (.inr rfl)

lemma w331252 (eg : V → E → P) (w135836 : ∀ v e, ∃ b, en (eg v e) b = v) (on : I → Prop) (m : I → ℕ)
    (A : ∀ i, V → (Λ ⊕ E × Fin (m i) → 𝓦.W) → w654877) (hA : ∀ i v, 𝓦.w588642 _ (A i v)) {wd : I → ℕ}
    (hw : ∀ i, wd i = if on i then m i else 0) (hM : M = ∑ i, wd i) (w229801 : M ≤ z) :
    w197049 (card V * (card P * M + o097893 on)) en (fun _ => M)
      (fun x => ∏ i, if on i then
        ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) else 1)
      (id : P × Fin z → P × Fin z) (fun v s => (∃ b, en s.1 b = v) ∧ s.2 < M)
      fun v i => w166318 eg (A i) (on i) (v187697 wd i) v := by
  refine ⟨fun v i => w483321 eg (hA i) _ _ v,
    sum_le_card_nsmul _ _ _ fun v _ => add_le_add ?_ (w623061 fun i hi => ?_), fun x => ?_⟩
  · rw [w388438]
    refine sum_le_card_nsmul _ _ _ fun p _ => (w623061 fun s h => h.2).trans ?_
    simp [w831099, Fin.card_filter_val_lt]
  · by_contra h
    exact hi (funext fun w => ite_eq_right h)
  let sl : (Σ i : {i // on i}, Fin (m i)) → Fin z := fun a => w238639 z (v187697 wd a.1 + a.2)
  have lt : ∀ a : Σ i : {i // on i}, Fin (m i), a.2 < wd a.1 := fun a => by rw [hw, ite_eq_left a.1.2]; exact a.2.2
  have w515962 : ∀ a : Σ i : {i // on i}, Fin (m i), v187697 wd a.1 + a.2 < M := fun a =>
    (Nat.add_lt_add_left (lt a) _).trans_le (hM ▸ w521484 wd a.1)
  have val : ∀ a, (sl a : ℕ) = v187697 wd a.1 + a.2 := fun a => w547857 ((w515962 a).trans_le w229801)
  have hi : sl.Injective := fun a a' h => by
    have h := congrArg Fin.val h
    rw [val, val] at h
    have e := Subtype.ext (w095867 (lt a) (lt a') h)
    obtain ⟨i, k⟩ := a
    obtain ⟨i', k'⟩ := a'
    obtain rfl : i = i' := e
    rw [show k = k' from Fin.ext (Nat.add_left_cancel h)]
  have hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M := fun s => by
    refine ⟨fun ⟨a, e⟩ => e ▸ val a ▸ w515962 a, fun hs => ?_⟩
    obtain ⟨i, k, hk, e⟩ := w315633 (hM ▸ hs)
    have ho : on i := by
      by_contra ho
      simp [hw, ho] at hk
    rw [hw, ite_eq_left ho] at hk
    exact ⟨⟨⟨i, ho⟩, k, hk⟩, Fin.ext ((val _).trans e)⟩
  simp only [prod_mul_distrib, w781523, id]
  rw [← w275146 hi hr fun y => ∏ v, ∏ i, w166318 eg (A i) (on i) (v187697 wd i) v (Sum.elim (x v) (y v))]
  have sub : ∀ T : I → w654877, (∏ i, if on i then T i else 1) = ∏ i : {i // on i}, T i := fun T => by
    rw [← prod_filter]; exact prod_subtype _ (by simp) T
  have comm : ∀ i, ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) =
      ∑ θ : Fin (m i) → P → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ q.2 (eg v q.1)) := fun i =>
    Fintype.sum_equiv (Equiv.piComm fun _ _ => 𝓦.W) _ _ fun _ => rfl
  simp only [sub, comm, w166318, ← w161527]
  refine sum_congr rfl fun θ _ => ?_
  rw [prod_comm]
  refine prod_congr rfl fun v _ => prod_congr rfl fun i _ => congrArg _ (funext ?_)
  rintro (l | ⟨e, k⟩)
  · rfl
  · exact (w047822 hi θ (w135836 v e) ⟨i, k⟩).symm

lemma w197049.guard [Nonempty V] {n : P → ℕ} {g : (V → Λ → 𝓦.W) → w654877} {cl : P × Fin z → U} {lv : V → U → Prop}
    {op : V → C → (Λ ⊕ U → 𝓦.W) → w654877} (h : w197049 N en n g cl lv op) (w757149 : I → Prop) :
    w197049 (N + card V * o097893 w757149) en n (fun x => v777704 (∀ i, ¬ w757149 i) * g x) cl lv
      fun v (c : C ⊕ I) => c.elim (op v) fun i _ => v777704 (¬ w757149 i) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun x => ?_⟩
  · rintro v (c | i)
    · exact h1 v c
    · exact 𝓦.w220534 _ (by by_cases h : w757149 i; exacts [.inl (w689352 (not_not.2 h)), .inr (w147641 h)])
  · simp only [w795530, ← add_assoc, sum_add_distrib] at h2 ⊢
    refine add_le_add h2 (sum_le_card_nsmul _ _ _ fun v _ => w623061 fun i hi => ?_)
    by_contra h
    exact hi (funext fun _ => w147641 h)
  · simp only [h3, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_assoc, prod_mul_distrib, w781523,
      mul_sum, forall_const]
    exact sum_congr rfl fun y _ => by ring

end w261637

end
end w357961.v810778.v900361

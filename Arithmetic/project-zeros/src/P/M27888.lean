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
  have hw : w i = ∑ i', if i' = i then w i' else 0 := by simp
  rw [v187697, hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rcases lt_trichotomy (Fintype.equivFin I i') (Fintype.equivFin I i) with h | h | h
  · have : i' ≠ i := fun e => by subst e; exact lt_irrefl _ h
    simp [h, h.le, this]
  · obtain rfl := (Fintype.equivFin I).injective h
    simp
  · have : i' ≠ i := fun e => by subst e; exact lt_irrefl _ h
    simp [not_lt.2 h.le, not_le.2 h, this]

lemma w005418 (h : Fintype.equivFin I i < Fintype.equivFin I i') : v187697 w i + w i ≤ v187697 w i' := by
  rw [w352471, v187697]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans_lt h) h2
  · exact Nat.zero_le _
  · exact le_rfl

lemma w521484 (w : I → ℕ) (i : I) : v187697 w i + w i ≤ ∑ i, w i := by
  rw [w352471]
  exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp

lemma w095867 (hk : k < w i) (hk' : k' < w i') (h : v187697 w i + k = v187697 w i' + k') : i = i' := by
  rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I i') with h' | h' | h'
  · have := w005418 (w := w) h'; omega
  · exact (Fintype.equivFin I).injective h'
  · have := w005418 (w := w) h'; omega

lemma w315633 (hs : s < ∑ i, w i) : ∃ i k, k < w i ∧ v187697 w i + k = s := by
  let f : (Σ i, Fin (w i)) → Fin (∑ i, w i) := fun a =>
    ⟨v187697 w a.1 + a.2, by have := w521484 w a.1; omega⟩
  have hf : f.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h : v187697 w i + k = v187697 w i' + k' := congrArg Fin.val h
    obtain rfl := w095867 k.2 k'.2 h
    obtain rfl : k = k' := Fin.ext (by omega)
    rfl
  obtain ⟨⟨i, k⟩, hk⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩).2 ⟨s, hs⟩
  exact ⟨i, k, k.2, congrArg Fin.val hk⟩
end w650810

variable {𝓦 : w614186} {V P E I S Λ U C : Type} [Fintype V] [Fintype P] [Fintype I] [Fintype S] [Fintype U] [Fintype C]
  {z M N : ℕ} {en : P → Bool → V}

def w946033 (en : P → Bool → V) (sl : S → Fin z) (θ : S → P → 𝓦.W) (v : V) (s : P × Fin z) : 𝓦.W :=
  if ∃ b, en s.1 b = v then Function.extend sl (fun a => θ a s.1) 0 s.2 else 0

lemma w047822 {sl : S → Fin z} (hi : sl.Injective) (θ : S → P → 𝓦.W) {v : V} {p : P} (h : ∃ b, en p b = v)
    (a : S) : w946033 en sl θ v (p, sl a) = θ a p := by
  simp [w946033, h, hi.extend_apply]

lemma w275146 {sl : S → Fin z} (hi : sl.Injective) (hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M)
    (Φ : (V → P × Fin z → 𝓦.W) → w654877) : ∑ θ : S → P → 𝓦.W, Φ (w946033 en sl θ) =
      ∑ y : V → P × Fin z → 𝓦.W, v777704 (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) * Φ y *
        v777704 (w265480 en (fun _ => M) y) := by
  have h0 : ∀ (θ : S → P → 𝓦.W) v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → w946033 en sl θ v s = 0 := by
    intro θ v s hs
    unfold w946033
    split_ifs with w573381
    · exact Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hs ⟨w573381, (hr _).1 ⟨a, ha⟩⟩
    · rfl
  have hg : ∀ θ : S → P → 𝓦.W, w265480 en (fun _ => M) (w946033 en sl θ) := by
    intro θ p j hj
    obtain ⟨a, rfl⟩ := (hr j).2 hj
    rw [w047822 hi θ ⟨false, rfl⟩, w047822 hi θ ⟨true, rfl⟩]
  refine Finset.sum_of_injOn (w946033 en sl) (fun θ _ θ' _ h => ?_) (by simp [Set.MapsTo])
    (fun y _ hy => ?_) (fun θ _ => ?_)
  · funext a p
    have := congrFun (congrFun h (en p false)) (p, sl a)
    rwa [w047822 hi θ ⟨false, rfl⟩, w047822 hi θ' ⟨false, rfl⟩] at this
  · by_contra w713276
    have h1 := w703454 (left_ne_zero_of_mul (left_ne_zero_of_mul w713276))
    have h2 := w703454 (right_ne_zero_of_mul w713276)
    refine hy ⟨fun a p => y (en p true) (p, sl a), by simp, funext fun v => funext fun s => ?_⟩
    obtain ⟨p, j⟩ := s
    by_cases hs : (∃ b, en p b = v) ∧ j < M
    · obtain ⟨⟨b, rfl⟩, hM⟩ := hs
      obtain ⟨a, rfl⟩ := (hr j).2 hM
      rw [w047822 hi _ ⟨b, rfl⟩]
      cases b
      · exact (h2 p (sl a) hM).symm
      · rfl
    · rw [h0 _ _ _ hs, h1 v _ hs]
  · rw [w147641 (h0 θ), w147641 (hg θ)]
    ring

variable [hz : Fact (2 ≤ z)]
def w238639 (z : ℕ) [hz : Fact (2 ≤ z)] (n : ℕ) : Fin z := ⟨n % z, Nat.mod_lt _ (by have := hz.out; omega)⟩
lemma w547857 {n : ℕ} (h : n < z) : (w238639 z n : ℕ) = n := by
  simp [w238639, Nat.mod_eq_of_lt h]

def w166318 (eg : V → E → P) {m : ℕ} (A : V → (Λ ⊕ E × Fin m → 𝓦.W) → w654877) (on : Prop) (o : ℕ) (v : V)
    (w : Λ ⊕ P × Fin z → 𝓦.W) : w654877 :=
  if on then A v fun l => w (l.map id fun q => (eg v q.1, w238639 z (o + q.2))) else 1

lemma w483321 (eg : V → E → P) {m : ℕ} {A : V → (Λ ⊕ E × Fin m → 𝓦.W) → w654877} (hA : ∀ v, 𝓦.w588642 _ (A v)) (on : Prop)
    (o : ℕ) (v : V) : 𝓦.w588642 (Λ ⊕ P × Fin z) (w166318 eg A on o v) := by
  unfold w166318
  split_ifs
  · exact w614186.comp (hA v) _
  · exact 𝓦.w220534 1 (.inr rfl)

lemma w331252 (eg : V → E → P) (w135836 : ∀ v e, ∃ b, en (eg v e) b = v) (on : I → Prop) (m : I → ℕ)
    (A : ∀ i, V → (Λ ⊕ E × Fin (m i) → 𝓦.W) → w654877) (hA : ∀ i v, 𝓦.w588642 _ (A i v)) {wd : I → ℕ}
    (hw : ∀ i, wd i = if on i then m i else 0) (hM : M = ∑ i, wd i) (w229801 : M ≤ z) :
    w197049 (card V * (card P * M + o097893 on)) en (fun _ => M)
      (fun x => ∏ i, if on i then
        ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) else 1)
      (id : P × Fin z → P × Fin z) (fun v s => (∃ b, en s.1 b = v) ∧ s.2 < M)
      fun v i => w166318 eg (A i) (on i) (v187697 wd i) v := by
  have hm : ∀ i, on i → wd i = m i := fun i h => by rw [hw, ite_eq_left h]
  have hle : ∀ i, v187697 wd i + wd i ≤ M := fun i => hM ▸ w521484 wd i
  let sl : (Σ i : {i // on i}, Fin (m i)) → Fin z := fun a => w238639 z (v187697 wd a.1.1 + a.2)
  have w721173 : ∀ a, (sl a : ℕ) = v187697 wd a.1.1 + a.2 := fun a => w547857 (by
    have := hle a.1.1; have := hm _ a.1.2; have := a.2.2; omega)
  have hi : sl.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h := congrArg Fin.val h
    simp only [w721173] at h
    obtain rfl : i = i' := Subtype.ext (w095867 (by rw [hm _ i.2]; exact k.2) (by rw [hm _ i'.2]; exact k'.2) h)
    obtain rfl : k = k' := Fin.ext (by omega)
    rfl
  have hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M := by
    intro s
    constructor
    · rintro ⟨⟨i, k⟩, rfl⟩
      simp only [w721173]
      have := hle i.1; have := hm _ i.2; have := k.2; omega
    · intro hs
      obtain ⟨i, k, hk, he⟩ := w315633 (w := wd) (hM ▸ hs)
      have hon : on i := by_contra fun h => by rw [hw, ite_eq_right h] at hk; omega
      exact ⟨⟨⟨i, hon⟩, ⟨k, hm i hon ▸ hk⟩⟩, Fin.ext (by rw [w721173]; exact he)⟩
  have hoff : ∀ i v (w : Λ ⊕ P × Fin z → 𝓦.W), ¬ on i → w166318 eg (A i) (on i) (v187697 wd i) v w = 1 := fun _ _ _ hn => ite_eq_right hn
  refine ⟨fun v i => w483321 eg (hA i) _ _ v, ?_, fun x => ?_⟩
  ·
    have hl : ∀ v, o097893 (fun s : P × Fin z => (∃ b, en s.1 b = v) ∧ s.2 < M) ≤ card P * M := fun v => by
      rw [w388438]
      calc _ ≤ ∑ p : P, o097893 (fun j : Fin z => (j : ℕ) < M) :=
            Finset.sum_le_sum fun p _ => w623061 fun j h => h.2
        _ = card P * M := by simp [w831099, Fin.card_filter_val_lt, min_eq_right w229801]
    have ho : ∀ v, o097893 (fun i => w166318 eg (A i) (on i) (v187697 wd i) v ≠ 1) ≤ o097893 on := fun v =>
      w623061 fun i h => by_contra fun hn => h (funext fun w => hoff i v w hn)
    calc _ ≤ ∑ v : V, (card P * M + o097893 on) :=
          Finset.sum_le_sum fun v _ => Nat.add_le_add (hl v) (ho v)
      _ = _ := by simp
  ·
    have hF : ∀ (θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W) (i : {i // on i}) v,
        w166318 eg (A i) (on i) (v187697 wd i) v (Sum.elim (x v) (w946033 en sl θ v)) =
          A i v (Sum.elim (x v) fun q => θ ⟨i, q.2⟩ (eg v q.1)) := by
      intro θ i v
      rw [w166318, ite_eq_left i.2]
      congr 1
      funext l
      rcases l with l | q
      · rfl
      · exact w047822 hi θ (w135836 v q.1) ⟨i, q.2⟩
    dsimp only
    symm
    calc _ = ∑ y : V → P × Fin z → 𝓦.W, v777704 (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) *
            (∏ v, ∏ i, w166318 eg (A i) (on i) (v187697 wd i) v (Sum.elim (x v) (y v))) *
              v777704 (w265480 en (fun _ => M) y) :=
          Finset.sum_congr rfl fun y _ => by
            simp only [Finset.prod_mul_distrib, w357961.v810778.w781523, id]
      _ = ∑ θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W,
            ∏ v, ∏ i, w166318 eg (A i) (on i) (v187697 wd i) v (Sum.elim (x v) (w946033 en sl θ v)) :=
          (w275146 hi hr _).symm
      _ = ∑ θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W,
            ∏ i : {i // on i}, ∏ v, A i v (Sum.elim (x v) fun q => θ ⟨i, q.2⟩ (eg v q.1)) := by
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [Finset.prod_comm, ← Finset.prod_filter_of_ne (p := on) fun i _ h => by_contra fun hn =>
              h (Finset.prod_eq_one fun v _ => hoff i v _ hn),
            Finset.prod_subtype (p := on) (univ.filter on) (by simp)]
          exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun v _ => hF θ i v
      _ = ∏ i : {i // on i}, ∑ u : Fin (m i) → P → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => u q.2 (eg v q.1)) :=
          w161527 (U := fun i : {i // on i} => Fin (m i)) fun i (u : Fin (m i) → P → 𝓦.W) => ∏ v, A i v (Sum.elim (x v) fun q => u q.2 (eg v q.1))
      _ = _ := by
          symm
          rw [← Finset.prod_filter_of_ne (p := on) fun i _ h => by_contra fun hn => h (ite_eq_right hn),
            Finset.prod_subtype (p := on) (univ.filter on) (by simp)]
          exact Finset.prod_congr rfl fun i _ => by
            rw [ite_eq_left i.2]
            exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ => rfl

lemma w197049.guard [Nonempty V] {n : P → ℕ} {g : (V → Λ → 𝓦.W) → w654877} {cl : P × Fin z → U} {lv : V → U → Prop}
    {op : V → C → (Λ ⊕ U → 𝓦.W) → w654877} (h : w197049 N en n g cl lv op) (w757149 : I → Prop) :
    w197049 (N + card V * o097893 w757149) en n (fun x => v777704 (∀ i, ¬ w757149 i) * g x) cl lv
      fun v (c : C ⊕ I) => c.elim (op v) fun i _ => v777704 (¬ w757149 i) := by
  refine ⟨fun v c => ?_, ?_, fun x => ?_⟩
  · rcases c with c | i
    · exact h.1 v c
    · refine 𝓦.w220534 (v777704 (¬ w757149 i)) ?_
      by_cases hb : w757149 i <;> simp [v777704, hb]
  · dsimp only
    have hb : ∀ v, o097893 (fun c : C ⊕ I => c.elim (op v) (fun i _ => v777704 (¬ w757149 i)) ≠ 1) ≤
        o097893 (op v · ≠ 1) + o097893 w757149 := fun v => by
      rw [w795530]
      exact Nat.add_le_add_left (w623061 fun i hi => by_contra fun hb => hi (funext fun _ => by simp [v777704, hb])) _
    calc _ ≤ ∑ v, (o097893 (lv v) + o097893 (op v · ≠ 1) + o097893 w757149) :=
          Finset.sum_le_sum fun v _ => by have := hb v; omega
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        exact Nat.add_le_add_right h.2.1 _
  · dsimp only
    rw [h.2.2 x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib,
      w357961.v810778.w781523, forall_const]
    ring

end w261637

end
end w357961.v810778.v900361

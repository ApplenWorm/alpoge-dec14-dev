module

public import P.M78752

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι κ J w613442 Kv : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype w613442] [Fintype Kv] {s s' : ℕ}
def v458770 (u f : F) : w654877 := if u = 1 then v777704 (f = 1) else if f = 1 then -1 else 1
lemma w134182 {α : Type} {P : α → Prop} {f : α → α} {W : α → w654877} (e : ∀ a, f (f a) = a) (h : ∀ a, P a → P (f a))
    (w : ∀ a, P a → W (f a) = -W a) (a) : W a * v777704 (P a) + W (f a) * v777704 (P (f a)) = 0 := by
  rw [propext (⟨fun o => e a ▸ h _ o, h a⟩ : P (f a) ↔ P a)]
  by_cases q : P a <;> simp [q, w]
lemma w678127 {A : Type} [Fintype A] {p : A → Prop} {q : Prop} {W : A → w654877} (a : A) (w : W a = 1)
    (h : ∀ b, p b ↔ b = a ∧ q) : ∑ b, W b * v777704 (p b) = v777704 q := by
  simp only [h, ← w123454, mul_left_comm (W _), w967944, w, one_mul]
lemma w109154 {k : ℕ} (w513829 : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → w654877)
    (r : J × ((Unit ⊕ w613442) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A), card A ≤ card J * (card Kv + 2 * k + 2) ∧
    w516496 (card J * (card Kv + 2 * k + 3)) L ∧ (∀ x, w849728 (L x)) ∧ ∀ x : J × ((Bool ⊕ w613442) ⊕ Kv) → F,
      w682678 x = ∑ a, L (Sum.elim x a) * v648205 fun i => Sum.elim x a (r i) := by
  obtain ⟨e, e0⟩ : ∃ e : J ↪ (Fin (k + 1) → F), ∀ j, e j 0 = 0 := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin k → F) (by simpa using w513829)
    exact ⟨⟨fun j => Fin.cons 0 (e j), (Fin.cons_right_injective _).comp e.injective⟩, fun _ => rfl⟩
  refine ⟨J × (Kv ⊕ Bool × Fin (k + 1)), inferInstance, _, fun y => y.2.elim (fun t => .inl (y.1, .inl (t.map (fun _ => true) id)))
    fun t => .inr (y.1, t), by simp [mul_add, add_assoc], w550935 (w516496.mul (w613196 fun j => w516496.val (.v910903 (.inr (j, .inr (false, 0))))
      (.v910903 (.inr (j, .inr (true, 0)))) (.v910903 (.inr (j, .inr (true, 0)))) fun u v _ => v458770 0 (u + v)) (w624417 fun j => w782360 (w624417 fun t => w722664 (.v910903 (.inr (j, .inl t)))
      (.v910903 (.inl (j, .inl (.inl true)))) (.v910903 (.inl (j, .inr t))) fun u a v => u = a * v) (w624417 fun t : Bool × _ =>
      w722664 (.v910903 (.inr (j, .inr t))) (.v910903 (.inl (j, .inl (.inl true)))) (.v910903 (.inl (j, .inl (.inl false)))) fun u a r =>
      (a = 0 → u = 0) ∧ (a = 1 → decide (r = 1) = t.1 → u = e j t.2)))) (by simp; linarith),
    fun _ => (w849728.v227210 fun _ => by unfold v458770; w356400).mul (w849728.v777704 _), fun x => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, v648205, mul_assoc, w123454, w682678, Sum.forall, Sum.map_inl, Sum.map_inr, id, forall_const, Prod.forall]
  generalize hc : (fun j k => x (j, .inl k)) = c
  simp only [congrFun₂ hc]
  have w723876 : ∀ i j, decide (c i (.inl false) = 1) = decide (c j (.inl false) = 1) ↔ c i (.inl false) = c j (.inl false) :=
    fun i j => by generalize c i _ = p, c j _ = q; revert p q; decide
  have ac := fun j => w506225 (c j (.inl true))
  by_cases q : ∀ i, c i (.inl true) = 1 → ∃ j, v244647 c i j ∧ c i (.inl false) ≠ c j (.inl false)
  · choose! μ hμ using q
    refine (w678127 (fun y => c y.1 (.inl true) * y.2.elim (fun t => x (y.1, .inr t)) fun t =>
      e (if decide (c y.1 (.inl false) = 1) = t.1 then y.1 else μ y.1) t.2) (by simp [e0, v458770]) fun a => ⟨?_, ?_⟩).symm
    · rintro ⟨h1, h2⟩
      have m := fun i j (m : v244647 c i j) => h2 i j ⟨m.1.trans m.2.1.symm, m.2.2⟩
      have u : ∀ i j, v244647 c i j → c i (.inl false) = c j (.inl false) → i = j := fun i j o r => e.injective (funext fun t =>
        (((h1 i).2 _ t).2 o.1 rfl).symm.trans (((m i j o).2 _ t).trans (((h1 j).2 _ t).2 o.2.1 (by rw [r]))))
      refine ⟨funext ?_, fun i o => ⟨_, (hμ i o).1, (hμ i o).2, fun j p => or_iff_not_imp_left.2 fun n =>
        (u _ _ ⟨(hμ i o).1.2.1, p.2.1, fun t => ((hμ i o).1.2.2 t).symm.trans (p.2.2 t)⟩ ?_).symm⟩, fun i j o t => by
        simpa [(h1 _).1, o.1, o.2.1] using (m i j o).1 t⟩
      · rintro ⟨j, t | ⟨b, t⟩⟩
        · exact (h1 j).1 t
        rcases ac j with o | o
        · simp [o, ((h1 j).2 b t).1 o]
        simp only [o, one_mul, Sum.elim_inr]; split_ifs with r
        · exact ((h1 j).2 b t).2 o r
        · exact ((m _ _ (hμ j o).1).2 b t).trans (((h1 _).2 b t).2 (hμ j o).1.2.1 (by have := mt (w723876 _ _).1 (hμ j o).2; grind))
      · have := mt (w723876 _ _).1 (hμ i o).2; have := mt (w723876 _ _).1 (mt (u i j p) (Ne.symm n))
        exact (w723876 _ _).1 (by grind)
    · rintro ⟨rfl, h1, h2⟩
      refine ⟨fun j => ⟨fun _ => rfl, fun b t => ⟨fun o => by simp [o], fun o r => by simp [o, r]⟩⟩, fun i j o => ?_⟩
      rcases ac i with r | r
      · simp [← o.1, r]
      have m : v244647 c i j := ⟨r, o.1 ▸ r, o.2⟩
      refine ⟨fun t => by simp [o.1, h2 i j m], fun b t => ?_⟩
      obtain ⟨l, l1, w079641, w166225⟩ := h1 i r
      rcases w166225 j m with rfl | rfl
      · rfl
      have a1 := (w166225 _ (hμ i r).1).resolve_left fun p => (hμ i r).2 (by rw [p])
      have a2 := (w166225 (μ j) ⟨r, (hμ j m.2.1).1.2.1, fun t => (o.2 t).trans ((hμ j m.2.1).1.2.2 t)⟩).resolve_right
        fun p => (hμ j m.2.1).2 (by rw [p])
      have := mt (w723876 _ _).1 w079641
      simp only [o.1, a1, a2, Sum.elim_inr]; congr 2; grind
  rw [w689352 fun o => q fun i r => (o.1 i r).imp fun _ o => ⟨o.1, o.2.1⟩]
  push Not at q
  obtain ⟨i, w674330, w399631⟩ := q
  let δ : J × (Kv ⊕ Bool × Fin (k + 1)) → F := fun y => v777704 (v244647 c i y.1 ∧ y.2 = .inr (!decide (c i (.inl false) = 1), 0))
  have w396367 : ∀ a, a + δ + δ = a := fun a => by ext; simp [add_assoc, CharTwo.add_self_eq_zero]
  refine (sum_ninvolution (· + δ) (w134182 w396367 ?_ fun a ⟨h1, h2⟩ => ?_) (fun a _ o => by
    simpa [δ, v244647, w674330] using congrFun o (i, .inr (!decide (c i (.inl false) = 1), 0))) (fun _ => mem_univ _) w396367).symm
  swap
  · have u : ∀ j, v244647 c i j ↔ j = i := fun j => ⟨fun o => e.injective (funext fun t => (((h1 j).2 _ t).2 o.2.1
      (by rw [w399631 j o])).symm.trans (((h2 i j ⟨o.1.trans o.2.1.symm, o.2.2⟩).2 _ t).symm.trans (((h1 i).2 _ t).2 o.1 rfl))),
      by rintro rfl; exact ⟨w674330, w674330, fun _ => rfl⟩⟩
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), ← neg_mul]
    refine congrArg₂ _ ?_ (prod_congr rfl fun j hj => by simp [δ, u, (mem_erase.1 hj).1])
    simp only [Pi.add_apply, δ, u]
    cases decide (c i (.inl false) = 1) <;> rcases w506225 (a (i, .inr (false, 0))) with p | p <;>
      rcases w506225 (a (i, .inr (true, 0))) with q | q <;> simp [p, q, v458770, CharTwo.add_self_eq_zero]
  refine fun a ⟨h1, h2⟩ => ⟨fun j => ⟨fun t => by simp [δ, (h1 j).1], fun b t => ⟨fun o => ?_, fun o r => ?_⟩⟩, fun j l o => ?_⟩
  · simp [δ, v244647, o, ((h1 j).2 b t).1 o]
  · rw [Pi.add_apply, ((h1 j).2 b t).2 o r, add_eq_left]
    exact w689352 fun p => by have := (w723876 _ _).2 (w399631 j p.1); grind
  · simp only [Pi.add_apply, δ, v244647, o.1, o.2, (h2 j l o).1, (h2 j l o).2, implies_true, and_self]
lemma w806831 {k : ℕ} (w513829 : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → w654877)
    (r : J × ((Unit ⊕ w613442) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A), card A ≤ card J * (card Kv + 2 * k + 2) ∧
    w516496 (card J * (card Kv + 2 * k + 3)) L ∧ ∀ x : J × ((Bool ⊕ w613442) ⊕ Kv) → F,
      w682678 x = ∑ a, L (Sum.elim x a) * v648205 fun i => Sum.elim x a (r i) :=
  let ⟨A, i, L, r, h1, h2, _, h3⟩ := w109154 w513829
  ⟨A, i, L, r, h1, h2, h3⟩

lemma w831517 {σ : ℕ} (h : card J ≤ 2 ^ σ) :
    w516496 (1000 * card J * (card w613442 + card Kv + 1) * (σ + 1) ^ 2) (v648205 (J := J) (w613442 := w613442) (Kv := Kv)) :=
  w987486 (w909573 _ J w613442 Kv σ (fun x j k => x (j, .inl k)) (fun x j k => x (j, .inr k)) h (fun _ _ => .v910903 _)
    fun _ _ => .v910903 _) fun x => by simp only [v648205, funext_iff]
variable {N k τ v b : ℕ}
lemma w043679 (w513829 : card J ≤ N) (hN : N ≤ 2 ^ k) (hb : card w613442 + card Kv + 2 * k + 4 ≤ b) :
    w516496 (1002 * (N * b * (k + 1) ^ 2)) (w682678 (J := J) (w613442 := w613442) (Kv := Kv)) := by
  obtain ⟨A, _, L, ρ, a1, a2, a3⟩ := w806831 (J := J) (w613442 := w613442) (Kv := Kv) (k := k) (by omega)
  have := (card J).zero_le
  have := (Nat.mul_le_mul w513829 (show card Kv + 2 * k + 3 ≤ b by omega)).trans (Nat.le_mul_of_pos_right _ (pow_pos k.succ_pos 2))
  refine w987486 (w550935 (w481191 (a2.mul (w550935 (s' := 1000 * N * b * (k + 1) ^ 2) (w609473 (w831517 (w513829.trans hN)) ρ)
    (by gcongr; simp; omega)))) (by linarith)) a3

def w105355 {n h : ℕ} (w983981 : Fin h → Kv) (z : Bool × Fin n × Kv → F) : w654877 :=
  v777704 (∀ p i, z (true, p, i) = z (false, Tuple.sort (fun q => w733006 fun b => z (false, q, w983981 b)) p, i))
lemma w365734 {n h : ℕ} (w983981 : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] : ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → w654877)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F), (∀ i, w843220 (r · i)) ∧
    w516496 (n * (5 * (h + τ) + 3)) L ∧ (∀ x, w849728 (L x)) ∧
    ∀ z, w105355 (n := n + 1) w983981 z = ∑ a, L (Sum.elim z a) * w682678 (r (Sum.elim z a)) := by
  refine ⟨_, fun x y => y.2.elim (Sum.elim (fun b => cond (b || y.1.1) 1 0) fun t => cond y.1.1 (x (.inr (y.1.2, t)))
    (w687516 τ y.1.2 t)) fun i => x (.inl (y.1.1, y.1.2, i)), ?_, w550935 (w624417 fun p : Fin n => w516496.v729578
    (fun b => .v910903 (.inl (true, p.castSucc, w983981 b))) (fun b => .v910903 (.inl (true, p.succ, w983981 b)))
    (fun b => .v910903 (.inr (p.castSucc, b))) fun b => .v910903 (.inr (p.succ, b))) (by simp), fun _ => w849728.v777704 _, fun z => ?_⟩
  · rintro ⟨⟨_ | _, p⟩, (_ | _) | _⟩ <;> first | exact .v910903 _ | exact .const _
  have w320296 : ∀ p : Fin (n + 1), w733006 (w687516 τ p) = p := fun p => w042790 (p.2.trans_le hn)
  have w554971 : ∀ p q : Fin (n + 1), (∀ t, w687516 τ p t = w687516 τ q t) ↔ p = q := fun p q =>
    ⟨fun e => Fin.ext (by rw [← w320296, funext e, w320296]), fun e _ => e ▸ rfl⟩
  have lex : ∀ (f : Fin (n + 1) → ℕ) (σ : Equiv.Perm (Fin (n + 1))), σ = Tuple.sort f ↔ ∀ p : Fin n,
      f (σ p.castSucc) * 2 ^ τ + σ p.castSucc < f (σ p.succ) * 2 ^ τ + σ p.succ := fun f σ => by
    rw [Tuple.eq_sort_iff', Fin.strictMono_iff_lt_succ]
    refine forall_congr' fun p => Prod.Lex.toLex_lt_toLex.trans ?_
    generalize σ p.castSucc = u, σ p.succ = v
    have := u.2; have := v.2
    rcases lt_trichotomy (f u) (f v) with o | o | o
    · simp [o]; nlinarith
    · simp [o]
    · simp [o.ne', o.not_gt]; nlinarith
  simp only [w105355, w682678, w123454, Sum.elim_inl, Sum.elim_inr, w071100, v244647, Bool.true_or, Bool.false_or, cond_true, true_and,
    forall_const]
  refine (v810778.w285766.w963056 (fun y => w687516 τ (Tuple.sort (fun q => w733006 fun b => z (false, q, w983981 b)) y.1) y.2) fun a =>
    ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩).symm
  · choose σ s1 s2 using fun p => show ∃ q : Fin (n + 1), (∀ t, a (p, t) = w687516 τ q t) ∧ ∀ p', (∀ t, a (p, t) = a (p', t)) → p' = p from by
      obtain ⟨⟨_ | _, q⟩, w802905, w538570, w179563⟩ := h2 (true, p)
      exacts [⟨q, w802905, fun p' e => by simpa using w179563 (true, p') e⟩, absurd rfl w538570]
    have e := fun p => h3 (true, p) (false, σ p) (s1 p)
    rw [← (lex _ (.ofBijective σ (Finite.injective_iff_bijective.1 fun p q o => s2 q p fun t => by rw [s1, s1, o]))).2
      (by simpa only [s1, e, w320296, Equiv.ofBijective_apply] using h1)]
    exact ⟨funext fun y => s1 _ _, e⟩
  · generalize hσ : Tuple.sort (α := ℕ) _ = σ at h1 h2
    subst h1
    refine ⟨by simpa only [h2, w320296] using (lex _ σ).1 hσ.symm, ?_, ?_⟩
    · rintro ⟨_ | _, p⟩
      · exact ⟨(true, σ.symm p), by simp, by simp, by rintro ⟨_ | _, q⟩ <;> simp +contextual [w554971, eq_comm (a := p), σ.eq_symm_apply]⟩
      · exact ⟨(false, σ p), by simp, by simp, by rintro ⟨_ | _, q⟩ <;> simp +contextual [w554971, eq_comm (a := q)]⟩
    · rintro ⟨_ | _, p⟩ ⟨_ | _, q⟩ <;> simp +contextual [w554971, h2]
lemma w678079 {n h : ℕ} (w983981 : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] : ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → w654877)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F), (∀ i, w843220 (r · i)) ∧
    w516496 (n * (5 * (h + τ) + 3)) L ∧ ∀ z, w105355 (n := n + 1) w983981 z = ∑ a, L (Sum.elim z a) * w682678 (r (Sum.elim z a)) :=
  let ⟨L, r, h1, h2, _, h3⟩ := w365734 w983981 hn
  ⟨L, r, h1, h2, h3⟩

end
end w357961.v810778

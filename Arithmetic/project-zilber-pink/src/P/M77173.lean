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
variable {ι κ J w613442 Kv : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype w613442] [Fintype Kv]
  {s s' : ℕ}
def v458770 (u f : F) : w654877 := if u = 1 then v777704 (f = 1) else if f = 1 then -1 else 1
private lemma w487923 (u f : F) : w849728 (v458770 u f) := by unfold v458770; w356400
private lemma w796771 : v458770 0 0 = 1 := by
  unfold v458770; rw [if_neg (by decide), if_neg (by decide)]
private lemma w105046 (a : F) : v458770 0 (a + 1) = -v458770 0 a := by
  have z : (0 : F) ≠ 1 := by decide
  have o : (1 : F) + 1 = 0 := by decide
  rcases w506225 a with rfl | rfl <;> simp [v458770, z, o]
lemma w134182 {α : Type} {P : α → Prop} {f : α → α} {W : α → w654877} (e : ∀ a, f (f a) = a)
    (h : ∀ a, P a → P (f a))
    (w : ∀ a, P a → W (f a) = -W a) (a) : W a * v777704 (P a) + W (f a) * v777704 (P (f a)) = 0 := by
  by_cases p : P a
  · rw [w147641 p, w147641 (h a p), w a p]; ring
  · rw [w689352 p, w689352 fun q => p (e a ▸ h _ q)]; ring
lemma w678127 {A : Type} [Fintype A] {p : A → Prop} {q : Prop} {W : A → w654877} (a : A) (w : W a = 1)
    (h : ∀ b, p b ↔ b = a ∧ q) : ∑ b, W b * v777704 (p b) = v777704 q := by
  rw [Fintype.sum_eq_single a fun b hb => by simp [h, hb]]; simp [h, w]
lemma w109154 {k : ℕ} (w513829 : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → w654877)
    (r : J × ((Unit ⊕ w613442) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A),
    card A ≤ card J * (card Kv + 2 * k + 2) ∧
    w516496 (card J * (card Kv + 2 * k + 3)) L ∧ (∀ x, w849728 (L x)) ∧ ∀ x : J × ((Bool ⊕ w613442) ⊕ Kv) → F,
      w682678 x = ∑ a, L (Sum.elim x a) * v648205 fun i => Sum.elim x a (r i) := by
  have w144612 : ∀ j, w733006 (w687516 k (Fintype.equivFin J j)) = Fintype.equivFin J j :=
    fun j => w042790 ((Fin.is_lt _).trans_le w513829)
  obtain ⟨e, he, he0⟩ : ∃ e : J → Fin (k + 1) → F, Function.Injective e ∧ ∀ j, e j 0 = 0 :=
    ⟨fun j => Fin.cons 0 (w687516 k (Fintype.equivFin J j)), fun i j h =>
      (Fintype.equivFin J).injective <|
      Fin.ext <| by simpa only [Fin.tail_cons, w144612] using congrArg (fun g => w733006 (Fin.tail g)) h,
      fun _ => Fin.cons_zero _ _⟩
  refine ⟨J × (Kv ⊕ Bool × Fin (k + 1)), inferInstance, fun y =>
    (∏ j, v458770 0 (y (.inr (j, .inr (true, 0))) + y (.inr (j, .inr (false, 0))))) *
    v777704 (∀ j, (∀ v, y (.inr (j, .inl v)) = y (.inl (j, .inl (.inl true))) * y (.inl (j, .inr v))) ∧
      ∀ w320200 : Bool × Fin (k + 1), (y (.inl (j, .inl (.inl true))) = 1 →
        (y (.inl (j, .inl (.inl false))) = 1 ↔ w320200.1 = true) → y (.inr (j, .inr w320200)) = e j w320200.2) ∧
        (y (.inl (j, .inl (.inl true))) ≠ 1 → y (.inr (j, .inr w320200)) = 0)),
    fun w => w.2.elim (fun u => .inl (w.1, .inl (u.map (fun _ => true) id))) fun c => .inr (w.1, c),
    le_of_eq (by
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]; ring),
    ?_, fun y => (w849728.v227210 fun _ => w487923 _ _).mul (w849728.v777704 _), fun x => ?_⟩
  · refine (w516496.mul (w613196 fun j => w516496.val (w843220.v910903 (.inr (j, .inr (true, 0))))
      (w843220.v910903 (.inr (j, .inr (false, 0)))) (w843220.v910903 (.inr (j, .inr (false, 0))))
      (fun u v _ => v458770 0 (u + v)) fun _ _ _ => w487923 _ _) (w624417 fun j => w782360
      (w624417 fun v => w722664 (w843220.v910903 (.inr (j, .inl v))) (w843220.v910903 (.inl (j, .inl (.inl true))))
        (w843220.v910903 (.inl (j, .inr v))) fun m a b => m = a * b)
      (w624417 fun w320200 => w722664 (w843220.v910903 (.inl (j, .inl (.inl true))))
        (w843220.v910903 (.inl (j, .inl (.inl false)))) (w843220.v910903 (.inr (j, .inr w320200)))
        fun a ρ m => (a = 1 → (ρ = 1 ↔ w320200.1 = true) → m = e j w320200.2) ∧ (a ≠ 1 → m = 0)))).mono
      (le_of_eq (by simp; ring)) fun _ => rfl
  let a := fun j => x (j, .inl (.inl true))
  let o := fun j => x (j, .inl (.inl false))
  let M := v244647 fun j k => x (j, .inl k)
  let W : (J × (Kv ⊕ Bool × Fin (k + 1)) → F) → w654877 := fun b =>
    ∏ j, v458770 0 (b (j, .inr (true, 0)) + b (j, .inr (false, 0)))
  let P : (J × (Kv ⊕ Bool × Fin (k + 1)) → F) → Prop := fun b =>
    (∀ j, (∀ v, b (j, .inl v) = a j * x (j, .inr v)) ∧
      ∀ w320200 : Bool × Fin (k + 1), (a j = 1 →
        (o j = 1 ↔ w320200.1) → b (j, .inr w320200) = e j w320200.2) ∧
        (a j ≠ 1 → b (j, .inr w320200) = 0)) ∧
    ∀ i j, (∀ u : Unit ⊕ w613442, x (i, .inl (u.map (fun _ => true) id)) =
      x (j, .inl (u.map (fun _ => true) id))) → ∀ w, b (i, w) = b (j, w)
  refine Eq.trans ?_ (Fintype.sum_congr (fun a => W a * v777704 (P a)) _ fun a =>
    ((congrArg (HMul.hMul (W a)) (w123454 _ _)).symm.trans (mul_assoc _ _ _).symm))
  have hU : ∀ i j, (∀ u : Unit ⊕ w613442, x (i, .inl (u.map (fun _ => true) id)) =
      x (j, .inl (u.map (fun _ => true) id))) ↔ a i = a j ∧
      ∀ t, x (i, .inl (.inr t)) = x (j, .inl (.inr t)) := fun i j => by simp [Sum.forall, a]
  have fl : ∀ (a c : F) (β : Bool), a ≠ c → ((c = 1 ↔ β) ↔ ¬(a = 1 ↔ β)) := by decide
  have two : ∀ a b c : F, a ≠ b → a ≠ c → b = c := by decide
  have mtr : ∀ i j l, M i j → M i l →
      M j l :=
    fun i j l m m' => ⟨m.2.1, m'.2.1, fun t => (m.2.2 t).symm.trans (m'.2.2 t)⟩
  have w871141 : ∀ b, P b → ∀ i j, M i j → ∀ w, b (i, w) = b (j, w) :=
    fun b hb i j m => hb.2 i j ((hU i j).2 ⟨m.1.trans m.2.1.symm, m.2.2⟩)
  have own : ∀ b, P b → ∀ j, a j = 1 → ∀ (β : Bool) t,
      (o j = 1 ↔ β) → b (j, .inr (β, t)) = e j t :=
    fun b hb j h β t hβ => ((hb.1 j).2 (β, t)).1 h hβ
  have w118672 : ∀ b, P b → ∀ i j, M i j →
      o i = o j → i = j :=
    fun b hb i j m hr => he (funext fun t => by
      rw [← own b hb i m.1 (decide (o i = 1)) t (by simp), w871141 b hb i j m,
        own b hb j m.2.1 (decide (o i = 1)) t (by simp [hr])])
  rw [w682678]
  by_cases H : ∀ i, a i = 1 → ∃ μ, M i μ ∧
      o i ≠ o μ
  · choose! μ hμ using H
    obtain ⟨a0, hm, hn⟩ : ∃ a0 : J × (Kv ⊕ Bool × Fin (k + 1)) → F,
        (∀ j v, a0 (j, .inl v) = a j * x (j, .inr v)) ∧ ∀ j β t,
        a0 (j, .inr (β, t)) = if a j = 1 then
          (if (o j = 1 ↔ β) then e j t else e (μ j) t) else 0 :=
      ⟨fun w => w.2.elim (fun v => a w.1 * x (w.1, .inr v)) fun w320200 =>
        if a w.1 = 1 then (if (o w.1 = 1 ↔ w320200.1)
          then e w.1 w320200.2 else e (μ w.1) w320200.2) else 0, fun _ _ => rfl, fun _ _ _ => rfl⟩
    symm
    refine w678127 a0 ?_ fun b => ?_
    · exact prod_eq_one fun j _ => by rw [hn, hn]; split_ifs <;> simp [he0, w796771]
    constructor
    · intro hb
      have other : ∀ i j, M i j →
          o i ≠ o j → j = μ i :=
        fun i j m hr => w118672 b hb j (μ i) (mtr i j (μ i) m (hμ i m.1).1) (two _ _ _ hr (hμ i m.1).2)
      refine ⟨funext fun ⟨j, w⟩ => ?_, fun i h => ⟨μ i, (hμ i h).1, (hμ i h).2, fun l m => ?_⟩,
        fun i j m v => ?_⟩
      · rcases w with v | ⟨β, t⟩
        · rw [hm]; exact (hb.1 j).1 v
        · rw [hn]; split_ifs with h1 h2
          · exact own b hb j h1 β t h2
          · rw [w871141 b hb j (μ j) (hμ j h1).1]
            exact own b hb _ (hμ j h1).1.2.1 β t ((fl _ _ β (hμ j h1).2).2 h2)
          · exact ((hb.1 j).2 (β, t)).2 h1
      · by_cases hr : o i = o l
        · exact .inl (w118672 b hb i l m hr).symm
        · exact .inr (other i l m hr)
      · have := w871141 b hb i j m (.inl v)
        have m1 : a i = 1 := m.1
        have w066881 : a j = 1 := m.2.1
        rw [(hb.1 i).1, (hb.1 j).1, m1, w066881, one_mul, one_mul] at this; exact this
    · rintro ⟨rfl, w573381, w107972⟩
      have uniq : ∀ i l, M i l → l = i ∨ l = μ i := fun i l m => by
        obtain ⟨j, -, -, w177911⟩ := w573381 i m.1
        rcases w177911 (μ i) (hμ i m.1).1 with h | h
        · exact absurd (congrArg o h.symm) (hμ i m.1).2
        · rw [h]; exact w177911 l m
      refine ⟨fun j => ⟨hm j, fun ⟨β, t⟩ => ⟨fun h1 h2 => by rw [hn, if_pos h1, if_pos h2],
        fun h1 => by rw [hn, if_neg h1]⟩⟩, fun i j hij => ?_⟩
      obtain ⟨ha, w111155⟩ := (hU i j).1 hij
      rintro (v | ⟨β, t⟩)
      · rw [hm, hm, ha]
        rcases w506225 (a j) with h | h
        · rw [h, zero_mul, zero_mul]
        · rw [w107972 i j ⟨ha.trans h, h, w111155⟩ v]
      · rw [hn, hn, ha]
        by_cases h : a j = 1
        · rw [if_pos h, if_pos h]
          have m : M i j := ⟨ha.trans h, h, w111155⟩
          rcases uniq i j m with rfl | hj
          · rfl
          rcases uniq j i (mtr i j i m ⟨m.1, m.1, fun _ => rfl⟩) with rfl | hi
          · rfl
          have hr : o i ≠ o j := by
            rw [hj]; exact (hμ i m.1).2
          rw [← hj, ← hi]
          by_cases hA : (o i = 1 ↔ β)
          · rw [if_pos hA, if_neg fun hB => (fl _ _ β hr).1 hB hA]
          · rw [if_neg hA, if_pos ((fl _ _ β hr).2 hA)]
        · rw [if_neg h, if_neg h]
  · push_neg at H
    obtain ⟨i, hi, hno⟩ := H
    have w804906 : M i i := ⟨hi, hi, fun _ => rfl⟩
    refine (w689352 ?_).trans ?_
    · rintro ⟨w573381, -⟩; obtain ⟨j, m, r, -⟩ := w573381 i hi; exact r (hno j m)
    obtain ⟨δ, w728815, w227763⟩ : ∃ δ : J × (Kv ⊕ Bool × Fin (k + 1)) → F, (∀ j v, δ (j, .inl v) = 0) ∧
        ∀ j β t, δ (j, .inr (β, t)) = if M i j ∧
          ¬(o i = 1 ↔ β) ∧ t = 0 then 1 else 0 :=
      ⟨fun w => w.2.elim (fun _ => 0) fun w320200 => if M i w.1 ∧
        ¬(o i = 1 ↔ w320200.1) ∧ w320200.2 = 0 then 1 else 0,
        fun _ _ => rfl, fun _ _ _ => rfl⟩
    have cls : ∀ b, P b → ∀ j, M i j → j = i :=
      fun b hb j m => (w118672 b hb i j m (hno j m)).symm
    have hP : ∀ b, P b → P (b + δ) := fun b hb =>
      ⟨fun j => ⟨fun v => by rw [Pi.add_apply, w728815, add_zero]; exact (hb.1 j).1 v,
        fun ⟨β, t⟩ => ⟨fun h1 h2 => by
          rw [Pi.add_apply, w227763, if_neg, add_zero]
          · exact ((hb.1 j).2 (β, t)).1 h1 h2
          · exact fun c => c.2.1 (by rwa [hno j c.1]),
        fun h1 => by
          rw [Pi.add_apply, w227763, if_neg, add_zero]
          · exact ((hb.1 j).2 (β, t)).2 h1
          · exact fun c => h1 c.1.2.1⟩⟩,
      fun i' j' hij w => by
        obtain ⟨ha, w111155⟩ := (hU i' j').1 hij
        have hm : M i i' ↔ M i j' :=
          ⟨fun m => ⟨m.1, ha.symm.trans m.2.1, fun t => (m.2.2 t).trans (w111155 t)⟩,
           fun m => ⟨m.1, ha.trans m.2.1, fun t => (m.2.2 t).trans (w111155 t).symm⟩⟩
        rcases w with v | ⟨β, t⟩
        · rw [Pi.add_apply, Pi.add_apply, w728815, w728815, hb.2 i' j' hij]
        · rw [Pi.add_apply, Pi.add_apply, w227763, w227763, hb.2 i' j' hij, hm]⟩
    have hW : ∀ b, P b → W (b + δ) = -W b := fun b hb => by
      have hd : ∀ j, j ≠ i → ∀ β, δ (j, .inr (β, 0)) = 0 := fun j hj β => by
        rw [w227763, if_neg]; exact fun c => hj (cls b hb j c.1)
      have hdi : δ (i, .inr (true, 0)) + δ (i, .inr (false, 0)) = 1 := by
        have z : (0 : F) ≠ 1 := by decide
        rw [w227763, w227763]; rcases w506225 (o i) with h | h <;> simp [h, w804906, z]
      show ∏ j, _ = -∏ j, _
      rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i), ← neg_mul]
      congr 1
      · rw [Pi.add_apply, Pi.add_apply, add_add_add_comm, hdi, w105046]
      · exact prod_congr rfl fun j hj => by
          rw [Pi.add_apply, Pi.add_apply, hd j (ne_of_mem_erase hj), hd j (ne_of_mem_erase hj),
            add_zero, add_zero]
    have w396367 : ∀ a : F, a + a = 0 := by decide
    have hgg : ∀ b : J × (Kv ⊕ Bool × Fin (k + 1)) → F, b + δ + δ = b := fun b => funext fun w => by
      rw [Pi.add_apply, Pi.add_apply, add_assoc, w396367, add_zero]
    symm
    refine sum_ninvolution (fun b => b + δ) (fun b => w134182 (f := fun b => b + δ) hgg hP hW b)
      (fun b _ h => ?_) (fun _ => mem_univ _) hgg
    have := congrFun h (i, .inr (decide (o i ≠ 1), 0))
    rw [Pi.add_apply, w227763, if_pos] at this
    · simp at this
    · exact ⟨w804906, by simp, rfl⟩
lemma w831517 {σ : ℕ} (h : card J ≤ 2 ^ σ) :
    w516496 (1000 * card J * (card w613442 + card Kv + 1) * (σ + 1) ^ 2)
      (v648205 (J := J) (w613442 := w613442) (Kv := Kv)) :=
  w987486 (w909573 _ J w613442 Kv σ (fun x j k => x (j, .inl k)) (fun x j k => x (j, .inr k)) h
    (fun _ _ => w843220.v910903 _) fun _ _ => w843220.v910903 _) fun x => by simp only [v648205, funext_iff]
variable {N k τ v b : ℕ}
lemma w043679 (w513829 : card J ≤ N) (hN : N ≤ 2 ^ k) (hb : card w613442 + card Kv + 2 * k + 4 ≤ b) :
    w516496 (1002 * (N * b * (k + 1) ^ 2)) (w682678 (J := J) (w613442 := w613442) (Kv := Kv)) := by
  obtain ⟨A, _, L, r, hA, hL, -, e⟩ := w109154 (w613442 := w613442) (Kv := Kv) (w513829.trans hN)
  refine w550935 (w987486 (w481191 (hL.mul (w609473 (w831517 (w613442 := Unit ⊕ w613442)
    (Kv := Kv ⊕ Bool × Fin (k + 1)) (w513829.trans hN)) r))) e) ?_
  have h1 := Nat.mul_le_mul_right ((k + 1) ^ 2) (Nat.mul_le_mul w513829 hb)
  have h2 : N * b ≤ N * b * (k + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin] at *
  nlinarith

def w105355 {n h : ℕ} (w983981 : Fin h → Kv) (z : Bool × Fin n × Kv → F) : w654877 :=
  v777704 (∀ p i, z (true, p, i) = z (false, Tuple.sort (fun q => w733006 fun b => z (false, q, w983981 b)) p, i))
private lemma w067276 {a b x y M : ℕ} (hx : x < M) (hy : y < M) :
    a * M + x < b * M + y ↔ a < b ∨ a = b ∧ x < y := by
  rcases lt_trichotomy a b with h | rfl | h
  · have := Nat.mul_le_mul_right M (show a + 1 ≤ b from h)
    simp only [h, true_or, iff_true]; nlinarith
  · simp
  · have := Nat.mul_le_mul_right M (show b + 1 ≤ a from h)
    simp only [h.not_gt, h.ne', false_or, false_and, iff_false, not_lt]; nlinarith
private lemma w543278 {N : ℕ} {V : Type} (hN : N ≤ 2 ^ τ) (T : Bool × Fin N → Fin τ → F)
    (hT : ∀ q, T (false, q) = w687516 τ q) (v : Bool × Fin N → V → F) :
    (w071100 (fun j k => Sum.elim (fun b => cond b 1 (cond j.1 1 0)) (T j) k) ∧
      ∀ i j, v244647 (fun j k => Sum.elim (fun b => cond b 1 (cond j.1 1 0)) (T j) k) i j →
        ∀ k, v i k = v j k) ↔
    ∃ σ : Fin N ≃ Fin N, ∀ p, T (true, p) = w687516 τ (σ p) ∧ v (true, p) = v (false, σ p) := by
  have w573381 : ∀ q q' : Fin N, w687516 τ q = w687516 τ q' ↔ q = q' := fun q q' =>
    ⟨fun e => Fin.ext (by rw [← w042790 (q.2.trans_le hN), e, w042790 (q'.2.trans_le hN)]),
      fun e => e ▸ rfl⟩
  have hR : ∀ i j : Bool × Fin N, (cond i.1 (1 : F) 0 = cond j.1 1 0) ↔ i.1 = j.1 := by
    rintro ⟨(_ | _), _⟩ ⟨(_ | _), _⟩ <;> simp
  have hM : ∀ i j, (∀ k, T i k = T j k) ↔ T i = T j := fun i j => funext_iff.symm
  simp only [w071100, v244647, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false, true_and, true_implies,
    ne_eq, hR, hM]
  constructor
  · rintro ⟨h, e⟩
    choose g hg using fun p => h (true, p)
    have hg1 : ∀ p, g p = (false, (g p).2) := fun p => Prod.ext (by simpa using (hg p).2.1) rfl
    have inj : Function.Injective fun p => (g p).2 := fun p p' (h' : (g p).2 = (g p').2) => by
      have := ((hg p).2.2 (true, p') (by rw [(hg p).1, (hg p').1, hg1 p, hg1 p', h'])).resolve_right
        fun c => (hg p).2.1 (by rw [← c])
      exact (Prod.ext_iff.1 this).2.symm
    refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), fun p => ?_⟩
    have t : T (true, p) = T (false, (g p).2) := (hg p).1.trans (congrArg T (hg1 p))
    exact ⟨t.trans (hT _), by first | exact e _ _ t | exact funext (e _ _ t)⟩
  · rintro ⟨σ, hσ⟩
    have hG : ∀ j, T j = w687516 τ (cond j.1 (σ j.2) j.2) := by
      rintro ⟨(_ | _), q⟩; exacts [hT q, (hσ q).1]
    simp only [hG, w573381]
    refine ⟨fun i => ⟨(!i.1, cond i.1 (σ i.2) (σ.symm i.2)), ?_⟩, ?_⟩
    · rcases i with ⟨(_ | _), q⟩ <;> refine ⟨by simp, by simp, ?_⟩ <;> rintro ⟨(_ | _), q'⟩ h <;>
        simp_all [σ.injective.eq_iff, Equiv.eq_symm_apply]
    · rintro ⟨(_ | _), x⟩ ⟨(_ | _), y⟩ h <;> intros <;> simp only [cond_true, cond_false, w573381] at h
      · rw [h]
      · rw [h, (hσ y).2]
      · rw [← h, (hσ x).2]
      · rw [σ.injective h]
lemma w365734 {n h : ℕ} (w983981 : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] :
    ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → w654877)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F),
    (∀ i, w843220 (r · i)) ∧
    w516496 (n * (5 * (h + τ) + 3)) L ∧ (∀ x, w849728 (L x)) ∧
    ∀ z, w105355 (n := n + 1) w983981 z = ∑ a, L (Sum.elim z a) * w682678 (r (Sum.elim z a)) := by
  haveI : Nonempty (Bool × Fin (n + 1) × Kv ⊕ Fin (n + 1) × Fin τ) :=
    ⟨.inl (true, 0, Classical.arbitrary Kv)⟩
  refine ⟨fun y => v777704 (∀ p : Fin n, w733006 (fun b => y (.inl (true, p.castSucc, w983981 b))) * 2 ^ τ +
      w733006 (fun t => y (.inr (p.castSucc, t))) <
      w733006 (fun b => y (.inl (true, p.succ, w983981 b))) * 2 ^ τ + w733006 (fun t => y (.inr (p.succ, t)))),
    fun y w707046 => Sum.elim (Sum.elim (fun b => cond b 1 (cond w707046.1.1 1 0))
      fun t => cond w707046.1.1 (y (.inr (w707046.1.2, t))) (w687516 τ w707046.1.2 t))
      (fun i => y (.inl (w707046.1.1, w707046.1.2, i))) w707046.2,
    ?_, w550935 (w624417 fun p => w516496.v729578 (fun _ => w843220.v910903 _) (fun _ => w843220.v910903 _) (fun _ => w843220.v910903 _)
      (fun _ => w843220.v910903 _)) (by simp), fun _ => w849728.v777704 _, fun z => ?_⟩
  · rintro ⟨⟨(_ | _), p⟩, ((_ | _) | t) | i⟩ <;> first | exact w843220.const _ | exact w843220.v910903 _
  have hq : ∀ q : Fin (n + 1), (q : ℕ) < 2 ^ τ := fun q => q.2.trans_le hn
  have w573381 : ∀ q : Fin (n + 1), w733006 (w687516 τ q) = q := fun q => w042790 (hq q)
  simp only [w105355, w682678, w123454, Sum.elim_inl, Sum.elim_inr]
  symm
  refine w285766.w963056
    (fun pt => w687516 τ (Tuple.sort (fun q => w733006 fun b => z (false, q, w983981 b)) pt.1) pt.2)
    fun a => ?_
  rw [w543278 hn (fun j t => cond j.1 (a (j.2, t)) (w687516 τ j.2 t)) (fun _ => rfl)
    fun j k => z (j.1, j.2, k)]
  constructor
  · rintro ⟨hl, σ, hσ⟩
    have hk : ∀ p, (w733006 fun b => z (true, p, w983981 b)) = w733006 fun b => z (false, σ p, w983981 b) :=
      fun p => congrArg w733006 (funext fun b => congrFun (hσ p).2 (w983981 b))
    have ht : ∀ p, (w733006 fun t => a (p, t)) = σ p := fun p => by
      rw [show (fun t => a (p, t)) = w687516 τ (σ p) from (hσ p).1, w573381]
    obtain rfl : σ = Tuple.sort (fun q => w733006 fun b => z (false, q, w983981 b)) :=
      Tuple.eq_sort_iff'.2 (Fin.strictMono_iff_lt_succ.2 fun p =>
      Prod.Lex.toLex_lt_toLex.2 (by
        have := hl p; rw [hk, hk, ht, ht, w067276 (hq _) (hq _)] at this; exact this))
    exact ⟨funext fun pt => congrFun (hσ pt.1).1 pt.2, fun p i => congrFun (hσ p).2 i⟩
  · rintro ⟨rfl, hs⟩
    refine ⟨fun p => ?_, Tuple.sort (fun q => w733006 fun b => z (false, q, w983981 b)),
      fun p => ⟨rfl, funext (hs p)⟩⟩
    have hk : ∀ p, (w733006 fun b => z (true, p, w983981 b)) =
        w733006 fun b => z (false, Tuple.sort (fun q => w733006 fun b => z (false, q, w983981 b)) p, w983981 b) :=
      fun p => congrArg w733006 (funext fun b => hs p (w983981 b))
    dsimp only
    rw [hk, hk, w573381, w573381, w067276 (hq _) (hq _)]
    exact Prod.Lex.toLex_lt_toLex.1
      ((Tuple.eq_sort_iff' (f := fun q => w733006 fun b => z (false, q, w983981 b))).1 rfl
      Fin.castSucc_lt_succ)
lemma w678079 {n h : ℕ} (w983981 : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] :
    ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → w654877)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F),
    (∀ i, w843220 (r · i)) ∧ w516496 (n * (5 * (h + τ) + 3)) L ∧
    ∀ z, w105355 (n := n + 1) w983981 z = ∑ a, L (Sum.elim z a) * w682678 (r (Sum.elim z a)) := by
  obtain ⟨L, r, h1, h2, -, h3⟩ := w365734 w983981 hn; exact ⟨L, r, h1, h2, h3⟩

end
end w357961.v810778

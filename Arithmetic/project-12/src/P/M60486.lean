module

public import P.M87689
public import P.M00506

@[expose] public section

open Finset

namespace w357961

namespace w080086.w851393
variable {g k : ℕ} {Q : Type}

def w297381 (i : Fin 2) (a n : Fin g) : w379801 g := fun t => if t = i then a else n

theorem w821044 (i : Fin 2) (a n : Fin g) (b : Bool) :
    w544040 (w297381 i a n) (i, b) = (i, if b then a.succ else a.castSucc, n) := by
  have hi : i.rev ≠ i := by revert i; decide
  simp [w544040, w297381, hi]

theorem w066126 (v : w552288 g) : ∃ s l, w544040 s l = v := by
  obtain ⟨i, a, n⟩ := v
  induction a using Fin.lastCases with
  | cast a => exact ⟨w297381 i a n, (i, false), by simp [w821044]⟩
  | last =>
    obtain _ | g := g
    · exact n.elim0
    · exact ⟨w297381 i (Fin.last g) n, (i, true), by simp [w821044]⟩

theorem w225163 (e : w552288 g → Q) :
    (∀ s i, e (w544040 s (i, true)) = e (w544040 s (i, false))) ↔ ∀ i a n, e (i, a, n) = e (i, 0, n) := by
  constructor
  · intro h i a n
    induction a using Fin.induction with
    | zero => rfl
    | succ a ih =>
      have := h (w297381 i a n) i
      simp only [w821044, ite_true, Bool.false_eq_true, ite_false] at this
      exact this.trans ih
  · intro h s i
    exact (h _ _ _).trans (h _ _ _).symm

variable [Fintype Q] [DecidableEq Q]

theorem w657237 : v923275 (fun _ : w379801 g => w412903 Q) = v094498 g Q := by
  funext x
  have w220495 : ∀ e : w552288 g → Q,
      (if ∀ p, e (v614483 p) = x p then ∏ s : w379801 g, w412903 Q (fun l => e (w544040 s l)) else 0) =
        if e = fun v => x (v.1, false, v.2.2) then v094498 g Q x else 0 := by
    intro e
    simp only [w412903, Fintype.prod_boole, w225163, v094498, ← ite_and]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨hp, hc⟩
      have h0 : ∀ i n, e (i, 0, n) = x (i, false, n) := fun i n => hp (i, false, n)
      refine ⟨funext fun v => (hc v.1 v.2.1 v.2.2).trans (h0 _ _), fun i n => ?_⟩
      exact (hp (i, true, n)).symm.trans ((hc _ _ _).trans (h0 _ _))
    · rintro ⟨rfl, hx⟩
      refine ⟨?_, fun _ _ _ => rfl⟩
      rintro ⟨i, _ | _, n⟩
      · rfl
      · exact (hx i n).symm
  simp only [v923275, w220495, sum_ite_eq', mem_univ, ite_true]

theorem w542284 {ι : Type} [Fintype ι] [DecidableEq ι] (B : w379801 g → ι → (w651222 → Q) → ℚ) :
    v923275 (fun s => ∑ i, B s i) = ∑ i : w379801 g → ι, v923275 fun s => B s (i s) := by
  funext x
  simp only [v923275, Finset.sum_apply, Fintype.prod_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem w844181 {B : w379801 g → (w651222 → Q) → ℚ} {s : w379801 g} (h : B s = 0) : v923275 B = 0 := by
  funext x
  refine sum_eq_zero fun e _ => ?_
  rw [prod_eq_zero (mem_univ s) (by rw [h]; rfl), ite_self]

theorem w054119 (c : w379801 g → Prop) [DecidablePred c] (B : w379801 g → (w651222 → Q) → ℚ) :
    v923275 (fun s => if c s then B s else 0) = if ∀ s, c s then v923275 B else 0 := by
  split_ifs with h
  · simp only [h, ite_true]
  · obtain ⟨s, hs⟩ := not_forall.1 h
    exact w844181 (s := s) (by simp [hs])

theorem w807493 (B : w379801 g → (w651222 → Q) → ℚ) (x) : |(v923275 B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| := by
  have hinj : Function.Injective fun (e : w552288 g → Q) (s : w379801 g) (l : w651222) => e (w544040 s l) := by
    intro e e' h
    funext v
    obtain ⟨s, l, rfl⟩ := w066126 v
    exact congrFun (congrFun h s) l
  calc |(v923275 B x : ℝ)| ≤ ∑ e : w552288 g → Q, ∏ s, |(B s (fun l => e (w544040 s l)) : ℝ)| := by
        rw [v923275, Rat.cast_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
        split_ifs
        · rw [Rat.cast_prod, abs_prod]
        · rw [Rat.cast_zero, abs_zero]; positivity
    _ ≤ ∑ z : w379801 g → w651222 → Q, ∏ s, |(B s (z s) : ℝ)| := by
        rw [← sum_image (f := fun z : w379801 g → w651222 → Q => ∏ s, |(B s (z s) : ℝ)|) hinj.injOn]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = ∏ s, ∑ z, |(B s z : ℝ)| := (Fintype.prod_sum fun s z => |(B s z : ℝ)|).symm

theorem w651688 (B : w379801 g → (w651222 → Q) → ℚ) :
    w356815 (push v614483 (v923275 B)) (w127807 fun s => push (w544040 s) (B s)) := by
  refine ⟨fun v x y => ∑ q : Q, if y = fun _ _ => q then (if ∀ p, v614483 p = v → q = x p then 1 else 0) else 0,
    fun x => ?_⟩
  push_cast
  rw [w905932 fun (v : w552288 g) (q : Q) (x : v879065 g → Q) (y : w379801 g → w651222 → Q) =>
    if y = fun _ _ => q then (if ∀ p, v614483 p = v → q = x p then (1 : ℚ) else 0) else 0]
  simp only [push, v923275, Finset.sum_apply]
  refine sum_congr rfl fun e _ => ?_
  refine Eq.trans ?_ (w713528 (Y := fun _ => w379801 g → w651222 → Q)
    (fun (v : w552288 g) (x : v879065 g → Q) => if ∀ p, v614483 p = v → e v = x p then (1 : ℚ) else 0)
    (fun v _ _ _ => e v) _ x).symm
  rw [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h v p hp => hp ▸ h p, fun h p => h _ p rfl⟩ rfl rfl

theorem w962739 {P : Type} (F : v412880 P) (B : w379801 g → (w651222 → Q) → ℚ) (Φ : w552288 g → P) :
    F.val (w156992 (v923275 B) (Φ ∘ v614483)) ≤ ∑ s, F.val (w156992 (B s) (Φ ∘ w544040 s)) := by
  by_cases h : ∀ s, B s ≠ 0
  · rw [← F.push']
    refine (F.v163401 (w651688 B).v163401 Φ).trans_eq ?_
    rw [F.w127807 _ fun s => w081962 (h s) _]
    exact sum_congr rfl fun s _ => F.push' _ _ _
  · obtain ⟨s, hs⟩ := not_forall.1 h
    rw [w844181 (not_not.1 hs), F.zero]
    exact sum_nonneg fun s _ => F.v479103 _

omit [Fintype Q] in
theorem w268910 (n : ℕ) (x : v879065 g → Fin n → Q) :
    w857491 n (v094498 g Q) x = if ∀ i d l, x (d, true, l) i = x (d, false, l) i then 1 else 0 := by
  simp only [w857491, v094498, Fintype.prod_boole]
  congr

omit [Fintype Q] in
theorem w421486 [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ _ : v879065 (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : v879065 a → Fin n → Q,
      w857491 n (v094498 a Q) x = w857491 j (v094498 (a * h) (Fin k → Q)) fun e => r e (x (w387122 e)) := by
  obtain ⟨ι⟩ : Nonempty (Fin n ↪ Fin h × Fin j × Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_right_comm, mul_assoc, mul_comm j k] using hn)
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  refine ⟨fun e u j' k' => Function.extend ι u (fun _ => q₀) (e.2.2.modNat, j', k'), fun x => ?_⟩
  rw [w268910, w268910]
  refine if_congr ⟨fun H j' d l => ?_, fun H i d l => ?_⟩ rfl rfl
  · simp only [w387122]
    rw [show x (d, true, l.divNat) = x (d, false, l.divNat) from funext fun i => H i d _]
  · have := congrFun (H (ι i).2.1 d (finProdFinEquiv (l, (ι i).1))) (ι i).2.2
    have hd : (finProdFinEquiv (l, (ι i).1)).divNat = l :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (l, (ι i).1))
    have hm : (finProdFinEquiv (l, (ι i).1)).modNat = (ι i).1 :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (l, (ι i).1))
    simpa only [w387122, hd, hm, Prod.mk.eta, ι.injective.extend_apply] using this

end w080086.w851393

end w357961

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
  have : i.rev ≠ i := by fin_cases i <;> decide
  simp [w544040, w297381, this]

theorem w066126 (v : w552288 g) : ∃ s l, w544040 s l = v := by
  obtain ⟨i, p, n⟩ := v
  induction p using Fin.lastCases with
  | last =>
    obtain _ | g := g
    · exact n.elim0
    exact ⟨w297381 i (Fin.last g) n, (i, true), by simp [w821044]⟩
  | cast a => exact ⟨w297381 i a n, (i, false), by simp [w821044]⟩

theorem w225163 (e : w552288 g → Q) :
    (∀ s i, e (w544040 s (i, true)) = e (w544040 s (i, false))) ↔
      ∀ i a n, e (i, a, n) = e (i, 0, n) := by
  refine ⟨fun h i a n => ?_, fun h s i => (h i _ _).trans (h i _ _).symm⟩
  induction a using Fin.induction with
  | zero => rfl
  | succ b ih =>
    exact (by simpa [w821044] using h (w297381 i b n) i :
      e (i, b.succ, n) = e (i, b.castSucc, n)).trans ih

variable [Fintype Q] [DecidableEq Q]

theorem w657237 : v923275 (fun _ : w379801 g => w412903 Q) = v094498 g Q := by
  funext x
  have key : ∀ e : w552288 g → Q, ((∀ p, e (v614483 p) = x p) ∧
      ∀ s i, e (w544040 s (i, true)) = e (w544040 s (i, false))) ↔
      e = (fun v => x (v.1, false, v.2.2)) ∧ ∀ i j, x (i, true, j) = x (i, false, j) := by
    intro e
    rw [w225163]
    constructor
    · rintro ⟨hp, ha⟩
      have h0 : ∀ i n, e (i, 0, n) = x (i, false, n) := fun i n => hp (i, false, n)
      refine ⟨funext fun ⟨i, a, n⟩ => (ha i a n).trans (h0 i n), fun i j => ?_⟩
      rw [← hp (i, true, j), ← h0]
      exact ha i _ j
    · rintro ⟨rfl, hx⟩
      refine ⟨fun ⟨i, b, n⟩ => ?_, fun _ _ _ => rfl⟩
      cases b
      · rfl
      · exact (hx i n).symm
  simp only [v923275, w412903, Fintype.prod_boole, ← ite_and]
  rw [Finset.sum_congr rfl fun e _ => if_congr (key e) rfl rfl]
  simp [ite_and, v094498]

theorem w542284 {ι : Type} [Fintype ι] [DecidableEq ι] (B : w379801 g → ι → (w651222 → Q) → ℚ) :
    v923275 (fun s => ∑ i, B s i) = ∑ i : w379801 g → ι, v923275 fun s => B s (i s) := by
  funext x
  simp only [v923275, Finset.sum_apply, Fintype.prod_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem w844181 {B : w379801 g → (w651222 → Q) → ℚ} {s : w379801 g} (h : B s = 0) : v923275 B = 0 := by
  funext x
  refine Finset.sum_eq_zero fun e _ => ite_eq_right_iff.2 fun _ => ?_
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [h])

theorem w054119 (c : w379801 g → Prop) [DecidablePred c] (B : w379801 g → (w651222 → Q) → ℚ) :
    v923275 (fun s => if c s then B s else 0) = if ∀ s, c s then v923275 B else 0 := by
  split_ifs with h
  · exact congrArg v923275 (funext fun s => if_pos (h s))
  · obtain ⟨s, hs⟩ := not_forall.1 h
    exact w844181 (s := s) (if_neg hs)

theorem w807493 (B : w379801 g → (w651222 → Q) → ℚ) (x) :
    |(v923275 B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| := by
  let φ : (w552288 g → Q) → w379801 g → w651222 → Q := fun e s l => e (w544040 s l)
  have hφ : Function.Injective φ := fun e e' h => funext fun v => by
    obtain ⟨s, l, rfl⟩ := w066126 v
    exact congrFun (congrFun h s) l
  have h1 : |(v923275 B x : ℝ)| ≤ ∑ e : w552288 g → Q, ∏ s, |(B s (φ e s) : ℝ)| := by
    simp only [v923275, Rat.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    split_ifs
    · exact le_of_eq (by rw [Rat.cast_prod, abs_prod])
    · rw [Rat.cast_zero, abs_zero]
      exact Finset.prod_nonneg fun _ _ => abs_nonneg _
  have h2 := Finset.sum_image (f := fun w : w379801 g → w651222 → Q => ∏ s, |(B s (w s) : ℝ)|)
    (s := Finset.univ) fun e _ e' _ h => hφ h
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w : w379801 g → w651222 → Q =>
    ∏ s, |(B s (w s) : ℝ)|) (Finset.subset_univ (Finset.univ.image φ))
    fun _ _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _
  rw [Fintype.prod_sum]
  exact h1.trans (h2.symm.trans_le h3)

theorem w651688 (B : w379801 g → (w651222 → Q) → ℚ) :
    w356815 (push v614483 (v923275 B)) (w127807 fun s => push (w544040 s) (B s)) := by
  refine ⟨fun v a b => ∑ q : Q, if b = (fun _ _ => q) ∧ ∀ p, v614483 p = v → a p = q then 1 else 0,
    fun x => ?_⟩
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_and]
  rw [w905932]
  simp only [Finset.sum_apply, w713528, push, w127807, v923275]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h v p hp => by subst hp; exact (h p).symm, fun h p => (h _ p rfl).symm⟩
    rfl rfl

theorem w962739 {P : Type} (F : v412880 P) (B : w379801 g → (w651222 → Q) → ℚ) (Φ : w552288 g → P) :
    F.val (w156992 (v923275 B) (Φ ∘ v614483)) ≤ ∑ s, F.val (w156992 (B s) (Φ ∘ w544040 s)) := by
  by_cases hB : ∀ s, B s ≠ 0
  · rw [← F.push' v614483 (v923275 B) Φ]
    refine (F.v163401 (w651688 B).v163401 Φ).trans_eq ?_
    rw [F.w127807 _ (fun s => w081962 (hB s) _) Φ]
    exact Finset.sum_congr rfl fun s _ => F.push' _ _ _
  · obtain ⟨s, hs⟩ := not_forall_not.1 hB
    rw [w844181 hs, F.zero]
    exact Finset.sum_nonneg fun _ _ => F.v479103 _

omit [Fintype Q] in
theorem w268910 (n : ℕ) (x : v879065 g → Fin n → Q) :
    w857491 n (v094498 g Q) x = if ∀ i d l, x (d, true, l) i = x (d, false, l) i then 1 else 0 := by
  simp only [w857491, v094498, Fintype.prod_boole]
  congr 1

omit [Fintype Q] in
theorem w421486 [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ _ : v879065 (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : v879065 a → Fin n → Q,
      w857491 n (v094498 a Q) x = w857491 j (v094498 (a * h) (Fin k → Q)) fun e => r e (x (w387122 e)) := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := Fin h × Fin j × Fin k)
    (by simp only [Fintype.card_prod, Fintype.card_fin]
        linarith [show h * k * j = h * (j * k) by ring])
  refine ⟨fun e u j' k' =>
    Function.extend ι u (fun _ => Classical.arbitrary Q) (e.2.2.modNat, j', k'),
    fun x => ?_⟩
  rw [w268910, w268910]
  refine if_congr ⟨fun hx j' d L => funext fun k' => ?_, fun hx i d l => ?_⟩ rfl rfl
  · simp only [w387122]
    rw [show x (d, true, L.divNat) = x (d, false, L.divNat) from funext fun i => hx i d _]
  · have H := congrFun (hx (ι i).2.1 d (finProdFinEquiv (l, (ι i).1))) (ι i).2.2
    have e := finProdFinEquiv.symm_apply_apply (l, (ι i).1)
    rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at e
    simp only [w387122, e.1, e.2, Prod.mk.eta, ι.injective.extend_apply] at H
    exact H

end w080086.w851393

end w357961

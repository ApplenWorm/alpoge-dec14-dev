module

public import P.M79427
import P.M77173

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.v509967

private lemma w514386 {m M : ℕ} (u w : Fin m → ℕ) (hu : ∀ i, u i ≤ M)
    (h : ∀ i j : Fin m, i.val < j.val → u i ≤ w j) : ∑ i, u i ≤ ∑ i, w i + M := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := w)]
    have := Finset.sum_le_sum (s := univ) fun (i : Fin m) _ => h i.castSucc i.succ (by simp)
    linarith [hu (Fin.last m)]

lemma w345584 (A C : Type) [Fintype A] [Fintype C] : ∃ f : A × C → ℕ, f.Injective ∧
    ∀ (v : A × C → ℕ) (M : ℕ), (∀ p, v p ≤ M) → (∀ p q, f p < f q → v p ≤ v q) →
      ∀ c, card C * ∑ a, v (a, c) ≤ ∑ p, v p + card C * M := by
  let e := Fintype.equivFin A
  refine ⟨fun p => (finProdFinEquiv (e p.1, Fintype.equivFin C p.2) : ℕ), Fin.val_injective.comp
    (finProdFinEquiv.injective.comp (e.injective.prodMap (Fintype.equivFin C).injective)),
    fun v M hM w573381 c => ?_⟩
  have key : ∀ c', ∑ a, v (a, c) ≤ ∑ a, v (a, c') + M := fun c' => by
    rw [← e.symm.sum_comp, ← e.symm.sum_comp]
    refine w514386 _ _ (fun _ => hM _) fun i j hij => w573381 _ _ ?_
    show _ + card C * (e (e.symm i)).val < _ + card C * (e (e.symm j)).val
    simp only [Equiv.apply_symm_apply]
    nlinarith [(Fintype.equivFin C c).2,
      Nat.mul_le_mul_left (card C) (show i.val + 1 ≤ j.val by omega)]
  simpa [sum_add_distrib, Fintype.sum_prod_type_right] using
    sum_le_sum fun c' (_ : c' ∈ univ) => key c'

lemma w523590.v563531 {I Kv : Type} [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv]
    {h τ : ℕ} (w983981 : Fin h → Kv) (hn : 2 * card I ≤ 2 ^ τ) : ∃ σ : (I × Kv → F) → Equiv.Perm I,
    (∀ (x : I × Kv → F) (p q : I), p < q →
      w733006 (fun b => x (σ x p, w983981 b)) ≤ w733006 fun b => x (σ x q, w983981 b)) ∧
    w523590 (3000 * (card I * (card Kv + 3 * τ + h + 4) * (τ + 1) ^ 2))
      fun x (p : I × Kv) => x (σ x p.1, p.2) := by
  obtain ⟨n, hn1⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I hn1
  let key : (I × Kv → F) → Fin (n + 1) → ℕ := fun x q => w733006 fun b => x (o q, w983981 b)
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort (key x)), fun x p q hpq =>
    Tuple.monotone_sort (key x) (o.symm.lt_iff_lt.2 hpq).le, ?_⟩
  obtain ⟨L, r, hr, hL, hS⟩ := w678079 (τ := τ) w983981 (n := n) (by omega)
  have hN : w516496 _ (w105355 (n := n + 1) w983981) := w987486 (w481191 (hL.mul ((w043679 (N := 2 * card I)
    (b := card Kv + 3 * τ + 4) (by simp [hn1]) hn (by simp only [Fintype.card_fin]; omega)).comp
      hr))) hS
  let rr : Bool × Fin (n + 1) × Kv → (I × Kv) ⊕ (I × Kv) := fun j =>
    bif j.1 then .inr (o j.2.1, j.2.2) else .inl (o j.2.1, j.2.2)
  refine (w609473 hN rr).mono ?_ fun x => w279204 ?_
  · simp only [Fintype.card_prod, Fintype.card_fin, hn1, Nat.succ_eq_add_one]
    have key : 6 * τ + 5 * h + 3 + 2004 * (card Kv + 3 * τ + 4) ≤
      3000 * (card Kv + 3 * τ + h + 4) := by omega
    nlinarith [Nat.mul_le_mul_left (n + 1) (Nat.mul_le_mul_right ((τ + 1) ^ 2) key),
      Nat.mul_le_mul_left ((n + 1) * (6 * τ + 5 * h + 3)) (Nat.one_le_pow 2 (τ + 1) (by omega))]
  · simp only [funext_iff, Prod.forall, rr, cond_true, cond_false]
    exact ⟨fun h a b => by simpa [Equiv.permCongr_apply, key] using h (o.symm a) b,
      fun h p i => by simpa [Equiv.permCongr_apply, key] using h (o p) i⟩

lemma w523590.w331937 {A C I w007812 w812906 : Type} [Fintype A] [Fintype C] [Fintype I] [Fintype w007812]
    [Fintype w812906] {N q τ : ℕ} (w169351 : A × C ≃ I) (ac : w812906 ↪ w007812) (h1 : card I * card w007812 ≤ N)
    (h2 : 2 * N ≤ 2 ^ τ) (h3 : 5 * τ + 10 ^ 4 ≤ q) :
    ∃ σ : (I × w007812 → F) → Equiv.Perm I, (∀ (x : I × w007812 → F) (c : C),
      card C * ∑ a : A, wt (fun s => x (σ x (w169351 (a, c)), ac s)) ≤
        ∑ p : I, wt (fun s => x (p, ac s)) + card C * card w812906) ∧
      w523590 (N * q ^ 20) fun x (p : I × w007812) => x (σ x p.1, p.2) := by
  by_cases hE : IsEmpty (I × w007812)
  · refine ⟨fun _ => 1, fun x c => ?_, w987486 w051011 fun _ => w147641 (Subsingleton.elim _ _)⟩
    rcases isEmpty_or_nonempty A with hA | ⟨⟨a⟩⟩
    · simp
    · haveI : IsEmpty w812906 := ⟨fun s => hE.false (w169351 (a, c), ac s)⟩
      simp [wt]
  obtain ⟨⟨i0, w575353⟩⟩ := not_isEmpty_iff.1 hE
  haveI : Nonempty I := ⟨i0⟩
  haveI : Nonempty w007812 := ⟨w575353⟩
  have hI := Fintype.card_pos (α := I)
  have hR := Fintype.card_pos (α := w007812)
  have w285604 : card w812906 ≤ card w007812 := Fintype.card_le_of_embedding ac
  have hIR := Nat.le_mul_of_pos_left (card w007812) hI
  have hRI := Nat.le_mul_of_pos_right (card I) hR
  have hτ : 1 ≤ τ := Nat.one_le_iff_ne_zero.2 fun h => by rw [h, pow_zero] at h2; omega
  have hw : ∀ (x : I × w007812 → F) p, wt (fun s => x (p, ac s)) < 2 ^ τ := fun x p =>
    ((card_filter_le _ _).trans_eq card_univ).trans_lt (by omega)
  have w573381 : ∀ b : w812906 → F, ∑ s, w733006 (v758983 τ fun _ : Fin 1 => b s) = wt b := fun b => by
    rw [wt, card_filter]
    refine sum_congr rfl fun s _ => ?_
    rw [w885416 hτ, w410035, Fin.sum_univ_one]
    generalize b s = f; revert f; decide
  let g1 : (I × w007812 → F) → I × (w007812 ⊕ Fin τ) → F := fun x p =>
    p.2.elim (fun r => x (p.1, r)) fun t => w687516 τ (wt fun s => x (p.1, ac s)) t
  have hg1 : w523590 (card I * (card w007812 + 300 * (card w812906 + 1) * (τ + 1))) g1 :=
    (w624417 fun p : I => w782360 (w174327 (f := fun y r => y (.inr (p, .inl r)))
      (g := fun y r => y (.inl (p, r))) (fun _ => w843220.v910903 _) fun _ => w843220.v910903 _)
      (w051190 (J := w812906) (w := τ) (a := fun y s => v758983 τ fun _ : Fin 1 => y (.inl (p, ac s)))
        (o := fun y t => y (.inr (p, .inr t))) (fun _ t => w082951 (fun _ => w843220.v910903 _) t)
        fun _ => w843220.v910903 _)).mono le_rfl fun y => w279204 <| by
      rw [funext_iff, Prod.forall]
      refine forall_congr' fun p => ?_
      rw [Sum.forall]
      exact and_congr funext_iff ⟨fun h => funext_iff.1 (w348184 (h.trans (w573381 _))), fun h => by
        rw [show (fun t => y (.inr (p, .inr t))) = w687516 τ (wt fun s => y (.inl (p, ac s))) from
          funext h, w042790 (hw (fun i => y (.inl i)) p), w573381]⟩
  obtain ⟨f, finj, hf⟩ := w345584 A C
  letI : LinearOrder I := LinearOrder.lift' (fun i => f (w169351.symm i)) (finj.comp w169351.symm.injective)
  obtain ⟨σ', hσ1, h2'⟩ := w523590.v563531 (I := I) (Kv := w007812 ⊕ Fin τ) (h := τ) (τ := τ) Sum.inr (by omega)
  refine ⟨fun x => σ' (g1 x), fun x c => ?_, ((hg1.comp h2').comp (w523590.v923614 fun k =>
    w523590.w061929 (fun _ : Unit => (k.1, Sum.inl k.2)) fun y => y ())).le ?_ fun x => rfl⟩
  · have := hf (fun p => wt fun s => x (σ' (g1 x) (w169351 p), ac s)) (card w812906)
      (fun p => (card_filter_le _ _).trans_eq card_univ) (fun p q hpq => by
        have := hσ1 (g1 x) (w169351 p) (w169351 q) (by
          show f (w169351.symm (w169351 p)) < f (w169351.symm (w169351 q)); simpa using hpq)
        change w733006 (w687516 τ (wt fun s => x (σ' (g1 x) (w169351 p), ac s))) ≤
          w733006 (w687516 τ (wt fun s => x (σ' (g1 x) (w169351 q), ac s))) at this
        rwa [w042790 (hw _ _), w042790 (hw _ _)] at this) c
    rw [← (w169351.trans (σ' (g1 x))).sum_comp fun i => wt fun s => x (i, ac s)]
    exact this
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have w094685 : τ + 1 ≤ q := by omega
    have hq4 : 10000 ≤ q := by omega
    have w307251 := Nat.mul_le_mul_right τ hR
    have e1 : card w007812 + τ ≤ card w007812 * (τ + 1) := by nlinarith
    have e2 : card w007812 + 300 * (card w812906 + 1) * (τ + 1) ≤ card w007812 * (601 * (τ + 1)) := by
      nlinarith [Nat.mul_le_mul_right (τ + 1) (show card w812906 + 1 ≤ 2 * card w007812 by omega)]
    have w694113 : card w007812 + τ + 3 * τ + τ + 4 ≤ card w007812 * (5 * (τ + 1)) := by nlinarith
    have hT : τ + 1 ≤ (τ + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have hq3 := Nat.mul_le_mul (Nat.pow_le_pow_left hq4 2) (Nat.pow_le_pow_left w094685 3)
    have w724196 : 603 * (τ + 1) + 15000 * (τ + 1) ^ 3 + 32 ≤ q ^ 5 := by nlinarith
    nlinarith [Nat.mul_le_mul_left (card I) e1, Nat.mul_le_mul_left (card I) e2,
      Nat.mul_le_mul_right ((τ + 1) ^ 2) (Nat.mul_le_mul_left (card I) w694113), Nat.mul_le_mul h1 w724196,
      Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by omega : q > 0) (by norm_num : 5 ≤ 20))]

end
end w357961.v810778

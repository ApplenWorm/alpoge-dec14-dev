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

lemma w345584 (A C : Type) [Fintype A] [Fintype C] : ∃ f : A × C → ℕ, f.Injective ∧
    ∀ (v : A × C → ℕ) (M : ℕ), (∀ p, v p ≤ M) → (∀ p q, f p < f q → v p ≤ v q) →
      ∀ c, card C * ∑ a, v (a, c) ≤ ∑ p, v p + card C * M := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  refine ⟨fun p => finProdFinEquiv (e p.1, Fintype.equivFin C p.2), fun p q h => by
    simpa [Prod.ext_iff] using Fin.ext h, fun v M a b c => ?_⟩
  rw [Fintype.sum_prod_type_right, ← smul_eq_mul, ← smul_eq_mul, ← card_univ, ← sum_const, ← sum_const,
    ← sum_add_distrib]
  refine sum_le_sum fun c' _ => ?_
  rw [← e.symm.sum_comp, ← e.symm.sum_comp fun a => v (a, c')]
  have b := fun i j (h : i < j) => b (e.symm i, c) (e.symm j, c') (by
    have := Nat.mul_le_mul_left (card C) h
    have := (Fintype.equivFin C c).2
    simp [Nat.mul_succ] at *; omega)
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    linarith [sum_le_sum fun (i : Fin n) (_ : i ∈ univ) => b i.castSucc i.succ i.castSucc_lt_succ,
      a (e.symm (.last n), c), (v (e.symm 0, c')).zero_le]

lemma w523590.v563531 {I Kv : Type} [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv] {h τ : ℕ}
    (w983981 : Fin h → Kv) (hn : 2 * card I ≤ 2 ^ τ) : ∃ σ : (I × Kv → F) → Equiv.Perm I,
    (∀ (x : I × Kv → F) (p q : I), p < q → w733006 (fun b => x (σ x p, w983981 b)) ≤ w733006 fun b => x (σ x q, w983981 b)) ∧
    w523590 (3000 * (card I * (card Kv + 3 * τ + h + 4) * (τ + 1) ^ 2)) fun x (p : I × Kv) => x (σ x p.1, p.2) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  obtain ⟨L, r, h1, h2, h3⟩ := w678079 (τ := τ) w983981 (show n + 1 ≤ _ by omega)
  let ρ : Bool × Fin (n + 1) × Kv ⊕ Fin (n + 1) × Fin τ → (I × Kv ⊕ I × Kv) ⊕ Fin (n + 1) × Fin τ :=
    Sum.map (fun p => cond p.1 (.inr (o p.2.1, p.2.2)) (.inl (o p.2.1, p.2.2))) id
  let σ := fun x : I × Kv → F => o.toEquiv.permCongr (Tuple.sort fun q => w733006 fun b => x (o q, w983981 b))
  refine ⟨σ, fun x p q l => Tuple.monotone_sort (fun q => w733006 fun b => x (o q, w983981 b)) (o.symm.strictMono l).le, ?_⟩
  have hp := w043679 (J := Bool × Fin (n + 1)) (w613442 := Fin τ) (Kv := Kv) (N := 2 * card I) (k := τ)
    (b := card Kv + 3 * τ + h + 4) (by simp [e]) hn (by simp; omega)
  refine w987486 (w550935 (w481191 ((w609473 h2 ρ).mul (hp.comp fun i => (h1 i).w876644 ρ))) ?_) fun z => ?_
  · have := Nat.le_mul_of_pos_right (card I * (card Kv + 3 * τ + h + 4)) (pow_pos τ.succ_pos 2)
    simp only [Fintype.card_prod, Fintype.card_fin, e] at this ⊢
    nlinarith [Nat.zero_le (n * card Kv), Nat.zero_le (n * τ), Nat.zero_le (n * h)]
  refine (w279204 ?_).trans ((h3 fun y => z (cond y.1 (.inr (o y.2.1, y.2.2)) (.inl (o y.2.1, y.2.2)))).trans
    (sum_congr rfl fun a _ => ?_))
  · rw [funext_iff, Prod.forall]
    exact o.surjective.forall.trans (by simp [σ])
  · congr <;> ext (_ | _) <;> rfl

lemma w523590.w331937 {A C I w007812 w812906 : Type} [Fintype A] [Fintype C] [Fintype I] [Fintype w007812] [Fintype w812906] {N q τ : ℕ}
    (w169351 : A × C ≃ I) (ac : w812906 ↪ w007812) (h1 : card I * card w007812 ≤ N) (h2 : 2 * N ≤ 2 ^ τ) (h3 : 5 * τ + 10 ^ 4 ≤ q) :
    ∃ σ : (I × w007812 → F) → Equiv.Perm I, (∀ (x : I × w007812 → F) (c : C),
      card C * ∑ a : A, wt (fun s => x (σ x (w169351 (a, c)), ac s)) ≤
        ∑ p : I, wt (fun s => x (p, ac s)) + card C * card w812906) ∧
      w523590 (N * q ^ 20) fun x (p : I × w007812) => x (σ x p.1, p.2) := by
  rcases isEmpty_or_nonempty (I × w007812) with hE | hE
  · refine ⟨fun _ => 1, fun x c => ?_, w987486 w051011 fun x => w147641 (Subsingleton.elim ..)⟩
    rw [sum_eq_zero fun a _ => by
      rw [wt, card_eq_zero, filter_eq_empty_iff]; exact fun s => hE.elim (w169351 (a, c), ac s)]
    simp
  have : Nonempty I := hE.map Prod.fst
  have : Nonempty w007812 := hE.map Prod.snd
  have hI : card I ≤ N := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans h1
  have hS := Fintype.card_le_of_embedding ac
  have hR : card w007812 ≤ N := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans h1
  have hIS : card I * card w812906 ≤ N := (Nat.mul_le_mul_left _ hS).trans h1
  have hpos : 0 < card I := Fintype.card_pos
  obtain ⟨f, f1, f2⟩ := w345584 A C
  obtain ⟨σ, s1, s2⟩ := @w523590.v563531 I (w007812 ⊕ Fin τ) _ (.lift' _ (f1.comp w169351.symm.injective)) _ _ _ τ τ .inr (by omega)
  have w392221 : ∀ a : w812906 → F, w733006 (w687516 τ (wt a)) = wt a := fun a => w042790 ((card_le_univ _).trans_lt (by omega))
  let w293067 := fun (x : I × w007812 → F) (p : I × (w007812 ⊕ Fin τ)) =>
    Sum.elim (fun k => x (p.1, k)) (w687516 τ (wt fun s => x (p.1, ac s))) p.2
  have hτ : 1 ≤ τ := Nat.pos_of_ne_zero fun o => by rw [o] at h2; omega
  have g1 : w523590 (card I * (card w007812 + 300 * (card w812906 + 1) * (τ + 1))) w293067 := by
    refine w987486 (w624417 fun p : I => w782360
      (w174327 (fun k => .v910903 (.inr (p, .inl k))) fun k => .v910903 (.inl (p, k)))
      (w051190 (a := fun (x : _ ⊕ _ → F) s => v758983 τ fun _ : Fin 1 => x (.inl (p, ac s)))
        (fun _ => w082951 fun _ => .v910903 _) fun t => .v910903 (.inr (p, .inr t)))) fun x => w279204 ?_
    have : ∀ a : w812906 → F, ∑ s, w733006 (v758983 τ fun _ : Fin 1 => a s) = wt a := fun a => by
      rw [wt, card_filter]
      exact sum_congr rfl fun s _ => by rw [w885416 hτ]; rcases w506225 (a s) with e | e <;> rw [e] <;> rfl
    simp only [this, funext_iff, Prod.forall, Sum.forall, w293067, Sum.elim_inl, Sum.elim_inr]
    exact forall_congr' fun p => and_congr_right fun _ =>
      ⟨fun h => (congrArg w733006 (funext h)).trans (w392221 _), fun h => congrFun (w348184 h)⟩
  refine ⟨fun x => σ (w293067 x), fun x c => ?_, ((g1.comp s2).comp (w523590.v923614 fun p : I × w007812 =>
    w523590.w061929 (fun _ : Unit => (p.1, .inl p.2)) fun x => x ())).le ?_ fun _ => rfl⟩
  · refine (f2 (fun p => wt fun s => x (σ (w293067 x) (w169351 p), ac s)) _ (fun p => card_le_univ _)
      (fun p q o => ?_) c).trans_eq ?_
    · rw [← w392221, ← w392221 fun s => x (σ _ (w169351 q), ac s)]
      exact s1 (w293067 x) (w169351 p) (w169351 q) (by change f (w169351.symm (w169351 p)) < f (w169351.symm (w169351 q)); simpa using o)
    · exact congrArg (· + _) ((w169351.trans (σ _)).sum_comp fun p => wt fun s => x (p, ac s))
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have a1 : card I * (card w007812 + τ) ≤ N * q := by nlinarith [Nat.mul_le_mul hI (show τ + 1 ≤ q by omega)]
  have a2 : card I * (card w007812 + 300 * (card w812906 + 1) * (τ + 1)) ≤ N * q ^ 2 := by
    have : (601 * (τ + 1)) ≤ q ^ 2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left N this, Nat.mul_le_mul_right τ hIS, Nat.mul_le_mul_right τ hI]
  have a3 : card I * (card w007812 + τ + 3 * τ + τ + 4) ≤ N * q := by
    nlinarith [Nat.mul_le_mul hI (show 5 * τ + 5 ≤ q by omega)]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  calc _ ≤ N * q + (N * q + (N * q ^ 2 + 3000 * (N * q * q ^ 2)) + N * (16 * 2 ^ 1)) := by gcongr; omega
    _ ≤ _ := by have : N * q ≤ N * q ^ 1 := by simp
                nb

end
end w357961.v810778

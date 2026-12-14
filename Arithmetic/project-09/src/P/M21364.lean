module

public import P.M50081
public import P.M87408

@[expose] public section

open Finset Filter Topology

namespace w357961

open w080086

namespace w372599

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j : ℕ}

omit [Fintype Q] in
theorem w733016 (B : Fin j → (v879065 (2 * m * h) → Fin k → Q) → ℚ)
    (z : w566519 m → Fin j → (v879065 (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) :
    w127807 (X := fun _ _ => _) (fun i => w188396 q (B i)) z =
      w127807 (X := fun _ _ => Fin k → Q) B (fun e i => (z (w545243 (w387122 e)) i).1 e) *
        w857491 j (v930599 m (Fin (h * k * q) → Q)) fun v i => (z v i).2 :=
  prod_mul_distrib

theorem w337758 {A : Type} [DecidableEq A] (z : w566519 m → Fin j → Bool → A) :
    w857491 j (v930599 m A) z = if ∀ e, (fun i => z (w366629 m e false) i e) = fun i => z (w366629 m e true) i e then 1
      else 0 := by
  simp only [w857491, v930599, w372561, funext_iff]
  split_ifs with h
  · exact prod_eq_one fun i _ => ite_eq_left fun e => h e i
  · obtain ⟨i, hi⟩ := not_forall.1 (mt forall_comm.1 h)
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem w097213 {L : Fin 3 → (w651222 → Q) → ℚ} {e b : ℝ} (hL : v265048 L e b) (A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (w566519 m → Fin j → (v879065 (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℤ), ∀ z,
      |θ * w857491 j (w188396 q (v094498 (2 * m * h) (Fin k → Q))) z - θ₁ * ∑ τ ∈ w403448 (2 * m * h) k j A A',
        (w127807 (X := fun _ _ => _) (fun i => w188396 q (v108763 L (τ i))) z : ℝ) - Z z| ≤
      1 / 2 ^ A + 3 ^ (j * k * (2 * m * h) ^ 2) * e ^ A' * b ^ (j * k * (2 * m * h) ^ 2 - A') := by
  obtain ⟨θ₁, Z, w512847⟩ := v891008 L hL (2 * m * h) k j A A' θ
  refine ⟨θ₁, fun z => if w857491 j (v930599 m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 1 then
    Z fun e i => (z (w545243 (w387122 e)) i).1 e else 0, fun z => ?_⟩
  have hz := w512847 fun e i => (z (w545243 (w387122 e)) i).1 e
  simp only [w591188 j (w188396 q _), w733016, ← w591188]
  by_cases h1 : w857491 j (v930599 m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 1
  · simpa only [h1, mul_one, ite_true] using hz
  · have h0 : w857491 j (v930599 m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 0 := by
      rw [w337758] at h1 ⊢
      exact ite_eq_right fun h => h1 (ite_eq_left h)
    refine le_trans ?_ ((abs_nonneg _).trans hz)
    simp [h0]

theorem w099943 {g A A' M : ℕ} {τ : Fin j → w624524 g k} (hτ : τ ∈ w403448 g k j A A')
    (hM : M + A + A' ≤ j * k * g ^ 2) :
    ∃ ω : Fin j → w494574 g k, (∀ i, (ω i).1.1 = τ i) ∧ ∑ i, v638967 (ω i) = M := by
  obtain ⟨-, hsum, h2, h1⟩ := mem_filter.1 hτ
  have w446516 : ∑ i, ∑ s, (τ i s 0 : ℕ) + ∑ i, ∑ s, (τ i s 1 : ℕ) + ∑ i, ∑ s, (τ i s 2 : ℕ) = j * k * g ^ 2 := by
    simp only [Fin.sum_univ_three] at hsum
    simp only [← sum_add_distrib, hsum, sum_const, card_univ, w114446, smul_eq_mul, Fintype.card_fin]
    ring
  obtain ⟨μ, hμ, hM'⟩ := w612778 (M := M) (fun p : Fin j × w379801 g => (τ p.1 p.2 0 : ℕ))
    (by rw [Fintype.sum_prod_type]; dsimp only; omega)
  refine ⟨fun i => ⟨(τ i, fun s => ⟨μ (i, s), (hμ (i, s)).trans_lt (τ i s 0).2⟩), fun s => hμ (i, s)⟩,
    fun _ => rfl, ?_⟩
  rw [← hM', Fintype.sum_prod_type]
  rfl

theorem w365618 (g k j A A' : ℕ) : (#(w403448 g k j A A') : ℝ) ≤ Real.exp (3 * g ^ 2 * Real.log (k + 1) * j) := by
  have : #(w403448 g k j A A') ≤ (k + 1) ^ (3 * g ^ 2 * j) := (card_le_univ _).trans_eq (by simp [← pow_mul])
  refine le_trans (by exact_mod_cast this : _ ≤ ((k : ℝ) + 1) ^ (3 * g ^ 2 * j)) (le_of_eq ?_)
  rw [← Real.exp_log (by positivity : (0 : ℝ) < (k + 1) ^ (3 * g ^ 2 * j)), Real.log_pow]
  congr 1
  push_cast
  ring

theorem w632113 {g : ℕ} {A B : Type} [DecidableEq A] [DecidableEq B] {f : A → B} (hf : Function.Injective f)
    (x : v879065 g → A) : v094498 g B (fun e => f (x e)) = v094498 g A x := by
  simp only [v094498, hf.eq_iff]

theorem w589171 [Nonempty Q] {ϱ n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : (Fin n → (v879065 (2 * m) → Fin ϱ → Q) × (Bool → Fin (ϱ * q) → Q)) →
        Fin j → (v879065 (2 * m * h) → Fin (k * ϱ) → Q) × (Bool → Fin (h * (k * ϱ) * q) → Q),
      ∀ x, w857491 n (v466245 m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
        w857491 j (w188396 q (v094498 (2 * m * h) (Fin (k * ϱ) → Q))) fun v => r (x v) := by
  obtain ⟨r, hr⟩ := w421486 (Q := Fin ϱ → Q) (a := 2 * m) hn
  obtain ⟨f⟩ : Nonempty ((Fin k → Fin ϱ → Q) ↪ (Fin (k * ϱ) → Q)) :=
    Function.Embedding.nonempty_of_card_le (by simp [← pow_mul, mul_comm])
  obtain ⟨φ⟩ : Nonempty ((Fin n → Fin (ϱ * q) → Q) ↪ (Fin j → Fin (h * (k * ϱ) * q) → Q)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
    refine Nat.pow_le_pow_right Fintype.card_pos ((Nat.mul_le_mul_left _ hn).trans_eq ?_)
    ring
  refine ⟨fun w i => (fun e => f (r e (fun t => (w t).1 (w387122 e)) i), fun b => φ (fun t => (w t).2 b) i),
    fun x => ?_⟩
  have hsrc : w857491 n (v466245 m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
      w857491 n (v094498 (2 * m) (Fin ϱ → Q)) (fun e t => (x (w545243 e) t).1 e) *
        w857491 n (v930599 m (Fin (ϱ * q) → Q)) fun v t => (x v t).2 := prod_mul_distrib
  rw [hsrc, w591188 j, w733016, hr, w337758, w337758]
  congr 1
  · exact prod_congr rfl fun i _ => (w632113 f.injective _).symm
  · exact if_congr (forall_congr' fun e => φ.injective.eq_iff.symm) rfl rfl

end w372599

end w357961

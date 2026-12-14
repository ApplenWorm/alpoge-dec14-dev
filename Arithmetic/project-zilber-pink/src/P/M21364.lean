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
        w857491 j (v930599 m (Fin (h * k * q) → Q)) fun v i => (z v i).2 := by
  simp only [w127807, w188396, w595371, push, w857491, prod_mul_distrib]

theorem w337758 {A : Type} [DecidableEq A] (z : w566519 m → Fin j → Bool → A) :
    w857491 j (v930599 m A) z =
      if ∀ e, (fun i => z (w366629 m e false) i e) = fun i => z (w366629 m e true) i e then 1
      else 0 := by
  simp only [w857491, v930599, w372561, funext_iff, forall_comm (α := Bool)]
  convert Fintype.prod_boole
  infer_instance

theorem w097213 {L : Fin 3 → (w651222 → Q) → ℚ} {e b : ℝ} (hL : v265048 L e b) (A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ)
      (Z : (w566519 m → Fin j → (v879065 (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℤ),
      ∀ z,
      |θ * w857491 j (w188396 q (v094498 (2 * m * h) (Fin k → Q))) z - θ₁ * ∑ τ ∈ w403448 (2 * m * h) k j A A',
        (w127807 (X := fun _ _ => _) (fun i => w188396 q (v108763 L (τ i))) z : ℝ) - Z z| ≤
      1 / 2 ^ A + 3 ^ (j * k * (2 * m * h) ^ 2) * e ^ A' * b ^ (j * k * (2 * m * h) ^ 2 - A') := by
  obtain ⟨θ₁, Z, w512847⟩ := w080086.v891008 _ hL (2 * m * h) k j A A' θ
  refine ⟨θ₁, fun z => if w857491 j (v930599 m _) (fun v i => (z v i).2) = 1 then
    Z fun e i => (z (w545243 (w387122 e)) i).1 e else 0, fun z => ?_⟩
  have := (sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have := hL.one_le
  simp only [w591188 j (w188396 _ _), w733016, w337758]
  split_ifs <;> simp_all [← sum_mul, w591188]
  positivity

theorem w099943 {g A A' M : ℕ} {τ : Fin j → w624524 g k} (hτ : τ ∈ w403448 g k j A A')
    (hM : M + A + A' ≤ j * k * g ^ 2) :
    ∃ ω : Fin j → w494574 g k, (∀ i, (ω i).1.1 = τ i) ∧ ∑ i, v638967 (ω i) = M := by
  simp only [w403448, mem_filter, mem_univ, true_and, Fin.sum_univ_three] at hτ
  obtain ⟨hk, h2, h1⟩ := hτ
  have e : ∑ i, ∑ s, ((τ i s 0 : ℕ) + τ i s 1 + τ i s 2) = j * k * g ^ 2 := by
    simp [hk]; ring
  simp only [sum_add_distrib] at e
  obtain ⟨μ, hμ, hM'⟩ := w612778 (fun p : Fin j × w379801 g => (τ p.1 p.2 0 : ℕ)) (M := M)
    (by simp only [Fintype.sum_prod_type]; omega)
  refine ⟨fun i => ⟨(τ i, fun s => ⟨μ (i, s), by have := hμ (i, s); have := (τ i s 0).2; omega⟩),
    fun s => hμ (i, s)⟩, fun _ => rfl, ?_⟩
  simpa [v638967, Fintype.sum_prod_type] using hM'

theorem w365618 (g k j A A' : ℕ) :
    (#(w403448 g k j A A') : ℝ) ≤ Real.exp (3 * g ^ 2 * Real.log (k + 1) * j) := by
  calc (#(w403448 g k j A A') : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (3 * g ^ 2 * j) := by
        exact_mod_cast (card_le_univ _).trans (by simp [← pow_mul])
    _ = _ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; push_cast; ring_nf

theorem w632113 {g : ℕ} {A B : Type} [DecidableEq A] [DecidableEq B] {f : A → B}
    (hf : Function.Injective f)
    (x : v879065 g → A) : v094498 g B (fun e => f (x e)) = v094498 g A x := by
  simp only [v094498, hf.eq_iff]

theorem w589171 [Nonempty Q] {ϱ n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : (Fin n → (v879065 (2 * m) → Fin ϱ → Q) × (Bool → Fin (ϱ * q) → Q)) →
        Fin j → (v879065 (2 * m * h) → Fin (k * ϱ) → Q) × (Bool → Fin (h * (k * ϱ) * q) → Q),
      ∀ x, w857491 n (v466245 m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
        w857491 j (w188396 q (v094498 (2 * m * h) (Fin (k * ϱ) → Q))) fun v => r (x v) := by
  obtain ⟨r₀, hr⟩ := w421486 (Q := Fin ϱ → Q) (a := 2 * m) (k := k) hn
  obtain ⟨f⟩ : Nonempty ((Fin k → Fin ϱ → Q) ↪ (Fin (k * ϱ) → Q)) :=
    Function.Embedding.nonempty_of_card_le (by simp [← pow_mul, mul_comm])
  obtain ⟨φ⟩ : Nonempty (Fin n × Fin (ϱ * q) ↪ Fin j × Fin (h * (k * ϱ) * q)) :=
    Function.Embedding.nonempty_of_card_le (by simp; nlinarith [Nat.zero_le (ϱ * q)])
  refine ⟨fun y i => (fun e => f (r₀ e (fun a => (y a).1 (w387122 e)) i),
    fun b t =>
      Function.extend φ (fun p => (y p.1).2 b p.2) (fun _ => Classical.arbitrary Q) (i, t)),
    fun x => ?_⟩
  simp only [w591188 j (w188396 _ _), w733016]
  rw [show w857491 n _ x =
      w857491 n (v094498 (2 * m) _) (fun e a => (x (w545243 e) a).1 e) * w857491 n (v930599 m _) fun v a => (x v a).2
    by simp only [w857491, v466245, w595371, push, prod_mul_distrib]]
  congr 1
  · simp only [w857491, w127807, w632113 f.injective] at hr ⊢
    exact hr _
  · rw [w337758, w337758]
    refine if_congr ⟨fun H e => funext fun i => funext fun t => ?_,
      fun H e => funext fun a => funext fun s => ?_⟩ rfl rfl
    · by_cases hp : ∃ p, φ p = (i, t)
      · obtain ⟨p, hp⟩ := hp
        simp only [← hp, φ.injective.extend_apply]
        exact congrFun (congrFun (H e) p.1) p.2
      · simp [Function.extend_apply' _ _ _ hp]
    · have := congrFun (congrFun (H e) (φ (a, s)).1) (φ (a, s)).2
      simpa [φ.injective.extend_apply] using this

end w372599

end w357961

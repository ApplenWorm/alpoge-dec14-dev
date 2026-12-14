import P.M88458
import P.M97943

namespace w295547

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ] {A : σ → Matrix κ κ ℤ} {adj : σ → σ} {t ρ : ℕ}
  {P Q : Matrix κ κ ℝ}

omit [DecidableEq κ] in
private theorem w875813 (a b : ℝ) (x : κ → ℝ) :
    v080867 (a • P + b • Q) x = a * v080867 P x + b * v080867 Q x := by
  simp only [v080867, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

omit [DecidableEq κ] in
private theorem w858031 (h : P.PosDef) (x : κ → ℝ) : 0 ≤ v080867 P x := by
  simpa [v080867] using h.posSemidef.dotProduct_mulVec_nonneg x

omit [DecidableEq κ] in
theorem v732368.v242335 (hP : v732368 A adj t P) (hQ : v732368 A adj t Q) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1) :
    v732368 A adj t ((1 - ε) • P + ε • Q) where
  posDef := (hP.posDef.smul (sub_pos.2 h₁)).add (hQ.posDef.smul h₀)
  separated m hm := by
    rw [w875813]
    nlinarith [hP.separated m hm, hQ.separated m hm]
  adjoint a := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      hP.adjoint, hQ.adjoint]
  bounded a x := by
    rw [w875813, w875813]
    nlinarith [hP.bounded a x, hQ.bounded a x]

theorem v480167 (ht : Fintype.card κ ≤ t) (hρ : w331429 t ≤ ρ) (hP : v732368 A adj t P)
    (hQ : v732368 A adj t Q) (p : w739545 ρ P) (q : w739545 ρ Q) : ∃ (n : ℕ) (F : ℕ → Matrix κ κ ℝ), F 0 = P ∧ F n = Q ∧
      (∀ i ≤ n, v732368 A adj t (F i) ∧ w739545 ρ (F i)) ∧
        ∀ i < n, w098372 (2 + w245430 t (2 * t * ρ)) (F (i + 1)) (F i) := by
  obtain ⟨y, y₀, hy⟩ := id q
  let Φ : Matrix κ κ ℝ → ℝ := fun F => ∑ i, v080867 F ((↑) ∘ y i)
  have single : ∀ F : Matrix κ κ ℝ, F.PosDef → ∀ i, v080867 F ((↑) ∘ y i) ≤ Φ F := fun F h i =>
    Finset.single_le_sum (f := fun i => v080867 F ((↑) ∘ y i)) (fun _ _ => w858031 h _) (Finset.mem_univ i)
  have ρ₁ : 1 ≤ ρ := (Nat.one_le_pow _ _ (by omega)).trans hρ
  have w859038 : Φ Q ≤ t * ρ := (Finset.sum_le_card_nsmul _ _ _ fun i _ => hy i).trans (by
    rw [nsmul_eq_mul, Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ht) (Nat.cast_nonneg _))
  have below : ∀ (c : ℕ) F, v732368 A adj t F → (∀ i, v080867 Q ((↑) ∘ y i) ≤ c) → Φ F ≤ c →
      w098372 (w245430 t c) Q F := fun c F h k le =>
    w677351 ht hQ.posDef h.posDef h.separated y₀ k fun i => (single F h.posDef i).trans le
  obtain ⟨c, hc⟩ := exists_nat_ge (max (Φ P) (Φ Q))
  rw [max_le_iff] at hc
  obtain ⟨ε, ε₀, ε₁, small⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε * w245430 t c ≤ 1 := by
    have : (0 : ℝ) ≤ w245430 t c := Nat.cast_nonneg _
    refine ⟨1 / (w245430 t c + 2), by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_ge (Φ P / ε)
  rw [div_le_iff₀ ε₀] at hk
  replace hc := hc.symm
  obtain ⟨w430135, w593578⟩ := hc
  induction k generalizing P with
  | zero | succ k ih => ?_
  all_goals
    by_cases w305471 : Φ P ≤ (2 * t * ρ : ℕ)
    · refine ⟨1, fun i => i.casesOn P fun _ => Q, rfl, rfl, ?_, ?_⟩
      · rintro (_ | i) -
        exacts [⟨hP, p⟩, ⟨hQ, q⟩]
      · rintro (_ | i) hi
        · refine fun x => (below _ P hP (fun i => ((single Q hQ.posDef i).trans w859038).trans ?_) w305471 x).trans ?_
          · exact_mod_cast (by nlinarith : t * ρ ≤ 2 * t * ρ)
          · exact mul_le_mul_of_nonneg_right (by simp) (w858031 hP.posDef x)
        · omega
  · exact absurd (hk.trans (by simp; positivity)) w305471
  obtain ⟨G, hG, g, le⟩ := (hP.v242335 hQ ε₀ ε₁).w509891 ht
  simp only [w098372, one_mul, w875813] at le
  have w452083 : Φ G ≤ (1 - ε) * Φ P + ε * Φ Q := by
    simp only [Φ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => le _
  have one : (1 : ℝ) ≤ t * ρ := by
    rcases Nat.eq_zero_or_pos t with rfl | pos
    · have : IsEmpty κ := Fintype.card_eq_zero_iff.1 (Nat.le_zero.1 ht)
      exact absurd (by simp [Φ]) w305471
    · exact_mod_cast Nat.mul_pos pos ρ₁
  push_cast at w305471 hk
  rw [not_le] at w305471
  have w717044 : w739545 ρ G := g.imp fun x k => ⟨k.1, fun i => (k.2 i).trans (Nat.cast_le.2 hρ)⟩
  obtain ⟨n, F, rfl, last, all, step⟩ := ih hG w717044 (by nlinarith) (by nlinarith)
  refine ⟨n + 1, fun i => i.casesOn P F, rfl, last, ?_, ?_⟩
  · rintro (_ | i) hi
    exacts [⟨hP, p⟩, all i (by omega)]
  · rintro (_ | i) hi
    · intro x
      have h₁ := below c P hP (fun i => (single Q hQ.posDef i).trans w430135) w593578 x
      have h₂ := w858031 hP.posDef x
      have h₃ : (0 : ℝ) ≤ w245430 t (2 * t * ρ) := Nat.cast_nonneg _
      have h₄ : ε * v080867 Q x ≤ v080867 P x := by nlinarith
      change v080867 (F 0) x ≤ _ * v080867 P x
      nlinarith [le x]
    · exact step i (by omega)

end w295547

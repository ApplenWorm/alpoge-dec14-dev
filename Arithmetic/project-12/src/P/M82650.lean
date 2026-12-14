import P.M70776

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w178017
open w357961 w357961.w075803 w357961.w075803.w700974 w903466 w357961.w560388.w480668

theorem w430048 : w854019 := by
  classical
  intro A d c₀ n b C J hA hB w515110
  have ht : (20 : ℝ) ≤ Real.log J := by
    have := hB.w115822.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have w000344 : 3 ≤ Real.log J := by linarith
  have w513829 : (20 : ℝ) ≤ J := hB.w144903
  have hb2 : 2 ≤ b := le_trans (by norm_num) hB.w233750
  obtain ⟨hη, w018422⟩ := w684300 w000344
  have h0 : (1 : ℝ) / 2 ≤ 1 / 2 := le_rfl
  have h1 : (1 : ℝ) / 2 < 1 := by norm_num
  have small : 3 * v066965 J < 1 - 1 / 2 := by
    have e1 : v066965 J ≤ 1 / 400 := by
      rw [v066965, inv_pow]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hL : 0 < Real.log J ^ b := by positivity
  set Λ : Finset ℝ := w757148 (1 / 2) (v066965 J) (Real.log J ^ b) with hΛ
  have mem := w193655 h0 h1 hη w018422 hL
  have pos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := w515110 Λ (fun l hl => ⟨(mem l hl).1,
    le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (w238431 h0 hη w018422 hL)
  have low : 27 ≤ Real.log J ^ b := by
    have : Real.log J ^ 2 ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb2
    nlinarith
  have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
    have p1 : Real.log J ^ b ≤ Real.log J ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) (by omega)
    have p2 := hB.w006057
    have w042049 : J ^ 2 ≤ J ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  choose ζ' w453731 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    w472863 (hKN P h.1 h.2).2 hη.le (w633269 h0 h1 hη w018422 hL small)
      (w960362 h0 h1 hη w018422 low (high.trans h.1)) (w245209 h0 h1 hη w018422) (lam := w682037 b J)
      fun l hl => (mem l hl).2.trans w894491
  let ζ : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then w158275 (𝒥 P h.1 h.2) else fun _ _ => 0
  let w668229 : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0
  have w647818 : w556548 d b C J Λ ζ := ⟨w000344, fun l hl => ⟨pos l hl, (mem l hl).2⟩,
    (w637915 h0 h1 hη w018422).trans_eq ?_, 𝒥, fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩
  rotate_left
  · rw [v066965, inv_pow, div_inv_eq_mul]
  · have hh : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := ⟨h, h'⟩
    funext σ _
    exact dif_pos hh
  have w533368 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
      w703644 (v066965 J) Λ (w682037 b J) (w668229 P) (ζ P) := by
    intro P h h'
    have hh : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := ⟨h, h'⟩
    exact (w453731 P hh).congr (by funext σ _; exact dif_pos hh) (by funext σ _; exact dif_pos hh)
  exact ⟨⟨b, C, c₀, J, hA, hB, ζ, w668229, w647818, w533368⟩, rfl, rfl, rfl, rfl⟩

end w439130.E.w178017

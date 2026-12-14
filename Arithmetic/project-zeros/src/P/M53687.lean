module
public import P.M58629
public import P.M85243
public import P.M24752
public import P.M52190
public import P.M93821
public import P.M71258
public import P.M44085
public import P.M24790
public import P.M17302
public import P.M94291
public import P.M05737
public import P.M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400

open w883580 w357961 w357961.w080701 w903466 w920300.w502244

theorem w614479 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      (∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) →
        dist ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (B' o) (Z o)) ⊞₂
            w851296 w.A.tow058570 B')
          ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z ⊞₂ w851296 w.A.tow058570 B') ≤ (sc.T ^ c₁)⁻¹) ∧
      (∀ Z : w131897 → Box N, w369767 Z →
        |w225675 ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z) ^ 2 - w249205 sc.n st| ≤ (sc.T ^ c₁)⁻¹) ∧
      (∀ Z : w131897 → Box N, w369767 Z → ∀ B : w036615, B.Is Z → w225675 (B.top w.A.tow058570) ^ 2 ≤ sc.T ^ 2 →
        -(∑ α, w604244 sc.n (st α)) - (sc.T ^ c₁)⁻¹ ≤
          w530770 ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z) (B.v480196 w.A.tow058570)) ∧
      (∀ Z : w131897 → Box N, w369767 Z →
        w.v090508 ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z) (sc.G ^ 5) (sc.G ^ 5) (sc.T ^ c₁)⁻¹) ∧
      (∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], w780015 c sc g e st m l L q₀ N Q' H →
        ∀ J' : ∀ α, w.w514595 sc (Q' α) (st α),
          v477383.w623087 (w828377 e (fun α => (J α).tow223076.tow889322) u N)
            (w828377 e (fun α => (J' α).tow223076.tow889322) u N) (sc.T ^ c₁)⁻¹) := by
  obtain ⟨c1, h1⟩ := w761928.w546903 hS c₁
  obtain ⟨c2, h2⟩ := w761928.w850532 hS c₁
  obtain ⟨w915672, h3⟩ := w761928.w373784 hS c₁
  obtain ⟨w905775, h4⟩ := w761928.w447432 hS c₁
  obtain ⟨w383179, h5⟩ := w761928.w707129 hS c₁
  refine ⟨max c1 (max c2 (max w915672 (max w905775 w383179))), ?_⟩
  intro c hc w sc g hR hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu
  exact ⟨h1 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h2 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h3 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h4 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h5 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu⟩

theorem w780015.mono {c c' : ℕ} (hcc : c ≤ c') {sc : w816080} {g : w566519} (hR : w111917 c' sc g)
    {Pl w776805 σ : Type} [Fintype σ] {e : w561867 Pl w776805 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    {H : ℝ} (h : w780015 c' sc g e st m l L q₀ N Q H) : w780015 c sc g e st m l L q₀ N Q H := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w195375 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ w857782) hR.2.2.2.1
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have w462571 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ w857782 hcc
  have w420389 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ w320978 hcc
  have hH : 0 ≤ H := le_trans zero_le_one h.w587268
  refine { h with
    w265841 := fun α => le_trans (mul_le_mul_of_nonneg_left w462571 (by positivity)) (h.w265841 α)
    w118401 := fun α => le_trans (mul_le_mul_of_nonneg_left w462571 (Nat.cast_nonneg _)) (h.w118401 α)
    w311812 := fun α => ?_
    w833329 := fun π => le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left w420389 hH) zero_le_one) (Nat.cast_nonneg _)) (h.w833329 π) }
  rcases le_total 0 (sc.Y ^ sc.n) with hY | hY
  · exact le_trans (mul_le_mul_of_nonneg_left w420389 hY) (h.w311812 α)
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY (pow_nonneg (le_trans zero_le_one w320978) _))
      (Nat.cast_nonneg _)

theorem w909213 (hS : w416668) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (ζ : ∀ α, w551197 w sc (N α) (st α)) (w716763 : ℝ), 2 ≤ w716763 →
      w152899 e N (|u| * w716763) 1 →
      v477383.w623087 (w828377 e (fun α => (J α).tow223076.tow889322) u N) (w479061 e (fun α => (ζ α).tow889322) u)
        (√(Fintype.card σ) * (5 * √(10 * Real.log w716763 / w716763) + 10 / sc.T)) := by
  obtain ⟨c₀, h₀⟩ := w761928.w477495 hS
  refine ⟨c₀, ?_⟩
  intro c hc w sc g hR hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w195375 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ w857782) hR.2.2.2.1
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  exact h₀ w sc g (w111917.mono hc hR) ((pow_le_pow_right₀ w320978 hc).trans hG) e st m l L q₀ N Q H
    (hC.mono hc hR)

end w920300.v307400

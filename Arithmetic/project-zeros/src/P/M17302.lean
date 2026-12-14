module

public import P.M58629
public import P.M85243
public import P.M24752
public import P.M52190
public import P.M93821
public import P.M76498
public import P.M48199
public import P.M30268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w761928

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

theorem w051166 {w : w883580.w178017} {Pl w776805 σ : Type} [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
    {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, w889322 w (ZMod (Q α))) (u : ℤ)
    (B' : w131897 → Box Q) (Z : w131897 → Box N) (h : w369767 (v908891 B' Z)) :
    (w828377 e J u N).Y Z = w831599 Z (w381257 Finset.univ (fun α => (J α).Y fun o => e.w381272 u (w961946 (B' o) (Z o)) α) ⊞₂
      (1 : ℝ≥0) • w851296 w.A.tow058570 B') := by
  unfold w828377
  rw [w889322.w636330 _ B' Z h]
  rfl

theorem w447432 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ Z : w131897 → Box N, w369767 Z →
        w.v090508 ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z) (sc.G ^ 5) (sc.G ^ 5) (sc.T ^ c₁)⁻¹ := by
  refine ⟨3 * c₁ + 30, ?_⟩
  intro c hc w sc g hR hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H w181343 J u _ Z w512847
  have hT : 100 ≤ sc.T := sc.w487912
  have w857782 : 1 ≤ sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := hR.2.2.2.1
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans hβ
  have w236722 : sc.T ^ c ≤ sc.G :=
    (pow_le_pow_left₀ (by linarith) (by nlinarith) c).trans hG
  have hPG : (sc.T ^ c₁) ^ 3 * sc.T ^ 30 ≤ sc.G := by
    refine le_trans (le_of_eq ?_) ((pow_le_pow_right₀ w857782 hc).trans w236722)
    rw [← pow_mul, ← pow_add]
    ring_nf
  have he : sc.e ≤ (sc.T ^ c₁ * sc.T ^ 2)⁻¹ := by
    refine hR.1.1.trans (inv_anti₀ (by positivity) ?_)
    rw [← pow_add]
    exact pow_le_pow_right₀ w857782 (by omega)
  have hK : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine w181343.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨B', hB', hi⟩ := w357961.w080701.w264918 (Box Q) w512847.1
  have w182151 : w369767 (v908891 B' Z) := w250976.2 ⟨hB', w512847, hi⟩
  have hV : w369767 fun o => w961946 (B' o) (Z o) :=
    v477383.w723595 (w876560 (Q := Q) (N := N)) _ w182151
  have hW : w369767 fun o => e.w381272 u (w961946 (B' o) (Z o)) :=
    v477383.w723595 (e.w259327 u) _ hV
  have hX : ∀ α, w369767 fun o => e.w381272 u (w961946 (B' o) (Z o)) α := fun α =>
    w644756 (X := fun α o => e.w381272 u (w961946 (B' o) (Z o)) α) hW α
  have hH : w357961.w080701.H B' ≤ sc.T ^ 2 := by
    rw [w293663 hB', Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => w181343.w328857 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T ^ 2 := by nlinarith
  rw [w051166 e _ u B' Z w182151]
  exact w225812.w441307 w _ B' Z hB'.1 w512847.1 hT (one_le_pow₀ w857782) hPG hK hH he
    (fun α => (J α).tow223076.mean _ (hX α)) (fun α => (J α).tow223076.approx _ (hX α))

end w920300.v307400.w761928

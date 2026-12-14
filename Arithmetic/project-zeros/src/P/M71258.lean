module

public import P.M58629
public import P.M85243
public import P.M24752
public import P.M52190
public import P.M93821
public import P.M27074
public import P.M67767
public import P.M30320
public import P.M26956
public import P.M30268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w761928

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

theorem w244763 {t P s : ℝ} (ht : 100 ≤ t) (hP : 1 ≤ P) (hs0 : 0 ≤ s) (hs : s ≤ t) :
    2 * ((P ^ 2 * t ^ 4)⁻¹ + Real.sqrt (2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s)) ≤ P⁻¹ := by
  have w846707 : 0 < t := by linarith
  have hP0 : 0 < P := by linarith
  set a : ℝ := (P * t)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have w462405 : 1 ≤ P * t := by nlinarith
  have w350689 : a ≤ 1 := by rw [ha]; exact inv_le_one_of_one_le₀ w462405
  have hE : (P ^ 2 * t ^ 4)⁻¹ = a ^ 2 * (t ^ 2)⁻¹ := by rw [ha]; ring
  have w342257 : 0 < t ^ 2 := by positivity
  have hb1 : (t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hb : (t ^ 2)⁻¹ * (1 + s) ≤ 1 := by
    rw [inv_mul_le_iff₀ w342257]
    nlinarith
  have w660186 : 2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s ≤ (2 * a) ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left hb (sq_nonneg a)
    rw [hE]
    nlinarith [h3, sq_nonneg a]
  have hsq : Real.sqrt (2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s) ≤ 2 * a :=
    calc Real.sqrt (2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s) ≤ Real.sqrt ((2 * a) ^ 2) :=
          Real.sqrt_le_sqrt w660186
      _ = 2 * a := Real.sqrt_sq (by positivity)
  have he : (P ^ 2 * t ^ 4)⁻¹ ≤ a := by
    rw [hE]
    calc a ^ 2 * (t ^ 2)⁻¹ ≤ a ^ 2 * 1 := mul_le_mul_of_nonneg_left hb1 (sq_nonneg a)
      _ = a * a := by ring
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left w350689 ha0.le
      _ = a := mul_one a
  have hti : 6 * t⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one w846707]
    linarith
  have w911673 : 6 * a ≤ P⁻¹ := by
    rw [ha, mul_inv]
    calc 6 * (P⁻¹ * t⁻¹) = P⁻¹ * (6 * t⁻¹) := by ring
      _ ≤ P⁻¹ * 1 := mul_le_mul_of_nonneg_left hti (inv_nonneg.2 hP0.le)
      _ = P⁻¹ := mul_one _
  linarith

theorem w546903 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) →
        dist ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (B' o) (Z o)) ⊞₂
            w851296 w.A.tow058570 B')
          ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z ⊞₂ w851296 w.A.tow058570 B') ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c₂, hIp⟩ := w113893.w307238 hS (2 * c₁ + 4)
  obtain ⟨c₃, w600426⟩ := w113893.w920193 hS (2 * c₁ + 4)
  refine ⟨max c₂ c₃, ?_⟩
  intro c hc w sc g hR hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu B' Z w182151
  have hip := hIp c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z w182151
  obtain ⟨Q₂, _, D, a₂, hU, ha₂, w238949, hd⟩ :=
    w600426 c (le_of_max_le_right hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z w182151
  have hT : 100 ≤ sc.T := sc.w487912
  have w857782 : 1 ≤ sc.T := by linarith
  have hB' : w369767 B' := (w250976.1 w182151).1
  have hV : w369767 fun o => w961946 (B' o) (Z o) :=
    v477383.w723595 (w876560 (Q := Q) (N := N)) _ w182151
  set a := (w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (B' o) (Z o)) with w018512
  have ha : a.v463997 = 0 := (w479061 e (fun α => (J α).tow223076.tow889322) u).mean _ hV
  have w741467 : v050344 (v908891 B' Z) a := by
    refine ((w479061 e (fun α => (J α).tow223076.tow889322) u).fix _ hV).mono ?_
    intro ω ω' h
    simp only [v908891, Prod.mk.injEq] at h
    show w961946 (B' ω) (Z ω) = w961946 (B' ω') (Z ω')
    rw [h.1, h.2]
  have hcell : (w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z = w831599 Z (a ⊞₂ w851296 w.A.tow058570 B') := by
    unfold w828377
    rw [w889322.w636330 _ B' Z w182151]
    show w831599 Z (a ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 B') = _
    rw [one_smul]
  have w237077 := (w920300.v476208.w037057 w.A hU
    (fun b : Box Q => ((fun α => ((b α).val : ZMod (Q₂ α))) : Box Q₂)) ha w741467 ha₂ w238949 hd hip).2.2
  have hK : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hH : w357961.w080701.H B' ≤ sc.T ^ 2 := by
    rw [w293663 hB', Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.w328857 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T ^ 2 := by nlinarith
  have w944985 : Real.sqrt (w357961.w080701.H B') ≤ sc.T :=
    calc Real.sqrt (w357961.w080701.H B') ≤ Real.sqrt (sc.T ^ 2) := Real.sqrt_le_sqrt hH
      _ = sc.T := Real.sqrt_sq (by linarith)
  rw [hcell]
  refine w237077.trans ?_
  have w462571 : sc.T ^ (2 * c₁ + 4) = (sc.T ^ c₁) ^ 2 * sc.T ^ 4 := by ring
  rw [w462571]
  exact w244763 hT (one_le_pow₀ w857782) (Real.sqrt_nonneg _) w944985

end w920300.v307400.w761928

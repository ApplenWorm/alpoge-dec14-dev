module

public import P.M53687
public import P.M54296
public import P.M51577
public import P.M09583
public import P.M48652
public import P.M61922

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w856066

open w883580 w883580.Cone w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400 w920300.v307400.w153456

private theorem w745615 {G T a S Λ : ℝ} (hG : 100 ≤ G) (w404670 : 0 ≤ T) (w743664 : T ≤ G) (ha : 1 ≤ a)
    (hS0 : 0 < S) (hS : S ≤ 13 * G ^ 2 * a) (hΛ : (G * a) ^ 20 ≤ Λ) :
    (G ^ 4 + 2000 * (T + 1) + 2000 * S * (2 * S / a⁻¹)) / (1 / (8 * S * a ^ 2) * Λ) ≤ a⁻¹ := by
  have ha0 : 0 < a := by linarith
  have w736210 : 0 < G := by linarith
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have e1 : 2 * S / a⁻¹ = 2 * S * a := by rw [div_inv_eq_mul]
  rw [e1, div_le_iff₀ (by positivity)]
  have e2 : a⁻¹ * (1 / (8 * S * a ^ 2) * Λ) = Λ / (8 * S * a ^ 3) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [e2, le_div_iff₀ (by positivity)]
  have w688451 : (10 : ℝ) ^ 4 ≤ G ^ 2 := by nlinarith
  have w238633 : (10 : ℝ) ^ 6 * G ≤ G ^ 4 := by nlinarith
  have w394784 : 2000 * (T + 1) ≤ G ^ 4 := by nlinarith
  have hS2 : S * S ≤ (13 * G ^ 2 * a) * (13 * G ^ 2 * a) := mul_le_mul hS hS hS0.le (by positivity)
  have w773225 : 1 ≤ a ^ 3 := one_le_pow₀ ha
  have hX : G ^ 4 + 2000 * (T + 1) + 2000 * S * (2 * S * a) ≤ 10 ^ 6 * G ^ 4 * a ^ 3 := by
    have r1 : 2000 * S * (2 * S * a) = 4000 * a * (S * S) := by ring
    rw [r1]
    have h3 : 4000 * a * (S * S) ≤ 4000 * a * ((13 * G ^ 2 * a) * (13 * G ^ 2 * a)) :=
      mul_le_mul_of_nonneg_left hS2 (by positivity)
    have r2 : 4000 * a * ((13 * G ^ 2 * a) * (13 * G ^ 2 * a)) = 676000 * (G ^ 4 * a ^ 3) := by ring
    have h4 : G ^ 4 ≤ G ^ 4 * a ^ 3 := le_mul_of_one_le_right (by positivity) w773225
    have w080042 : 10 ^ 6 * G ^ 4 * a ^ 3 = 10 ^ 6 * (G ^ 4 * a ^ 3) := by ring
    rw [w080042]
    linarith
  have w873088 : 8 * S * a ^ 3 ≤ 8 * (13 * G ^ 2 * a) * a ^ 3 := by
    have := mul_le_mul_of_nonneg_right hS (by positivity : (0 : ℝ) ≤ a ^ 3)
    linarith
  calc (G ^ 4 + 2000 * (T + 1) + 2000 * S * (2 * S * a)) * (8 * S * a ^ 3)
      ≤ (10 ^ 6 * G ^ 4 * a ^ 3) * (8 * (13 * G ^ 2 * a) * a ^ 3) :=
        mul_le_mul hX w873088 (by positivity) (by positivity)
    _ = 104 * 10 ^ 6 * (G ^ 6 * a ^ 7) := by ring
    _ ≤ (G ^ 14 * a ^ 13) * (G ^ 6 * a ^ 7) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have w428469 : (104 * 10 ^ 6 : ℝ) ≤ G ^ 14 :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 14)
        have h13 : G ^ 14 ≤ G ^ 14 * a ^ 13 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha)
        linarith
    _ = (G * a) ^ 20 := by ring
    _ ≤ Λ := hΛ

open Classical in
theorem w648510 (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) →
      sc.ω.w953472 (sc.T ^ c₁)⁻¹ fun P => ∀ (w134757 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ sc.n), w098394 sc.τ E (fun α => w136914 fun o => w961946 (B' o) (Z o) α) →
          dist (w.A.w420401 P ((w884070 e (fun α => (J α).tow223076.tow889322) u N).Y (v908891 B' Z)))
            ((w.core P).v133105 (w381257 Finset.univ (Sum.elim
              (fun π => w255659 (w.sys P w134757) sc.n (st (e.up π))
                  (fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω) ⊞₂
                w255659 (w.sys P w134757) sc.n (st (e.lo π)) (E (e.lo π)))
              (fun i => w255659 (w.sys P w134757) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ w851296 (w.core P).W' B')) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c₀, hc₀⟩ := w418197.w331560 (c₁ + 2)
  refine ⟨max c₀ (c₁ + 2), ?_⟩
  intro c hc w sc g hR w465659 Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ w391041 hCS J u hu B' Z hU
  have hc0 : c₀ ≤ c := le_trans (le_max_left _ _) hc
  have w960916 : c₁ + 2 ≤ c := le_trans (le_max_right _ _) hc
  have hX : w369767 (fun o => w961946 (B' o) (Z o)) :=
    v477383.w723595 (w876560 (Q := Q) (N := N)) _ hU
  obtain ⟨hA, hM⟩ := hc₀ c hc0 w sc g hR w465659 e st m l L q₀ N Q w391041 hCS J u hu _ hX
  have w857782 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have w404670 : 0 < sc.T := by linarith
  set a : ℝ := sc.T ^ (c₁ + 2) with w112074
  have w350689 : 1 ≤ a := one_le_pow₀ (by linarith)
  have ha0 : 0 < a := by linarith
  have w120786 : 0 < a⁻¹ := inv_pos.mpr ha0
  have w710687 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w350689
  have w109544 : w369767 B' := hU.v206528
  have w820612 : Loc B' := w109544.1
  have w252779 : H B' ≤ sc.T ^ 2 := by
    rw [w369767.H w109544]
    have hcard : (Fintype.card (w920300.w502244.Box Q) : ℝ) = ∏ α, (Q α : ℝ) := by
      simp only [w920300.w502244.Box, Fintype.card_pi, ZMod.card, Nat.cast_prod]
    rw [hcard, Real.log_prod (fun α _ => Nat.cast_ne_zero.mpr (NeZero.ne (Q α)))]
    have h1 : ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hCS.w328857 α
    have h2 : (Fintype.card σ : ℝ) ≤ sc.T := hCS.card_le.trans (by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = sc.T := Real.rpow_one _)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h3 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    nlinarith
  have hF := w443747 w w820612 (N := sc.T) (e := a⁻¹) (by linarith) w120786 w710687 w252779
  set S : ℝ := sc.G ^ 2 + 10 * sc.T ^ 2 / a⁻¹ + 2 with hS
  have w190203 : 0 ≤ 10 * sc.T ^ 2 / a⁻¹ := by positivity
  have hS0 : 0 < S := by rw [hS]; positivity
  have w873088 : sc.G ^ 2 + 2 * a⁻¹ ≤ S := by rw [hS]; linarith
  have w773264 : 10 * sc.T ^ 2 / a⁻¹ + 2 * a⁻¹ ≤ S := by rw [hS]; nlinarith [sq_nonneg sc.G]
  have w575649 : S ≤ 13 * sc.G ^ 2 * a := by
    rw [hS, div_inv_eq_mul]
    have w944431 : sc.T ^ 2 ≤ sc.G ^ 2 := pow_le_pow_left₀ w404670.le w743664 2
    have w688451 : 1 ≤ sc.G ^ 2 := by nlinarith
    have w456038 : sc.T ^ 2 * a ≤ sc.G ^ 2 * a := mul_le_mul_of_nonneg_right w944431 ha0.le
    have w475049 : sc.G ^ 2 ≤ sc.G ^ 2 * a := le_mul_of_one_le_right (by positivity) w350689
    have w303567 : 1 ≤ sc.G ^ 2 * a := le_trans w688451 w475049
    nlinarith
  have M := w.w950564 hA hF (δ := a⁻¹) (S := S) (K := 1 / (8 * S * a ^ 2)) w120786 w873088 w773264
    (by positivity) sc.ω
  have hsq : √(8 * S * (1 / (8 * S * a ^ 2))) = a⁻¹ := by
    have r : 8 * S * (1 / (8 * S * a ^ 2)) = a⁻¹ ^ 2 := by
      first
        | (field_simp; done)
        | (field_simp; ring)
    rw [r, Real.sqrt_sq w120786.le]
  have hΛ : (sc.G * a) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans (pow_le_pow_left₀ (mul_pos (by linarith) ha0).le ?_ 20) sc.w659948
    have he0 := sc.w126749
    have w682459 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    have h1 : sc.T ^ c ≤ sc.e⁻¹ := (le_inv_comm₀ he0 (by positivity)).1 w682459
    have h2 : a ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) w960916
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (h2.trans h1) (by linarith)
  have w531659 := w745615 (G := sc.G) (T := sc.T) (S := S) (Λ := sc.ω.Λ) (a := a) (by linarith) w404670.le w743664
    w350689 hS0 w575649 hΛ
  have w428469 : 14 * a⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    have w236722 : 0 < sc.T ^ c₁ := by positivity
    have w404379 : a = sc.T ^ c₁ * sc.T ^ 2 := by rw [w112074, pow_add]
    have w749456 : (14 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have k : 14 * sc.T ^ c₁ ≤ a := by rw [w404379]; nlinarith
    calc 14 * a⁻¹ = 14 / a := by ring
      _ ≤ 14 / (14 * sc.T ^ c₁) := div_le_div_of_nonneg_left (by norm_num) (by positivity) k
      _ = (sc.T ^ c₁)⁻¹ := div_mul_cancel_left₀ (by norm_num) _
  refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω hM M) (by linarith) ?_
  rintro P - ⟨h1, h2⟩ w134757 w618006 E hE
  rw [w405871 P w820612, hsq] at h2
  have hY : (w884070 e (fun α => (J α).tow223076.tow889322) u N).Y (v908891 B' Z) =
      (w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (B' o) (Z o)) ⊞₂
        w851296 w.A.tow058570 B' := by
    show (w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (B' o) (Z o)) ⊞₂
      (1 : ℝ≥0) • w851296 w.A.tow058570 B' = _
    rw [one_smul]
  rw [hY, (w.core P).w046540, (w.core P).w740514 w820612]
  refine (dist_triangle _ _ _).trans (le_trans (add_le_add h2 ((w933315 _ _ _ _).trans
    (add_le_add (h1 w134757 E hE) (dist_self _).le))) ?_)
  linarith

end w920300.v307400.w856066

module

public import P.M42529
public import P.M93831
public import P.M04396
public import P.M51188
public import P.M94518
public import P.M52460
public import P.M23067
public import P.M66101
public import P.M87567
public import P.M86808

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w134335.w202097

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v599355

theorem w515116 (hH : w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
      [Nonempty τ] (M N e : ℕ) (P : τ → w189047) (U : ℝ),
    w046837.w362625 ce c Θ B x sc h η n m τ M N e P (fun _ => e) U →
    ∀ {D R o ε δ : ℝ}, 0 ≤ D → N * D ≤ h * sc.T → 0 ≤ R → R ≤ Θ ^ 2 → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) →
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ s : v568754 w sc h η P (fun _ => 2 ^ e) D R o ε,
      w648824.w974681 sc (fun α => (P α).w321324 h η) s.y (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) δ →
    ∃ y : w889322 w (∀ k : τ × Fin N, ZMod (2 ^ e)),
      v542217 y (Θ ^ 5 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) ∧
      (∀ (J : ∀ α, w.w514595 sc (2 ^ e) ((P α).w321324 h η)) (X : w131897 → ∀ k : τ × Fin N, ZMod (2 ^ e)), w369767 X →
        dist (y.Y X) (w.w300709 N J fun k ω => X ω k) ≤
          (ε + w648824.v670591 sc 6) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ)) ∧
      w648824.w974681 sc (fun k : τ × Fin N => (P k.1).w321324 h η) y (3 * sc.n * Real.log sc.Y)
        (U - 20 * Real.log sc.T) (δ + w648824.v670591 sc 6) := by
  obtain ⟨w833587, H₁⟩ := w986176.w369966 hH
  obtain ⟨w956120, H₂⟩ := w046837.w045752 hH 0
  obtain ⟨w725936, H₃⟩ := w046837.w821168 0
  refine ⟨max w833587 (max w956120 w725936), fun ce hce => ?_⟩
  obtain ⟨c₁, H₁'⟩ := H₁ ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, H₂'⟩ := H₂ ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, w547475⟩ := H₃ ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max c₁ (max c₂ c₃), fun c hc => ?_⟩
  intro Θ B x w sc h η n m τ _ _ _ M N e P U hN D R o ε δ hD0 w393929 w221876 w199998 w116903 w939206 hε0 w316566 w522544 hU s w726839
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w767044 : 0 < h := lt_of_lt_of_le (pow_pos w404670 _) hN.w370779.w712866
  obtain ⟨w350050, -⟩ := w547475 c (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) Θ B x w sc h η n m τ
    M N e P (fun _ => e) U w767044 hN.step.w910063 (by linarith [hN.step.w536597]) hN
  obtain ⟨-, -, -, w606310, w543909, w029467, -⟩ :=
    H₂' c (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) Θ B x w sc h η n m τ M N e P (fun _ => e) U hN
  obtain ⟨s', w706193, w478074⟩ := H₁' c (le_trans (le_max_left _ _) hc) Θ B x w sc h η n m τ M N e P U hN hD0 w393929 w221876
    w199998 w116903 w939206 hε0 w316566 w522544 hU s w726839
  have hQ : ∀ α, ∃ (Q : ℕ) (_ : NeZero Q), ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Nonempty (w.w514595 sc Q ((P α).w321324 h η)) := fun α =>
    ⟨2 ^ (e + 2 * sc.n), inferInstance, (w543909 α).1, (w543909 α).2.2.2,
      w606310 α (2 ^ (e + 2 * sc.n)) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))⟩
  have w020527 : 2 / sc.T ≤ w648824.v670591 sc 6 := by
    unfold w648824.v670591
    have h1 : sc.T ^ (-(1 / 2 : ℝ)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6)) :=
      Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have h2 : 2 / sc.T ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg w404670.le, ← Real.sqrt_eq_rpow, div_le_iff₀ w404670]
      have hs : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt w404670.le
      have w659897 : 10 ≤ Real.sqrt sc.T := by
        rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith [sc.w487912])
      have w533691 : 0 < Real.sqrt sc.T := by linarith
      have w941848 : (Real.sqrt sc.T)⁻¹ * sc.T = Real.sqrt sc.T := by
        rw [inv_mul_eq_div, div_eq_iff w533691.ne']
        exact hs.symm
      rw [w941848]
      linarith
    linarith
  have w556379 : o₁ sc ≤ w648824.v670591 sc 6 := by
    unfold o₁ w648824.v670591
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  refine ⟨w695718.w545507 N s.y, ?_, fun J X hX => ?_, ?_⟩
  · have := w272972 (v477383.w546029 (w695718.w778611 N τ (2 ^ e))) s'.rat
    rw [w706193] at this
    exact this
  · refine (w978459.w302201 w350050 N s hε0 (w029467 (Classical.arbitrary τ)) hQ J X hX).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · have := w695718.w656715 (p := fun α => (P α).w321324 h η) w478074
    rw [w706193] at this
    exact w004620 le_rfl (by linarith) this

end w920300.v599355.w134335.w202097

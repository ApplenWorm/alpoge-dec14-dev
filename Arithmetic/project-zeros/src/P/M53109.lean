module
public import P.M03453
public import P.M51685
public import P.M88017
public import P.M98408

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

def w154622 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {w272274 Q q₁ w397086 : ℕ} [NeZero w272274] [NeZero Q] [NeZero q₁] [NeZero w397086],
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q ≤ w272274 → 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * w397086 ≤ q₁ →
    sc.T ^ C * w397086 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → w683295 ≤ Real.log w272274 → Real.log w272274 + Real.log h + 40 * Real.log sc.T ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log w397086 → w683295 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η),
      ∀ ζ : ∀ x : w386538 Φ β r, w551197 w sc q₁ ((w772776 (β := β) h η k₀ x).w321324 h η), (∀ x, w648824.w464626 (ζ x)) →
        ∀ (v : Fin 3) (B' : w131897 → w502244.Box fun _ : w386538 Φ β r => Q) (Z : w131897 → w502244.Box fun _ : w386538 Φ β r => w397086),
          w369767 (fun o => (B' o, Z o)) →
            dist ((w803705 (some (w592841 v)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y
                  (fun o => w961946 (B' o) (Z o)) ⊞₂ w851296 w.A.tow058570 B')
              ((w803705 (some (w592841 v)) w397086 (w889322.v361912 fun x => (ζ x).tow889322)).Y Z ⊞₂ w851296 w.A.tow058570 B') ≤
              C * w648824.v670591 sc 6 * Real.sqrt (Fintype.card (w386538 Φ β r))

theorem w226361 {w : w883580.w178017} (s o F : w.A.M.F) {eA eB w164545 : ℝ}
    (hA : w225675 o ^ 2 ≤ w225675 s ^ 2 + eA) (hB : w225675 s ^ 2 - eB ≤ w530770 (o ⊞₂ F) s) (hC : w530770 s F ≤ w164545) :
    dist (s ⊞₂ F) (o ⊞₂ F) ^ 2 ≤ eA + 2 * eB + 2 * w164545 := by
  have h1 := v758105 (s ⊞₂ F) (o ⊞₂ F)
  have h2 := w909958 s F
  have h3 := w909958 o F
  have h4 := w828581 (o ⊞₂ F) s F
  have h5 := w828581 F o F
  have w911673 := w044525 (s ⊞₂ F) (o ⊞₂ F)
  have h7 := w044525 (o ⊞₂ F) F
  have w376869 := w206583 F
  have w004267 := w044525 o F
  linarith

theorem w792318 : w154622 := by
  obtain ⟨c₁, C₁, h₁⟩ := w990366.w953737
  obtain ⟨c₂, C₂, h₂⟩ := w990366.w053455
  obtain ⟨c₃, C₃, h₃⟩ := w990366.w099180
  set C' : ℝ := |C₁| + 2 * |C₂| + 2 * |C₃| with hC'
  refine ⟨max c₁ (max c₂ c₃), max (Real.sqrt C') (max C₁ (max C₂ C₃)), ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q q₁ w397086 _ _ _ _ hN hR w556976 hq₁ hQ hY hl₁ hl₂ w016268 w931845 w003373 w187761
    J ζ hζ v B' Z hU
  have hR₁ := hR.mono (le_max_left c₁ (max c₂ c₃))
  have hR₂ := hR.mono ((le_max_left c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have w791105 := hR.mono ((le_max_right c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have hl₂' : Real.log w272274 ≤ US := by
    have := Real.log_nonneg w857782
    have := Real.log_nonneg ((one_le_pow₀ w857782).trans hR.env.w935568)
    linarith
  have hQi : ∀ w076845 : ℝ, w076845 ≤ max (Real.sqrt C') (max C₁ (max C₂ C₃)) → sc.T ^ w076845 * (w397086 : ℝ) ≤ Q := fun w076845 hi =>
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le w857782 hi) (Nat.cast_nonneg _)) hQ
  have hQ₁ := hQi C₁ ((le_max_left _ _).trans (le_max_right _ _))
  have hQ₂ := hQi C₂ (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have w769016 := hQi C₃ (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hA := h₁ hN hR₁ w556976 hq₁ hQ₁ hY hl₁ hl₂' w016268 w931845 w003373 w187761 J ζ hζ v B' Z hU
  have hB := h₂ hN hR₂ w556976 hq₁ hQ₂ hY hl₁ hl₂ w016268 w931845 w003373 w187761 J ζ hζ v B' Z hU
  have hC := h₃ hN w791105 w556976 hq₁ w769016 hY hl₁ hl₂' w016268 w931845 w003373 w187761 J ζ hζ v B' Z hU
  clear hY
  have hsq := w226361 _ _ _ hA hB hC
  set M : ℝ := (Fintype.card (w386538 Φ β r) : ℝ) with hM
  have w646646 : 0 ≤ M := Nat.cast_nonneg _
  have w439291 : 0 ≤ w648824.v670591 sc 6 := by unfold w648824.v670591; exact Real.rpow_nonneg (by linarith [sc.w487912]) _
  have w802460 : 0 ≤ w648824.v670591 sc 6 ^ 2 * M := mul_nonneg (sq_nonneg _) w646646
  have w819175 : 0 ≤ C' := by positivity
  have key : ∀ d : ℝ, 0 ≤ d →
      d ^ 2 ≤ C₁ * w648824.v670591 sc 6 ^ 2 * M + 2 * (C₂ * w648824.v670591 sc 6 ^ 2 * M) + 2 * (C₃ * w648824.v670591 sc 6 ^ 2 * M) →
      d ≤ max (Real.sqrt C') (max C₁ (max C₂ C₃)) * w648824.v670591 sc 6 * Real.sqrt M := by
    intro d w579870 hd
    have k₁ : C₁ * w648824.v670591 sc 6 ^ 2 * M ≤ |C₁| * w648824.v670591 sc 6 ^ 2 * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) w802460
    have k₂ : C₂ * w648824.v670591 sc 6 ^ 2 * M ≤ |C₂| * w648824.v670591 sc 6 ^ 2 * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) w802460
    have k₃ : C₃ * w648824.v670591 sc 6 ^ 2 * M ≤ |C₃| * w648824.v670591 sc 6 ^ 2 * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) w802460
    have hK : (Real.sqrt C' * w648824.v670591 sc 6 * Real.sqrt M) ^ 2 = C' * w648824.v670591 sc 6 ^ 2 * M := by
      rw [mul_pow, mul_pow, Real.sq_sqrt w819175, Real.sq_sqrt w646646]
    have hK0 : 0 ≤ Real.sqrt C' * w648824.v670591 sc 6 * Real.sqrt M := by positivity
    have w469865 : d ^ 2 ≤ (Real.sqrt C' * w648824.v670591 sc 6 * Real.sqrt M) ^ 2 := by
      have hsplit : (|C₁| + 2 * |C₂| + 2 * |C₃|) * w648824.v670591 sc 6 ^ 2 * M = |C₁| * w648824.v670591 sc 6 ^ 2 * M +
          2 * (|C₂| * w648824.v670591 sc 6 ^ 2 * M) + 2 * (|C₃| * w648824.v670591 sc 6 ^ 2 * M) := by ring
      rw [hK, hC', hsplit]; linarith [k₁, k₂, k₃, hd]
    have w041014 : d ≤ Real.sqrt C' * w648824.v670591 sc 6 * Real.sqrt M := by
      nlinarith [w469865, w579870, hK0]
    exact w041014.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) w439291)
      (Real.sqrt_nonneg _))
  exact key _ dist_nonneg hsq

end w920300.v468098

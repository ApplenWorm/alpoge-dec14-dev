import P.M89658
import P.M40766

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466
open w439130.E (v936915 w932892 w060389)
open w439130.E.w816080 (v987712 v405171)

namespace w749415

theorem w552188 {K V σ B : Type} [Field K] [AddCommGroup V] [Module K V] [Finite σ]
    [DecidableEq σ] [Fintype B] {top bot : B → σ} (hsep : v405171 top bot) (t : B → K) {v : σ → V}
    (w573381 : LinearIndependent K v) :
    LinearIndependent K fun α => v α + ∑ β, if top β = α then t β • v (bot β) else 0 := by
  have := Fintype.ofFinite σ
  rw [Fintype.linearIndependent_iff] at w573381 ⊢
  intro g hg
  set g' : σ → K := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * t β else 0 with hg'
  have e1 : ∑ α, g α • (v α + ∑ β, if top β = α then t β • v (bot β) else 0) =
      ∑ α, g α • v α + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_ite, _root_.smul_zero]
    congr 1
    rw [Finset.sum_comm]
    simp
  have e2 : ∑ γ, g' γ • v γ = ∑ γ, g γ • v γ + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [hg', add_smul, Finset.sum_add_distrib, Finset.sum_smul, ite_smul, _root_.zero_smul]
    congr 1
    rw [Finset.sum_comm]
    simp [mul_smul]
  have h0 := w573381 g' (by rw [e2, ← e1, hg])
  have htop : ∀ β, g (top β) = 0 := by
    intro β
    have w713276 : ∀ β', ¬bot β' = top β := fun β' h => hsep.2 β β' h.symm
    simpa [hg', w713276] using h0 (top β)
  intro γ
  simpa [hg', htop] using h0 γ

theorem w411579 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hsep : v405171 top bot) (c : B → R) (w : σ → 𝒜 → R) :
    w025540 top bot (-c) (w025540 top bot c w) = w := by
  funext α l
  have hb : ∀ β, w025540 top bot c w (bot β) l = w (bot β) l := fun β => by
    simp [w025540, hsep.2 _ β]
  simp only [w025540] at hb ⊢
  simp only [hb, Pi.neg_apply]
  rw [add_assoc, ← Finset.sum_add_distrib, add_eq_left]
  exact Finset.sum_eq_zero fun β _ => by split_ifs <;> ring

theorem w880839 {A : v166225} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B] (P : A.w682678)
    {top bot : B → σ} (hsep : v405171 top bot) (c : B → A.v129527) {w : σ → 𝒜 → A.v129527} (h : w999350 P w) :
    w999350 P (w025540 top bot c w) := by
  unfold w999350 w012146 at h ⊢
  convert w552188 hsep (fun β => (P.2 (c β)).coeff 0) h using 1
  funext α l
  simp only [Matrix.of_apply, w025540, map_add, map_sum, Finset.sum_apply, Pi.add_apply]
  rw [← WittVector.constantCoeff_apply, map_add, map_sum]
  simp only [apply_ite, map_mul, map_zero, WittVector.constantCoeff_apply, ite_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]

theorem w951972 {A : v166225} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B]
    (P : A.w682678) {top bot : B → σ} (hsep : v405171 top bot) (c : B → A.v129527) (w : σ → 𝒜 → A.v129527) :
    w999350 P (w025540 top bot c w) ↔ w999350 P w := by
  refine ⟨fun h => ?_, w880839 P hsep c⟩
  simpa [w411579 hsep c w] using w880839 P hsep (-c) h

theorem w950355 {𝒜 : Type} {Z : 𝒜 → v936915} {φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ} {g : w354531} {π : ℝ}
    (hoff : w932892 (w060389 g Z) (v987712 φ Z) π) (hψ : ∀ v, ψ (φ v) = v) : w932892 (w060389 g⁻¹ Z) (v987712 ψ Z) π := by
  let e : w131897 ≃ᵐ w131897 :=
    { toEquiv := g.1, measurable_toFun := w194019 g, measurable_invFun := w194019 g⁻¹ }
  have hP : w682678.map e = w682678 := w376822 g
  unfold w932892 w080701.v780494 at hoff ⊢
  refine le_trans (measureReal_mono (s₂ := e ⁻¹' {ω | ∃ α, w060389 g Z α ω ≠ v987712 φ Z α ω})
    fun ω hω => ?_) (le_of_eq_of_le ?_ hoff)
  · obtain ⟨β, hβ⟩ := hω
    by_contra hc
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at hc
    have w573381 : (fun α => Z α ω) = φ fun α => Z α (g.1 ω) := funext fun α => by
      simpa [w060389, v987712, e] using hc α
    apply hβ
    change Z β (g.1 ω) = ψ (fun α => Z α ω) β
    rw [w573381, hψ]
  · simp only [Measure.real]
    rw [← e.map_apply, hP]

theorem w237746 {A : v166225} {n : ℕ} (S : v501792 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.w682678} {Z : 𝒜 → v936915} {w : σ → 𝒜 → A.v129527} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' p p' : ℝ} (h : S.w557519 P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.w557519 P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

theorem w953202 {A : v166225} {n : ℕ} (S : v501792 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.w682678} (hP : P ∈ S.W) (Z : 𝒜 → v936915) {w : σ → 𝒜 → A.v129527} (hw : w999350 P w)
    (p : ℝ) : S.w557519 P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hξ := (S.cont P hP).w515110.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
  have hr := v166225.w817772 P (0 : ℝ≥0) (0 : A.M.F)
  rw [_root_.smul_zero] at hξ
  simp only [w903466.zero_smul'] at hr hξ
  have w167635 : S.v749107 w 0 P E = 0 := hξ
  rw [hr, w167635, dist_self]

end w749415

open w749415 in
theorem w083213 : w643385 := by
  intro w072617 transfer point move w130928 w037948 A n K hN 𝒜 σ _ _ _ _ Z w
  have hL := w037948 K hN
  have hM := w072617 K.S
  have hπ : 0 < K.π := hN.w987722.1
  have w275207 : K.S.w456622 ≤ K.μ := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 20 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.w118401] : 1 ≤ K.Q))
    nlinarith [hN.w456622.1, hN.w456622.2.1]
  have hμ : 0 ≤ K.μ := hN.w456622.1.trans w275207
  have w592256 : K.S.v159054 ≤ 1 := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 60 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.w118401] : 1 ≤ K.Q))
    exact hN.tr.1.trans (div_le_one_of_le₀ hQ (by positivity))
  refine
    { mono := ?_, carry := ?_, back := ?_, box := ?_, smul := ?_, w456294 := ?_, zero := ?_,
      w381272 := ?_, w130928 := ?_ }
  · intro a y e e' i i' c c' h he hi hc
    refine ⟨hL.mono c c' y h.1 hc, hM.mono h.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ) fun P _ hq => w237746 K.S hq he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)⟩
  · intro 𝒜' _ _ Z' φ w' g a y e i i' c hloc hoff w275348 h
    refine ⟨(hL.mv g y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z' φ w' g _ hloc hoff w275348
    have hc : ((i + i' : ℕ) : ℝ) * K.π - i' * K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro φ ψ w' g a y e i c hloc hoff hψ w275348 h
    refine ⟨(hL.mv g⁻¹ y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z ψ w' g⁻¹ _ hloc (w950355 hoff hψ) w275348
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro a b y y' e e' i c c' h h' hcc
    have w264636 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hN.w118401]) (by norm_num)
    have hlo : K.S.w135607 y := hL.low c y h.1 ((Nat.le_add_right c c').trans (hcc.trans w264636))
    have w888618 : K.S.w135607 y' := hL.low c' y' h'.1 ((Nat.le_add_left c' c).trans (hcc.trans w264636))
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, hM.mono (hM.and (hM.and h.2 h'.2)
      (transfer K.S y y' hlo w888618).2.2) ?_ fun P hP hq => ?_⟩
    · push_cast
      linarith
    · exact w237746 K.S ((move K.S P Z w a y e _ hP hq.1.1).box b y' e' _ hq.1.2 hq.2.2.1)
        (by linarith) le_rfl
  · intro a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1)
      (Nat.mul_le_mul_right c (Nat.le_succ N)), hM.mono h.2 ?_ fun P hP hq => ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ hμ
      exact_mod_cast Nat.le_mul_of_pos_left c (Nat.succ_pos N)
    · have h' := (move K.S P Z w a y e _ hP hq).smul (N : ℝ≥0)
      rwa [NNReal.coe_natCast] at h'
  · intro a y e i hs h
    refine ⟨hL.w456294 y hs, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).smul (K.k : ℝ≥0)
    rwa [NNReal.coe_natCast] at h'
  · intro i hw
    refine ⟨hL.zero, ?_⟩
    have h0 := hM.of_forall (q := fun P => K.S.w557519 P Z w 0 0 0 (i * K.π))
      fun P hP => w953202 K.S hP Z (hw P) _
    simpa [v501792.w710721] using h0
  · intro B _ top bot c a y e i m hsep hc
    refine and_congr Iff.rfl ⟨fun h => hM.mono h le_rfl fun P hP hq => ?_,
      fun h => hM.mono h le_rfl fun P hP hq => ?_⟩
    · have hw : w999350 P w := (w951972 P hsep c w).1 hq.1
      refine ⟨hw, fun E hE => ?_⟩
      rw [← ((point K.S P w E hP hw hE.1).w381272 top bot c hsep).2 a hc]
      exact hq.2 E hE
    · refine ⟨w880839 P hsep c hq.1, fun E hE => ?_⟩
      rw [((point K.S P w E hP hq.1 hE.1).w381272 top bot c hsep).2 a hc]
      exact hq.2 E hE
  · intro a y e i c h
    exact (w130928 K.S Z).rep w a y e _ _ h.2

end w439130.w906888.w682013.v992012

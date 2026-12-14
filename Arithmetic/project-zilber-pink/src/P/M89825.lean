import P.M56061
import P.M76406

set_option autoImplicit false
noncomputable section
namespace w581521.Z.w328453
open Matrix MvPolynomial Function Filter Topology
variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} [Fintype L]
  {w x x' : Fin s → K} {β : w779472 s → L → ℂ} {p : w779472 s} {q : K} {n : ℕ}

lemma w773583 {σ : Type} [Fintype σ] {u : w779472 s → σ → ℂ} {u' : σ → w779472 s →L[ℂ] ℂ} (h : ∀ o, HasFDerivAt (u · o) (u' o) p)
    (Q : MvPolynomial σ ℚ) : HasFDerivAt (fun z => aeval (u z) Q) (∑ o, aeval (u p) (pderiv o Q) • u' o) p := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const (a : ℂ) p
  | add P Q a b => simpa [add_smul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X P i a =>
    simp only [map_mul, aeval_X]
    convert a.fun_mul (h i) using 1
    simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, Finset.smul_sum, mul_smul, apply_ite (aeval (u p))]
lemma w354640 (a : AnalyticAt ℂ β p) (q : K) : AnalyticAt ℂ (fun z => ev (β z) q) p :=
  AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 a) _
lemma w787867 {σ : Type} {u : σ → K} (m : ∀ i, u i ∈ w682062 L) (G : MvPolynomial σ ℚ) : aeval u G ∈ w682062 L := by
  have := w228282.w642562.w468006 (w682062 L).val (fun i => ⟨u i, m i⟩) G
  exact (show aeval u G = _ from this) ▸ Subtype.prop _
abbrev w340883 (y : L → ℂ) (a : K) : ℝ := NormedField.toAbsoluteValue ℂ (ev y a)
variable (δ L₀ n β p) in
def w161820 : Prop := ∀ᶠ z in 𝓝 p, AnalyticAt ℂ β z ∧ w300491 (β z) ∧ ∀ q ∈ w046264 δ L₀ n, ∀ a,
  fderiv ℂ (fun z => ev (β z) q) z (Pi.single a 1) = ev (β z) (δ a q)

variable (S : v568754 δ L₀ w) (hL : w046264 δ L₀ (n + 1) ⊆ L)
include S hL
lemma v568754.w107538 (w464246 : AnalyticAt ℂ β p) (h : ∀ᶠ z in 𝓝 p, w300491 (β z) ∧ ∀ a, ev (β z) (w a) = z a) (m : q ∈ w046264 δ L₀ n)
    {Q : MvPolynomial (Option (Fin s)) ℚ} (e : aeval (fun o : Option _ => o.elim q w) Q = 0)
    (ne : ev (β p) (aeval (fun o : Option _ => o.elim q w) (pderiv none Q)) ≠ 0) (a : Fin s) :
    fderiv ℂ (fun z => ev (β z) q) p (Pi.single a 1) = ev (β p) (δ a q) := by
  have w382937 : ∀ o : Option (Fin s), o.elim q w ∈ w046264 δ L₀ n := Option.rec m (S.mem' n)
  have w093127 := fun o => w672670 (hL (.inl (w382937 o)))
  have t := h.self_of_nhds.1
  have z0 : ∀ y : L → ℂ, w300491 y → ev y 0 = 0 := fun y t => by simpa using t.w455305 0
  have d := (w773583 (fun o : Option _ => (w354640 w464246 (o.elim q w)).differentiableAt.hasFDerivAt) Q).unique
    ((hasFDerivAt_const (0 : ℂ) p).congr_of_eventuallyEq (h.mono fun z c => (c.1.comp w093127 Q).symm.trans (by rw [e, z0 _ c.1])))
  have d1 := congrArg (fun T : w779472 s →L[ℂ] ℂ => T (Pi.single a 1)) d
  have d2 := congrArg (ev (β p)) (w228282.K.w949358 (δ a) (fun o : Option _ => o.elim q w) Q)
  rw [e, map_zero, z0 _ t, t.v580090 (fun _ => w787867 w093127 _) fun o => w672670 (hL (S.w547637 (w382937 o) a))] at d2
  have d3 : ∀ b, fderiv ℂ (fun z => ev (β z) (w b)) p (Pi.single a 1) = ev (β p) (δ a (w b)) := fun b => by
    rw [EventuallyEq.fderiv_eq (h.mono fun z c => c.2 b), (hasFDerivAt_apply b p).fderiv,
      show δ a (w b) = (1 : Matrix _ _ K) a b from congrFun (congrFun S.dual a) b, one_apply]
    split_ifs with c
    · simpa [c] using (t.w455305 1).symm
    · simp [c, z0 _ t]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Fintype.sum_option, Option.elim_none,
    Option.elim_some, ContinuousLinearMap.zero_apply, ContinuousLinearMap.add_apply, d3, ← t.comp w093127] at d1 d2
  exact mul_left_cancel₀ ne (add_right_cancel (d1.trans d2))
lemma v568754.w559623 (G : w161820 δ L₀ β p n) {j : ℕ} (hx : ∀ a, x a ∈ w046264 δ L₀ j) (x0 : w218667 δ x ≠ 0) (hq : q ∈ w046264 δ L₀ j) :
    ∀ l : List (Fin s), j + l.length ≤ n → w080424 (fun z b a => ev (β z) (v592540 δ x b (w a))) l (fun z => ev (β z) q) =ᶠ[𝓝 p]
      fun z => ev (β z) (w857491 δ x l q)
  | [], _ => .rfl
  | b :: l, hl => by
    have hl' : j + l.length ≤ n := (Nat.le_succ _).trans hl
    have m := mono hl' (w647272 hx hq l)
    filter_upwards [(v568754.w559623 G hx x0 hq l hl').fderiv (𝕜 := ℂ), G] with z c d
    refine (congrArg (fun T : w779472 s →L[ℂ] ℂ => T fun a => ev (β z) (v592540 δ x b (w a))) c).trans ?_
    rw [w857491, S.w977770 x0, d.2.1.v580090 (fun a => w672670 (hL (w432523 (fun a => mono ((Nat.le_add_right _ _).trans hl) (hx a))
      (S.mem' n a) b))) fun a => w672670 (hL (S.w547637 m a)), pi_eq_sum_univ' fun a => ev (β z) (v592540 δ x b (w a))]
    simp only [map_sum, map_smul, smul_eq_mul, d.2.2 _ m]
lemma v568754.bound (G : w161820 δ L₀ β p n) {T C : ℝ} {m i e : ℕ} (w744651 : 0 ≤ T) (C0 : 0 ≤ C)
    (H : ∀ A (x : ℝ), AnalyticAt ℂ A p → 1 ≤ x → (∀ q ∈ L₀, w340883 (β p) q ≤ 1 → v579169 A i (fun z => ev (β z) q) p x) →
      ‖(of (A p)).det‖ ^ m * T ≤ C * x ^ e) {x₀ : Fin s → K} (t₀ : Top δ L₀ (w340883 (β p)) 0 x₀) (t' : Top δ L₀ (w340883 (β p)) n x') :
    ∀ k, k * i ≤ n → ∀ x, Top δ L₀ (w340883 (β p)) (k * i) x → T ^ k * w340883 (β p) (w218667 δ x₀) ^ (3 ^ i * e) ≤
      (C * w340883 (β p) (w218667 δ x') ^ m) ^ k * w340883 (β p) (w218667 δ x) ^ (3 ^ i * e) := by
  obtain ⟨w464246, pt, -⟩ := G.self_of_nhds
  have V := pt.w161593 (NormedField.toAbsoluteValue ℂ)
  have r : ∀ j ≤ n, ∀ a ∈ w046264 δ L₀ (j + 1), a ∈ w682062 L := fun j h a c => w672670 (hL (mono (Nat.succ_le_succ h) c))
  intro k
  induction k with
  | zero => exact fun _ x t => by simpa using pow_le_pow_left₀ (V.nn _) (t.le fun a => ⟨mono (by simp) (t₀.1 a).1, (t₀.1 a).2⟩) _
  | succ k ih =>
    intro hk x₂ t₂
    rw [Nat.succ_mul] at hk t₂
    have hk' : k * i ≤ n := (Nat.le_add_right _ _).trans hk
    obtain ⟨x, t⟩ := S.top V (r _ hk')
    have p0 := S.v585129 V t
    have x0 : w218667 δ x ≠ 0 := fun c => by rw [c, V.zero] at p0; exact p0.false
    have w382937 := fun a => (t.1 a).1
    have o : 1 ≤ w340883 (β p) (w218667 δ x₂) / w340883 (β p) (w218667 δ x) :=
      (one_le_div p0).2 (t₂.le fun a => ⟨mono (Nat.le_add_right _ _) (w382937 a), (t.1 a).2⟩)
    have b := H (fun z b a => ev (β z) (v592540 δ x b (w a))) _ (analyticAt_pi_iff.2 fun _ => analyticAt_pi_iff.2 fun _ => w354640 w464246 _)
      (one_le_pow₀ (n := 3 ^ i) o) fun q hq w087246 l hl => by
        rw [(S.w559623 hL G w382937 x0 (mono (Nat.zero_le _) hq) l (by omega)).self_of_nhds]
        exact (S.w324956 V (r _ hk) t t₂ (mono (Nat.zero_le _) hq) w087246 l (by omega)).trans
          (pow_le_pow_right₀ o (Nat.pow_le_pow_right three_pos hl))
    have d : _ = (of fun b a => ev (β p) (v592540 δ x b (w a))).det := pt.det (M := of fun b a => v592540 δ x b (w a)) fun b a => r _ hk' _ (w432523 w382937 (S.mem' _ a) b)
    rw [S.w134653 x0, det_nonsing_inv, Ring.inverse_eq_inv] at d
    have d' : ‖(of fun b a => ev (β p) (v592540 δ x b (w a))).det‖ = (w340883 (β p) (w218667 δ x))⁻¹ :=
      (congrArg norm d.symm).trans (V.v308409 (r _ hk' _ (S.w588131 w382937)) (r _ hk' _ (S.inv' _ _ (S.w588131 w382937))))
    rw [d', ← pow_mul, div_pow, inv_pow, inv_mul_le_iff₀ (pow_pos p0 m), ← mul_assoc, ← mul_div_assoc,
      le_div_iff₀ (pow_pos p0 _)] at b
    have c := pow_le_pow_left₀ (V.nn _) (t'.le fun a => ⟨mono hk' (w382937 a), (t.1 a).2⟩) m
    have n1 := V.nn (w218667 δ x')
    have w570428 := V.nn (w218667 δ x₂)
    calc _ = T * (T ^ k * w340883 (β p) (w218667 δ x₀) ^ (3 ^ i * e)) := by ring
      _ ≤ T * _ := mul_le_mul_of_nonneg_left (ih hk' x t) w744651
      _ = (C * w340883 (β p) (w218667 δ x') ^ m) ^ k * (T * w340883 (β p) (w218667 δ x) ^ (3 ^ i * e)) := by ring
      _ ≤ _ * (w340883 (β p) (w218667 δ x') ^ m * C * w340883 (β p) (w218667 δ x₂) ^ (3 ^ i * e)) :=
        mul_le_mul_of_nonneg_left (b.trans (by gcongr)) (by positivity)
      _ = _ := by ring

end w581521.Z.w328453

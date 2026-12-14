import P.M80119

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630 w717044)

private lemma w381688 (p : ℕ) {K : Type} [Field K] (n : ℕ) {ι κ : Type}
    {t : ℝ} {k : ℕ} (r : w300491 p κ (w007973 K n ι)) (w666504 : (k : ℝ) < t) :
    w717044 p K n t k r = ⊥ := by
  have h : (w360719 p (fun _ : κ => n) K 1 t ⊓ w271546 p (fun _ : κ => n) K 1 k) = ⊥ := by
    rw [eq_bot_iff]
    intro P hP
    rw [Submodule.mem_inf] at hP
    obtain ⟨h₁, h₂⟩ := hP
    rw [w360719, mem_restrictSupport_iff] at h₁
    rw [w271546, mem_restrictSupport_iff] at h₂
    rw [Submodule.mem_bot, ← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have e₁ : t ≤ v957260 p 1 a := h₁ ha
    have e₂ : v957260 p 1 a ≤ k := h₂ ha
    linarith
  rw [w717044, h, Submodule.map_bot]

private lemma w591561 (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι : Type}
    [Field K] [CommRing S] [Algebra K S] (x : w300491 p ι S) (P : MvPolynomial ι (WittVector p K)) :
    ev K _ x ((w092630 p K (w317477 p (fun _ : ι => m + 1) K) P).coeff 0) =
      (w092630 p K x P).coeff 0 := by
  let f : w007973 K (m + 1) ι →+* S := (ev K (fun _ : ι => m + 1) x).toRingHom
  let φ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp
      ((WittVector.map f).comp (w092630 p K (w317477 p (fun _ : ι => m + 1) K)))
  let ψ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp (w092630 p K x)
  have key : φ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [φ, ψ, f, RingHom.comp_apply, w092630, coe_eval₂Hom, eval₂_C,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp
    · intro i
      simp only [φ, ψ, f, RingHom.comp_apply, w092630, coe_eval₂Hom, eval₂_X,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp only [ev, AlgHom.toRingHom_eq_coe, w317477, Order.lt_add_one_iff, WittVector.coeff_mk,
        zero_le, ↓reduceDIte, RingHom.coe_coe]
      exact MvPolynomial.aeval_X _ _
  have h := congrArg (fun g => g P) key
  simpa [φ, ψ, f, WittVector.constantCoeff_apply, WittVector.map_coeff] using h

theorem w670852 : w960165 := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ ρ Q x w666504 hQ hunit
  obtain ⟨E, -, hE⟩ := hQ
  rw [w381688 p (m + 1) _ (by exact_mod_cast w666504), Submodule.bot_mul,
    Submodule.mem_bot] at hE
  have w513829 : (w092630 p K (w317477 p (fun _ : σ ⊕ ν => m + 1) K) (v882934 ρ)).coeff 0 ≠ 0 := by
    intro h0
    have h1 := w591561 p m x (v882934 ρ)
    rw [h0, map_zero] at h1
    have hu := hunit.map (WittVector.constantCoeff (p := p) (R := S))
    rw [WittVector.constantCoeff_apply, ← h1] at hu
    exact not_isUnit_zero hu
  exact (mul_eq_zero.mp hE).resolve_left (pow_ne_zero _ w513829)

end w439130.w078010

module
public import P.M25128
public import P.M04901

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w962227 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {n : ℕ}
    (z : ι → ℤ) (ρ : MvPolynomial ι ℤ) (hρ : eval z ρ = 0) {i : ℕ} (hi : i < n) :
    ev K (fun _ : ι => n) (w664217 p K z) ((aeval (w317477 p (fun _ : ι => n) K) ρ).coeff i) = 0 := by
  set φ : v129527 K (fun _ : ι => n) →+* K := (ev K (fun _ : ι => n) (w664217 p K z)).toRingHom with hφ
  set T : WittVector p (v129527 K fun _ : ι => n) →+* TruncatedWittVector p n K :=
    (WittVector.truncate (p := p) n).comp (WittVector.map φ) with hT
  have huni : ∀ l, T (w317477 p (fun _ : ι => n) K l) = WittVector.truncate (p := p) n (w664217 p K z l) := by
    intro l
    apply TruncatedWittVector.ext
    intro j
    simp only [hT, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, w317477,
      WittVector.coeff_mk, dif_pos j.isLt, hφ, ev]
    exact aeval_X _ _
  have key : T (aeval (w317477 p (fun _ : ι => n) K) ρ) = 0 := by
    rw [w600693.w104209, funext huni, ← w600693.w104209, w600693.w126766, hρ, Int.cast_zero,
      map_zero]
  have hc := congrArg (TruncatedWittVector.coeff (⟨i, hi⟩ : Fin n)) key
  simp only [hT, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, hφ,
    AlgHom.coe_toRingHom, TruncatedWittVector.coeff_zero] at hc
  exact hc

theorem w735246 {p : ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S] {ι : Type}
    {dep : ι → ℕ} {A : Type} [CommRing A] [Algebra K A] (φ : A →ₐ[K] S) (f : v973332 dep → A) (hf : ∀ v, φ (f v) = 0)
    (Q : v129527 K dep) (hQ : Q ∈ w360719 p dep K 1 1) : φ (aeval f Q) = 0 := by
  have h0 : Q.coeff 0 = 0 := by
    by_contra h
    have hmem : (0 : v174850 dep) ∈ (Q.support : Set (v174850 dep)) := by simpa [MvPolynomial.mem_support_iff] using h
    have := ((mem_restrictSupport_iff K).1 hQ) hmem
    simp only [Set.mem_setOf_eq, v957260, map_zero] at this
    exact absurd this (by norm_num)
  rw [comp_aeval_apply, show (fun v => φ (f v)) = 0 from funext hf, aeval_zero]
  exact (congrArg (algebraMap K S) h0).trans (map_zero _)

theorem w142041 : w314367 := by
  intro p _ n k R F z P _ hz hP
  set φ := ev (w080701.w702044 p) (fun _ : w502142 R => n) (w664217 p (w080701.w702044 p) z) with hφ
  have h0 : w783971 p (w080701.w702044 p) n k (w881762 p n R F) ≤ LinearMap.ker φ.toLinearMap := by
    rintro _ ⟨Q, hQ, rfl⟩
    rw [LinearMap.mem_ker]
    exact w735246 φ _
      (fun v => w962227 z _ (hz v.1.1) v.2) Q (Submodule.mem_inf.1 hQ).1
  have hle : w783971 p (w080701.w702044 p) n k (w881762 p n R F) *
      w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 k ≤ LinearMap.ker φ.toLinearMap := by
    refine Submodule.mul_le.2 fun a ha b _ => ?_
    have ha' := h0 ha
    rw [LinearMap.mem_ker] at ha' ⊢
    simp only [AlgHom.toLinearMap_apply] at ha' ⊢
    rw [map_mul, ha', zero_mul]
  have := hle hP
  rwa [LinearMap.mem_ker] at this

end w439130.v447140

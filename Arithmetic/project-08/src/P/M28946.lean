module
public import P.M87500

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

private lemma w354674 (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) :
    LinearIndependent ℝ ![2 * π / μ * (τ : ℂ), 2 * π / μ] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have w605702 : (2 * π / μ : ℂ) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hμ
  have h1 : (2 * π / μ : ℂ) * ((s : ℂ) * τ + t) = 0 := by
    rw [← hst]; simp only [Complex.real_smul]; ring
  have h2 : (s : ℂ) * τ + t = 0 := (mul_eq_zero.mp h1).resolve_left w605702
  have w588651 := congrArg Complex.im h2
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.zero_im] at w588651
  have hs : s = 0 := by
    rcases mul_eq_zero.mp w588651 with h | h
    · exact h
    · exact absurd h τ.im_pos.ne'
  refine ⟨hs, ?_⟩
  have w795422 := congrArg Complex.re h2
  simpa [hs] using w795422

private noncomputable def w658353 (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) : PeriodPair :=
  ⟨2 * π / μ * τ, 2 * π / μ, w354674 τ μ hμ⟩

private lemma w423445 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (W : WeierstrassCurve R) (x : R) : φ (w526547 W x) = w526547 (W.map φ) (φ x) := by
  simp [w526547, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
    map_ofNat]

private lemma w015719 {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) (ha : a ≠ 0) (k : ℕ)
    (hk : k ∈ Finset.Ico 1 p) : k • a ≠ 0 := by
  intro h
  apply ha
  have w532320 : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    rintro ⟨c, rfl⟩
    simp only [Finset.mem_Ico] at hk
    rcases c with _ | c
    · omega
    · nlinarith
  funext i
  have := congrFun h i
  simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
  exact this.resolve_left w532320

theorem w049047 : w843760 := by
  intro hA hR F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hS hW hM
  obtain ⟨e, f, ζ, he, hf, hζ, hσ, hx⟩ := hA F W p n s k κ ρ ι τ μ hΔ hp hT hS hW hM
  refine ⟨e, f, ζ, he, hf, hζ, hσ, fun a ha => ?_⟩
  set L := w658353 τ μ hM.1 with hL
  set w476770 := (W.baseChange (AlgebraicClosure F)).map ι with w506240
  have w006444 : w556194 w476770.c₄ w476770.c₆ τ μ := by
    simpa [w506240, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆] using hM
  have hp3 : 3 ≤ p := by omega
  have key := hR w476770 p τ μ L a (fun k => ι ((k • e a).xRep 0)) hp3 w006444 rfl rfl ha (by
    intro k hk
    have hka := w015719 a ha k hk
    have h := hx L rfl rfl (k • a) hka
    rw [map_nsmul] at h
    simpa [w506240, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂] using h)
  rw [← key]
  simp only [w546650, map_div₀, map_pow, map_prod, w423445, w506240, WeierstrassCurve.map_Δ]

theorem w237630 : w320063 := by
  intro hA F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hS hW hM
  obtain ⟨e, f, ζ, he, hf, hζ, hσ, -⟩ := hA F W p n s k κ ρ ι τ μ hΔ hp hT hS hW hM
  exact ⟨e, f, ζ, he, hf, hζ, hσ⟩

theorem w422900 : w029016 := by
  intro hA w270582 hML hRA hC hT w171548 w467323 w703352 hD
  exact hRA (hA hC hT w171548 w467323 w703352) (w270582 hD hML)

end w387988

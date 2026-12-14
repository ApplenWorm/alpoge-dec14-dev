module
public import P.M39924
public import P.M62728
public import P.M49128
public import P.M55047
public import P.M40770
public import P.M97077
public import P.M50173
import P.M53852

@[expose] public section

namespace w387988.v622112


open w351061 IsDedekindDomain NumberField Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma w490143 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [Matrix.SpecialLinearGroup.det_coe, map_one] at h
  exact h.symm

private lemma w856020 (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma w373161 (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * g⁻¹.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← w856020, mul_inv_cancel]
  simp

private lemma w750588 (g : SL(2, ℤ)) (a : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) = a := by
  rw [Matrix.mulVec_mulVec, w373161, Matrix.one_mulVec]

private lemma w458224 (g : SL(2, ℤ)) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec a ≠ 0 := fun h => ha (by
  have e := w750588 g⁻¹ a
  rw [inv_inv, h, Matrix.mulVec_zero] at e
  exact e.symm)

private lemma w192143 :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have w462571 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [w462571, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [w462571, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma w989178 {M : Type} [Field M] {κ : M →+* ℂ} {ζ : M}
    (hζ : IsPrimitiveRoot ζ p) (K : Subfield ℂ) (hK : ∀ x : M, κ x ∈ K) :
    ∀ x ∈ w012249 p, x ∈ K := by
  have hκ : IsPrimitiveRoot (κ ζ) p := hζ.map_of_injective κ.injective
  obtain ⟨i, -, hi⟩ := hκ.eq_pow_of_pow_eq_one w192143.pow_eq_one
  have hle : w012249 p ≤ K.toSubring := by
    refine Subring.closure_le.2 ?_
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz, ← hi, ← map_pow]
    exact hK _
  exact fun x hx => hle hx

private lemma w587432 {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R)
    {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det = t) (g h : SL(2, ℤ)) :
    ∃ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t ∧
      ∀ τ z : ℍ, R ψ (g • τ) (h • z) = R ψ' τ z := by
  have h₁ : (ψ * g.1.map ((↑) : ℤ → ZMod p)).det = t := by
    rw [Matrix.det_mul, w490143, mul_one, hψ]
  have hd : (h⁻¹.1.map ((↑) : ℤ → ZMod p) * (ψ * g.1.map ((↑) : ℤ → ZMod p))).det = t := by
    rw [Matrix.det_mul, w490143, one_mul, h₁]
  refine ⟨_, hd, fun τ z => ?_⟩
  rw [(hR.w635701 ψ g h τ (h • z) hψ).2]
  have e := (hR.w635701 _ g h τ z hd).1
  rwa [← Matrix.mul_assoc, w373161, Matrix.one_mul] at e

end Helpers

theorem w746241 {L M : Type} [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra L M] [FiniteDimensional L M] [IsGalois L M] {p : ℕ} [Fact p.Prime]
    (hp : 10 ^ 40 ≤ p) {κ : M →+* ℂ} {ζ : M} (hζ : IsPrimitiveRoot ζ p) {W : WeierstrassCurve L}
    (hΔ : W.Δ ≠ 0) (P : w478571 L M W p κ ζ) {w'' : HeightOneSpectrum (𝓞 M)}
    {w : HeightOneSpectrum (𝓞 L)} (hwv : w262961 w'' w) (w596092 : w698702 w (6 * p : L) = 0)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) (hjc : w.valuation L (w420111 W - c) < 1) (K : Subfield ℂ)
    (hK : ∀ x : M, κ x ∈ K) (v' : Valuation K ℝ≥0) (w855606 : w026095 κ w'' K hK v')
    (w014942 : w128397 K p c) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R)
    (ψ S : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (hS : S.det = 1)
    (w592256 : (S.adjugate * ψ).trace = 0)
    (τ₀ τ₁ : ℍ) (γ₀ : SL(2, ℤ)) (w242663 : P.τ = γ₀ • τ₀) (w095346 : w949631 τ₀ ∈ K) (hj₁ : w949631 τ₁ ∈ K)
    (h0 : w949631 τ₁ ≠ 0) (h1728 : w949631 τ₁ ≠ 1728)
    (w315680 : ∀ k a, w709496 k p a τ₀ ∈ K) (w665027 : ∀ k a, w709496 k p a τ₁ ∈ K)
    (w159470 : ∀ k a, a ≠ 0 → v' (⟨_, w665027 k (S.mulVec a)⟩ - ⟨_, w315680 k a⟩) < 1)
    (ε : ℝ≥0) (hε : 0 < ε) (w316566 : ε ≤ 1) (w493912 : v' (⟨_, w095346⟩ - (c : K)) ≤ ε)
    (w648658 : v' (⟨_, hj₁⟩ - (c : K)) ≤ ε)
    (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (w051453 : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (w949631 (ofComplex z) - w949631 τ₁) ^ e * H z)
    (hHK : H τ₁ ∈ K) :
    v' ⟨H τ₁, hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
  classical
  obtain ⟨-, w144036, w445303, -, w638893, w328628, -⟩ := w478533
  obtain ⟨w725057, w417243, -, w513829, -, -⟩ := w793698
  have hp' : 1000 ≤ p := le_trans (by norm_num) hp
  have hcyc := w989178 hζ K hK
  obtain ⟨g, hg⟩ := w095096 w144036 w445303 w638893 w328628 w144604 w725057 w513829
    w017905 w991363 hΔ hp' hζ P hwv w596092 hc hjc K hK v' w855606 w014942
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : SL(2, ℤ), γ₀ * g₁ = g := ⟨γ₀⁻¹ * g, mul_inv_cancel_left _ _⟩
  have hm₀ : w565782 κ w'' p (w944130 c) τ₀ (w130661 c) g₁ K v' := by
    intro a ha
    obtain ⟨h₁, h₂, hle₂, hlt⟩ := hg _ (w458224 γ₀ ha)
    have e₁ : w709496 (w944130 c) p a τ₀ =
        w709496 (w944130 c) p ((γ₀.1.map ((↑) : ℤ → ZMod p)).mulVec a) P.τ := by
      rw [w242663, w144036]
    have e₂ : w709496 (w944130 c) p a (g₁ • w130661 c) =
        w709496 (w944130 c) p ((γ₀.1.map ((↑) : ℤ → ZMod p)).mulVec a) (g • w130661 c) := by
      rw [← w144036 (w944130 c) p γ₀ a, smul_smul, hg₁]
    have hk₁ : w709496 (w944130 c) p a τ₀ ∈ K := by rw [e₁]; exact h₁
    have hk₂ : w709496 (w944130 c) p a (g₁ • w130661 c) ∈ K := by rw [e₂]; exact h₂
    have q₁ : (⟨_, hk₁⟩ : K) = ⟨_, h₁⟩ := Subtype.ext e₁
    have q₂ : (⟨_, hk₂⟩ : K) = ⟨_, h₂⟩ := Subtype.ext e₂
    exact ⟨hk₁, hk₂, by rw [q₂]; exact hle₂, by rw [q₁, q₂]; exact hlt⟩
  obtain ⟨γ, w575956, s, hscard, hs⟩ := w926706 hp' ψ S hS w592256
  have hm₁ : w565782 κ w'' p (w944130 c) τ₁ (w130661 c) (γ * g₁) K v' := by
    intro b' hb'
    obtain ⟨a, rfl⟩ : ∃ a, S.mulVec a = b' :=
      ⟨(γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b', by rw [← w575956]; exact w750588 γ b'⟩
    have ha : a ≠ 0 := by
      rintro rfl
      exact hb' (Matrix.mulVec_zero S)
    obtain ⟨h₁, h₂, hle₂, hlt⟩ := hm₀ a ha
    have e₂ : w709496 (w944130 c) p (S.mulVec a) ((γ * g₁) • w130661 c) =
        w709496 (w944130 c) p a (g₁ • w130661 c) := by
      rw [← w575956, mul_smul, w144036]
    have hk₂ : w709496 (w944130 c) p (S.mulVec a) ((γ * g₁) • w130661 c) ∈ K := by
      rw [e₂]; exact h₂
    have q₂ : (⟨_, hk₂⟩ : K) = ⟨_, h₂⟩ := Subtype.ext e₂
    refine ⟨w665027 _ _, hk₂, by rw [q₂]; exact hle₂, ?_⟩
    rw [q₂, ← sub_add_sub_cancel _ (⟨_, w315680 (w944130 c) a⟩ : K)]
    exact Valuation.map_add_lt _ (w159470 _ a ha) hlt
  obtain ⟨T₁, hl₁, he₁, hv₁, w630998, hu₁⟩ := w795433 w144036 w445303 w328628
    w253973 w513829 w991363 hp' hζ hwv w596092 hc K hK v' w855606 w014942 hm₀
    (N * s.card)
  obtain ⟨T₂, hl₂, he₂, hv₂, w216612, hu₂⟩ := w795433 w144036 w445303 w328628
    w253973 w513829 w991363 hp' hζ hwv w596092 hc K hK v' w855606 w014942 hm₁
    (N * s.card)
  have hs' : ∀ X ∈ s, w109447 ψ X ∧
      w891620 X (g₁ • w130661 c) ((γ * g₁) • w130661 c) ∧ -X ∉ s := by
    intro X hX
    obtain ⟨hh, hneg, w120650⟩ := hs X hX
    exact ⟨hh, by rw [mul_smul]; exact w120650 _, hneg⟩
  obtain ⟨Q, ιF, _, F, w544475, hQi, w070215, w669174, ⟨k₀, hk₀⟩, w612022⟩ :=
    w114724 hR ψ hψ K hcyc v' s hs' hl₁ hl₂ he₁ he₂ hv₁ hv₂
  have hF : ∀ i, AnalyticAt ℂ (fun z => F i τ₀ (ofComplex z)) τ₁ ∧
      (e : ℕ∞) ≤ analyticOrderAt (fun z => F i τ₀ (ofComplex z)) τ₁ := by
    intro i
    obtain ⟨g', h', hgh⟩ := w612022 i
    obtain ⟨ψ', hψ', w599753⟩ := w587432 hR hψ g' h'
    obtain ⟨B, φ, w354342, -⟩ := he₂ h'
    have hT : AnalyticAt ℂ (fun z => T₂ (h' • ofComplex z)) τ₁ :=
      (UpperHalfPlane.mdifferentiable_iff.1 w354342.1).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds τ₁.im_pos)
    have hB : AnalyticAt ℂ (fun z => T₁ (g' • τ₀) * T₂ (h' • ofComplex z)) τ₁ :=
      analyticAt_const.mul hT
    have hA := hle ψ' hψ'
    have q : (fun z => F i τ₀ (ofComplex z)) =
        (fun z => R ψ' τ₀ (ofComplex z)) * fun z => T₁ (g' • τ₀) * T₂ (h' • ofComplex z) := by
      funext z
      simp only [Pi.mul_apply, hgh, w599753, mul_assoc]
    rw [q]
    refine ⟨hA.1.mul hB, ?_⟩
    rw [analyticOrderAt_mul hA.1 hB]
    exact le_add_right hA.2
  obtain ⟨w157548, w432456⟩ :=
    w673997 Q w544475 F w669174 τ₀ τ₁ ⟨_, w095346⟩ ⟨_, hj₁⟩ rfl rfl h0 h1728 e hF
  set H' : ℂ → ℂ := fun z => H z * T₁ τ₀ * T₂ (ofComplex z) with w837062
  obtain ⟨B, φ, w354342, -⟩ := he₂ 1
  have hT₂ : ContinuousAt (fun z => T₂ (ofComplex z)) τ₁ := by
    have h := (UpperHalfPlane.mdifferentiable_iff.1 w354342.1).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds τ₁.im_pos)
    simpa only [Function.comp_def, one_smul] using h.continuousAt
  have w099749 : ContinuousAt H' τ₁ := (hH.mul continuousAt_const).mul hT₂
  have w977343 : ∀ᶠ z in nhds (τ₁ : ℂ),
      F k₀ τ₀ (ofComplex z) = (w949631 (ofComplex z) - w949631 τ₁) ^ e * H' z := by
    filter_upwards [w051453] with z hz
    rw [hk₀, hz, w837062]
    ring
  have w006917 : H' τ₁ ∈ K := by
    simp only [w837062, ofComplex_apply]
    exact mul_mem (mul_mem hHK w630998) w216612
  set w' : ℕ := if c = 0 then 3 else 2 with hw'
  have w296580 : 0 < w' := by rw [hw']; split_ifs <;> norm_num
  have w136421 : (w' : ℝ) ≤ 3 := by rw [hw']; split_ifs <;> norm_num
  have w169087 := w410379 v' Q w544475 (c : K) ⟨_, w095346⟩ ⟨_, hj₁⟩ w' e
    (N * s.card) w296580 ε hε w316566 w493912 w648658
    (fun i d => w759250 v' c (Q.coeff i) (hQi i) d)
    (fun i d hd => w323090 w417243 w513829 hc (Q.coeff i) g₁ (γ * g₁) _ (w070215 i) d hd)
    w157548 _ (w432456 k₀ H' w099749 w977343 w006917)
  have w107972 : v' ⟨H' τ₁, w006917⟩ = v' ⟨H τ₁, hHK⟩ := by
    have q : (⟨H' τ₁, w006917⟩ : K) = ⟨H τ₁, hHK⟩ * ⟨T₁ τ₀, w630998⟩ * ⟨T₂ τ₁, w216612⟩ := by
      ext
      simp [w837062, ofComplex_apply]
    rw [q, map_mul, map_mul, hu₁, hu₂, mul_one, mul_one]
  rw [← w107972]
  refine w169087.trans (NNReal.rpow_le_rpow_of_exponent_ge hε w316566 ?_)
  rw [hscard]
  have h3 : ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) / 3 ≤
      ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) / w' :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast w296580) w136421
  push_cast at h3 ⊢
  linarith

end w387988.v622112

module
public import P.M73945
public import P.M83453
public import P.M66732
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

@[expose] public section

namespace w387988

open w351061 PowerSeries WeierstrassCurve Filter Topology Complex

def w371362 (p i : ℕ) : ℤ := if i < p then 1 else p

def w488632 (p i : ℕ) : ℤ := if i < p then i else 0

def w257589 (p i : ℕ) : ℤ := if i < p then p else 1

def w484621 {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) : ℕ :=
  if a 0 = 0 then p else (a 1 / a 0).val

private noncomputable def w123281 (τ : UpperHalfPlane) (μ : ℂ) (hμ : μ ≠ 0) : PeriodPair where
  ω₁ := 2 * (Real.pi : ℂ) / μ * τ
  ω₂ := 2 * (Real.pi : ℂ) / μ
  indep := by
    refine LinearIndependent.pair_iff.mpr fun s t hst ↦ ?_
    have hc : 2 * (Real.pi : ℂ) / μ ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact div_ne_zero (mul_ne_zero two_ne_zero this) hμ
    have h0 : (s : ℂ) * τ + t = 0 := by
      have : 2 * (Real.pi : ℂ) / μ * ((s : ℂ) * τ + t) = 0 := by
        rw [← hst]; simp only [Complex.real_smul]; ring
      exact (mul_eq_zero.mp this).resolve_left hc
    have w588651 := congrArg Complex.im h0
    have w795422 := congrArg Complex.re h0
    simp at w588651 w795422
    have hs : s = 0 := by
      rcases w588651 with h | h
      · exact h
      · exact absurd h τ.im_pos.ne'
    subst hs
    simp at w795422
    exact ⟨rfl, w795422⟩

theorem w630846 {τ μ : ℂ} (hτ : 0 < τ.im) (hμ : μ ≠ 0) :
    ∃ L : PeriodPair, L.ω₁ = 2 * Real.pi / μ * τ ∧ L.ω₂ = 2 * Real.pi / μ :=
  ⟨w123281 ⟨τ, hτ⟩ μ hμ, rfl, rfl⟩

private lemma w510151 {W : WeierstrassCurve ℂ} {τ : UpperHalfPlane} {μ : ℂ}
    (hM : w556194 W.c₄ W.c₆ τ μ) : W.Δ = μ ^ 12 * ModularForm.discriminant τ := by
  have h := W.c_relation
  rw [hM.2.1, hM.2.2] at h
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  linear_combination h / 1728

private lemma w113307 (hML : w123001) {W : WeierstrassCurve ℂ}
    (hb : W.b₂ = 0) {τ τ' : UpperHalfPlane} {μ μ' : ℂ} (hM : w556194 W.c₄ W.c₆ τ μ)
    (hμ' : μ' ≠ 0) (L L' : PeriodPair) (hL₁ : L.ω₁ = 2 * (Real.pi : ℂ) / μ * τ)
    (hL₂ : L.ω₂ = 2 * (Real.pi : ℂ) / μ) (w732039 : L'.ω₁ = 2 * (Real.pi : ℂ) / μ' * τ')
    (w280558 : L'.ω₂ = 2 * (Real.pi : ℂ) / μ') {p : ℕ} (P : W.toAffine.Point) (X : ℕ → ℂ)
    (hX : ∀ k ∈ Finset.Ico 1 p, (k • P).xRep 0 = X k)
    (hg : L'.g₂ = L.g₂ + 60 * ∑ k ∈ Finset.Ico 1 p, (X k ^ 2 - L.g₂ / 12))
    (hr : w546650 W p P =
      μ ^ 12 * ModularForm.discriminant τ / (μ' ^ 12 * ModularForm.discriminant τ')) :
    w213862 W p P = w645424 τ' := by
  have hμ := hM.1
  have hg₂ : L.g₂ = W.c₄ / 12 := by
    rw [(hML τ μ L hμ hL₁ hL₂).1, hM.2.1]
  have w910414 : L'.g₂ = μ' ^ 4 * ModularForm.E₄ τ' / 12 := (hML τ' μ' L' hμ' w732039 w280558).1
  have w207071 : W.b₄ = -W.c₄ / 24 := by
    have : W.c₄ = W.b₂ ^ 2 - 24 * W.b₄ := rfl
    rw [this, hb]; ring
  have hsum : ∑ k ∈ Finset.Ico 1 p, (6 * (k • P).xRep 0 ^ 2 + W.b₂ * (k • P).xRep 0 + W.b₄) =
      6 * ∑ k ∈ Finset.Ico 1 p, (X k ^ 2 - L.g₂ / 12) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hX k hk, hb, w207071, hg₂]; ring
  have hc : W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * (k • P).xRep 0 ^ 2 + W.b₂ * (k • P).xRep 0 + W.b₄) =
      μ' ^ 4 * ModularForm.E₄ τ' := by
    rw [hsum]
    have w264636 : 60 * ∑ k ∈ Finset.Ico 1 p, (X k ^ 2 - L.g₂ / 12) =
        μ' ^ 4 * ModularForm.E₄ τ' / 12 - W.c₄ / 12 := by
      rw [← w910414, hg, hg₂]; ring
    linear_combination 12 * w264636
  have hd := ModularForm.discriminant_ne_zero τ
  have hd' := ModularForm.discriminant_ne_zero τ'
  have w331450 := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ'
  have hτ' : UpperHalfPlane.ofComplex (τ' : ℂ) = τ' := UpperHalfPlane.ofComplex_apply τ'
  unfold w213862
  rw [hc, hr, w510151 hM, w645424, hτ']
  have hE : ModularForm.E₄ τ' ^ 3 - ModularForm.E₆ τ' ^ 2 ≠ 0 := by
    intro h; apply hd'; rw [w331450, h]; simp
  rw [w331450]
  field_simp

private lemma w911261 {p : ℕ} {x : ℤ} (h : (x : ZMod p) = 0) : (p : ℤ) ∣ x :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h

private lemma w349313 {L : PeriodPair} {p : ℕ} [NeZero p]
    (a : Fin 2 → ZMod p) (k : ℕ) :
    (k : ℂ) * w734033 L p a - w734033 L p (k • a) ∈ L.lattice := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  obtain ⟨c₀, hc₀⟩ := w911261 (p := p)
    (x := (k * (a 0).val : ℤ) - ((k • a) 0).val) (by push_cast; simp)
  obtain ⟨c₁, hc₁⟩ := w911261 (p := p)
    (x := (k * (a 1).val : ℤ) - ((k • a) 1).val) (by push_cast; simp)
  refine PeriodPair.mem_lattice.mpr ⟨c₀, c₁, ?_⟩
  have e₀ : ((k : ℂ) * (a 0).val - ((k • a) 0).val) = p * c₀ := by exact_mod_cast hc₀
  have e₁ : ((k : ℂ) * (a 1).val - ((k • a) 1).val) = p * c₁ := by exact_mod_cast hc₁
  simp only [w734033]
  field_simp
  linear_combination (-L.ω₁) * e₀ - L.ω₂ * e₁

private lemma w724115 {L : PeriodPair} {p : ℕ} [NeZero p] {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : w734033 L p a ∉ L.lattice := by
  intro h
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [w734033] at hmn
  have key : (((a 0).val : ℝ) - p * m) • L.ω₁ + (((a 1).val : ℝ) - p * n) • L.ω₂ = 0 := by
    simp only [Complex.real_smul]
    push_cast
    field_simp at hmn
    linear_combination -hmn
  obtain ⟨h₀, h₁⟩ := LinearIndependent.pair_iff.mp L.indep _ _ key
  have w573381 : ∀ (x : ZMod p) (m : ℤ), (x.val : ℝ) - p * m = 0 → x = 0 := by
    intro x m hx
    have hz : (x.val : ℤ) = p * m := by exact_mod_cast sub_eq_zero.mp hx
    have hdvd : p ∣ x.val := Int.natCast_dvd_natCast.mp ⟨_, hz⟩
    exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _))
  refine ha (funext fun i ↦ ?_)
  fin_cases i
  · simpa using w573381 _ _ h₀
  · simpa using w573381 _ _ h₁

private lemma w549439 {L L' : PeriodPair} {p : ℕ} [Fact p.Prime]
    {a : Fin 2 → ZMod p} (h0 : a 0 = 0) (ha : a ≠ 0) (h₁ : L'.ω₁ = L.ω₁) (h₂ : L'.ω₂ = L.ω₂ / p)
    (w : ℂ) : w ∈ L'.lattice ↔ ∃ k : ℤ, w - k * w734033 L p a ∈ L.lattice := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h1 : a 1 ≠ 0 := by
    intro h1; apply ha; funext i; fin_cases i <;> simp [h0, h1]
  obtain ⟨c, hc⟩ := w911261 (p := p)
    (x := (((a 1)⁻¹).val * (a 1).val : ℤ) - 1) (by push_cast; simp [inv_mul_cancel₀ h1])
  have w382967 : (((a 1)⁻¹).val : ℂ) * (a 1).val - 1 = p * c := by exact_mod_cast hc
  have hz : w734033 L p a = (a 1).val * L.ω₂ / p := by
    simp [w734033, h0]
  rw [hz]
  constructor
  · intro hw
    obtain ⟨A, B, rfl⟩ := PeriodPair.mem_lattice.mp hw
    refine ⟨B * ((a 1)⁻¹).val, PeriodPair.mem_lattice.mpr ⟨A, -B * c, ?_⟩⟩
    rw [h₁, h₂]
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
    linear_combination (norm := skip) (B * L.ω₂ / p) * w382967
    field_simp
    ring
  · rintro ⟨k, hk⟩
    obtain ⟨C, D, hCD⟩ := PeriodPair.mem_lattice.mp hk
    refine PeriodPair.mem_lattice.mpr ⟨C, k * (a 1).val + D * p, ?_⟩
    rw [h₁, h₂]
    simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast]
    linear_combination (norm := skip) hCD
    field_simp
    ring

private lemma w618752 {L L' : PeriodPair} {p : ℕ} [Fact p.Prime]
    {a : Fin 2 → ZMod p} (h0 : a 0 ≠ 0)
    (h₁ : L'.ω₁ = (L.ω₁ + (a 1 / a 0).val * L.ω₂) / p) (h₂ : L'.ω₂ = L.ω₂)
    (w : ℂ) : w ∈ L'.lattice ↔ ∃ k : ℤ, w - k * w734033 L p a ∈ L.lattice := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨c₁, hc₁⟩ := w911261 (p := p)
    (x := (((a 0)⁻¹).val * (a 0).val : ℤ) - 1) (by push_cast; simp [inv_mul_cancel₀ h0])
  obtain ⟨c₂, hc₂⟩ := w911261 (p := p)
    (x := ((a 1 / a 0).val * (a 0).val : ℤ) - (a 1).val) (by push_cast; simp [div_mul_cancel₀ _ h0])
  obtain ⟨c₃, hc₃⟩ := w911261 (p := p)
    (x := ((a 1 / a 0).val : ℤ) - (a 1).val * ((a 0)⁻¹).val) (by push_cast; simp [div_eq_mul_inv])
  have e₁ : (((a 0)⁻¹).val : ℂ) * (a 0).val - 1 = p * c₁ := by exact_mod_cast hc₁
  have e₂ : (((a 1 / a 0).val : ℂ)) * (a 0).val - (a 1).val = p * c₂ := by exact_mod_cast hc₂
  have e₃ : (((a 1 / a 0).val : ℂ)) - (a 1).val * ((a 0)⁻¹).val = p * c₃ := by exact_mod_cast hc₃
  simp only [w734033]
  constructor
  · intro hw
    obtain ⟨A, B, rfl⟩ := PeriodPair.mem_lattice.mp hw
    refine ⟨A * ((a 0)⁻¹).val, PeriodPair.mem_lattice.mpr ⟨-A * c₁, A * c₃ + B, ?_⟩⟩
    rw [h₁, h₂]
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_natCast]
    linear_combination (norm := skip) (A * L.ω₁ / p) * e₁ - (A * L.ω₂ / p) * e₃
    field_simp
    ring
  · rintro ⟨k, hk⟩
    obtain ⟨C, D, hCD⟩ := PeriodPair.mem_lattice.mp hk
    refine PeriodPair.mem_lattice.mpr
      ⟨k * (a 0).val + C * p, -k * c₂ - C * (a 1 / a 0).val + D, ?_⟩
    rw [h₁, h₂]
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    linear_combination (norm := skip) hCD + (k * L.ω₂ / p) * e₂
    field_simp
    ring

theorem w405585 (hML : w123001) (w646408 : w472299)
    (W : WeierstrassCurve ℂ) (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p)
    (hb : W.b₂ = 0) {τ μ : ℂ} (hτ : 0 < τ.im)
    (hM : w556194 W.c₄ W.c₆ (UpperHalfPlane.ofComplex τ) μ) (L : PeriodPair)
    (hL₁ : L.ω₁ = 2 * Real.pi / μ * τ) (hL₂ : L.ω₂ = 2 * Real.pi / μ) (a : Fin 2 → ZMod p)
    (ha : a ≠ 0) (P : W.toAffine.Point)
    (hx : ∀ k ∈ Finset.Ico 1 p,
      (k • P).xRep 0 = L.weierstrassP (w734033 L p (k • a)) - W.b₂ / 12) :
    w645424 (w295793 (w371362 p (w484621 a)) (w488632 p (w484621 a)) 0
      (w257589 p (w484621 a)) τ) = w213862 W p P := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have w673009 : (UpperHalfPlane.ofComplex τ : ℂ) = τ := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hτ]
  have w824907 : L.ω₁ = 2 * (Real.pi : ℂ) / μ * (UpperHalfPlane.ofComplex τ) := by rw [w673009]; exact hL₁
  have hμ := hM.1
  have hz : w734033 L p a ∉ L.lattice := w724115 ha
  have hpz : (p : ℂ) * w734033 L p a ∈ L.lattice := by
    refine PeriodPair.mem_lattice.mpr ⟨(a 0).val, (a 1).val, ?_⟩
    simp only [w734033, Int.cast_natCast]
    field_simp
  have hX : ∀ k ∈ Finset.Ico 1 p,
      (k • P).xRep 0 = L.weierstrassP (k * w734033 L p a) := by
    intro k hk
    rw [hx k hk, hb, zero_div, sub_zero]
    have h := L.weierstrassP_add_coe (w734033 L p (k • a))
      ⟨_, w349313 (L := L) a k⟩
    simp only at h
    rw [← h]
    congr 1
    ring
  have hr : w546650 W p P = w285655 (UpperHalfPlane.ofComplex τ) a := by
    rw [← w646408 W p (UpperHalfPlane.ofComplex τ) μ L a
      (fun k ↦ L.weierstrassP (w734033 L p (k • a)) - W.b₂ / 12) (by omega) hM w824907 hL₂ ha
      (fun k _ ↦ rfl)]
    unfold w546650
    congr 2
    exact Finset.prod_congr rfl fun k hk ↦ by rw [hx k hk]
  by_cases h0 : a 0 = 0
  · have hi : w484621 a = p := by simp [w484621, h0]
    rw [hi]
    simp only [w371362, w488632,   w257589, lt_irrefl, ite_false]
    have hw : w295793 p 0 0 1 τ = p * τ := by simp [w295793]
    have w648883 : 0 < (w295793 p 0 0 1 τ).im := by
      rw [hw]; simpa using mul_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p) hτ
    have hτ' : (UpperHalfPlane.ofComplex (w295793 p 0 0 1 τ) : ℂ) = p * τ := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos w648883]; exact hw
    have hμ' : (p : ℂ) * μ ≠ 0 := mul_ne_zero hp0 hμ
    set τ' := UpperHalfPlane.ofComplex (w295793 p 0 0 1 τ)
    set L' := w123281 τ' (p * μ)   hμ'
    have h₁ : L'.ω₁ = L.ω₁ := by
      simp only [L', w123281, hτ', hL₁]; field_simp
    have h₂ : L'.ω₂ = L.ω₂ / p := by
      simp only [L', w123281, hL₂]; field_simp
    have hg := w337092 L L' p hp   _ hz hpz (w549439 h0 ha h₁ h₂)
    have w890153 : w663149 p • UpperHalfPlane.ofComplex τ = τ' := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_pos_real_smul, hτ', w673009]
      simp [w663149, Complex.real_smul]
    have key := w113307            hML hb (τ' := τ') hM hμ' L L' w824907 hL₂ rfl rfl P
      (fun k ↦ L.weierstrassP (k * w734033 L p a)) hX hg (by
        rw [hr]
        simp only [w285655, h0, ite_true, w890153]
        have hd := ModularForm.discriminant_ne_zero τ'
        field_simp)
    rw [key, hτ', hw]
  · have hbl : (a 1 / a 0).val < p := ZMod.val_lt _
    have hi : w484621 a = (a 1 / a 0).val := by simp [w484621, h0]
    rw [hi]
    simp only [w371362, w488632, w257589, hbl, ite_true]
    have hw : w295793 1 ((a 1 / a 0).val : ℕ) 0 p τ = (τ + (a 1 / a 0).val) / p := by
      simp [w295793]
    have w648883 : 0 < (w295793 1 ((a 1 / a 0).val : ℕ) 0 p τ).im := by
      rw [hw, Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
      exact div_pos hτ (by exact_mod_cast hp.pos)
    have hτ' : (UpperHalfPlane.ofComplex (w295793 1 ((a 1 / a 0).val : ℕ) 0 p τ) : ℂ) =
        (τ + (a 1 / a 0).val) / p := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos w648883]; exact hw
    set τ' := UpperHalfPlane.ofComplex (w295793 1 ((a 1 / a 0).val : ℕ) 0 p τ)
    set L' := w123281 τ' μ hμ
    have h₁ : L'.ω₁ = (L.ω₁ + (a 1 / a 0).val * L.ω₂) / p := by
      simp only [L', w123281, hτ', hL₁, hL₂]; field_simp
    have h₂ : L'.ω₂ = L.ω₂ := by simp only [L', w123281, hL₂]
    have hg := w337092 L L' p hp _ hz hpz (w618752 h0 h₁ h₂)
    have w890153 : w570638 p • (((a 1 / a 0).val : ℝ) +ᵥ UpperHalfPlane.ofComplex τ) = τ' := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_vadd, hτ', w673009]
      simp only [w570638, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
      field_simp
      ring
    have key := w113307 hML hb (τ' := τ') hM hμ L L' w824907 hL₂ rfl rfl P
      (fun k ↦ L.weierstrassP (k * w734033 L p a)) hX hg (by
        rw [hr]
        simp only [w285655, h0, ite_false, w890153]
        have hd := ModularForm.discriminant_ne_zero τ'
        field_simp)
    rw [key, hτ', hw]

end w387988

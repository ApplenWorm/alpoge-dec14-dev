module
public import P.M73945
public import P.M11029
public import P.M47446

@[expose] public section

namespace w387988

open w351061 Filter Topology Complex
open scoped Classical

theorem w144425 (L : PeriodPair) {p : ℕ} (hp : 0 < p) (m n : ℤ) :
    ((m : ℂ) * L.ω₁ + n * L.ω₂) / p ∈ L.lattice ↔ (p : ℤ) ∣ m ∧ (p : ℤ) ∣ n := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  constructor
  · intro h
    obtain ⟨M, N, hMN⟩ := PeriodPair.mem_lattice.1 h
    have h0 : ((M * p - m : ℤ) : ℝ) • L.ω₁ + ((N * p - n : ℤ) : ℝ) • L.ω₂ = 0 := by
      simp only [Complex.real_smul]
      push_cast
      rw [eq_div_iff hp'] at hMN
      linear_combination hMN
    have := LinearIndependent.pair_iff.1 L.indep _ _ h0
    have h1 : M * p - m = 0 := by exact_mod_cast this.1
    have h2 : N * p - n = 0 := by exact_mod_cast this.2
    exact ⟨⟨M, by linarith⟩, ⟨N, by linarith⟩⟩
  · rintro ⟨⟨m', rfl⟩, ⟨n', rfl⟩⟩
    refine PeriodPair.mem_lattice.2 ⟨m', n', ?_⟩
    push_cast
    field_simp

private lemma w177207 {p : ℕ} [NeZero p] (x y : ZMod p) :
    (p : ℤ) ∣ ((x.val : ℤ) - y.val) ↔ x = y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [ZMod.natCast_zmod_val, sub_eq_zero]

private lemma w129050 {p : ℕ} [NeZero p] (x y : ZMod p) :
    (p : ℤ) ∣ ((x.val : ℤ) + y.val) ↔ x = -y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [ZMod.natCast_zmod_val, add_eq_zero_iff_eq_neg]

theorem w724115 {p : ℕ} [Fact p.Prime] (L : PeriodPair) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : w734033 L p a ∉ L.lattice := by
  intro h
  have hp := (Fact.out : p.Prime).pos
  have h' : (((a 0).val : ℤ) * L.ω₁ + ((a 1).val : ℤ) * L.ω₂) / p ∈ L.lattice := by
    simpa [w734033] using h
  obtain ⟨h0, h1⟩ := (w144425 L hp _ _).1 h'
  apply ha
  funext i
  fin_cases i
  · simpa using (w177207 (a 0) 0).1 (by simpa using h0)
  · simpa using (w177207 (a 1) 0).1 (by simpa using h1)

theorem w991766 {p : ℕ} [Fact p.Prime] (L : PeriodPair)
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : L.weierstrassP (w734033 L p a) = L.weierstrassP (w734033 L p b)) :
    a = b ∨ a = -b := by
  have hp := (Fact.out : p.Prime).pos
  rcases (w532041 L).2 _ (w724115 L ha) _ (w724115 L hb) h
    with h' | h'
  · have e : w734033 L p a - w734033 L p b =
        ((((a 0).val : ℤ) - (b 0).val : ℤ) * L.ω₁ + (((a 1).val : ℤ) - (b 1).val : ℤ) * L.ω₂) /
          p := by
      simp only [w734033]; push_cast; ring
    rw [e, w144425 L hp] at h'
    left
    funext i
    fin_cases i
    · exact (w177207 _ _).1 h'.1
    · exact (w177207 _ _).1 h'.2
  · have e : w734033 L p a + w734033 L p b =
        ((((a 0).val : ℤ) + (b 0).val : ℤ) * L.ω₁ + (((a 1).val : ℤ) + (b 1).val : ℤ) * L.ω₂) /
          p := by
      simp only [w734033]; push_cast; ring
    rw [e, w144425 L hp] at h'
    right
    funext i
    fin_cases i
    · exact (w129050 _ _).1 h'.1
    · exact (w129050 _ _).1 h'.2

private lemma w266108 {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ L : PeriodPair, L.ω₁ = τ ∧ L.ω₂ = 1 := by
  refine ⟨⟨τ, 1, LinearIndependent.pair_iff.2 fun s t hst ↦ ?_⟩, rfl, rfl⟩
  simp only [Complex.real_smul, mul_one] at hst
  have w588651 := congrArg Complex.im hst
  have w795422 := congrArg Complex.re hst
  simp at w588651 w795422
  rcases w588651 with hs | hs
  · subst hs; simp at w795422; exact ⟨rfl, w795422⟩
  · linarith

private lemma w334465 (w149565 : w780344) {p : ℕ} [Fact p.Prime]
    {τ μ : ℂ → ℂ} (w925012 : ℂ → PeriodPair) (hτ : ContinuousAt τ 0) (hμ : ContinuousAt μ 0)
    (w588651 : 0 < (τ 0).im) (hμ0 : μ 0 ≠ 0)
    (hL : ∀ᶠ t in 𝓝 (0 : ℂ), (w925012 t).ω₁ = 2 * Real.pi / μ t * τ t ∧ (w925012 t).ω₂ = 2 * Real.pi / μ t)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ContinuousAt (fun t ↦ (w925012 t).weierstrassP (w734033 (w925012 t) p a)) 0 := by
  have hp := (Fact.out : p.Prime).pos
  have hN : ∀ w : ℂ, ∃ N : PeriodPair, 0 < w.im → N.ω₁ = w ∧ N.ω₂ = 1 := by
    intro w
    by_cases hw : 0 < w.im
    · obtain ⟨N, h1, h2⟩ := w266108 hw
      exact ⟨N, fun _ ↦ ⟨h1, h2⟩⟩
    · obtain ⟨N, -, -⟩ := w266108 (τ := Complex.I) (by simp)
      exact ⟨N, fun h ↦ absurd h hw⟩
  choose N hN using hN
  set b₀ : ℤ := ((a 0).val : ℤ)
  set b₁ : ℤ := ((a 1).val : ℤ)
  have w595136 : ∀ᶠ w in 𝓝 (τ 0), (N w).ω₁ = w ∧ (N w).ω₂ = 1 :=
    (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds w588651)).mono fun w hw ↦ hN w hw
  have hnot : ((b₀ : ℂ) * τ 0 + b₁) / p ∉ (N (τ 0)).lattice := by
    have := w724115 (N (τ 0)) ha
    rw [w734033, (hN _ w588651).1, (hN _ w588651).2, mul_one] at this
    simpa [b₀, b₁] using this
  have hc := w149565 b₀ b₁ p (τ 0) N w588651 hp w595136 hnot
  have hcomp : ContinuousAt (fun t ↦ (N (τ t)).weierstrassP ((b₀ * τ t + b₁) / p)) 0 :=
    ContinuousAt.comp (g := fun w ↦ (N w).weierstrassP ((b₀ * w + b₁) / p)) hc hτ
  have hfac : ContinuousAt (fun t ↦ (μ t / (2 * Real.pi)) ^ 2) 0 :=
    (hμ.div_const _).pow 2
  refine (hfac.mul hcomp).congr ?_
  have w629466 : ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im :=
    (Complex.continuous_im.continuousAt.comp hτ).eventually (lt_mem_nhds w588651)
  filter_upwards [hL, w629466, hμ.eventually_ne hμ0] with t hl ht hμt
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_pos.ne'
    exact mul_ne_zero two_ne_zero (by exact_mod_cast this)
  have w076920 : (2 * Real.pi / μ t : ℂ) ≠ 0 := div_ne_zero hpi hμt
  have hrel : ∀ w, w ∈ (w925012 t).lattice ↔ ∃ v ∈ (N (τ t)).lattice, w = 2 * Real.pi / μ t * v := by
    intro w
    simp only [PeriodPair.mem_lattice, hl.1, hl.2, (hN _ ht).1, (hN _ ht).2]
    constructor
    · rintro ⟨m, n, rfl⟩
      exact ⟨m * τ t + n * 1, ⟨m, n, rfl⟩, by ring⟩
    · rintro ⟨v, ⟨m, n, rfl⟩, rfl⟩
      exact ⟨m, n, by ring⟩
  have hd : w734033 (w925012 t) p a = 2 * Real.pi / μ t * ((b₀ * τ t + b₁) / p) := by
    simp only [w734033, hl.1, hl.2, b₀, b₁]
    push_cast
    ring
  show (μ t / (2 * Real.pi)) ^ 2 * _ = _
  rw [hd, w952687 (N (τ t)) (w925012 t) _ w076920 hrel]
  congr 1
  field_simp

theorem w622509 (w149565 : w780344) {p : ℕ} [Fact p.Prime]
    {τ μ g : ℂ → ℂ} (w925012 : ℂ → PeriodPair) (hτ : ContinuousAt τ 0) (hμ : ContinuousAt μ 0)
    (w588651 : 0 < (τ 0).im) (hμ0 : μ 0 ≠ 0)
    (hL : ∀ᶠ t in 𝓝 (0 : ℂ), (w925012 t).ω₁ = 2 * Real.pi / μ t * τ t ∧ (w925012 t).ω₂ = 2 * Real.pi / μ t)
    (hg : ContinuousAt g 0) {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (h0 : g 0 = (w925012 0).weierstrassP (w734033 (w925012 0) p a₀)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ a : Fin 2 → ZMod p, a ≠ 0 →
      g t = (w925012 t).weierstrassP (w734033 (w925012 t) p a) → a = a₀ ∨ a = -a₀ := by
  have w000881 : ∀ a : Fin 2 → ZMod p, ∀ᶠ t in 𝓝 (0 : ℂ), a ≠ 0 →
      g t = (w925012 t).weierstrassP (w734033 (w925012 t) p a) → a = a₀ ∨ a = -a₀ := by
    intro a
    by_cases w926297 : a = 0 ∨ a = a₀ ∨ a = -a₀
    · refine Eventually.of_forall fun t ha _ ↦ ?_
      rcases w926297 with h | h | h
      · exact absurd h ha
      · exact Or.inl h
      · exact Or.inr h
    · push_neg at w926297
      obtain ⟨ha, w350689, w158765⟩ := w926297
      have hc : ContinuousAt (fun t ↦ g t - (w925012 t).weierstrassP (w734033 (w925012 t) p a)) 0 :=
        hg.sub (w334465 w149565 w925012 hτ hμ w588651 hμ0 hL ha)
      have w713276 : g 0 - (w925012 0).weierstrassP (w734033 (w925012 0) p a) ≠ 0 := by
        rw [h0, sub_ne_zero]
        intro h
        rcases w991766 (w925012 0) ha ha₀ h.symm with h' | h'
        · exact w350689 h'
        · exact w158765 h'
      filter_upwards [hc.eventually_ne w713276] with t ht _ hgt
      exact absurd (sub_eq_zero.2 hgt) ht
  filter_upwards [Filter.eventually_all.2 w000881] with t ht a ha hga
  exact ht a ha hga

end w387988

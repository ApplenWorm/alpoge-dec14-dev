module
public import P.M90671

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w357961 w357961.w560388.w846893 NumberField Height Module w121505

private def v897773.w500531 {ι : Type} [DecidableEq ι] (V : v897773 ι)
    (D : MvPolynomial ι ℤ) : v897773 ι where
  dependent := V.dependent
  eqn := V.eqn
  Δ := V.Δ * D
  w245440 := V.w245440.mul_right D

private theorem w591950 {ι : Type} (F : MvPolynomial ι ℤ) (z : ι → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hz : ∀ l, w439130.v023688 (z l) ≤ B) :
    w439130.v023688 (eval z F) ≤
      F.totalDegree * B + Real.log (1 + ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|) := by
  set E := Real.exp B with w730890
  have w400209 : 1 ≤ E := Real.one_le_exp hB
  have w332046 : ∀ l, |((z l : ℤ) : ℝ)| ≤ E := by
    intro l
    have h := hz l
    unfold w439130.v023688 at h
    have hpos : 0 < max 1 |((z l : ℤ) : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
    calc |((z l : ℤ) : ℝ)| ≤ max 1 |((z l : ℤ) : ℝ)| := le_max_right _ _
      _ = Real.exp (Real.log (max 1 |((z l : ℤ) : ℝ)|)) := (Real.exp_log hpos).symm
      _ ≤ E := Real.exp_le_exp.mpr h
  set D := F.totalDegree
  set T := ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|
  have w295639 : ∀ m ∈ F.support, |∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| ≤ E ^ D := by
    intro m hm
    rw [Finset.abs_prod]
    calc ∏ i ∈ m.support, |((z i : ℤ) : ℝ) ^ m i| ≤ ∏ i ∈ m.support, E ^ m i := by
          gcongr with i
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (w332046 i) _
      _ = E ^ (m.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
      _ ≤ E ^ D := pow_le_pow_right₀ w400209 (le_totalDegree hm)
  have habs : |((eval z F : ℤ) : ℝ)| ≤ T * E ^ D := by
    rw [eval_eq]
    push_cast
    calc _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ) * ∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)| * E ^ D := Finset.sum_le_sum fun m hm => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (w295639 m hm) (abs_nonneg _)
      _ = T * E ^ D := by rw [Finset.sum_mul]
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have w193190 : 1 ≤ E ^ D := one_le_pow₀ w400209
  have hmax : max 1 |((eval z F : ℤ) : ℝ)| ≤ (1 + T) * E ^ D :=
    max_le (by nlinarith) (by nlinarith)
  unfold w439130.v023688
  calc Real.log (max 1 |((eval z F : ℤ) : ℝ)|) ≤ Real.log ((1 + T) * E ^ D) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = D * B + Real.log (1 + T) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, w730890, Real.log_exp]
        ring

private theorem w294710 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} {F G : v129527 K dep} (hF : F ∈ w271546 p dep K ω γ) (hG : G ∈ w271546 p dep K ω γ') :
    F * G ∈ w271546 p dep K ω (γ + γ') := by
  classical
  rw [w271546, mem_restrictSupport_iff] at hF hG ⊢
  intro m hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul F G (Finset.mem_coe.mp hm))
  have h₁ : v957260 p ω m₁ ≤ γ := hF (Finset.mem_coe.mpr hm₁)
  have h₂ : v957260 p ω m₂ ≤ γ' := hG (Finset.mem_coe.mpr hm₂)
  change v957260 p ω (m₁ + m₂) ≤ γ + γ'
  simp only [v957260, map_add] at h₁ h₂ ⊢
  exact add_le_add h₁ h₂

private theorem w579604 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') {F : v129527 K dep} (hF : F ∈ w271546 p dep K ω γ) : F ∈ w271546 p dep K ω γ' := by
  rw [w271546, mem_restrictSupport_iff] at hF ⊢
  exact fun m hm => (show v957260 p ω m ≤ γ from hF hm).trans h

private theorem w559757 {p : ℕ} {ι K : Type} [Field K] (l : ι) :
    ∃ v : v973332 (fun _ : ι => 2), v.1 = (l, 0) ∧
      (w317477 p (fun _ : ι => 2) K l).coeff 0 = (X v : v129527 K fun _ : ι => 2) :=
  ⟨⟨(l, 0), by norm_num⟩, rfl, by simp [w317477, WittVector.coeff_mk]⟩

private theorem w786542 {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] (l : ι) :
    w199037 p (fun _ : ι => 2) K (X l) ∈ w271546 p (fun _ : ι => 2) K 1 1 := by
  obtain ⟨v, w573381, hu⟩ := w559757 (p := p) (K := K) l
  rw [w199037, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, X_pow_eq_monomial, w271546,
    mem_restrictSupport_iff]
  intro m hm
  have hm' := support_monomial_subset (Finset.mem_coe.mp hm)
  rw [Finset.mem_singleton] at hm'
  subst hm'
  change v957260 p 1 _ ≤ 1
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [v957260, w269440, Pi.one_apply, one_mul, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp), w573381, nsmul_eq_mul]
  field_simp
  simp

private theorem w403965 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {c γ : ℝ} {T : ι → Prop} {F : v129527 K dep} (hF : F ∈ w271546 p dep K 1 γ)
    (hT : ∀ v ∈ F.vars, T v.1.1) (hω : ∀ l, T l → ω l = c) (hc : 0 ≤ c) :
    F ∈ w271546 p dep K ω (c * γ) := by
  rw [w271546, mem_restrictSupport_iff] at hF ⊢
  intro m hm
  have h₁ : v957260 p 1 m ≤ γ := hF hm
  have h₂ : v957260 p ω m = c * v957260 p 1 m := by
    simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v w573381 => ?_
    rw [hω _ (hT v ((mem_vars_iff_mem_support v).2 ⟨m, Finset.mem_coe.mp hm, w573381⟩))]
    simp only [Pi.one_apply]
    ring
  change v957260 p ω m ≤ c * γ
  rw [h₂]
  exact mul_le_mul_of_nonneg_left h₁ hc

private theorem w126766 {p : ℕ} [Fact p.Prime] {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (w664217 p K z) F = ((eval z F : ℤ) : WittVector p K) := by
  induction F using MvPolynomial.induction_on with
  | C n => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf, w664217]

private theorem w622169 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] (n : ℤ) :
    (n : WittVector p K).coeff 0 = (n : K) :=
  map_intCast (WittVector.constantCoeff (p := p) (R := K)) n

private theorem w523075 {p : ℕ} {ι S K : Type} [Field K] [CommRing S]
    [Algebra K S] (x : w300491 p ι S) (l : ι) :
    ev K (fun _ : ι => 2) x (w199037 p (fun _ : ι => 2) K (X l)) = (x l).coeff 0 ^ p := by
  obtain ⟨v, w573381, hu⟩ := w559757 (p := p) (K := K) l
  rw [w199037, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, map_pow, ev, aeval_X, w573381]

private theorem w386927 {𝒞 : Cone} {g e b : ℕ} (w114966 : 𝒞.v768034 g e b) (d : ℕ) :
    ∃ p₁ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₁ < p →
      ∀ x : Fin d → w300491 p (𝒞.θ ⊕ 𝒞.η) (w080701.w702044 p), (∀ j, 𝒞.w884527 (x j)) →
        ∃ P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth, 𝒞.w103428 p g e b P ∧
          ∀ j, ∃ f, ev (w080701.w702044 p) _ (x j) (P f) ≠ 0 := by
  obtain ⟨p₀, hp₀⟩ := w114966 d
  refine ⟨p₀, fun p _ hp x hx => ?_⟩
  obtain ⟨P, h₁, h₂, h₃⟩ := hp₀ p hp x hx
  exact ⟨P, ⟨h₁, h₃⟩, h₂⟩

private theorem w980417 {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S]
    {F G : MvPolynomial ι ℤ} (hFG : F ∣ G) (y : w300491 p ι S) (h : IsUnit ((aeval y G).coeff 0)) :
    IsUnit ((aeval y F).coeff 0) := by
  obtain ⟨H, rfl⟩ := hFG
  rw [map_mul, WittVector.mul_coeff_zero] at h
  exact isUnit_of_mul_isUnit_left h

private theorem w075915 {𝒞 : Cone} {d₀ d' g e b a a' k : ℕ} {a₀ : 𝒞.θ} {α : 𝒞.A}
    [DecidableEq (w121505 𝒞 d₀ d')] (V : v897773 (w121505 𝒞 d₀ d'))
    (hV : ∀ j, V.Δ * w198722 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j ∈
      Ideal.span (Set.range V.eqn))
    (hsplit : w029791) (w557215 : w904445) {p₁ p₂ p₃ p₄ : ℕ}
    (hp₁ : ∀ (p : ℕ) [Fact p.Prime], p₁ < p →
      ∀ x : Fin d' → w300491 p (𝒞.θ ⊕ 𝒞.η) (w080701.w702044 p), (∀ j, 𝒞.w884527 (x j)) →
        ∃ P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth, 𝒞.w103428 p g e b P ∧
          ∀ j, ∃ f, ev (w080701.w702044 p) _ (x j) (P f) ≠ 0)
    (hp₂ : ∀ (p : ℕ) [Fact p.Prime], p₂ < p → a * b ≤ p →
      ∀ P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth, 𝒞.w103428 p g e b P →
        ∀ c : Bool, ∃ R, w972122 (d₀ := d₀) (d' := d') p g a b a' a₀ c P R)
    (hp₃ : ∀ (p : ℕ) [Fact p.Prime], p₃ < p → a * b ≤ p →
      ∀ (P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth), 𝒞.w103428 p g e b P →
      ∀ R R' : v129527 (w080701.w702044 p) (w651953 𝒞 d₀ d'),
        w972122 p g a b a' a₀ true P R → w972122 p g a b a' a₀ false P R' →
        ∀ (S : Type) [Field S] [Algebra (w080701.w702044 p) S] (x : w300491 p (w121505 𝒞 d₀ d') S),
          (∀ i, aeval x (w198722 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
          IsUnit ((aeval x (w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
          ev (w080701.w702044 p) _ x (w199037 p _ _ (X (v485645 1)) * R) =
            ev (w080701.w702044 p) _ x (w199037 p _ _ (X (v485645 0)) * R'))
    (hp₄ : ∀ (p : ℕ) [Fact p.Prime], p₄ < p → a * b ≤ p →
      ∀ (P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth), 𝒞.w103428 p g e b P →
      ∀ R : v129527 (w080701.w702044 p) (w651953 𝒞 d₀ d'), w972122 p g a b a' a₀ true P R →
      ∀ (x : w300491 p (w121505 𝒞 d₀ d') (w080701.w702044 p))
        (ρ : Fin d' → WittVector p (w080701.w702044 p)),
        (∀ i, aeval x (w198722 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
        IsUnit ((aeval x (w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        (w026991 true).map (w335304 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
        (∀ σ, ∃ f, ev (w080701.w702044 p) _ (w322904 true x (ρ σ)) (P f) ≠ 0) →
        ev (w080701.w702044 p) _ x R ≠ 0)
    (ζ : w121505 𝒞 d₀ d' → ℤ)
    (hζ : ∀ i, eval ζ (w198722 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0)
    (τ : w121505 𝒞 d₀ d' → ℝ) (τ₀ : ℝ) (hτ : ∀ l, v232321 true l → τ l = τ₀) (w242663 : 0 ≤ τ₀)
    (hk₁ : p₁ ≤ k) (hk₂ : p₂ ≤ k) (hk₃ : p₃ ≤ k) (hk₄ : p₄ ≤ k) (hab : a * b ≤ k)
    (hka : a' + 2 ≤ k) (p : ℕ) [Fact p.Prime] (hkp : k < p)
    (hM : ¬ (p : ℤ) ∣ eval ζ (V.Δ * w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)) :
    ∃ P R : v129527 (w080701.w702044 p) (fun _ : w121505 𝒞 d₀ d' => 2),
      P ∈ w271546 p _ _ 1 k ∧ R ∈ w271546 p _ _ 1 k ∧ P ∈ w271546 p _ _ τ (a' * τ₀) ∧
      ev (w080701.w702044 p) _ (w664217 p (w080701.w702044 p) ζ) P ≠ 0 ∧
      ∀ (S : Type) [Field S] [Algebra (w080701.w702044 p) S] (x : w300491 p (w121505 𝒞 d₀ d') S),
        (V.w500531 (w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).w884527 x →
        ev (w080701.w702044 p) _ x P = ev (w080701.w702044 p) _ x (w199037 p _ _ (X (v485645 2)) * R) := by
  classical
  set x : w300491 p (w121505 𝒞 d₀ d') (w080701.w702044 p) := w664217 p (w080701.w702044 p) ζ with hx
  have w317217 : ∀ i, aeval x (w198722 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0 := by
    intro i
    rw [hx, w126766, hζ i, Int.cast_zero]
  have hnd : ¬ (p : ℤ) ∣ eval ζ (w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) := by
    intro h
    apply hM
    rw [eval_mul]
    exact Dvd.dvd.mul_left h _
  have hunit : IsUnit ((aeval x (w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) := by
    rw [hx, w126766, w622169, isUnit_iff_ne_zero]
    intro h
    exact hnd ((CharP.intCast_eq_zero_iff (w080701.w702044 p) p _).mp h)
  have w886061 : (X (den true) : w433030 𝒞 d₀ d') ∣
      w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold w641284
    exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _)
  have w744432 : w146543 (w880696 (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (w650741 true) (𝒞.Δ α))) ∣ w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold w641284
    exact (dvd_mul_left _ _).mul_right _
  have hden : IsUnit ((x (den true)).coeff 0) := by
    have := w980417 w886061 x hunit
    rwa [aeval_X] at this
  have hΔ := w980417 w744432 x hunit
  obtain ⟨ρ, hρ, -, -⟩ := hsplit 𝒞 d₀ d' a₀ α true p (w080701.w702044 p) x hunit
  have w432456 : ∀ σ, ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (w335304 x)).eval
      (ρ σ) = 0 := by
    intro σ
    rw [hρ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  have hy : ∀ σ, 𝒞.w884527 (w322904 true x (ρ σ)) := fun σ =>
    w557215 𝒞 d₀ d' g α p (w080701.w702044 p) x (ρ σ) (fun i => w317217 (Sum.inl (true, i))) hden hΔ
      (w432456 σ)
  obtain ⟨P, w974144, w229202⟩ := hp₁ p (by omega) (fun σ => w322904 true x (ρ σ)) hy
  have hab' : a * b ≤ p := by omega
  obtain ⟨R, hR⟩ := hp₂ p (by omega) hab' P w974144 true
  obtain ⟨R', hR'⟩ := hp₂ p (by omega) hab' P w974144 false
  have w929847 : ((a' : ℝ) + 2) ≤ k := by exact_mod_cast hka
  refine ⟨R, w199037 p _ _ (X (v485645 4)) * w199037 p _ _ (X (v485645 3)) * R' +
    w199037 p _ _ (X (v485645 5)) * R, ?_, ?_, ?_, ?_, ?_⟩
  · exact w579604 (by linarith) hR.1
  · have h4 := w786542 (p := p) (K := w080701.w702044 p) (v485645 4 : w121505 𝒞 d₀ d')
    have h3 := w786542 (p := p) (K := w080701.w702044 p) (v485645 3 : w121505 𝒞 d₀ d')
    have h5 := w786542 (p := p) (K := w080701.w702044 p) (v485645 5 : w121505 𝒞 d₀ d')
    refine Submodule.add_mem _ ?_ ?_
    · exact w579604 (by linarith) (w294710 (w294710 h4 h3) hR'.1)
    · exact w579604 (by linarith) (w294710 h5 hR.1)
  · rw [mul_comm]
    exact w403965 hR.1 hR.2.1 hτ w242663
  · exact hp₄ p (by omega) hab' P w974144 R hR x ρ w317217 hunit hρ w229202
  · intro S _ _ y hy'
    have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) S).injective p
    obtain ⟨heq, hu⟩ := hy'
    have hu' : IsUnit ((aeval y (V.Δ * w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff
        0) := hu
    have w663008 : aeval y V.Δ ≠ 0 := by
      intro h0
      have := w980417 (dvd_mul_right V.Δ _) y hu'
      rw [h0, WittVector.zero_coeff] at this
      exact not_isUnit_zero this
    have hUy := w980417 (dvd_mul_left _ V.Δ) y hu'
    have w619238 : ∀ j, aeval y (w198722 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j) = 0 := by
      intro j
      have hle : Ideal.span (Set.range V.eqn) ≤ RingHom.ker (aeval y).toRingHom :=
        Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact RingHom.mem_ker.mpr (heq i))
      have h0 : aeval y (V.Δ * w198722 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j) = 0 :=
        RingHom.mem_ker.mp (hle (hV j))
      rw [map_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left w663008
    have w759487 := hp₃ p (by omega) hab' P w974144 R R' hR hR' S y w619238 hUy
    have h1 := w619238 (Sum.inr (Sum.inr 1))
    have h2 := w619238 (Sum.inr (Sum.inr 2))
    simp only [w198722, w332275, map_sub, map_mul, map_add, aeval_X, map_one] at h1 h2
    have w860464 : (y (v485645 0)).coeff 0 = (y (v485645 2)).coeff 0 * (y (v485645 3)).coeff 0 := by
      rw [← WittVector.mul_coeff_zero, sub_eq_zero.mp h1]
    have h2' : (y (v485645 4)).coeff 0 * (y (v485645 1)).coeff 0 +
        (y (v485645 5)).coeff 0 * (y (v485645 2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, ← WittVector.mul_coeff_zero, ← WittVector.add_coeff_zero,
        sub_eq_zero.mp h2, WittVector.one_coeff_zero]
    have w613992 : ((y (v485645 4)).coeff 0) ^ p * ((y (v485645 1)).coeff 0) ^ p +
        ((y (v485645 5)).coeff 0) ^ p * ((y (v485645 2)).coeff 0) ^ p = 1 := by
      rw [← mul_pow, ← mul_pow, ← add_pow_char, h2', one_pow]
    have h0p : ((y (v485645 0)).coeff 0) ^ p =
        ((y (v485645 2)).coeff 0) ^ p * ((y (v485645 3)).coeff 0) ^ p := by
      rw [w860464, mul_pow]
    simp only [map_mul, map_add, w523075] at w759487 ⊢
    linear_combination (-(ev (w080701.w702044 p) _ y R)) * w613992 +
      ((y (v485645 4)).coeff 0) ^ p * w759487 +
      ((y (v485645 4)).coeff 0) ^ p * (ev (w080701.w702044 p) _ y R') * h0p

private theorem w542579 {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (fun l => (z l : K)) F = ((eval z F : ℤ) : K) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F l hF => simp [hF]

private theorem w796135 (x : ℤ) : 0 ≤ w439130.v023688 x := Real.log_nonneg (le_max_left _ _)

private theorem w247589 {x : ℤ} (hx : 0 < x) : w439130.v023688 x = Real.log ((x : ℤ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  unfold w439130.v023688
  rw [abs_of_pos (by linarith), max_eq_right h1]

private theorem w660073 (hL : w346606) (hS : w676606) (hsplit : w029791)
    (hnorm : w485488) (w759487 : w372153) (hnz : w126689)
    (w557215 : w904445) (w102971 : w270050) (hcone : w486229)
    (𝒞 : Cone) (g e b : ℕ) (hg : 0 < g) (w114966 : 𝒞.v768034 g e b) (d : ℕ) (ε : ℝ) (hε : 0 < ε)
    (d₀ d' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) :
    ∃ w779472 : ℝ, ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
      [Algebra L L'], finrank ℚ L = d₀ → finrank ℚ L' = d' → d' ≤ d →
      ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'), IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.w071940 t y) G = 0) → aeval (𝒞.w071940 t y) (𝒞.Δ α) ≠ 0 →
      t a₀ ≠ 0 →
      g * logHeight (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) / finrank ℚ L' ≤
        (e + ε) * logHeight t / finrank ℚ L +
          (g * (Real.log |(discr L : ℝ)| / finrank ℚ L) + w779472) := by
  classical
  obtain ⟨a₁, ha₁⟩ := w102971 𝒞 g e d ε hg hε
  set a : ℕ := max a₁ 1 with w112074
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast le_max_right a₁ 1
  obtain ⟨C₁, hC₁⟩ := hcone 𝒞
  obtain ⟨a', p₂, hp₂⟩ := hnorm 𝒞 d₀ d' g e b a a₀
  obtain ⟨p₃, hp₃⟩ := w759487 𝒞 d₀ d' g e b a a' a₀ α
  obtain ⟨p₄, hp₄⟩ := hnz 𝒞 d₀ d' g e b a a' a₀ α
  obtain ⟨p₁, hp₁⟩ := w386927 w114966 d'
  obtain ⟨C, hC⟩ := ha₁ a (le_max_left _ _) d₀ d' a' a₀ α
  obtain ⟨m, V, -, w552039, w820068⟩ := hS (w121505 𝒞 d₀ d') (w189180 𝒞 d')
    (w198722 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a')
  set w016332 : ℝ := max C 1
  have w880037 : 1 ≤ w016332 := le_max_right _ _
  have w715685 : C ≤ w016332 := le_max_left _ _
  set V' : Fin m → v897773 (w121505 𝒞 d₀ d') :=
    fun s => (V s).w500531 (w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)
  set k : ℕ := (1 + a * b + (a' + 2) + p₁ + p₂ + p₃ + p₄) + ∑ s, ((V' s).Δ.totalDegree +
    ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊) with hk
  have w532320 : 0 < k := by omega
  set η : ℝ := ε * a / (32 * w016332) with w086375
  have hη : 0 < η := by positivity
  have hJ₀ := fun s => hL (w121505 𝒞 d₀ d') (V' s) k w532320 η hη
  choose J₀ hJ₀ using hJ₀
  set J₁ : ℝ := ∑ s, |J₀ s| + 4 * a' * w016332 / (ε * a) + 1 with hJ₁
  have w022392 : 0 ≤ ∑ s, |J₀ s| := Finset.sum_nonneg fun s _ => abs_nonneg _
  refine ⟨max C (g * 𝒞.k₁ * J₁ + g * |C₁| + 1), ?_⟩
  intro L L' _ _ _ _ _ w262360 w863646 hd' t y hadj hrel hα ht
  have w295241 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have w632629 : 0 ≤ logHeight t / finrank ℚ L := div_nonneg (logHeight_nonneg _) w295241.le
  have hdisc : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) w295241.le
    have h := discr_ne_zero L
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs h
    exact_mod_cast this
  by_cases w513829 : logHeight t / finrank ℚ L ≤ J₁
  · have h1 := hC₁ L L' t y hrel
    rw [mul_div_assoc] at h1
    have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    have w057517 : (0 : ℝ) ≤ 𝒞.k₁ := Nat.cast_nonneg _
    have h2 : (g : ℝ) * (logHeight (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) / finrank ℚ L') ≤
        g * (𝒞.k₁ * J₁ + |C₁|) := by
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) hg0
      gcongr
      exact le_abs_self _
    have h3 : 0 ≤ (e + ε) * logHeight t / finrank ℚ L := by
      rw [mul_div_assoc]; exact mul_nonneg (by positivity) w632629
    have h4 : 0 ≤ (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) := mul_nonneg hg0 hdisc
    have h5 := le_max_right C (g * 𝒞.k₁ * J₁ + g * |C₁| + 1)
    rw [mul_div_assoc]
    nlinarith
  · push Not at w513829
    by_contra w677666
    push Not at w677666
    have w573381 : (e + ε) * (logHeight t / d₀) + g * (Real.log |(discr L : ℝ)| / d₀) + C <
        g * (logHeight (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) / d') := by
      rw [← w262360, ← w863646]
      rw [mul_div_assoc, mul_div_assoc] at w677666
      linarith [le_max_left C (g * 𝒞.k₁ * J₁ + g * |C₁| + 1)]
    obtain ⟨ζ, w398118, w106514, w296032, w240852, w462329, w242783⟩ :=
      hC L L' w262360 w863646 hd' t y hadj hrel hα ht w573381
    rw [w262360] at w513829 w632629
    set J : ℝ := logHeight t / d₀ with w094489
    obtain ⟨s, w141672, w692665⟩ := w820068 ℚ (fun l => (ζ l : ℚ)) (by
      intro j; rw [w542579, w398118 j, Int.cast_zero])
    have w035257 : ∀ i, eval ζ ((V s).eqn i) = 0 := by
      intro i; have := w141672 i; rw [w542579] at this; exact_mod_cast this
    have w348168 : eval ζ (V s).Δ ≠ 0 := by
      intro h; apply w692665; rw [w542579, h, Int.cast_zero]
    set J' : ℝ := 8 * w016332 * (J + 1) with hJ'
    have hJ1 : 1 ≤ J + 1 := by linarith
    have w413845 : w016332 ≤ w016332 * (J + 1) := le_mul_of_one_le_right (by linarith) hJ1
    have w989827 : J + 1 ≤ J' :=
      (one_mul (J + 1)).symm.le.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have w225842 : 8 ≤ J' := by
      have := mul_le_mul_of_nonneg_left w413845 (show (0 : ℝ) ≤ 8 by norm_num)
      rw [hJ']; linarith
    set τ₀ : ℝ := (w439130.v023688 (ζ (den true)) + w016332) / J' with w242663
    have w475746 : τ₀ * J' = w439130.v023688 (ζ (den true)) + w016332 := div_mul_cancel₀ _ (by linarith)
    have w080108 := w796135 (ζ (den true))
    have w647906 : 0 ≤ τ₀ := div_nonneg (by linarith) (by linarith)
    set τ : w121505 𝒞 d₀ d' → ℝ := fun l => if v232321 true l then τ₀ else 1 / 4 with hτ
    have w406710 : ∀ l, w439130.v023688 (ζ l) ≤ w016332 * (J + 1) := fun l =>
      (w240852 l).trans (mul_le_mul_of_nonneg_right w715685 (by linarith))
    have w036682 := hJ₀ s J' ζ τ (v485645 2) (a' * τ₀) (eval ζ (V' s).Δ) ?_ ?_ ?_ w296032
      (by positivity) ?_ dvd_rfl ?_ ?_
    · rw [w247589 w296032] at w036682
      have w954744 : η * J' = ε * a * (J + 1) / 4 := by
        rw [w086375, hJ']; field_simp; ring
      have h1 : ((a' : ℝ) * τ₀ + η) * J' = a' * (w439130.v023688 (ζ (den true)) + w016332) +
          ε * a * (J + 1) / 4 := by
        rw [add_mul, mul_assoc, w475746, w954744]
      rw [h1] at w036682
      have w613749 : 0 < ε * a := by positivity
      have h2 : 4 * a' * w016332 / (ε * a) < J - 1 := by linarith
      rw [div_lt_iff₀ w613749] at h2
      linarith
    · have : J₀ s ≤ ∑ s, |J₀ s| := (le_abs_self _).trans
        (Finset.single_le_sum (f := fun s => |J₀ s|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ s))
      have : 0 ≤ 4 * a' * w016332 / (ε * a) := by positivity
      linarith
    · intro l
      by_cases hl : v232321 true l
      · simp only [hτ, hl, ↓reduceIte]
        refine ⟨?_, w647906, ?_⟩
        · rw [w475746]; linarith [w462329 l hl, w715685]
        · rw [div_le_iff₀ (by linarith), hJ']
          linarith [w406710 (den true)]
      · simp only [hτ, hl, ↓reduceIte]
        refine ⟨?_, by norm_num, le_rfl⟩
        rw [hJ']
        linarith [w406710 l]
    · intro i; exact w035257 i
    · change eval ζ ((V s).Δ * w641284 a₀ α) ≠ 0
      rw [eval_mul]; exact mul_ne_zero w348168 w106514
    · have hB : 0 ≤ w016332 * (J + 1) := mul_nonneg (by linarith) (by linarith)
      have w159769 := w591950 (V' s).Δ ζ _ hB w406710
      have w795580 : ((V' s).Δ.totalDegree : ℝ) +
          Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) ≤ k := by
        have h1 := Finset.single_le_sum (f := fun s => (V' s).Δ.totalDegree +
          ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
        have h2 := Nat.le_ceil (Real.log (1 + ∑ n ∈ (V' s).Δ.support,
          |(((V' s).Δ.coeff n : ℤ) : ℝ)|))
        have h3 : (V' s).Δ.totalDegree + ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support,
            |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊ ≤ k := by
          omega
        have h4 : (((V' s).Δ.totalDegree + ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support,
            |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast h3
        push_cast at h4
        linarith
      have hs0 : 0 ≤ ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)| :=
        Finset.sum_nonneg (fun n _ => abs_nonneg _)
      have w823810 : 0 ≤ Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) :=
        Real.log_nonneg (by linarith)
      have w842001 : (0 : ℝ) ≤ (V' s).Δ.totalDegree := Nat.cast_nonneg _
      have w517688 : w016332 * (J + 1) ≤ J' := by rw [hJ']; linarith
      have e1 := mul_le_mul_of_nonneg_left w517688 w842001
      have e2 : Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) ≤
          Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) * J' :=
        le_mul_of_one_le_right w823810 (by linarith)
      have w694113 := mul_le_mul_of_nonneg_right w795580 (show (0 : ℝ) ≤ J' by linarith)
      linarith
    · intro p _ hkp w729626
      exact w075915 (V s) (w552039 s) hsplit w557215 hp₁ hp₂ hp₃ hp₄ ζ w398118 τ τ₀
        (fun l hl => by simp only [hτ, hl, ↓reduceIte]) w647906 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) p hkp w729626

theorem w768788 : w887805 := by
  intro hL hS hsplit hnorm w759487 hnz w557215 w102971 hgen hcone 𝒞 g e b hg w114966 d ε hε
  have key := w660073 hL hS hsplit hnorm w759487 hnz w557215 w102971 hcone 𝒞 g e b hg w114966 d ε hε
  choose w779472 hCs using key
  refine ⟨∑ i : Fin (d + 1) × Fin (d + 1) × 𝒞.θ × 𝒞.A, |w779472 i.1 i.2.1 i.2.2.1 i.2.2.2|,
    hgen 𝒞 g e d ε _ ?_⟩
  intro L L' _ _ _ _ _ hd' t y hadj hrel hΔ ht
  obtain ⟨α, hα⟩ := hΔ
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, t a₀ ≠ 0 := by
    by_contra h; push Not at h; exact ht (funext h)
  have hd₀ : finrank ℚ L ≤ finrank ℚ L' :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (algebraMap L L').toRatAlgHom.toLinearMap) (algebraMap L L').injective
  have h1 := hCs (finrank ℚ L) (finrank ℚ L') a₀ α L L' rfl rfl hd' t y hadj hrel hα ha₀
  refine h1.trans ?_
  gcongr
  exact (le_abs_self _).trans (Finset.single_le_sum
    (f := fun i : Fin (d + 1) × Fin (d + 1) × 𝒞.θ × 𝒞.A => |w779472 i.1 i.2.1 i.2.2.1 i.2.2.2|)
    (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (⟨finrank ℚ L, by omega⟩, ⟨finrank ℚ L', by omega⟩, a₀, α)))

end w439130.w611278

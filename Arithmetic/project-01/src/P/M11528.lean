module
public import P.M00268
public import P.M93171
public import P.M45214
public import P.M71302

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w357961 w357961.w560388.w846893 w121505 w348975

section Main

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem w355122 (x : w300491 p (w121505 𝒞 d₀ d') S) (ρ : WittVector p S)
    (q r : Polynomial (w433030 𝒞 d₀ d')) :
    w371438 x ρ (q.comp r) = (q.map (w335304 x)).eval (w371438 x ρ r) := by
  simp [w371438, Polynomial.map_comp, Polynomial.eval_comp]

private theorem w021371 (x : w300491 p (w121505 𝒞 d₀ d') S) (ρ : WittVector p S)
    (f : 𝒞.θ ⊕ 𝒞.η → Polynomial (w433030 𝒞 d₀ d'))
    (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    w371438 x ρ (aeval f G) = aeval (fun v => w371438 x ρ (f v)) G := by
  induction G using MvPolynomial.induction_on with
  | C n => simp
  | add G H hG hH => simp [hG, hH]
  | mul_X G v hG => simp [hG]

private theorem w321053 (x : w300491 p (w121505 𝒞 d₀ d') S) (c : Bool)
    (ρ : WittVector p S) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    w371438 x ρ (aeval (w650741 c) G) = aeval (w322904 c x ρ) G :=
  w021371 x ρ _ G

private theorem w778340 (q : Polynomial (WittVector p S)) (r : WittVector p S) :
    (q.eval r).coeff 0 = (q.map WittVector.constantCoeff).eval (r.coeff 0) := by
  rw [← WittVector.constantCoeff_apply, ← WittVector.constantCoeff_apply, Polynomial.eval_map,
    ← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id]

private theorem w567280 (x : w300491 p (w121505 𝒞 d₀ d') S) (c : Bool)
    (ρ : Fin d' → WittVector p S)
    (hρ : ∀ h : Polynomial (WittVector p S),
      w880696 ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x)) d' h =
        ∏ σ, h.eval (ρ σ))
    (h : Polynomial (w433030 𝒞 d₀ d')) :
    (w335304 x (w880696 (w026991 c) d' h)).coeff 0 = ∏ σ, (w371438 x (ρ σ) h).coeff 0 := by
  rw [w655537 _ (w517687 c), hρ, ← WittVector.constantCoeff_apply, map_prod]
  rfl

private theorem w492969 (x : w300491 p (w121505 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x w197796)) (E : w433030 𝒞 d₀ d')
    (hE : aeval x (w146543 E) = 0) : w335304 x E = 0 := by
  obtain ⟨u, hu, he⟩ := w282911 x h₁ h₂ h₃ E
  rw [he] at hE
  exact hu.mul_right_eq_zero.1 hE

private theorem w092390 (x : w300491 p (w121505 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true))) (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x w197796))
    (E : w433030 𝒞 d₀ d') (hE : (aeval x (w146543 E)).coeff 0 ≠ 0) :
    (w335304 x E).coeff 0 ≠ 0 := by
  obtain ⟨u, -, he⟩ := w282911 x h₁ h₂ h₃ E
  rw [he, WittVector.mul_coeff_zero] at hE
  exact right_ne_zero_of_mul hE

private theorem w523075 [Algebra (w080701.w702044 p) S] (x : w300491 p (w121505 𝒞 d₀ d') S)
    (l : w121505 𝒞 d₀ d') :
    ev (w080701.w702044 p) (w651953 𝒞 d₀ d') x (w199037 p _ _ (X l)) = (x l).coeff 0 ^ p := by
  have hu : (w317477 p (w651953 𝒞 d₀ d') (w080701.w702044 p) l).coeff 0 =
      X ⟨(l, 0), by simp [w651953]⟩ := by
    simp [w317477, w651953]
  have hx : ev (w080701.w702044 p) (w651953 𝒞 d₀ d') x (X ⟨(l, 0), by simp [w651953]⟩) =
      (x l).coeff 0 :=
    MvPolynomial.aeval_X _ _
  rw [w199037, MvPolynomial.aeval_X, hu, map_pow, hx]
  simp [w651953]

private theorem w792152 (x : w300491 p (w121505 𝒞 d₀ d') S) (c : Bool) :
    w335304 x (X (den c)) = x (den c) := by
  cases c <;> simp [w335304, w923613, den, w761997, w376566]

private theorem w173815 {S : Type} [Field S] (x : w300491 p (w121505 𝒞 d₀ d') S)
    (a₀ : 𝒞.θ) (α : 𝒞.A)
    (hunit :
      IsUnit ((aeval x (w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0)) :
    (x (den true)).coeff 0 ≠ 0 ∧ (x (den false)).coeff 0 ≠ 0 ∧
    (x w197796).coeff 0 ≠ 0 ∧
    (∀ c, (aeval x (w146543 (w880696 (w026991 c) d'
      ((Polynomial.derivative (w335294 c)).comp (w114471 c))))).coeff 0 ≠ 0) ∧
    (∀ c, (aeval x (w146543 (w880696 (w026991 c) d' (w132028 c)))).coeff 0 ≠ 0) ∧
    (aeval x (w146543 (w880696 (w026991 true) d'
      (aeval (w650741 true) (𝒞.Δ α))))).coeff 0 ≠ 0 ∧
    (aeval x (w146543 w316890)).coeff 0 ≠ 0 := by
  have h := hunit.ne_zero
  rw [← WittVector.constantCoeff_apply] at h
  simp only [w641284, map_mul, Fintype.prod_bool, aeval_X, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, ⟨⟨⟨-, w378312⟩, w112793⟩, ⟨⟨-, hDf⟩, hGf⟩⟩⟩, -⟩, hΔ⟩, hN⟩ := h
  rw [WittVector.constantCoeff_apply] at h₁ h₂ h₃ w378312 w112793 hDf hGf hΔ hN
  exact ⟨h₁, h₂, h₃, fun c => by cases c; exacts [hDf, w378312],
    fun c => by cases c; exacts [hGf, w112793], hΔ, hN⟩

private theorem w203436 [Algebra (w080701.w702044 p) S] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth) (x : w300491 p (w121505 𝒞 d₀ d') S)
    (ρ : WittVector p S) :
    w521261 g a b a₀ c P x ρ =
      (w371438 x ρ ((Polynomial.derivative (w335294 c)).comp (w114471 c))).coeff 0 ^ (p * g * a) *
        (∑ f, (w371438 x ρ (w252135 c f)).coeff 0 ^ p *
          ev (w080701.w702044 p) 𝒞.depth (w322904 c x ρ) (P f)) ^ a *
        ((w322904 c x ρ (Sum.inl a₀)).coeff 0) ^ (p - a * b) := by
  rw [w521261, w355122]
  rfl

private theorem w102539 (x : w300491 p (w121505 𝒞 d₀ d') S) (g : ℕ) (c : Bool)
    (w005232 : ∀ i, w335304 x (w026056 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0)
    (r : WittVector p S)
    (hr : ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x)).eval r = 0) :
    ∑ f, w371438 x r (w252135 c f) * aeval (w322904 c x r) (𝒞.W f) ^ g =
      w371438 x r (w132028 c) ^ g := by
  have h := w060701 x c _ r (fun k => w005232 (Sum.inr (Sum.inr k))) hr
  rw [map_sub, map_sum, map_pow, sub_eq_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_mul, map_pow, w321053]

private theorem w559772 {K : Type*} [Field K] {p a b g e k₁ wp w965897 : ℕ}
    (hab : a * b ≤ p) (hw : a * e + 1 + w965897 = a * g * k₁ + wp) (D D' G G' μ Y T T' : K) (hμ : μ ≠ 0)
    (h : T' * G ^ (p * g) * μ ^ (p * g * k₁) = T * G' ^ (p * g) * μ ^ (p * e + b)) :
    D' ^ (p * g * a) * T' ^ a * (μ * Y) ^ (p - a * b) * ((D * G) ^ (g * a)) ^ p * (μ ^ w965897) ^ p =
      D ^ (p * g * a) * T ^ a * Y ^ (p - a * b) * ((D' * G') ^ (g * a)) ^ p * (μ ^ wp) ^ p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = a * b + q := ⟨p - a * b, by omega⟩
  have hq : a * b + q - a * b = q := by omega
  rw [hq]
  have h' : (T' * G ^ ((a * b + q) * g) * μ ^ ((a * b + q) * g * k₁)) ^ a =
      (T * G' ^ ((a * b + q) * g) * μ ^ ((a * b + q) * e + b)) ^ a := by rw [h]
  apply mul_right_cancel₀ (pow_ne_zero ((a * b + q) * g * k₁ * a) hμ)
  have E : (μ ^ wp) ^ (a * b + q) * μ ^ ((a * b + q) * g * k₁ * a) =
      μ ^ ((a * b + q) * (a * e + 1 + w965897)) := by
    rw [← pow_mul, ← pow_add, hw]
    congr 1
    ring
  linear_combination (D' ^ ((a * b + q) * g * a) * D ^ ((a * b + q) * g * a) * Y ^ q *
      μ ^ (q + w965897 * (a * b + q))) * h' -
    (D ^ ((a * b + q) * g * a) * T ^ a * Y ^ q * ((D' * G') ^ (g * a)) ^ (a * b + q)) * E

end Main

private theorem w883220 {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {S T : Type}
    [CommRing S] [CommRing T] [Algebra (w080701.w702044 p) S] [Algebra (w080701.w702044 p) T]
    (φ : S →ₐ[w080701.w702044 p] T) (x : w300491 p ι S) (Q : v129527 (w080701.w702044 p) dep) :
    ev (w080701.w702044 p) dep (fun l => WittVector.map (φ : S →+* T) (x l)) Q =
      φ (ev (w080701.w702044 p) dep x Q) := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

private theorem w848813 {p : ℕ} [Fact p.Prime] {ι : Type} {S T : Type} [CommRing S]
    [CommRing T] (φ : S →+* T) (x : ι → WittVector p S) (E : MvPolynomial ι ℤ) :
    aeval (fun l => WittVector.map φ (x l)) E = WittVector.map φ (aeval x E) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem w272044 (hsplit : w029791) {𝒞 : Cone}
    {d₀ d' g e b a a' : ℕ}
    {a₀ : 𝒞.θ} {α : 𝒞.A} {p : ℕ} [Fact p.Prime] (hab : a * b ≤ p)
    {P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth} (hP : 𝒞.w103428 p g e b P)
    {R R' : v129527 (w080701.w702044 p) (w651953 𝒞 d₀ d')}
    (hR : w972122 p g a b a' a₀ true P R) (hR' : w972122 p g a b a' a₀ false P R')
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (w080701.w702044 p) S]
    (x : w300491 p (w121505 𝒞 d₀ d') S)
    (w317217 : ∀ i, aeval x (w198722 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0)
    (hunit :
      IsUnit ((aeval x (w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0)) :
    ev (w080701.w702044 p) _ x (w199037 p _ _ (X (v485645 1)) * R) =
      ev (w080701.w702044 p) _ x (w199037 p _ _ (X (v485645 0)) * R') := by
  classical
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) S).injective p
  obtain ⟨hn₁, hn₂, hn₃, hD, hG, hΔ, hN⟩ := w173815 x a₀ α hunit
  have hu₁ := WittVector.isUnit_of_coeff_zero_ne_zero _ hn₁
  have hu₂ := WittVector.isUnit_of_coeff_zero_ne_zero _ hn₂
  have hu₃ := WittVector.isUnit_of_coeff_zero_ne_zero _ hn₃
  have w205491 :
      ∀ c i, w335304 x (w026056 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0 :=
    fun c i => w492969 x hu₁ hu₂ hu₃ _ (w317217 (Sum.inl (c, i)))
  have w168253 :
      ∀ i, w335304 x (w897279 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') i) = 0 :=
    fun i => w492969 x hu₁ hu₂ hu₃ _ (w317217 (Sum.inr (Sum.inl i)))
  have w225198 :
      x (v485645 0) * w335304 x (w035197 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') =
        x (v485645 1) *
          w335304 x (w199404 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') := by
    obtain ⟨u, hu, h₁, h₂⟩ := w888396 x hu₁ hu₂ hu₃
      (w035197 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') (w199404 g e a a')
    have h := w317217 (Sum.inr (Sum.inr 0))
    simp only [w198722, w332275, map_sub, map_mul, aeval_X, h₁, h₂] at h
    apply hu.mul_left_cancel
    linear_combination h
  obtain ⟨ρ, hc, hinj, hnorm⟩ := hsplit 𝒞 d₀ d' a₀ α true p S x hunit
  obtain ⟨ρ', hc', -, w747185⟩ := hsplit 𝒞 d₀ d' a₀ α false p S x hunit
  have w432456 : ∀ σ,
      ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (w335304 x)).eval (ρ σ) =
        0 := by
    intro σ
    rw [hc, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  set w644929 : Fin d' → WittVector p S := fun σ => w371438 x (ρ σ) w037892
  set lam : Fin d' → WittVector p S := fun σ => w371438 x (ρ σ) w357239
  have w063869 : ∀ σ,
      ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false).map (w335304 x)).eval (w644929 σ) =
        0 := by
    intro σ
    have h := w060701 x true _ (ρ σ) (fun k => w168253 (Sum.inl k)) (w432456 σ)
    rwa [w355122] at h
  have hinv : ∀ σ,
      ((w836129 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')).map (w335304 x)).eval (w644929 σ) =
        ρ σ := by
    intro σ
    have h := w060701 x true _ (ρ σ) (fun k => w168253 (Sum.inr (Sum.inl k))) (w432456 σ)
    rw [map_sub, w355122, sub_eq_zero] at h
    rw [h]
    simp [w371438]
  have w167635 : ∀ σ, w322904 false x (w644929 σ) =
      fun v => lam σ ^ 𝒞.v668546 v * w322904 true x (ρ σ) v := by
    intro σ
    funext v
    have h := w060701 x true _ (ρ σ) (fun k => w168253 (Sum.inr (Sum.inr (v, k)))) (w432456 σ)
    rw [map_sub, w355122, map_mul, map_pow, sub_eq_zero] at h
    exact h
  have w376249 : Function.Injective fun σ => (w644929 σ).coeff 0 := by
    intro σ τ hστ
    apply hinj
    simp only at hστ ⊢
    rw [← hinv σ, ← hinv τ, w778340, w778340, hστ]
  have w582812 : Function.Injective w644929 := fun σ τ h => w376249 (by simp only [h])
  have hms := w705936 ρ' w644929 w582812 (fun σ => by rw [← hc']; exact w063869 σ)
  have w728137 : ∀ {M : Type} [CommMonoid M] (F : WittVector p S → M),
      ∏ τ, F (ρ' τ) = ∏ σ, F (w644929 σ) := by
    intro M _ F
    rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod,
      show (Finset.univ.val.map fun τ => F (ρ' τ)) = (Finset.univ.val.map ρ').map F from
        (Multiset.map_map F ρ' _).symm, hms, Multiset.map_map]
    rfl
  have w234599 : (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false).map (w335304 x) =
      ∏ σ, (Polynomial.X - Polynomial.C (w644929 σ)) := by
    rw [hc']
    exact w728137 fun r => Polynomial.X - Polynomial.C r
  have w721677 : ∀ h : Polynomial (WittVector p S),
      w880696 ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false).map (w335304 x)) d' h =
        ∏ σ, h.eval (w644929 σ) := fun h => by
    rw [w747185 h]
    exact w728137 fun r => h.eval r
  have hroots : ∀ (c : Bool) (r : Fin d' → WittVector p S),
      (∀ h : Polynomial (WittVector p S),
        w880696 ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x)) d' h =
          ∏ σ, h.eval (r σ)) →
      ∀ (E : Polynomial (w433030 𝒞 d₀ d')),
        (aeval x (w146543 (w880696 (w026991 c) d' E))).coeff 0 ≠ 0 →
        ∀ σ, (w371438 x (r σ) E).coeff 0 ≠ 0 := by
    intro c r hr E hE σ
    have h := w092390 x hu₁ hu₂ hu₃ _ hE
    rw [w567280 x c r hr] at h
    exact Finset.prod_ne_zero_iff.mp h σ (Finset.mem_univ σ)
  have hμ : ∀ σ, (lam σ).coeff 0 ≠ 0 := hroots true ρ hnorm _ hN
  have w498175 : ∀ σ, (w371438 x (ρ σ) (w132028 true)).coeff 0 ≠ 0 :=
    hroots true ρ hnorm _ (hG true)
  have w391614 : ∀ σ, (w371438 x (w644929 σ) (w132028 false)).coeff 0 ≠ 0 :=
    hroots false w644929 w721677 _ (hG false)
  have hDs : ∀ σ, (w371438 x (w644929 σ)
      ((Polynomial.derivative (w335294 false)).comp (w114471 false))).coeff 0 ≠ 0 :=
    hroots false w644929 w721677 _ (hD false)
  have w477261 : Submodule.span _ (𝒞.w526785 : Set _) = 𝒞.I :=
    Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  have hy : ∀ σ, 𝒞.w884527 (w322904 true x (ρ σ)) := by
    intro σ
    refine ⟨fun G w669937 => ?_, α, ?_⟩
    · have hle : 𝒞.I ≤ RingHom.ker (aeval (w322904 true x (ρ σ))).toRingHom := by
        rw [← w477261]
        refine Submodule.span_le.mpr fun G hG => ?_
        have h := w060701 x true _ (ρ σ)
          (fun k => w205491 true (Sum.inr (Sum.inl (⟨G, hG⟩, k)))) (w432456 σ)
        rw [w321053] at h
        exact RingHom.mem_ker.mpr h
      exact RingHom.mem_ker.mp (hle w669937)
    · have h := hroots true ρ hnorm _ hΔ σ
      rw [w321053] at h
      exact Ne.isUnit h
  have hw : a * e + 1 + (-(w546809 (𝒞 := 𝒞) g e a)).toNat =
      a * g * 𝒞.k₁ + (w546809 (𝒞 := 𝒞) g e a).toNat := by
    have h1 := Int.toNat_sub_toNat_neg (w546809 (𝒞 := 𝒞) g e a)
    have h2 : w546809 (𝒞 := 𝒞) g e a = a * ((e : ℤ) - g * 𝒞.k₁) + 1 := rfl
    zify
    linear_combination -h1 - h2
  have hw1 : 𝒞.v668546 (Sum.inl a₀) = 1 := rfl
  have w254445 : ∀ σ, w521261 g a b a₀ false P x (w644929 σ) *
      (((w371438 x (ρ σ) ((Polynomial.derivative (w335294 true)).comp
        (w114471 true))).coeff 0 *
        (w371438 x (ρ σ) (w132028 true)).coeff 0) ^ (g * a)) ^ p *
      ((lam σ).coeff 0 ^ (-(w546809 (𝒞 := 𝒞) g e a)).toNat) ^ p =
      w521261 g a b a₀ true P x (ρ σ) *
      (((w371438 x (w644929 σ) ((Polynomial.derivative (w335294 false)).comp
        (w114471 false))).coeff 0 *
        (w371438 x (w644929 σ) (w132028 false)).coeff 0) ^ (g * a)) ^ p *
      ((lam σ).coeff 0 ^ (w546809 (𝒞 := 𝒞) g e a).toNat) ^ p := by
    intro σ
    have hs := w763376 hP (w322904 true x (ρ σ)) (hy σ) (lam σ) (hμ σ)
      (fun f => w371438 x (ρ σ) (w252135 true f))
      (fun f => w371438 x (w644929 σ) (w252135 false f))
      (w371438 x (ρ σ) (w132028 true)) (w371438 x (w644929 σ) (w132028 false)) (w498175 σ)
      (w102539 x g true (w205491 true) (ρ σ) (w432456 σ))
      (by rw [← w167635 σ]; exact w102539 x g false (w205491 false) (w644929 σ) (w063869 σ))
    rw [w203436, w203436, w167635 σ]
    simp only [hw1, pow_one, WittVector.mul_coeff_zero]
    exact w559772 hab hw _ _ _ _ _ _ _ _ (hμ σ) hs
  have hNF : ∀ (c : Bool) (r : Fin d' → WittVector p S),
      (∀ h : Polynomial (WittVector p S),
        w880696 ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x)) d' h =
          ∏ σ, h.eval (r σ)) →
      (w335304 x (w897317 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g a c)).coeff 0 =
        ∏ σ, ((w371438 x (r σ) ((Polynomial.derivative (w335294 c)).comp
          (w114471 c))).coeff 0 *
          (w371438 x (r σ) (w132028 c)).coeff 0) ^ (g * a) := by
    intro c r hr
    rw [w897317, w567280 x c r hr]
    refine Finset.prod_congr rfl fun σ _ => ?_
    simp only [map_pow, map_mul, ← WittVector.constantCoeff_apply]
  have hL : (w335304 x (w316890 (𝒞 := 𝒞) (d₀ := d₀) (d' := d'))).coeff 0 =
      ∏ σ, (lam σ).coeff 0 := w567280 x true ρ hnorm _
  have w821411 :
      (w335304 x (w199404 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a')).coeff 0 =
      (x (den true)).coeff 0 ^ a' *
        (∏ σ, ((w371438 x (ρ σ) ((Polynomial.derivative (w335294 true)).comp
          (w114471 true))).coeff 0 * (w371438 x (ρ σ) (w132028 true)).coeff 0) ^ (g * a)) *
        (∏ σ, (lam σ).coeff 0) ^ (-(w546809 (𝒞 := 𝒞) g e a)).toNat := by
    rw [← hL, ← hNF true ρ hnorm, ← w792152 x true]
    simp only [w199404, map_mul, map_pow, ← WittVector.constantCoeff_apply]
  have w115381 :
      (w335304 x (w035197 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a')).coeff 0 =
      (x (den false)).coeff 0 ^ a' *
        (∏ σ, ((w371438 x (w644929 σ) ((Polynomial.derivative (w335294 false)).comp
          (w114471 false))).coeff 0 *
            (w371438 x (w644929 σ) (w132028 false)).coeff 0) ^ (g * a)) *
        (∏ σ, (lam σ).coeff 0) ^ (w546809 (𝒞 := 𝒞) g e a).toNat := by
    rw [← hL, ← hNF false w644929 w721677, ← w792152 x false]
    simp only [w035197, map_mul, map_pow, ← WittVector.constantCoeff_apply]
  have w618899 := congrArg (fun w : WittVector p S => w.coeff 0 ^ p) w225198
  simp only [WittVector.mul_coeff_zero, w821411, w115381] at w618899
  have w036682 : (∏ σ, w521261 g a b a₀ false P x (w644929 σ)) *
      (∏ σ, ((w371438 x (ρ σ) ((Polynomial.derivative (w335294 true)).comp
        (w114471 true))).coeff 0 *
          (w371438 x (ρ σ) (w132028 true)).coeff 0) ^ (g * a)) ^ p *
      ((∏ σ, (lam σ).coeff 0) ^ (-(w546809 (𝒞 := 𝒞) g e a)).toNat) ^ p =
      (∏ σ, w521261 g a b a₀ true P x (ρ σ)) *
      (∏ σ, ((w371438 x (w644929 σ) ((Polynomial.derivative (w335294 false)).comp
        (w114471 false))).coeff 0 *
          (w371438 x (w644929 σ) (w132028 false)).coeff 0) ^ (g * a)) ^ p *
      ((∏ σ, (lam σ).coeff 0) ^ (w546809 (𝒞 := 𝒞) g e a).toNat) ^ p := by
    simp only [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun σ _ => w254445 σ
  rw [map_mul, map_mul, w523075, w523075,
    hR.2.2 S x ρ (fun i => w317217 (Sum.inl (true, i))) (Ne.isUnit hn₁) hc,
    hR'.2.2 S x w644929 (fun i => w317217 (Sum.inl (false, i))) (Ne.isUnit hn₂) w234599]
  have w213756 : ((x (den false)).coeff 0 ^ a' *
        (∏ σ, ((w371438 x (w644929 σ) ((Polynomial.derivative (w335294 false)).comp
          (w114471 false))).coeff 0 *
            (w371438 x (w644929 σ) (w132028 false)).coeff 0) ^ (g * a)) *
        (∏ σ, (lam σ).coeff 0) ^ (w546809 (𝒞 := 𝒞) g e a).toNat) ^ p ≠ 0 := by
    refine pow_ne_zero _ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn₂) ?_) ?_)
    · exact Finset.prod_ne_zero_iff.mpr fun σ _ => pow_ne_zero _ (mul_ne_zero (hDs σ) (w391614 σ))
    · exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun σ _ => hμ σ)
  apply mul_right_cancel₀ w213756
  linear_combination (-((x (v485645 1)).coeff 0 ^ p * (x (den true)).coeff 0 ^ (p * a') *
      (x (den false)).coeff 0 ^ (p * a'))) * w036682 -
    ((x (den false)).coeff 0 ^ (p * a') * ∏ σ, w521261 g a b a₀ false P x (w644929 σ)) * w618899

public theorem w873714 : w760198 := by
  intro 𝒞 d₀ d' g e b a a' a₀ α p _ hab P hP R R' hR hR' S _ _ x w317217 hunit
  let φ : S →ₐ[w080701.w702044 p] AlgebraicClosure S :=
    IsScalarTower.toAlgHom (w080701.w702044 p) S (AlgebraicClosure S)
  have hφ : Function.Injective φ := φ.toRingHom.injective
  have key := w272044 (w797455 w490255) hab hP hR
    hR' (AlgebraicClosure S)
    (fun l => WittVector.map (φ : S →+* AlgebraicClosure S) (x l))
    (fun i => by rw [w848813, w317217 i, map_zero])
    (by rw [w848813, WittVector.map_coeff]; exact hunit.map φ)
  rw [w883220, w883220] at key
  exact hφ key

end w439130.w611278

module
public import P.M72827
public import P.M21600
public import P.M35192
public import P.M63911

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial Filter Topology

variable {g : ℕ}

open Classical in
private def w093441 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : w935068 g M}
    (f : w748910 M τ b → ℂ) : (Fin g → ℂ) → ℂ :=
  fun w => if h : w ∈ w748910 M τ b then f ⟨w, h⟩ else 0

private theorem w080696 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : w137641 τ)
    (b : w935068 g M) {f : w748910 M τ b → ℂ} (hf : f ∈ w558961 M τ b) :
    ∃ (N : ℕ) (F : (Fin g → ℂ) → ℂ), AnalyticOnNhd ℂ F Set.univ ∧
      ∀ z : w748910 M τ b, w304546 M τ z b ^ N * f z = F z := by
  have hθ := w459582 g M τ hτ b
  unfold w558961 at hf
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨c, rfl⟩ := hy
    refine ⟨1, fun z => w304546 M τ z c, w459582 g M τ hτ c, fun z => ?_⟩
    have hz : w304546 M τ z b ≠ 0 := z.2
    simp only [w225383, pow_one]
    exact mul_div_cancel₀ _ hz
  | algebraMap r =>
    exact ⟨0, fun _ => r, analyticOnNhd_const, fun z => by simp⟩
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨N₁, F₁, hF₁, e₁⟩ := h₁
    obtain ⟨N₂, F₂, hF₂, e₂⟩ := h₂
    refine ⟨N₁ + N₂, fun z => w304546 M τ z b ^ N₂ * F₁ z +
      w304546 M τ z b ^ N₁ * F₂ z, ((hθ.pow N₂).mul hF₁).add ((hθ.pow N₁).mul hF₂),
      fun z => ?_⟩
    simp only [Pi.add_apply]
    rw [← e₁ z, ← e₂ z]
    ring
  | mul f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨N₁, F₁, hF₁, e₁⟩ := h₁
    obtain ⟨N₂, F₂, hF₂, e₂⟩ := h₂
    refine ⟨N₁ + N₂, fun z => F₁ z * F₂ z, hF₁.mul hF₂, fun z => ?_⟩
    simp only [Pi.mul_apply]
    rw [← e₁ z, ← e₂ z]
    ring

private theorem w638717 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : w137641 τ)
    (b : w935068 g M) (z₀ : w748910 M τ b) : IsDomain (w558961 M τ b) := by
  have hθ := w459582 g M τ hτ b
  have : Nontrivial (w558961 M τ b) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have := congrArg (fun f : w558961 M τ b => (f : w748910 M τ b → ℂ) z₀) h
    simp at this
  have : NoZeroDivisors (w558961 M τ b) := by
    refine ⟨fun {f₁ f₂} h12 => ?_⟩
    by_contra w713276
    push Not at w713276
    obtain ⟨h1, h2⟩ := w713276
    obtain ⟨y, hy⟩ : ∃ y : w748910 M τ b, (f₂ : w748910 M τ b → ℂ) y ≠ 0 := by
      by_contra w264725
      push Not at w264725
      exact h2 (Subtype.ext (funext w264725))
    obtain ⟨N, F, hF, w772004⟩ := w080696 M τ hτ b f₁.2
    obtain ⟨N', G, hG, w659517⟩ := w080696 M τ hτ b f₂.2
    have w728137 : ∀ w, w304546 M τ w b * F w * G w = 0 := by
      intro w
      by_cases hw : w304546 M τ w b = 0
      · simp [hw]
      · have hfh : (f₁ : w748910 M τ b → ℂ) ⟨w, hw⟩ * (f₂ : w748910 M τ b → ℂ) ⟨w, hw⟩
            = 0 := by
          have := congrArg
            (fun k : w558961 M τ b => (k : w748910 M τ b → ℂ) ⟨w, hw⟩) h12
          simpa using this
        have e1 := w772004 ⟨w, hw⟩
        have e2 := w659517 ⟨w, hw⟩
        simp only at e1 e2
        rw [← e1, ← e2]
        calc _ = w304546 M τ w b * w304546 M τ w b ^ N * w304546 M τ w b ^ N' *
              ((f₁ : w748910 M τ b → ℂ) ⟨w, hw⟩ * (f₂ : w748910 M τ b → ℂ) ⟨w, hw⟩) := by
              ring
          _ = 0 := by rw [hfh, mul_zero]
    have w312585 : G y ≠ 0 := by
      rw [← w659517 y]
      exact mul_ne_zero (pow_ne_zero _ y.2) hy
    have w752278 : ∀ᶠ w in 𝓝 (y : Fin g → ℂ), G w ≠ 0 :=
      (hG y (Set.mem_univ _)).continuousAt.eventually_ne w312585
    have w579418 : (fun w => w304546 M τ w b * F w) =ᶠ[𝓝 (y : Fin g → ℂ)] 0 := by
      filter_upwards [w752278] with w hw
      exact (mul_eq_zero.mp (w728137 w)).resolve_right hw
    have w264725 := (hθ.mul hF).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) w579418
    apply h1
    apply Subtype.ext
    funext z
    have hz : w304546 M τ z b ≠ 0 := z.2
    have h0 := w264725 (Set.mem_univ (z : Fin g → ℂ))
    simp only [Pi.zero_apply] at h0
    have w164261 : F z = 0 := (mul_eq_zero.mp h0).resolve_left hz
    have e := w772004 z
    rw [w164261] at e
    simpa using (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hz)
  exact NoZeroDivisors.to_isDomain _

private theorem w839903 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : w137641 τ)
    (b : w935068 g M) : IsOpen (w748910 M τ b) :=
  isOpen_ne_fun (f := fun z => w304546 M τ z b) (g := fun _ => (0 : ℂ))
    (continuousOn_univ.mp (w459582 g M τ hτ b).continuousOn) continuous_const

private theorem w266893 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : w935068 g M}
    (f : w748910 M τ b → ℂ) (z : w748910 M τ b) : w093441 f z = f z := by
  simp [w093441, z.2]

private theorem w641446 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : w935068 g M}
    (f f' : w748910 M τ b → ℂ) : w093441 (f + f') = w093441 f + w093441 f' := by
  funext w
  simp only [w093441, Pi.add_apply]
  split_ifs <;> simp

private theorem w042529 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : w935068 g M}
    (f f' : w748910 M τ b → ℂ) : w093441 (f * f') = w093441 f * w093441 f' := by
  funext w
  simp only [w093441, Pi.mul_apply]
  split_ifs <;> simp

private theorem w010568 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : w935068 g M}
    (r : ℂ) (f : w748910 M τ b → ℂ) : w093441 (r • f) = r • w093441 f := by
  funext w
  simp only [w093441, Pi.smul_apply]
  split_ifs <;> simp

private theorem w605496 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    {b : w935068 g M} (f : w748910 M τ b → ℂ) (F : (Fin g → ℂ) → ℂ)
    (hF : ∀ w (hw : w ∈ w748910 M τ b), f ⟨w, hw⟩ = F w) {z : Fin g → ℂ}
    (hz : z ∈ w748910 M τ b) : w093441 f =ᶠ[𝓝 z] F := by
  filter_upwards [(w839903 M τ hτ b).mem_nhds hz] with w hw
  simp [w093441, hw, hF w hw]

private theorem w917054 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    {b : w935068 g M} {f : w748910 M τ b → ℂ} (hf : f ∈ w558961 M τ b)
    {z : Fin g → ℂ} (hz : z ∈ w748910 M τ b) : AnalyticAt ℂ (w093441 f) z := by
  unfold w558961 at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨c, rfl⟩ := hf
    have hA : AnalyticAt ℂ (fun w => w304546 M τ w c / w304546 M τ w b) z :=
      ((w459582 g M τ hτ c) z (Set.mem_univ z)).div
        ((w459582 g M τ hτ b) z (Set.mem_univ z)) hz
    exact hA.congr (w605496 hτ _ _ (fun w hw => rfl) hz).symm
  | algebraMap r =>
    exact (analyticAt_const (v := r)).congr
      (w605496 hτ _ _ (fun w hw => by simp) hz).symm
  | add f f' _ _ hf hf' => rw [w641446]; exact hf.add hf'
  | mul f f' _ _ hf hf' => rw [w042529]; exact hf.mul hf'

private def w952145 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {b : w935068 g M}
    (k : Fin g) (f : w748910 M τ b → ℂ) : w748910 M τ b → ℂ :=
  fun z => fderiv ℂ (w093441 f) z (Pi.single k 1)

private theorem w438004 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {b : w935068 g M} (P : MvPolynomial (w935068 g M) ℂ) (z : w748910 M τ b) :
    aeval (w225383 M τ b) P z =
      eval (fun a => w304546 M τ z a / w304546 M τ z b) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, w225383]

private theorem w111023 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    {b : w935068 g M}
    (hP : ∀ (c : w935068 g M) (k : Fin g), ∃ P : MvPolynomial (w935068 g M) ℂ,
      ∀ z, w304546 M τ z b ≠ 0 →
        fderiv ℂ (fun w => w304546 M τ w c / w304546 M τ w b) z (Pi.single k 1) =
          eval (fun a => w304546 M τ z a / w304546 M τ z b) P)
    (k : Fin g) {f : w748910 M τ b → ℂ} (hf : f ∈ w558961 M τ b) :
    w952145 k f ∈ w558961 M τ b := by
  unfold w558961 at hf ⊢
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨c, rfl⟩ := hf
    obtain ⟨P, hPc⟩ := hP c k
    have h : w952145 k (w225383 M τ b c) = aeval (w225383 M τ b) P := by
      funext z
      rw [w952145, (w605496 hτ _
        (fun w => w304546 M τ w c / w304546 M τ w b) (fun w hw => rfl) z.2).fderiv_eq,
        hPc z z.2, w438004]
    rw [h, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  | algebraMap r =>
    have h : w952145 k (algebraMap ℂ (w748910 M τ b → ℂ) r) = 0 := by
      funext z
      rw [w952145, (w605496 hτ _ (fun _ => r) (fun w hw => by simp)
        z.2).fderiv_eq]
      simp
    rw [h]
    exact zero_mem _
  | add f f' hf hf' w679092 w981842 =>
    have h : w952145 k (f + f') = w952145 k f + w952145 k f' := by
      funext z
      simp only [w952145, Pi.add_apply, w641446]
      rw [fderiv_add (w917054 hτ hf z.2).differentiableAt
        (w917054 hτ hf' z.2).differentiableAt]
      rfl
    rw [h]
    exact add_mem w679092 w981842
  | mul f f' hf hf' w679092 w981842 =>
    have h : w952145 k (f * f') = f * w952145 k f' + f' * w952145 k f := by
      funext z
      simp only [w952145, Pi.add_apply, Pi.mul_apply, w042529]
      rw [fderiv_mul (w917054 hτ hf z.2).differentiableAt
        (w917054 hτ hf' z.2).differentiableAt]
      simp [w266893]
    rw [h]
    exact add_mem (mul_mem hf w981842) (mul_mem hf' w679092)

private def w397390 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : w137641 τ)
    (b : w935068 g M)
    (hP : ∀ (c : w935068 g M) (k : Fin g), ∃ P : MvPolynomial (w935068 g M) ℂ,
      ∀ z, w304546 M τ z b ≠ 0 →
        fderiv ℂ (fun w => w304546 M τ w c / w304546 M τ w b) z (Pi.single k 1) =
          eval (fun a => w304546 M τ z a / w304546 M τ z b) P)
    (k : Fin g) : Derivation ℂ (w558961 M τ b) (w558961 M τ b) :=
  Derivation.mk'
    { toFun := fun f => ⟨w952145 k f, w111023 hτ hP k f.2⟩
      map_add' := fun f f' => by
        ext z
        change fderiv ℂ (w093441 (f + f' : w748910 M τ b → ℂ)) z (Pi.single k 1) = _
        rw [w641446, fderiv_add (w917054 hτ f.2 z.2).differentiableAt
          (w917054 hτ f'.2 z.2).differentiableAt]
        rfl
      map_smul' := fun r f => by
        ext z
        change fderiv ℂ (w093441 (r • f : w748910 M τ b → ℂ)) z (Pi.single k 1) = _
        rw [w010568,
          fderiv_const_smul (w917054 hτ f.2 z.2).differentiableAt]
        rfl }
    fun f f' => by
      ext z
      change fderiv ℂ (w093441 (f * f' : w748910 M τ b → ℂ)) z (Pi.single k 1) = _
      rw [w042529, fderiv_mul (w917054 hτ f.2 z.2).differentiableAt
        (w917054 hτ f'.2 z.2).differentiableAt]
      simp [w266893, w952145]

private theorem w442378 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : w137641 τ)
    (b : w935068 g M)
    (hP : ∀ (c : w935068 g M) (k : Fin g), ∃ P : MvPolynomial (w935068 g M) ℂ,
      ∀ z, w304546 M τ z b ≠ 0 →
        fderiv ℂ (fun w => w304546 M τ w c / w304546 M τ w b) z (Pi.single k 1) =
          eval (fun a => w304546 M τ z a / w304546 M τ z b) P)
    (k : Fin g) (c : w935068 g M) (z : w748910 M τ b) :
    ((w397390 M τ hτ b hP k
      ⟨w225383 M τ b c, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : w558961 M τ b) :
        w748910 M τ b → ℂ) z =
      fderiv ℂ (fun w => w304546 M τ w c / w304546 M τ w b) z (Pi.single k 1) := by
  change fderiv ℂ (w093441 (w225383 M τ b c)) z (Pi.single k 1) = _
  rw [(w605496 hτ _
    (fun w => w304546 M τ w c / w304546 M τ w b) (fun w hw => rfl) z.2).fderiv_eq]

private theorem w623443 {n : Type*} (c : n → ℂ) (P : MvPolynomial n ℂ) :
    P - C (eval c P) ∈ Ideal.span (Set.range fun j => (X j - C (c j) : MvPolynomial n ℂ)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    have h : P + Q - C (eval c (P + Q)) = (P - C (eval c P)) + (Q - C (eval c Q)) := by
      simp only [map_add]; ring
    rw [h]
    exact add_mem hP hQ
  | mul_X P j hP =>
    have hX : (X j - C (c j) : MvPolynomial n ℂ) ∈
        Ideal.span (Set.range fun j => (X j - C (c j) : MvPolynomial n ℂ)) :=
      Ideal.subset_span ⟨j, rfl⟩
    have h : P * X j - C (eval c (P * X j)) =
        P * (X j - C (c j)) + C (c j) * (P - C (eval c P)) := by
      simp only [eval_X, map_mul]; ring
    rw [h]
    exact add_mem (Ideal.mul_mem_left _ _ hX) (Ideal.mul_mem_left _ _ hP)

private theorem w895000 {C : Type*} [CommRing C] [Algebra ℂ C] {n : Type*}
    (p : Ideal C) [p.IsPrime] (x : n → C) (c : n → ℂ)
    (hxc : ∀ j, x j - algebraMap ℂ C (c j) ∈ p) (u : C) (hu : u ∉ p)
    (het : (MvPolynomial.aeval (fun i ↦ algebraMap C (Localization.Away u) (x i)) :
        MvPolynomial n ℂ →ₐ[ℂ] Localization.Away u).toRingHom.Etale) :
    IsLocalRing.maximalIdeal (Localization.AtPrime p) =
      Ideal.span (Set.range fun j =>
        algebraMap C (Localization.AtPrime p) (x j - algebraMap ℂ C (c j))) := by
  classical
  let w085608 : MvPolynomial n ℂ →+* C := (MvPolynomial.aeval x).toRingHom
  have w029106 : ∀ j, w085608 (X j - MvPolynomial.C (c j)) = x j - algebraMap ℂ C (c j) := by
    intro j; simp [w085608]
  set J : Ideal (MvPolynomial n ℂ) :=
    Ideal.span (Set.range fun j => (X j - MvPolynomial.C (c j) : MvPolynomial n ℂ)) with w513829
  have w941490 : J ≤ p.comap w085608 := Ideal.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    change w085608 _ ∈ p
    rw [w029106]; exact hxc j)
  have w768266 : p.comap w085608 = J := by
    refine le_antisymm (fun P hP => ?_) w941490
    have h1 := w623443 c P
    have h2 : MvPolynomial.C (eval c P) ∈ p.comap w085608 := by
      have := sub_mem hP (w941490 h1); simpa using this
    have h3 : eval c P = 0 := by
      by_contra w713276
      apply (inferInstance : p.IsPrime).ne_top
      have h4 : w085608 (MvPolynomial.C (eval c P)) ∈ p := h2
      rw [show w085608 (MvPolynomial.C (eval c P)) = algebraMap ℂ C (eval c P) by simp [w085608]]
        at h4
      exact Ideal.eq_top_of_isUnit_mem _ h4 ((IsUnit.mk0 _ w713276).map _)
    simpa [h3] using h1
  let L := Localization.Away u
  let S := Localization.AtPrime p
  have hle : Submonoid.powers u ≤ p.primeCompl := Submonoid.powers_le.mpr hu
  let : Algebra L S :=
    IsLocalization.localizationAlgebraOfSubmonoidLe L S (Submonoid.powers u) p.primeCompl hle
  have : IsScalarTower C L S :=
    IsLocalization.localization_isScalarTower_of_submonoid_le L S _ _ hle
  have : IsLocalization ((p.primeCompl).map (algebraMap C L)) S :=
    IsLocalization.isLocalization_of_submonoid_le L S _ _ hle
  let fL : MvPolynomial n ℂ →+* L :=
    (MvPolynomial.aeval (fun i ↦ algebraMap C L (x i)) : MvPolynomial n ℂ →ₐ[ℂ] L).toRingHom
  let : Algebra (MvPolynomial n ℂ) L := fL.toAlgebra
  have : Algebra.Etale (MvPolynomial n ℂ) L := het
  let : Algebra (MvPolynomial n ℂ) S := ((algebraMap L S).comp fL).toAlgebra
  have : IsScalarTower (MvPolynomial n ℂ) L S := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FormallyUnramified L S :=
    Algebra.FormallyUnramified.of_isLocalization ((p.primeCompl).map (algebraMap C L))
  have : Algebra.FormallyUnramified (MvPolynomial n ℂ) S :=
    Algebra.FormallyUnramified.comp _ L _
  have : Algebra.EssFiniteType L S :=
    Algebra.EssFiniteType.of_isLocalization _ ((p.primeCompl).map (algebraMap C L))
  have : Algebra.EssFiniteType (MvPolynomial n ℂ) S := Algebra.EssFiniteType.comp _ L _
  have w296595 : algebraMap (MvPolynomial n ℂ) S = (algebraMap C S).comp w085608 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change algebraMap L S (fL (MvPolynomial.C a)) = algebraMap C S (w085608 (MvPolynomial.C a))
      simp only [fL, w085608, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      rw [IsScalarTower.algebraMap_apply ℂ C L, ← IsScalarTower.algebraMap_apply C L S]
    · intro i
      change algebraMap L S (fL (X i)) = algebraMap C S (w085608 (X i))
      simp only [fL, w085608, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      rw [← IsScalarTower.algebraMap_apply C L S]
  have : (p.comap w085608).IsPrime := Ideal.comap_isPrime w085608 p
  let w987681 := Localization.AtPrime (p.comap w085608)
  let φ : w987681 →+* S := Localization.localRingHom (p.comap w085608) p w085608 rfl
  let : Algebra w987681 S := φ.toAlgebra
  have : IsLocalHom (algebraMap w987681 S) := Localization.isLocalHom_localRingHom (p.comap w085608) p w085608 rfl
  have : IsScalarTower (MvPolynomial n ℂ) w987681 S := IsScalarTower.of_algebraMap_eq (fun P => by
    change algebraMap _ S P = φ (algebraMap _ w987681 P)
    rw [Localization.localRingHom_to_map, w296595]; rfl)
  have : Algebra.FormallyUnramified w987681 S :=
    Algebra.FormallyUnramified.of_restrictScalars (MvPolynomial n ℂ) w987681 S
  have : Algebra.EssFiniteType w987681 S := Algebra.EssFiniteType.of_comp (MvPolynomial n ℂ) w987681 S
  have hmax := Algebra.FormallyUnramified.map_maximalIdeal (R := w987681) (S := S)
  change IsLocalRing.maximalIdeal S = _
  rw [← hmax, ← IsLocalization.AtPrime.map_eq_maximalIdeal (p.comap w085608) w987681, Ideal.map_map,
    ← IsScalarTower.algebraMap_eq, w768266, w513829, Ideal.map_span, ← Set.range_comp]
  refine congrArg Ideal.span (congrArg Set.range (funext fun j => ?_))
  simp only [Function.comp_apply, w296595, RingHom.comp_apply, w029106]
  rfl

private theorem w407062 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : w137641 τ)
    (b : w935068 g M)
    (hP : ∀ (c : w935068 g M) (k : Fin g), ∃ P : MvPolynomial (w935068 g M) ℂ,
      ∀ z, w304546 M τ z b ≠ 0 →
        fderiv ℂ (fun w => w304546 M τ w c / w304546 M τ w b) z (Pi.single k 1) =
          eval (fun a => w304546 M τ z a / w304546 M τ z b) P)
    (w592256 : Algebra.trdeg ℂ (w558961 M τ b) ≤ Fintype.card (Fin g))
    (z₀ : w748910 M τ b) (I : Fin g → w935068 g M)
    (w513829 : w856286 M τ b I z₀ ≠ 0) : w789195 M τ b z₀ I := by
  classical
  have := w638717 M τ hτ b z₀
  let φ : w558961 M τ b →ₐ[ℂ] FractionRing (w558961 M τ b) :=
    IsScalarTower.toAlgHom ℂ _ _
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  let D := w397390 M τ hτ b hP
  let x : Fin g → w558961 M τ b := fun j =>
    ⟨w225383 M τ b (I j), Algebra.subset_adjoin ⟨I j, rfl⟩⟩
  let t : w558961 M τ b := (Matrix.of fun a j => D a (x j)).det
  let ev : w558961 M τ b →+* ℂ :=
    (Pi.evalRingHom (fun _ : w748910 M τ b => ℂ) z₀).comp (w558961 M τ b).val.toRingHom
  have w846707 : ev t = w856286 M τ b I z₀ := by
    rw [RingHom.map_det, w856286, ← Matrix.det_transpose]
    congr 1
    ext j k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply]
    exact w442378 M τ hτ b hP k (I j) z₀
  have ht : t ≠ 0 := fun h => w513829 (by rw [← w846707, h, map_zero])
  let d : Fin g → Derivation ℂ (FractionRing (w558961 M τ b))
      (FractionRing (w558961 M τ b)) :=
    fun a => w439130.w056416.Derivation.w675239 (D a)
  have hd : ∀ a y, d a (φ y) = φ (D a y) := fun a y =>
    w439130.w056416.Derivation.w369206 (D a) y
  let s : Set (w558961 M τ b) := Subtype.val ⁻¹' Set.range (w225383 M τ b)
  have hfin : s.Finite := (Set.finite_range _).preimage Subtype.val_injective.injOn
  have hgen : Algebra.adjoin ℂ s = ⊤ := Algebra.adjoin_adjoin_coe_preimage
  have hφt : φ t ≠ 0 := fun h => ht (hφ (by rw [h, map_zero]))
  have w905221 : ∀ y, φ y ∈ Algebra.adjoin ℂ (insert (φ t)⁻¹ (φ '' s)) := by
    intro y
    refine Algebra.adjoin_mono (Set.subset_insert _ _) ?_
    rw [← AlgHom.map_adjoin, hgen]
    exact ⟨y, Algebra.mem_top, rfl⟩
  have w557112 : (φ t)⁻¹ * (Matrix.of fun a j => d a (φ (x j))).det = 1 := by
    have : (Matrix.of fun a j => d a (φ (x j))) =
        (φ : w558961 M τ b →+* FractionRing (w558961 M τ b)).mapMatrix
          (Matrix.of fun a j => D a (x j)) := by
      ext a j
      simp [hd]
    rw [this, ← RingHom.map_det]
    exact inv_mul_cancel₀ hφt
  obtain ⟨a, ha, het⟩ := w729997.w649133 (K := ℂ) φ hφ s hfin
    hgen t (φ t)⁻¹ (mul_inv_cancel₀ hφt) x d (φ t)⁻¹
    (Algebra.subset_adjoin (Set.mem_insert _ _)) w557112 (fun y _ a => by rw [hd]; exact w905221 _) w592256
  refine w895000 (w093732 M τ b z₀) x
    (fun j => w225383 M τ b (I j) z₀) (fun j => ?_) _ ?_ het
  · change ev _ = 0
    simp [ev, x]
  · change ev _ ≠ 0
    rw [map_mul, w846707]
    simpa [ev] using mul_ne_zero ha w513829

theorem w512487 : w643512 := by
  intro w188932 w351038 g
  obtain ⟨M₁, hM₁, hD⟩ := w188932 g
  obtain ⟨M₂, hM₂, hT⟩ := w351038 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hdvd τ hτ b z₀ I w513829 => ?_⟩
  exact w407062 M τ hτ b (hD M hM (dvd_trans (dvd_mul_right _ _) hdvd) τ hτ b)
    (hT M hM (dvd_trans (dvd_mul_left _ _) hdvd) τ hτ b) z₀ I w513829

end w439130.w611278

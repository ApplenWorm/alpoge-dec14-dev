module
public import P.M49949

public section

noncomputable section

namespace w439130.w611278

open Matrix Complex Filter Topology

section Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def w998563 (F : Option ι → (ι → ℂ) → ℂ) :
    Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun s t => t.elim (F s 0) fun p =>
    fderiv ℂ (F s) 0 (Pi.single p 1) / (2 * Real.pi * I)

private def w172443 (Φ : (ι → ℂ) → ι → ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun q p => q.elim (p.elim 1 fun _ => 0) fun q =>
    p.elim 0 fun p => fderiv ℂ Φ 0 (Pi.single p 1) q

private def w779693 (S : (ι → ℂ) → ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun q p => q.elim (p.elim (S 0) fun p => fderiv ℂ S 0 (Pi.single p 1) /
    (2 * Real.pi * I)) fun q => p.elim 0 fun p => if q = p then S 0 else 0

private lemma w900711 (v : ι → ℂ) : v = ∑ q, v q • (Pi.single q 1 : ι → ℂ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma w293464 {G : Option ι → (ι → ℂ) → ℂ} {Φ : (ι → ℂ) → ι → ℂ}
    (w120671 : Φ 0 = 0) (hΦ : DifferentiableAt ℂ Φ 0) (hG : ∀ s, DifferentiableAt ℂ (G s) 0) :
    w998563 G * w172443 Φ = w998563 fun s => G s ∘ Φ := by
  ext s t
  cases t with
  | none => simp [w998563, w172443, Matrix.mul_apply, Fintype.sum_option, w120671]
  | some p =>
    have w590061 : DifferentiableAt ℂ (G s) (Φ 0) := by rw [w120671]; exact hG s
    simp only [w998563, w172443, Matrix.mul_apply, Fintype.sum_option,
      Matrix.of_apply, Option.elim_none, Option.elim_some, mul_zero, zero_add,
      fderiv_comp 0 w590061 hΦ, ContinuousLinearMap.comp_apply, w120671]
    conv_rhs => rw [w900711 (fderiv ℂ Φ 0 (Pi.single p 1))]
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, smul_eq_mul]
    ring

private lemma w988535 {F : Option ι → (ι → ℂ) → ℂ} {S : (ι → ℂ) → ℂ}
    (κ : Option ι → ℂ) (hF : ∀ s, DifferentiableAt ℂ (F s) 0) (hS : DifferentiableAt ℂ S 0) :
    w998563 (fun s t => S t * κ s * F s t) =
      diagonal κ * (w998563 F * w779693 S) := by
  ext s t
  rw [diagonal_mul]
  cases t with
  | none =>
    simp [w998563, w779693, Matrix.mul_apply, Fintype.sum_option]
    ring
  | some p =>
    have hd : HasFDerivAt (fun t => S t * κ s * F s t)
        ((S 0 * κ s) • fderiv ℂ (F s) 0 + F s 0 • κ s • fderiv ℂ S 0) 0 :=
      (hS.hasFDerivAt.mul_const (κ s)).mul (hF s).hasFDerivAt
    simp only [w998563, w779693, Matrix.mul_apply, Fintype.sum_option,
      Matrix.of_apply, Option.elim_none, Option.elim_some, hd.fderiv,
      _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

private lemma w884565 (S : (ι → ℂ) → ℂ) :
    (w779693 S).det = S 0 ^ Fintype.card ι * S 0 := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ι)]
  have w031928 : reindex (Equiv.optionEquivSumPUnit.{0} ι) (Equiv.optionEquivSumPUnit.{0} ι)
      (w779693 S) = fromBlocks (diagonal fun _ => S 0) 0
        (Matrix.of fun (_ : Unit) p => fderiv ℂ S 0 (Pi.single p 1) / (2 * Real.pi * I))
        (Matrix.of fun (_ : Unit) (_ : Unit) => S 0) := by
    ext (i | i) (j | j) <;> simp [w779693, diagonal_apply]
  rw [w031928, det_fromBlocks_zero₁₂, det_diagonal, det_unique]
  simp

private lemma w317277 {F G : Option ι → (ι → ℂ) → ℂ}
    {Φ : (ι → ℂ) → ι → ℂ} {S : (ι → ℂ) → ℂ} (κ : Option ι → ℂ) (w120671 : Φ 0 = 0)
    (hΦ : DifferentiableAt ℂ Φ 0) (hG : ∀ s, DifferentiableAt ℂ (G s) 0)
    (hF : ∀ s, DifferentiableAt ℂ (F s) 0) (hS : DifferentiableAt ℂ S 0)
    (heq : ∀ s, (fun t => G s (Φ t)) =ᶠ[𝓝 0] fun t => S t * κ s * F s t) :
    (w998563 G).det * (w172443 Φ).det =
      (∏ s, κ s) * (w998563 F).det * (S 0 ^ Fintype.card ι * S 0) := by
  have w963259 : w998563 (fun s => G s ∘ Φ) =
      w998563 (fun s t => S t * κ s * F s t) := by
    ext s t
    cases t with
    | none => simp [w998563, (heq s).eq_of_nhds]
    | some p =>
      have := (heq s).fderiv_eq (𝕜 := ℂ)
      simp only [w998563, Matrix.of_apply, Option.elim_some]
      rw [show (G s ∘ Φ) = fun t => G s (Φ t) from rfl, this]
  rw [← det_mul, w293464 w120671 hΦ hG, w963259, w988535 κ hF hS,
    det_mul, det_mul, det_diagonal, w884565, mul_assoc]

end Algebra

variable {g : ℕ}

private lemma w190758 (τ : Matrix (Fin g) (Fin g) ℂ) : w730529 τ 0 = τ := by
  simp [w730529]

private lemma w385497 (σ : Matrix (Fin g) (Fin g) ℂ) (p : w574215 g)
    (t : ℂ) : w730529 σ (t • Pi.single p 1) = σ + t • w629181 p := by
  simp [w730529, Pi.single_apply, ite_smul, Finset.sum_ite_eq']

private lemma w759734 {M : ℕ} {σ : Matrix (Fin g) (Fin g) ℂ}
    {c : w935068 g M} (p : w574215 g)
    (hd : DifferentiableAt ℂ (fun t => w667951 M (w730529 σ t) c) 0) :
    w424508 M σ c p = fderiv ℂ (fun t => w667951 M (w730529 σ t) c) 0
      (Pi.single p 1) / (2 * Real.pi * I) := by
  unfold w424508
  have w990265 : (fun t : ℂ => w667951 M (σ + t • w629181 p) c) =
      (fun t => w667951 M (w730529 σ t) c) ∘
        fun t : ℂ => t • (Pi.single p 1 : w574215 g → ℂ) := by
    funext t
    simp [w385497]
  have w706694 : HasDerivAt (fun t : ℂ => t • (Pi.single p 1 : w574215 g → ℂ))
      (Pi.single p 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p 1 : w574215 g → ℂ)
  rw [w990265, (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) w706694 (by simp)).deriv]

private lemma w029374 {M : ℕ} (σ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M)
    (hd : ∀ s, DifferentiableAt ℂ (fun t => w667951 M (w730529 σ t) (f s)) 0) :
    w593078 M σ f =
      (w998563 fun s t => w667951 M (w730529 σ t) (f s)).det := by
  unfold w593078
  congr 1
  ext s t
  cases t with
  | none => simp [w998563, w190758]
  | some p => simp [w998563, w759734 p (hd s)]


private def w749691 (X : Matrix (Fin g) (Fin g) ℂ) : w574215 g → ℂ :=
  fun p => if p.1.1 = p.1.2 then X p.1.1 p.1.2 / 2 else X p.1.1 p.1.2

private lemma w446978 (p : w574215 g) (i j : Fin g) :
    w629181 p i j =
      (if p.1.1 = i ∧ p.1.2 = j then 1 else 0) + (if p.1.2 = i ∧ p.1.1 = j then 1 else 0) := by
  simp [w629181, Matrix.single_apply]

private lemma w117165 (σ X : Matrix (Fin g) (Fin g) ℂ) (hX : X.IsSymm) :
    w730529 σ (w749691 X) = σ + X := by
  ext i j
  simp only [w730529, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    w446978, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
  congr 1
  have hsub : ∀ p q : w574215 g, p.1.1 = q.1.1 → p.1.2 = q.1.2 → p = q :=
    fun p q h1 h2 => Subtype.ext (Prod.ext h1 h2)
  rcases lt_trichotomy i j with h | rfl | h
  · have h0 : ∀ p : w574215 g, (if p.1.2 = i ∧ p.1.1 = j then w749691 X p else 0) = 0 := by
      intro p
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      have hp := p.2
      rw [h1, h2] at hp
      exact absurd hp (not_le.2 h)
    rw [Finset.sum_eq_single ⟨(i, j), h.le⟩, Finset.sum_eq_zero fun p _ => h0 p]
    · simp [w749691, h.ne]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, j), h.le⟩ h1 h2) hp
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩, Finset.sum_eq_single (f := fun p : w574215 g =>
      if p.1.2 = i ∧ p.1.1 = i then w749691 X p else 0) ⟨(i, i), le_rfl⟩]
    · simp [w749691]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, i), le_rfl⟩ h2 h1) hp
    · simp
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, i), le_rfl⟩ h1 h2) hp
    · simp
  · have h0 : ∀ p : w574215 g, (if p.1.1 = i ∧ p.1.2 = j then w749691 X p else 0) = 0 := by
      intro p
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      have hp := p.2
      rw [h1, h2] at hp
      exact absurd hp (not_le.2 h)
    rw [Finset.sum_eq_zero fun p _ => h0 p, Finset.sum_eq_single ⟨(j, i), h.le⟩]
    · simp [w749691, h.ne, hX.apply i j]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(j, i), h.le⟩ h2 h1) hp
    · simp

section Entries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}

private lemma w924878 {P Q : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x)
    (hQ : ∀ i j, DifferentiableAt ℂ (fun t => Q t i j) x) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => (P t * Q t) i j) x := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (hP i k).mul (hQ k j)

private lemma w582937 {P : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x) :
    DifferentiableAt ℂ (fun t => (P t).det) x := by
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ =>
    (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i t => P t (σ i) i)
      fun i _ => (hP (σ i) i).hasFDerivAt).differentiableAt.const_mul _

private lemma w308878 {P : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x) (h0 : (P x).det ≠ 0) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => (P t)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine ((w582937 hP).inv h0).mul (w582937 fun k l => ?_)
  by_cases hk : k = j
  · simp [Matrix.updateRow_apply, hk]
  · simpa [Matrix.updateRow_apply, hk] using hP k l

private lemma w232616 {P : E → Matrix (Fin g) (Fin g) ℂ}
    (K L : Matrix (Fin g) (Fin g) ℂ) (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x)
    (i j : Fin g) : DifferentiableAt ℂ (fun t => (K * P t + L) i j) x := by
  simp only [Matrix.add_apply]
  exact (w924878 (P := fun _ => K) (fun _ _ => differentiableAt_const _) hP i
    j).add_const (L i j)

end Entries

private lemma w592786 (τ : Matrix (Fin g) (Fin g) ℂ)
    (t₀ : w574215 g → ℂ) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => w730529 τ t i j) t₀ := by
  simp only [w730529, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact (differentiableAt_const _).add
    (DifferentiableAt.fun_sum fun p _ => (differentiableAt_apply p t₀).mul_const _)

private lemma w860319
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (h0 : (w072645 γ τ).det ≠ 0) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => w078386 γ (w730529 τ t) i j) 0 := by
  have hC := w592786 τ (0 : w574215 g → ℂ)
  unfold w078386 w067932 w072645
  refine w924878 (w232616 _ _ hC)
    (w308878 (w232616 _ _ hC) ?_) i j
  simpa [w190758, w072645] using h0

private def w860001 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (t : w574215 g → ℂ) : w574215 g → ℂ :=
  w749691 (w078386 γ (w730529 τ t) - w078386 γ τ)

private lemma w120611 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : w860001 γ τ 0 = 0 := by
  ext p
  simp [w860001, w749691, w190758]

private lemma w337801 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (h0 : (w072645 γ τ).det ≠ 0) :
    DifferentiableAt ℂ (w860001 γ τ) 0 := by
  refine differentiableAt_pi.2 fun p => ?_
  have hE := w860319 γ τ h0 p.1.1 p.1.2
  by_cases hp : p.1.1 = p.1.2
  · simp only [w860001, w749691, hp, ↓reduceIte, Matrix.sub_apply] at hE ⊢
    simp only [div_eq_mul_inv]
    exact (hE.sub_const _).mul_const _
  · simp only [w860001, w749691, hp, ↓reduceIte, Matrix.sub_apply]
    exact hE.sub_const _

private lemma w705059 (hS : w555604) {M : ℕ}
    {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : w137641 σ) (c : w935068 g M) :
    DifferentiableAt ℂ (fun t => w667951 M (w730529 σ t) c) 0 := by
  obtain ⟨ε, hε, -, hd⟩ := hS g M σ hσ
  exact ((hd c).contDiffAt (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero

theorem w806382 : w245309 := by
  intro w301784 w851231 w627014 g M hM γ hγ τ hτ ⟨f, hf⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨f, by rwa [Subsingleton.elim (w078386 γ τ) τ]⟩
  obtain ⟨π, ζ, hζ, -, hθ⟩ := w851231 g M hM γ hγ
  have w931902 : 0 < M := ((f none).1 ⟨0, hg⟩).pos
  have w396909 : ∀ c, ζ c ≠ 0 := fun c h => by
    have := hζ c
    rw [h, zero_pow (by positivity)] at this
    exact zero_ne_one this
  have w965683 : ∀ τ', w137641 τ' → ∃ s : ℂ, s ≠ 0 ∧ ∀ c,
      w667951 M (w078386 γ τ') (π c) = s * ζ c * w667951 M τ' c := by
    intro τ' hτ'
    obtain ⟨s, A, N, hs, -, h⟩ := hθ τ' hτ'
    exact ⟨s, hs, fun c => by simpa [w667951] using h 0 c⟩
  obtain ⟨hden, w278049, -⟩ := w301784 g γ hγ τ hτ
  obtain ⟨ε, hε, w930476, -⟩ := w627014 g M τ hτ
  set Φ := w860001 γ τ with w149044
  set F : Option (w574215 g) → (w574215 g → ℂ) → ℂ :=
    fun s t => w667951 M (w730529 τ t) (f s) with w517647
  set G : Option (w574215 g) → (w574215 g → ℂ) → ℂ :=
    fun s u => w667951 M (w730529 (w078386 γ τ) u) ((π ∘ f) s) with w281082
  have hF : ∀ s, DifferentiableAt ℂ (F s) 0 :=
    fun s => w705059 w627014 hτ (f s)
  have hG : ∀ s, DifferentiableAt ℂ (G s) 0 :=
    fun s => w705059 w627014 w278049 (π (f s))
  have w120671 : Φ 0 = 0 := w120611 γ τ
  have hΦ : DifferentiableAt ℂ Φ 0 := w337801 γ τ hden.ne_zero
  have w752278 : ∀ᶠ t in 𝓝 (0 : w574215 g → ℂ), w137641 (w730529 τ t) :=
    Metric.eventually_nhds_iff.2 ⟨ε, hε, fun t ht => w930476 t (by simpa using ht)⟩
  have w003287 : ∀ᶠ t in 𝓝 (0 : w574215 g → ℂ),
      w730529 (w078386 γ τ) (Φ t) = w078386 γ (w730529 τ t) := by
    filter_upwards [w752278] with t ht
    rw [w149044, w860001, w117165 _ _
      (((w301784 g γ hγ _ ht).2.1.1).sub w278049.1), add_sub_cancel]
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, w667951 M τ (f s₀) ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (det_eq_zero_of_column_eq_zero none fun s => by simp [h s])
  have hF0 : F s₀ 0 ≠ 0 := by simpa [w517647, w190758] using hs₀
  have w094276 : ∀ᶠ t in 𝓝 (0 : w574215 g → ℂ), F s₀ t ≠ 0 :=
    (hF s₀).continuousAt.eventually_ne hF0
  set S : (w574215 g → ℂ) → ℂ := fun t => G s₀ (Φ t) * (ζ (f s₀) * F s₀ t)⁻¹ with w677583
  have w590061 : DifferentiableAt ℂ (G s₀) (Φ 0) := by rw [w120671]; exact hG s₀
  have hS : DifferentiableAt ℂ S 0 := by
    show DifferentiableAt ℂ (fun t => G s₀ (Φ t) * (ζ (f s₀) * F s₀ t)⁻¹) 0
    exact (DifferentiableAt.comp (x := 0) w590061 hΦ).mul
      (((hF s₀).const_mul _).inv (mul_ne_zero (w396909 _) hF0))
  have heq : ∀ s, (fun t => G s (Φ t)) =ᶠ[𝓝 0] fun t => S t * ζ (f s) * F s t := by
    intro s
    filter_upwards [w752278, w003287, w094276] with t ht hc w713276
    obtain ⟨σ, -, hσ⟩ := w965683 _ ht
    simp only [w281082, w677583, w517647, hc, Function.comp_apply, hσ] at w713276 ⊢
    field_simp [w396909 (f s₀)]
  have hS0 : S 0 ≠ 0 := by
    obtain ⟨σ, w732630, hσ⟩ := w965683 τ hτ
    simp only [w677583, w281082, w517647, w120671, w190758, Function.comp_apply, hσ] at hF0 ⊢
    simp [w732630, w396909 (f s₀), hF0]
  have key := w317277 (fun s => ζ (f s)) w120671 hΦ hG hF hS heq
  refine ⟨π ∘ f, fun h => ?_⟩
  rw [w029374 _ _ hG] at h
  rw [← w029374 _ _ hF] at key
  rw [h, zero_mul] at key
  refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s _ => w396909 _) hf)
    (mul_ne_zero (pow_ne_zero _ hS0) hS0) key.symm

end w439130.w611278

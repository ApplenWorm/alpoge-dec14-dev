module

public import P.M78757

noncomputable section

namespace w439130.w611278

open Matrix MvPolynomial Filter Topology

private def w215939 {g : ℕ} (M : ℕ) (s : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    w935068 g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => s * w667951 M τ c) (fun f => s ^ w277345 g * w593078 M τ f)

private lemma w817215 {g : ℕ} (p : w574215 g) (a b : Fin g) :
    w629181 p a b =
      (if p.1.1 = a ∧ p.1.2 = b then 1 else 0) + (if p.1.2 = a ∧ p.1.1 = b then 1 else 0) := by
  simp [w629181, Matrix.single_apply]

private lemma w461291 {g : ℕ} {X : Matrix (Fin g) (Fin g) ℂ}
    (hX : X.IsSymm) : ∃ t : w574215 g → ℂ, ∑ q, t q • w629181 q = X := by
  refine ⟨fun q => if q.1.1 = q.1.2 then X q.1.1 q.1.1 / 2 else X q.1.1 q.1.2, ?_⟩
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, w817215]
  rcases le_or_gt a b with hab | hab
  · rw [Fintype.sum_eq_single (⟨(a, b), hab⟩ : w574215 g)]
    · by_cases h : a = b
      · subst h; simp; ring
      · simp [h, Ne.symm h]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      have h2 : ¬ (d = a ∧ c = b) := by
        rintro ⟨rfl, rfl⟩
        exact hq (Subtype.ext (Prod.ext (le_antisymm hcd hab) (le_antisymm hab hcd)))
      simp [h1, h2]
  · rw [Fintype.sum_eq_single (⟨(b, a), hab.le⟩ : w574215 g)]
    · simp [hab.ne, hab.ne', hX.apply a b]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := by
        rintro ⟨rfl, rfl⟩
        exact absurd hcd (not_le.2 hab)
      have h2 : ¬ (d = a ∧ c = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      simp [h1, h2]

private lemma w869520 (g : ℕ) : w137641 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul _, ?_⟩
  have e : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e]
  exact PosDef.one

private lemma w799068 {g : ℕ} {A B : Matrix (Fin g) (Fin g) ℂ} (hA : w137641 A)
    (hB : w137641 B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    w137641 (a • A + b • B) := by
  refine ⟨(hA.1.smul a).add (hB.1.smul b), ?_⟩
  have e : (a • A + b • B).map Complex.im = a • A.map Complex.im + b • B.map Complex.im := by
    ext i j
    simp
  rw [e]
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simpa using hB.2
  · exact (hA.2.smul ha').add_posSemidef (hB.2.posSemidef.smul hb)

private lemma w160521 {g M : ℕ} (hθ : w555604) (hW : w436434)
    {τ₀ D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) {z₀ : ℂ} (hz₀ : w137641 (τ₀ + z₀ • D)) :
    (∀ᶠ z in 𝓝 z₀, w137641 (τ₀ + z • D)) ∧
    (∀ c : w935068 g M,
      DifferentiableAt ℂ (fun z => w667951 M (τ₀ + z • D) c) z₀) ∧
    ∀ f : Frame g M, DifferentiableAt ℂ (fun z => w593078 M (τ₀ + z • D) f) z₀ := by
  obtain ⟨t, ht⟩ := w461291 hD
  set σ := τ₀ + z₀ • D with hσ
  have w706694 : ∀ z : ℂ, τ₀ + z • D = w730529 σ ((z - z₀) • t) := by
    intro z
    have e : ∑ p, ((z - z₀) • t) p • w629181 p = (z - z₀) • D := by
      rw [← ht, Finset.smul_sum]
      simp [mul_smul]
    rw [w730529, hσ, e, sub_smul]
    abel
  have hdiff : Differentiable ℂ fun z : ℂ => (z - z₀) • t := by fun_prop
  have h0 : (z₀ - z₀) • t = 0 := by simp
  obtain ⟨ε, hε, hS, hC⟩ := hθ g M σ hz₀
  obtain ⟨ε', hε', -, hF⟩ := hW g M σ hz₀
  refine ⟨?_, fun c => ?_, fun f => ?_⟩
  · have hball : ∀ᶠ z in 𝓝 z₀, (z - z₀) • t ∈ Metric.ball (0 : w574215 g → ℂ) ε :=
      hdiff.continuous.continuousAt.preimage_mem_nhds (by rw [h0]; exact Metric.ball_mem_nhds 0 hε)
    filter_upwards [hball] with z hz
    rw [w706694]
    exact hS _ (by simpa using hz)
  · have hd : DifferentiableAt ℂ (fun u => w667951 M (w730529 σ u) c)
        ((z₀ - z₀) • t) := by
      rw [h0]
      exact ((hC c).differentiableOn one_ne_zero).differentiableAt (Metric.ball_mem_nhds 0 hε)
    have e : (fun z => w667951 M (τ₀ + z • D) c) =
        (fun u => w667951 M (w730529 σ u) c) ∘ fun z : ℂ => (z - z₀) • t := by
      funext z
      simp only [Function.comp_apply, w706694 z]
    rw [e]
    exact hd.comp z₀ (hdiff z₀)
  · have hd : DifferentiableAt ℂ (fun u => w593078 M (w730529 σ u) f)
        ((z₀ - z₀) • t) := by
      rw [h0]
      exact ((hF f).differentiableOn one_ne_zero).differentiableAt (Metric.ball_mem_nhds 0 hε')
    have e : (fun z => w593078 M (τ₀ + z • D) f) =
        (fun u => w593078 M (w730529 σ u) f) ∘ fun z : ℂ => (z - z₀) • t := by
      funext z
      simp only [Function.comp_apply, w706694 z]
    rw [e]
    exact hd.comp z₀ (hdiff z₀)

private lemma w334431 {ι : Type*} {x : ℂ → ι → ℂ} {z₀ : ℂ}
    (hx : ∀ i, DifferentiableAt ℂ (fun z => x z i) z₀) (P : MvPolynomial ι ℂ) :
    DifferentiableAt ℂ (fun z => aeval (x z) P) z₀ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul (hx n)

private lemma w871230 {g M : ℕ} (hθ : w555604) (hW : w436434)
    {P Q : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ}
    (hPQ : ∀ x ∈ w537183 g M, aeval x (P * Q) = 0) {τ₀ τ₁ : Matrix (Fin g) (Fin g) ℂ}
    (w242663 : w137641 τ₀) (hτ₁ : w137641 τ₁) {s₀ : ℂ} (s₁ : ℂ)
    (hP : aeval (w215939 M s₀ τ₀) P ≠ 0) : aeval (w215939 M s₁ τ₁) Q = 0 := by
  set D := τ₁ - τ₀ with w134855
  have hD : D.IsSymm := hτ₁.1.sub w242663.1
  set Ω : Set ℂ := {z | w137641 (τ₀ + z • D)} with w976298
  have hopen : IsOpen Ω := isOpen_iff_mem_nhds.2 fun z hz => (w160521 (M := M) hθ hW hD hz).1
  have hconv : Convex ℝ Ω := by
    intro z hz w hw a b ha hb hab
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    have e : τ₀ + (a • z + b • w) • D = a • (τ₀ + z • D) + b • (τ₀ + w • D) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      linear_combination (-τ₀ i j) * hab'
    show w137641 _
    rw [e]
    exact w799068 hz hw ha hb hab
  have w990265 : ∀ R : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ,
      DifferentiableOn ℂ
        (fun z => aeval (w215939 M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) R) Ω := by
    intro R z hz
    obtain ⟨-, hc, hf⟩ := w160521 (M := M) hθ hW hD hz
    have hs : DifferentiableAt ℂ (fun z : ℂ => s₀ + z * (s₁ - s₀)) z := by fun_prop
    refine (w334431 (fun i => ?_) R).differentiableWithinAt
    rcases i with c | f
    · exact hs.mul (hc c)
    · exact (hs.pow _).mul (hf f)
  set w568150 := fun z => aeval (w215939 M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) P
  set w268104 := fun z => aeval (w215939 M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) Q
  have h0 : (0 : ℂ) ∈ Ω := by simpa [w976298] using w242663
  have h1 : (1 : ℂ) ∈ Ω := by simpa [w976298, w134855] using hτ₁
  have w728137 : ∀ z ∈ Ω, w568150 z * w268104 z = 0 := by
    intro z hz
    have := hPQ (w215939 M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) ⟨_, hz, _, rfl⟩
    simpa [w568150, w268104, w215939] using this
  have hP0 : w568150 0 ≠ 0 := by simpa [w568150] using hP
  have w774940 : ∀ᶠ z in 𝓝 (0 : ℂ), w568150 z ≠ 0 :=
    ((w990265 P).differentiableAt (hopen.mem_nhds h0)).continuousAt.eventually_ne hP0
  have w927599 : w268104 =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [w774940, hopen.mem_nhds h0] with z hz w646642
    exact (mul_eq_zero.1 (w728137 z w646642)).resolve_left hz
  have w579418 := ((w990265 Q).analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hconv.isPreconnected h0 w927599 h1
  simpa [w268104, w134855] using w579418

public theorem w913917 : w149920 := by
  intro hθ hW g M
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ) ∈ w351290 g M := by
      rw [htop]
      exact Submodule.mem_top
    rw [w351290, mem_vanishingIdeal_iff] at h1
    have := h1 _ ⟨_, w869520 g, 0, rfl⟩
    simp at this
  · intro P Q hPQ
    rw [or_iff_not_imp_left]
    intro hP
    simp only [w351290, mem_vanishingIdeal_iff] at hPQ hP ⊢
    push Not at hP
    obtain ⟨_, ⟨τ₀, w242663, s₀, rfl⟩, hx₀⟩ := hP
    rintro _ ⟨τ₁, hτ₁, s₁, rfl⟩
    exact w871230 hθ hW hPQ w242663 hτ₁ s₁ hx₀

end w439130.w611278

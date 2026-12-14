module
public import P.M49949

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private theorem w862454 (D : Matrix (Fin g) (Fin g) ℂ) (hD : D.IsSymm) :
    ∃ v : w574215 g → ℂ, ∑ p, v p • w629181 p = D := by
  refine ⟨fun p => if p.1.1 = p.1.2 then D p.1.1 p.1.2 / 2 else D p.1.1 p.1.2, ?_⟩
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : w574215 g)]
  · rcases lt_trichotomy a b with h | rfl | h
    · simp [w629181, min_eq_left h.le, max_eq_right h.le, h.ne, h.ne']
    · simp only [w629181, min_self, max_self, ite_true, Matrix.smul_apply,
        Matrix.add_apply, single_apply, and_self, smul_eq_mul]
      ring
    · simp [w629181, min_eq_right h.le, max_eq_left h.le, h.ne, h.ne', hD.apply b a]
  · rintro ⟨⟨i, j⟩, hij⟩ - hp
    have h1 : ¬(i = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩
      exact hp (Subtype.ext (by simp [min_eq_left hij, max_eq_right hij]))
    have h2 : ¬(j = a ∧ i = b) := by
      rintro ⟨rfl, rfl⟩
      exact hp (Subtype.ext (by simp [min_eq_right hij, max_eq_left hij]))
    simp [w629181, h1, h2]
  · simp

private theorem w175879 {A B : Matrix (Fin g) (Fin g) ℂ} (hA : w137641 A)
    (hB : w137641 B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    w137641 ((a : ℂ) • A + (b : ℂ) • B) := by
  unfold w137641 at *
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, w347809⟩ := hB
  refine ⟨(hA1.smul _).add (hB1.smul _), ?_⟩
  have w428092 : ((a : ℂ) • A + (b : ℂ) • B).map Complex.im =
      a • A.map Complex.im + b • B.map Complex.im := by
    ext i j
    simp
  rw [w428092]
  rcases ha.lt_or_eq with ha' | rfl
  · exact (hA2.smul ha').add_posSemidef (w347809.posSemidef.smul hb)
  · have hb' : b = 1 := by linarith
    subst hb'
    simpa using w347809

private theorem w741932 (τ₀ D : Matrix (Fin g) (Fin g) ℂ) :
    Convex ℝ {z : ℂ | w137641 (τ₀ + z • D)} := by
  intro x hx y hy a b ha hb hab
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have key : τ₀ + (a • x + b • y) • D = (a : ℂ) • (τ₀ + x • D) + (b : ℂ) • (τ₀ + y • D) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    linear_combination (-(τ₀ i j)) * hab'
  rw [Set.mem_ofPred_eq, key]
  exact w175879 hx hy ha hb hab

private theorem w869520 : w137641 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨isSymm_one.smul I, ?_⟩
  have h : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  rw [h]
  exact PosDef.one

private theorem w668569 (hS : w555604) (M : ℕ)
    {τ₀ D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) {z₀ : ℂ} (hz₀ : w137641 (τ₀ + z₀ • D)) :
    (∀ᶠ z in 𝓝 z₀, w137641 (τ₀ + z • D)) ∧
      ∀ c : w935068 g M,
        DifferentiableAt ℂ (fun z => w667951 M (τ₀ + z • D) c) z₀ := by
  obtain ⟨v, w573381⟩ := w862454 D hD
  obtain ⟨ε, hε, hball, hC⟩ := hS g M _ hz₀
  have w706694 : ∀ z : ℂ, τ₀ + z • D = w730529 (τ₀ + z₀ • D) ((z - z₀) • v) := by
    intro z
    have hsum : ∑ p, ((z - z₀) • v) p • w629181 p = (z - z₀) • D := by
      rw [← w573381, Finset.smul_sum]
      simp [smul_smul]
    unfold w730529
    rw [hsum, sub_smul]
    abel
  have hdl : Differentiable ℂ fun z : ℂ => (z - z₀) • v := by fun_prop
  have hmem : ∀ᶠ z in 𝓝 z₀, (z - z₀) • v ∈ Metric.ball (0 : w574215 g → ℂ) ε := by
    refine hdl.continuous.continuousAt.eventually_mem ?_
    simpa using Metric.ball_mem_nhds (0 : w574215 g → ℂ) hε
  refine ⟨hmem.mono fun z hz => ?_, fun c => ?_⟩
  · rw [w706694 z]
    exact hball _ (mem_ball_zero_iff.mp hz)
  · have hd : DifferentiableAt ℂ (fun t => w667951 M (w730529 (τ₀ + z₀ • D) t) c)
        ((z₀ - z₀) • v) := by
      rw [sub_self, zero_smul]
      exact ((hC c).contDiffAt (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero
    have heq : (fun z => w667951 M (τ₀ + z • D) c) =
        (fun t => w667951 M (w730529 (τ₀ + z₀ • D) t) c) ∘ fun z => (z - z₀) • v := by
      funext z
      simp only [Function.comp_apply, ← w706694 z]
    rw [heq]
    exact hd.comp z₀ (hdl z₀)

private theorem w312705 {ι : Type*} (F : ℂ → ι → ℂ) {z₀ : ℂ}
    (hF : ∀ i, DifferentiableAt ℂ (fun z => F z i) z₀) (P : MvPolynomial ι ℂ) :
    DifferentiableAt ℂ (fun z => aeval (F z) P) z₀ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    fun_prop
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    fun_prop

theorem w198763 : w493798 := by
  intro hS g M
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (w935068 g M) ℂ) ∈ w405514 g M := by
      rw [htop]
      exact Submodule.mem_top
    have hmem : w453003 M (I • (1 : Matrix (Fin g) (Fin g) ℂ)) ∈ w479845 g M :=
      ⟨_, w869520, 1, by simp⟩
    have := (mem_vanishingIdeal_iff.mp h1) _ hmem
    simp at this
  · intro P Q hPQ
    rw [or_iff_not_imp_left]
    intro hP
    unfold w405514 at hP hPQ ⊢
    rw [mem_vanishingIdeal_iff] at hP hPQ ⊢
    push Not at hP
    obtain ⟨x₀, ⟨τ₀, w242663, s₀, rfl⟩, hx₀⟩ := hP
    rintro x ⟨τ₁, hτ₁, s₁, rfl⟩
    set D := τ₁ - τ₀ with w134855
    have hD : D.IsSymm := hτ₁.1.sub w242663.1
    set Ω : Set ℂ := {z : ℂ | w137641 (τ₀ + z • D)} with w976298
    let F : ℂ → w935068 g M → ℂ := fun z c =>
      (s₀ + z * (s₁ - s₀)) * w667951 M (τ₀ + z • D) c
    have w022859 : ∀ z ∈ Ω, F z ∈ w479845 g M := fun z hz =>
      ⟨τ₀ + z • D, hz, s₀ + z * (s₁ - s₀), by funext c; simp [F, w453003]⟩
    have w995398 : ∀ z ∈ Ω, ∀ c, DifferentiableAt ℂ (fun w => F w c) z := by
      intro z hz c
      exact ((differentiableAt_const s₀).add (differentiableAt_id.mul_const _)).mul
        ((w668569 hS M hD hz).2 c)
    have hopen : IsOpen Ω := isOpen_iff_mem_nhds.mpr fun z hz => (w668569 hS M hD hz).1
    have h0 : (0 : ℂ) ∈ Ω := by simpa [w976298] using w242663
    have h1 : (1 : ℂ) ∈ Ω := by simpa [w976298, w134855] using hτ₁
    have hF0 : F 0 = s₀ • w453003 M τ₀ := by funext c; simp [F, w453003]
    have w203289 : F 1 = s₁ • w453003 M τ₁ := by funext c; simp [F, w453003, w134855]
    have w579418 : ∀ z ∈ Ω, aeval (F z) P * aeval (F z) Q = 0 := by
      intro z hz
      have h := hPQ (F z) (w022859 z hz)
      rwa [map_mul] at h
    have hfne : ∀ᶠ z in 𝓝 (0 : ℂ), aeval (F z) P ≠ 0 :=
      (w312705 F (w995398 0 h0) P).continuousAt.eventually_ne (by rwa [hF0])
    have w000881 : (fun z => aeval (F z) Q) =ᶠ[𝓝 0] 0 := by
      filter_upwards [hopen.mem_nhds h0, hfne] with z hz hfz
      exact (mul_eq_zero.mp (w579418 z hz)).resolve_left hfz
    have hdiff : DifferentiableOn ℂ (fun z => aeval (F z) Q) Ω := fun z hz =>
      (w312705 F (w995398 z hz) Q).differentiableWithinAt
    have w264725 := (hdiff.analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (w741932 τ₀ D).isPreconnected h0 w000881
    simpa [w203289] using w264725 h1

end w439130.w611278

import P.M49405

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} {Ω : Type} [Field Ω] [Algebra w340002 Ω]

omit [NumberField K] in
private lemma w959969 (ι : K →+* w340002) (w775528 : w569116 Ω) (a : 𝓞 K) :
    w775528.d ((((algebraMap w340002 Ω).comp ι).comp (algebraMap (𝓞 K) K)) a) = 0 := by
  simp only [RingHom.comp_apply]
  exact w775528.d.map_algebraMap _

omit [NumberField K] in
private lemma w885335 (ι : K →+* w340002) (w775528 : w569116 Ω) (p : (𝓞 K)[X]) :
    w775528.d (eval₂RingHom (((algebraMap w340002 Ω).comp ι).comp (algebraMap (𝓞 K) K)) w775528.t p) =
      eval₂RingHom (((algebraMap w340002 Ω).comp ι).comp (algebraMap (𝓞 K) K)) w775528.t (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, derivative_add, map_add, hp, hq]
  | monomial n a =>
    rw [derivative_monomial]
    simp only [coe_eval₂RingHom, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, w775528.w503969,
      w959969, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]
    ring

omit [NumberField K] in
private lemma w281275 (P Q : (𝓞 K)[X][X]) : w629126 (P + Q) = w629126 P + w629126 Q := by
  unfold w629126
  exact sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [derivative_add])

omit [NumberField K] in
private lemma w644500 (n : ℕ) (p : (𝓞 K)[X]) : w629126 (monomial n p) =
    monomial n (derivative p) := by
  unfold w629126
  exact sum_monomial_index _ _ (by simp)

omit [NumberField K] in
private lemma w204494 (ι : K →+* w340002) (w775528 : w569116 Ω) (y : Ω) (P : (𝓞 K)[X][X]) :
    w775528.d (v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y P) =
        v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y (w629126 P) +
      v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y (derivative P) * w775528.d y := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [v080867, eval₂_add, map_add, w281275] at hP hQ ⊢
    rw [hP, hQ]; ring
  | monomial n p =>
    rw [w644500, derivative_monomial]
    simp only [v080867, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, w885335,
      smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

private lemma w227051 (M : v827334 K δ Λ) (ι : K →+* w340002) (w775528 : w569116 Ω) (y : Ω) :
    v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y (.C M.Δ) ≠ 0 := by
  intro h
  have hinj : Function.Injective (ι.comp (algebraMap (𝓞 K) K)) :=
    ι.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hp : M.Δ.map (ι.comp (algebraMap (𝓞 K) K)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).2 M.ne_zero
  apply hp
  apply transcendental_iff.1 w775528.transcendental
  simpa [v080867, aeval_def, eval₂_map, RingHom.comp_assoc] using h

theorem w942190 (M : v827334 K δ Λ) (ι : K →+* w340002) (w775528 : w569116 Ω) (y : Ω)
    (hM : M.w597018 ι w775528 y)
    (e c k : ℕ) (A : (𝓞 K)[X][X]) :
    (e : Ω) * v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y (.C M.R) *
        w775528.d (v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y A / v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y
            (.C M.Δ) ^ (k + 1)) +
      (c : Ω) * w775528.d (v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y (.C M.R)) *
        (v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y A / v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y
            (.C M.Δ) ^ (k + 1)) =
      v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y (w192772 M e c k A) /
        v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y (.C M.Δ) ^ (k + 2) := by
  classical
  set ev := v080867 ((algebraMap w340002 Ω).comp ι) w775528.t y with w000881
  have hD := w227051 M ι w775528 y
  rw [← w000881] at hD
  have hg : ev M.g = 0 := hM.1
  have h0 : ev (w629126 M.g) + ev (derivative M.g) * w775528.d y = 0 := by
    rw [w000881, ← w204494, hM.1, map_zero]
  obtain ⟨Q, hQ⟩ := M.w096180
  have hB : ev M.B * ev (derivative M.g) = ev (.C M.Δ) := by
    have := congrArg ev hQ
    simp only [w000881, v080867, eval₂_sub, eval₂_mul] at this hg ⊢
    rw [hg, zero_mul, sub_eq_zero] at this
    exact this
  have hdy : ev (.C M.Δ) * w775528.d y = - (ev M.B * ev (w629126 M.g)) := by
    linear_combination ev M.B * h0 - w775528.d y * hB
  have hC : ∀ p : (𝓞 K)[X], w775528.d (ev (.C p)) = ev (.C (derivative p)) := by
    intro p
    rw [w000881, w204494, derivative_C, w629126]
    simp [v080867, sum_C_index]
  have hE : ∀ P, ev P = eval₂RingHom (eval₂RingHom
      (((algebraMap w340002 Ω).comp ι).comp (algebraMap (𝓞 K) K)) w775528.t) y P :=
    fun _ => rfl
  have w208548 : w775528.d y = -(ev M.B * ev (w629126 M.g)) / ev (.C M.Δ) := by
    field_simp
    linear_combination hdy
  have w143579 : w775528.d (ev A) = ev (w629126 A) + ev (derivative A) * w775528.d y := w204494 ι w775528 y A
  rw [hE (w192772 M e c k A)]
  simp only [w192772, map_mul, map_sub, map_add, map_natCast]
  simp only [← hE]
  rw [Derivation.leibniz_div, Derivation.leibniz_pow, hC, hC, w143579, w208548]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  push_cast
  ring

end w403962.w578840

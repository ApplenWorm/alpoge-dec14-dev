import Mathlib
import P.M84265
set_option autoImplicit false

noncomputable section
namespace w810138.w468798
open MvPolynomial

private lemma w310208 {σ : Type*} {P : MvPolynomial σ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (r : ℂ) (x : σ → ℂ) : eval (r • x) P = r ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hd]
  ring

variable {g M : ℕ}

private def w022450 (T : Finset (w529675 g M)) : MvPolynomial (w529675 g M) ℂ := ∏ i ∈ T, X i

private lemma w654568 (T : Finset (w529675 g M)) :
    (w022450 T).IsHomogeneous T.card := by
  have h := IsHomogeneous.prod T (fun i => (X i : MvPolynomial (w529675 g M) ℂ)) (fun _ => 1)
    (fun i _ => isHomogeneous_X ℂ i)
  simpa [w022450] using h

private lemma w141324 (T : Finset (w529675 g M)) (τ : w300491 g) :
    eval (w814753 M τ) (w022450 T) = w344779 M T τ := by
  simp [w022450, w344779, map_prod]

private def w386598 (c₀ : w529675 g M) (T : Finset (w529675 g M)) (K : ℕ) (d : Option (w529675 g M) →₀ ℕ) :
    MvPolynomial (w529675 g M) ℂ :=
  X c₀ ^ (K + 4 ^ g * d none - ∑ c, d (some c)) * w022450 T ^ (K - d none) *
    ∏ c, X c ^ d (some c)

private lemma w756724 (c₀ : w529675 g M) {T : Finset (w529675 g M)} (hT : T.card = 4 ^ g)
    {K : ℕ} {d : Option (w529675 g M) →₀ ℕ} (ha : d none ≤ K) (hb : ∑ c, d (some c) ≤ K) :
    (w386598 c₀ T K d).IsHomogeneous ((4 ^ g + 1) * K) := by
  have h := (((isHomogeneous_X_pow c₀ (K + 4 ^ g * d none - ∑ c, d (some c))).mul
    ((w654568 T).pow (K - d none))).mul
    (IsHomogeneous.prod Finset.univ (fun c => (X c : MvPolynomial (w529675 g M) ℂ) ^ d (some c))
      (fun c => d (some c)) (fun c _ => isHomogeneous_X_pow c _)))
  rw [w386598]
  convert h using 1
  rw [hT, Nat.mul_sub]
  have h1 : 4 ^ g * d none ≤ 4 ^ g * K := Nat.mul_le_mul_left _ ha
  generalize 4 ^ g * d none = u at h1 ⊢
  generalize ∑ c, d (some c) = b at hb ⊢
  generalize 4 ^ g = N at h1 ⊢
  rw [Nat.add_mul, one_mul]
  omega

private lemma w957578 (c₀ : w529675 g M) (T : Finset (w529675 g M)) {K : ℕ}
    {d : Option (w529675 g M) →₀ ℕ} (ha : d none ≤ K) (hb : ∑ c, d (some c) ≤ K) {v : w541248 g}
    (h₀ : w814753 M (sym v) c₀ ≠ 0) (hχ : w344779 M T (sym v) ≠ 0) :
    eval (w814753 M (sym v)) (w386598 c₀ T K d) =
      (w814753 M (sym v) c₀ * w344779 M T (sym v)) ^ K * ∏ j, w598970 M c₀ T v j ^ d j := by
  have hb' : ∑ c, d (some c) ≤ K + 4 ^ g * d none := le_add_right hb
  simp only [w386598, map_mul, map_pow, map_prod, eval_X, w141324,
    Fintype.prod_option, w598970, Option.elim, v455516, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ h₀ hb', pow_sub₀ _ hχ ha]
  rw [pow_add, pow_mul]
  field_simp
  ring

private def w380106 (c₀ : w529675 g M) (T : Finset (w529675 g M)) (f : MvPolynomial (Option (w529675 g M)) ℂ) :
    MvPolynomial (w529675 g M) ℂ :=
  ∑ d ∈ f.support, C (f.coeff d) * w386598 c₀ T f.totalDegree d

private lemma w742857 {f : MvPolynomial (Option (w529675 g M)) ℂ} {d : Option (w529675 g M) →₀ ℕ}
    (hd : d ∈ f.support) : d none ≤ f.totalDegree ∧ ∑ c, d (some c) ≤ f.totalDegree := by
  have h := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option] at h
  omega

private lemma w952516 (c₀ : w529675 g M) {T : Finset (w529675 g M)} (hT : T.card = 4 ^ g)
    (f : MvPolynomial (Option (w529675 g M)) ℂ) :
    (w380106 c₀ T f).IsHomogeneous ((4 ^ g + 1) * f.totalDegree) :=
  IsHomogeneous.sum _ _ _ fun _ hd =>
    (w756724 c₀ hT (w742857 hd).1 (w742857 hd).2).C_mul _

private lemma w482810 (c₀ : w529675 g M) (T : Finset (w529675 g M))
    (f : MvPolynomial (Option (w529675 g M)) ℂ) {v : w541248 g}
    (h₀ : w814753 M (sym v) c₀ ≠ 0) (hχ : w344779 M T (sym v) ≠ 0) :
    eval (w814753 M (sym v)) (w380106 c₀ T f) =
      (w814753 M (sym v) c₀ * w344779 M T (sym v)) ^ f.totalDegree * eval (w598970 M c₀ T v) f := by
  rw [w380106, map_sum, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [map_mul, eval_C, w957578 c₀ T (w742857 hd).1 (w742857 hd).2 h₀ hχ]
  ring

theorem w128026 : w255218 := by
  intro g M c₀ T hT
  refine ⟨fun f => ?_, fun F hF => ?_⟩
  · refine ⟨fun τ => eval (w814753 M τ) (X c₀ * w022450 T * w380106 c₀ T f),
      ⟨_, _, (((isHomogeneous_X ℂ c₀).mul (w654568 T)).mul
        (w952516 c₀ hT f)), fun _ => Set.mem_univ _, rfl⟩, fun v w573381 => ?_⟩
    simp only [map_mul, eval_X, w141324]
    by_cases h : w814753 M (sym v) c₀ ≠ 0 ∧ w344779 M T (sym v) ≠ 0
    · have hv' : v ∈ w131897 M c₀ T := ⟨w573381, h⟩
      rw [w482810 c₀ T f h.1 h.2]
      simp [hv', h.1, h.2]
    · have hv' : v ∉ w131897 M c₀ T := fun hO => h hO.2
      rw [not_and_or, not_not, not_not] at h
      rcases h with h | h <;> simp [h, hv']
  · obtain ⟨k, P, hP, -, rfl⟩ := hF
    refine ⟨rename some P, fun v w573381 => ?_⟩
    have h₀ : w814753 M (sym v) c₀ ≠ 0 := w573381.2.1
    have hx : w598970 M c₀ T v ∘ some = (w814753 M (sym v) c₀)⁻¹ • w814753 M (sym v) := by
      funext c
      simp [w598970, v455516, div_eq_inv_mul]
    rw [eval_rename, hx, w310208 hP]
    simp [h₀]

end w810138.w468798

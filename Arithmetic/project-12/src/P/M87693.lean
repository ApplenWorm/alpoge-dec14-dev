import P.M38354
import P.M85440

noncomputable section

namespace w439130.w242815

open NumberField IsDedekindDomain Height Module w439130.w559789 w439130.w559789.Field w439130.w057554 w439130.w208215

namespace w288016

theorem v526583 {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {n : ℕ}
    {G : MvPolynomial (Fin 4) k} (hG : G.IsHomogeneous n) (c : A) (x : Fin 4 → A) :
    MvPolynomial.aeval (fun i => c * x i) G = c ^ n * MvPolynomial.aeval x G := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = n := by
    rw [hG.degree_eq_sum_deg_support hd]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)).symm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w466053 {k L : Type} [Field k] [Field L] [Algebra k L] (G : MvPolynomial (Fin 4) k)
    (u v : Fin 4 → k) (t : L) (ht : Transcendental k t)
    (h : MvPolynomial.aeval (fun i => t * algebraMap k L (u i) + algebraMap k L (v i)) G = 0)
    (r : k) : MvPolynomial.eval (fun i => r * u i + v i) G = 0 := by
  set p : Polynomial k :=
    MvPolynomial.aeval (fun i => Polynomial.C (u i) * Polynomial.X + Polynomial.C (v i)) G
    with w218842
  have h1 : Polynomial.aeval t p =
      MvPolynomial.aeval (fun i => t * algebraMap k L (u i) + algebraMap k L (v i)) G := by
    rw [w218842, MvPolynomial.comp_aeval_apply]
    refine congrArg (fun f => MvPolynomial.aeval f G) (funext fun i => ?_)
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    ring
  have hp : p = 0 := (transcendental_iff.mp ht) p (h1.trans h)
  have h2 := MvPolynomial.comp_aeval_apply
    (fun i => Polynomial.C (u i) * Polynomial.X + Polynomial.C (v i)) (Polynomial.aeval r) G
  rw [← w218842, hp, map_zero] at h2
  have hf : (fun i => r * u i + v i) =
      fun i => Polynomial.aeval r (Polynomial.C (u i) * Polynomial.X + Polynomial.C (v i)) := by
    funext i
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  rw [← MvPolynomial.aeval_eq_eval, hf, ← h2]

theorem w637529 {k L : Type} [Field k] [Field L] [Algebra k L] (ζ η : k)
    (a : Fin 4 → L) (w248070 : w345138 k a) (h0 : a 0 = ζ • a 1) (h2 : a 2 = η • a 3) :
    Transcendental k (a 1 / a 3) := by
  intro hs
  obtain ⟨i, j, hij⟩ := w248070
  apply hij
  set c : Fin 4 → k := ![ζ, 1, η, 1] with hc
  set b : Fin 4 → L := ![a 1, a 1, a 3, a 3] with hb
  have hab : ∀ i, a i = algebraMap k L (c i) * b i := by
    intro i
    fin_cases i <;> simp [c, b, h0, h2, Algebra.smul_def]
  have hz : ∀ y : L, IsAlgebraic k (y / y) := by
    intro y
    by_cases hy : y = 0
    · simp [hy, isAlgebraic_zero]
    · simp [hy, isAlgebraic_one]
  have w917417 : ∀ i j, IsAlgebraic k (b i / b j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [b] <;>
      first | exact hz _ | exact hs | (rw [← inv_div]; exact hs.inv)
  rw [hab i, hab j, mul_div_mul_comm, ← map_div₀]
  exact (isAlgebraic_algebraMap _).mul (w917417 i j)

end w288016

theorem w288016 : w268449 := by
  intro k L _ _ _ ζ η a w248070 w706694
  obtain ⟨h0, h2⟩ := w706694
  have ht := w439130.w242815.w288016.w637529 ζ η a w248070 h0 h2
  obtain ⟨w350689, w773225⟩ := div_ne_zero_iff.mp ht.ne_zero
  have ht' : Transcendental k (a 3 / a 1) := fun h => ht (by rw [← inv_div]; exact h.inv)
  set u : Fin 4 → k := ![ζ, 1, 0, 0] with hu
  set v : Fin 4 → k := ![0, 0, η, 1] with w573381
  ext x
  simp only [v439092, Set.mem_ofPred_eq, w124057, smul_eq_mul]
  constructor
  · intro hx
    constructor
    · have := hx 1 (MvPolynomial.X 0 - MvPolynomial.C ζ * MvPolynomial.X 1)
        ((MvPolynomial.isHomogeneous_X _ _).sub ((MvPolynomial.isHomogeneous_X _ _).C_mul ζ))
        (by simp [h0, Algebra.smul_def])
      simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C] at this
      exact sub_eq_zero.mp this
    · have := hx 1 (MvPolynomial.X 2 - MvPolynomial.C η * MvPolynomial.X 3)
        ((MvPolynomial.isHomogeneous_X _ _).sub ((MvPolynomial.isHomogeneous_X _ _).C_mul η))
        (by simp [h2, Algebra.smul_def])
      simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C] at this
      exact sub_eq_zero.mp this
  · rintro ⟨hx0, hx2⟩ n G hG w292498
    have e1 : a = fun i => a 3 * ((a 1 / a 3) * algebraMap k L (u i) + algebraMap k L (v i)) := by
      funext i
      fin_cases i <;> simp [u, v, h0, h2, Algebra.smul_def] <;> field_simp
    have e2 : a = fun i => a 1 * ((a 3 / a 1) * algebraMap k L (v i) + algebraMap k L (u i)) := by
      funext i
      fin_cases i <;> simp [u, v, h0, h2, Algebra.smul_def] <;> field_simp
    have w239942 : MvPolynomial.aeval
        (fun i => (a 1 / a 3) * algebraMap k L (u i) + algebraMap k L (v i)) G = 0 := by
      have hG' := w292498
      rw [e1, w439130.w242815.w288016.v526583 hG] at hG'
      exact (mul_eq_zero.mp hG').resolve_left (pow_ne_zero _ w773225)
    have w667311 : MvPolynomial.aeval
        (fun i => (a 3 / a 1) * algebraMap k L (v i) + algebraMap k L (u i)) G = 0 := by
      have hG' := w292498
      rw [e2, w439130.w242815.w288016.v526583 hG] at hG'
      exact (mul_eq_zero.mp hG').resolve_left (pow_ne_zero _ w350689)
    by_cases hx3 : x 3 = 0
    · have ex : x = fun i => x 1 * (0 * v i + u i) := by
        funext i
        fin_cases i <;> simp [u, v, hx0, hx2, hx3, mul_comm]
      rw [ex, ← MvPolynomial.aeval_eq_eval, w439130.w242815.w288016.v526583 hG,
        MvPolynomial.aeval_eq_eval,
        w439130.w242815.w288016.w466053 G v u _ ht' w667311 0, mul_zero]
    · have ex : x = fun i => x 3 * ((x 1 / x 3) * u i + v i) := by
        funext i
        fin_cases i <;> simp [u, v, hx0, hx2] <;> field_simp
      rw [ex, ← MvPolynomial.aeval_eq_eval, w439130.w242815.w288016.v526583 hG,
        MvPolynomial.aeval_eq_eval,
        w439130.w242815.w288016.w466053 G u v _ ht w239942 _, mul_zero]

end w439130.w242815

module

public import P.M89084

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999
open Polynomial IntermediateField

namespace w844582

def v095923 (g f : w260135) : w260135 := v608009 g * derivative f - derivative g * v608009 f

def w374670 (f A₀ A₁ : w260135) : w260135 := A₀ * v095923 A₁ f - A₁ * v095923 A₀ f

abbrev w084059 : ℚ[X] →+* E := (algebraMap w260135 E).comp C

theorem w991419 (G : w260135) (n : ℕ) : (v608009 G).coeff n = derivative (G.coeff n) := by
  classical
  simp only [v608009, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · simp [not_not.mp h]

theorem w317989 (c : ℚ[X]) : v608009 (C c) = C (derivative c) := by
  ext1 n
  rw [w991419, coeff_C, coeff_C]
  split_ifs <;> simp

theorem w005209 {K : Type*} [Field K] [CharZero K] (δ : Derivation ℤ K K) (q : ℚ) :
    δ (q : K) = 0 := by
  have hd : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : (q : K) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  have h2 := congrArg δ h1
  have hn : δ (q.num : K) = 0 := by simp
  have hd' : δ (q.den : K) = 0 := by simp
  rw [δ.leibniz, hn, hd', smul_zero, zero_add, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left hd

def w312160 {K : Type*} [Field K] [CharZero K] (δ : Derivation ℤ K K) : Derivation ℚ K K :=
  Derivation.mk'
    { toFun := δ
      map_add' := δ.map_add
      map_smul' := fun q z => by
        simp only [Rat.smul_def, δ.leibniz, w005209, RingHom.id_apply, smul_eq_mul, mul_zero,
          add_zero] }
    (fun a b => δ.leibniz a b)

theorem w835969 {K : Type} [Field K] {alg : Algebra ℚ K} {m : Module ℚ K}
    (D : @Derivation ℚ K K _ _ _ alg _ m) : ∃ δ : Derivation ℤ K K, ∀ z, δ z = D z :=
  ⟨{  toFun := D
      map_add' := D.map_add
      map_smul' := fun n z => by simp
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }, fun _ => rfl⟩

theorem w147017 {K : Type*} [Field K] [CharZero K] (δ : Derivation ℤ K K)
    {r : K} (hr : IsAlgebraic ℚ r) : δ r = 0 := by
  have hi := hr.isIntegral
  have hs : (minpoly ℚ r).Separable := (minpoly.irreducible hi).separable
  have h := (w312160 δ).map_aeval (minpoly ℚ r) r
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval ℚ r))

theorem w637529 {K : Type} [Field K] [CharZero K] (δ : Derivation ℤ K K) (x ρ : K)
    (f A₀ A₁ : w260135) (a : ℚ) (hf : aevalAeval x ρ f = a)
    (hchain : ∀ g : w260135, δ (aevalAeval x ρ g) =
      aevalAeval x ρ (v608009 g) + aevalAeval x ρ (derivative g) * δ ρ)
    (hW : aevalAeval x ρ (w374670 f A₀ A₁) ≠ 0) :
    Transcendental ℚ (aevalAeval x ρ A₁ / aevalAeval x ρ A₀) := by
  intro halg
  have h0 := w147017 δ halg
  have hfd : aevalAeval x ρ (v608009 f) + aevalAeval x ρ (derivative f) * δ ρ = 0 := by
    rw [← hchain, hf, w005209]
  have w036682 : aevalAeval x ρ A₀ * δ (aevalAeval x ρ A₁) -
      aevalAeval x ρ A₁ * δ (aevalAeval x ρ A₀) = 0 := by
    by_cases w573381 : aevalAeval x ρ A₀ = 0
    · simp [w573381]
    · rw [δ.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 (inv_ne_zero w573381))
  rw [hchain A₁, hchain A₀] at w036682
  apply hW
  simp only [w374670, v095923, map_mul, map_sub]
  linear_combination aevalAeval x ρ (derivative f) * w036682 -
    (aevalAeval x ρ A₀ * aevalAeval x ρ (derivative A₁) -
      aevalAeval x ρ A₁ * aevalAeval x ρ (derivative A₀)) * hfd

theorem w320758 {K : Type} [Field K] [CharZero K] [Algebra E K] (c : ℚ[X]) :
    aeval (algebraMap E K (ι (C X))) c = algebraMap E K (ι (C c)) := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    simp only [ι, map_add]
  | monomial n q =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [ι, map_mul, map_pow, aeval_X, aeval_C]
    congr 1
    exact (eq_ratCast ((algebraMap E K).comp ((algebraMap w260135 E).comp (C.comp C))) q).symm

theorem w362701 {K : Type} [Field K] [CharZero K] [Algebra E K] (ρ : K) (g : w260135) :
    aevalAeval (algebraMap E K (ι (C X))) ρ g = aeval ρ (g.map w084059) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, aeval_C, aeval_X, w320758]
    rfl

theorem v113546 {K : Type} [Field K] [CharZero K] [Algebra E K] [Differential E] [Differential K]
    [DifferentialAlgebra E K]
    (hD : ∀ c : ℚ[X], Differential.deriv (ι (C c)) = ι (C (derivative c))) (ρ : K) (g : w260135) :
    Differential.deriv (aevalAeval (algebraMap E K (ι (C X))) ρ g) =
      aevalAeval (algebraMap E K (ι (C X))) ρ (v608009 g) +
        aevalAeval (algebraMap E K (ι (C X))) ρ (derivative g) * Differential.deriv ρ := by
  have hm : Differential.mapCoeffs (g.map w084059) = (v608009 g).map w084059 := by
    ext1 n
    rw [Differential.coeff_mapCoeffs, coeff_map, coeff_map, w991419]
    exact hD _
  rw [w362701, w362701, w362701, Differential.deriv_aeval_eq, hm, derivative_map]

theorem w310351 (f : w260135) (A : Fin 2 → w260135) (hd : 1 ≤ f.natDegree)
    (hA : LinearIndependent ℚ⟮ι f⟯ (fun i => ι (A i))) (D : Derivation ℚ E E)
    (w105040 : ∀ g, D (ι g) * ι (derivative f) = ι (v608009 g * derivative f - derivative g * v608009 f))
    (w732115 : ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯) : w374670 f (A 0) (A 1) ≠ 0 := by
  intro hW
  have hy : derivative f ≠ 0 := fun h => by
    have := derivative_eq_zero.mp h
    omega
  have hfy : ι (derivative f) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective w260135 E)).mpr hy
  have h0 : ι (A 0) ≠ 0 := hA.ne_zero 0
  have h' : (ι (A 0) * D (ι (A 1)) - ι (A 1) * D (ι (A 0))) * ι (derivative f) = 0 := by
    have h := congrArg ι hW
    have h1 := w105040 (A 0)
    have h2 := w105040 (A 1)
    simp only [w374670, v095923, ι, map_mul, map_sub, map_zero] at h h1 h2 ⊢
    linear_combination algebraMap w260135 E (A 0) * h2 - algebraMap w260135 E (A 1) * h1 + h
  have w573381 := (mul_eq_zero.mp h').resolve_right hfy
  have hD : D (ι (A 1) / ι (A 0)) = 0 := by
    rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, w573381, mul_zero]
  have hk := (w732115 _).mp hD
  have := Fintype.linearIndependent_iff.mp hA ![⟨_, hk⟩, -1] (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul]
    rw [IntermediateField.smul_def]
    simp [div_mul_cancel₀ _ h0])
  simpa using this 1

theorem w938316 (f Q : w260135) (hQ : Q ≠ 0) :
    {a : ℚ | ∃ p : E[X], Irreducible p ∧ p ∣ (f - C (C a)).map w084059 ∧
      p ∣ Q.map w084059}.Finite := by
  classical
  have hinj : Function.Injective w084059 := (IsFractionRing.injective w260135 E).comp C_injective
  have hQ' : Q.map w084059 ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hQ
  refine (((UniqueFactorizationMonoid.factors (Q.map w084059)).toFinset.finite_toSet.biUnion
    (t := fun q => {a : ℚ | q ∣ (f - C (C a)).map w084059}) fun q hq => ?_)).subset ?_
  · refine Set.Subsingleton.finite fun a ha b hb => ?_
    by_contra hab
    have hirr : Irreducible q :=
      UniqueFactorizationMonoid.irreducible_of_factor q (Multiset.mem_toFinset.mp hq)
    have hc : w084059 (C (b - a)) ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (C_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hab)))
    have hdvd : q ∣ C (w084059 (C (b - a))) := by
      have := dvd_sub ha hb
      convert this using 1
      simp only [Polynomial.map_sub, Polynomial.map_C, map_sub]
      ring
    exact hirr.not_isUnit (isUnit_of_dvd_unit hdvd (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)))
  · rintro a ⟨p, hp, hpa, hpQ⟩
    obtain ⟨q, hq, hpq⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hQ' hp hpQ
    exact Set.mem_biUnion (Multiset.mem_toFinset.mpr hq) (hpq.symm.dvd.trans hpa)

theorem w877983 {K : Type} [Field K] [CharZero K] (x ρ : K) (g A : w260135)
    (h : aevalAeval x ρ g = 0) : aevalAeval x ρ (A %ₘ g) = aevalAeval x ρ A := by
  conv_rhs => rw [← modByMonic_add_div A g]
  rw [map_add, map_mul, h, zero_mul, add_zero]

end w844582

open w844582 in
theorem w765727 : w844582 := by
  intro w184031 w273280 _ w512967 f A hm hd hc hA w057948
  obtain ⟨D, -, w105040, w732115⟩ := w184031 f hd hc
  have hW := w310351 f A hd hA D w105040 w732115
  refine ((w273280 f).union ((w512967 f (A 0) hm hd (w057948 0)).union ((w512967 f (A 1) hm hd (w057948 1)).union
    (w938316 f _ hW)))).subset ?_
  intro a ha
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_exists, not_and] at hn
  obtain ⟨hs, h0, h1, hp⟩ := hn
  apply ha
  have hgm : (f - C (C a)).Monic :=
    hm.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp (by omega)))
  have hgd : 0 < ((f - C (C a)).map w084059).natDegree := by
    rw [hgm.natDegree_map, natDegree_sub_C]
    omega
  obtain ⟨p, w527694, hpi, hpd⟩ := exists_monic_irreducible_factor _ (not_isUnit_of_natDegree_pos _ hgd)
  have : Fact (Irreducible p) := ⟨hpi⟩
  have : Fact p.Monic := ⟨w527694⟩
  obtain ⟨δ, hδ⟩ := w835969 D
  let : Differential E := ⟨δ⟩
  have : CharZero (AdjoinRoot p) := charZero_of_injective_algebraMap (algebraMap E _).injective
  have hD : ∀ c : ℚ[X], Differential.deriv (ι (C c)) = ι (C (derivative c)) := by
    intro c
    change δ (ι (C c)) = _
    rw [hδ]
    have hy : derivative f ≠ 0 := fun h => by
      have := derivative_eq_zero.mp h
      omega
    have hfy : ι (derivative f) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective w260135 E)).mpr hy
    have h := w105040 (C c)
    rw [w317989, derivative_C, zero_mul, sub_zero] at h
    simp only [ι, map_mul] at h hfy ⊢
    exact mul_right_cancel₀ hfy h
  have w432456 : ∀ g : w260135, aevalAeval (algebraMap E (AdjoinRoot p) (ι (C X))) (AdjoinRoot.root p) g =
      AdjoinRoot.mk p (g.map w084059) := fun g => by rw [w362701, AdjoinRoot.aeval_eq]
  have hg0 : aevalAeval (algebraMap E (AdjoinRoot p) (ι (C X))) (AdjoinRoot.root p)
      (f - C (C a)) = 0 := by
    rw [w432456, AdjoinRoot.mk_eq_zero]
    exact hpd
  have w741467 : aevalAeval (algebraMap E (AdjoinRoot p) (ι (C X))) (AdjoinRoot.root p) f = a := by
    rw [map_sub, sub_eq_zero, aevalAeval_C, aeval_C] at hg0
    rw [hg0]
    exact eq_ratCast _ a
  refine ⟨hs, _, _, h0, h1, AdjoinRoot p, inferInstance, inferInstance,
    algebraMap E (AdjoinRoot p) (ι (C X)), AdjoinRoot.root p, w741467, ?_⟩
  rw [w877983 _ _ _ _ hg0, w877983 _ _ _ _ hg0]
  refine w637529 Differential.deriv _ _ f (A 0) (A 1) a w741467 (v113546 hD _) ?_
  rw [w432456, Ne, AdjoinRoot.mk_eq_zero]
  exact hp p hpi hpd

end w439130.v648205.w308999

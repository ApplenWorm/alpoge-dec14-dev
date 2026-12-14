import P.M00775

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

private def w415241 (m : ℕ) : v973332 (w158898 1 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

private theorem w482363 {m : ℕ} {v : v973332 (w158898 1 (m + 1))} (h : v.1.2 = 0) : v = w415241 m := by
  obtain ⟨⟨l, j⟩, w573381⟩ := v
  simp only at h
  subst h
  obtain rfl : l = 0 := Subsingleton.elim _ _
  rfl

private theorem w714700 {K : Type} [Field K] (m : ℕ) (g : Polynomial K) (k : ℕ) :
    (Polynomial.aeval (X (w415241 m) : v129527 K (w158898 1 (m + 1))) g).coeff (single (w415241 m) k) = g.coeff k := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Pi.add_apply, Finsupp.coe_add, hf, hg, Polynomial.coeff_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial, coeff_monomial,
      Polynomial.coeff_monomial, mul_one]
    exact if_congr (Finsupp.single_injective _).eq_iff rfl rfl

private theorem w923577 (p : ℕ) [Fact p.Prime] (m k : ℕ) :
    v957260 p 1 (single (w415241 m) k) = k / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [v957260, weight_single, w269440, nsmul_eq_mul, Pi.one_apply, one_mul]
  simp only [w415241, w158898, zero_add, pow_succ]
  field_simp

theorem w200089 : w401401 := by
  intro p _ K _ _ m B θ R hB hθ hR w795580 hind
  set v0 := w415241 m
  set f : Polynomial K := MvPolynomial.aeval (fun _ => Polynomial.X) R with w059655
  have w897961 : Polynomial.aeval (X v0 : v129527 K (w158898 1 (m + 1))) f = R := by
    have := hom_congr_vars (f₁ := ((Polynomial.aeval (X v0 : v129527 K (w158898 1 (m + 1)))).comp
      (MvPolynomial.aeval fun _ => Polynomial.X) : v129527 K (w158898 1 (m + 1)) →ₐ[K] v129527 K (w158898 1 (m + 1))).toRingHom)
      (f₂ := RingHom.id _) (p₁ := R) (p₂ := R) (by ext; simp) (fun i hi _ => ?_) rfl
    · simpa [w059655] using this
    · have hi' : i.1.2 = 0 := (mem_supported.1 hR) hi
      rw [w482363 hi']
      simp [v0]
  by_contra w713276
  have hf : f ≠ 0 := fun h => w713276 (by rw [← w897961, h, map_zero])
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hq : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  have w047192 : (f.natDegree : ℝ) ≤ (p : ℝ) ^ m * (B * θ) := by
    have hmem : single v0 f.natDegree ∈ R.support := by
      rw [MvPolynomial.mem_support_iff, ← w897961, w714700]
      exact Polynomial.leadingCoeff_ne_zero.2 hf
    have := ((mem_restrictSupport_iff _).1 w795580) hmem
    rw [Set.mem_ofPred_eq, w923577, div_le_iff₀ hq] at this
    linarith
  set k : ℕ := ⌊(p : ℝ) ^ m * θ⌋₊ + 1 with w921635
  have hk : (p : ℝ) ^ m * θ < k := by rw [w921635, Nat.cast_add_one]; exact Nat.lt_floor_add_one _
  have hdvd : ∀ i : Fin (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ k ∣ f := by
    intro i
    have hi := hind (fun _ => ((i : ℕ) : ℤ)) fun _ => ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.1 i.2⟩
    rw [w084218, Submodule.mem_comap] at hi
    have w592256 : v159054 _ K (w664217 p K fun _ => ((i : ℕ) : ℤ)) R =
        Polynomial.aeval (X v0 : v129527 K (w158898 1 (m + 1))) (Polynomial.taylor ((i : ℕ) : K) f) := by
      rw [← w897961, ← Polynomial.aeval_algHom_apply, Polynomial.taylor_apply, Polynomial.aeval_comp]
      refine congrArg (Polynomial.aeval · f) ?_
      have hc : (w664217 p K (fun _ : Fin 1 => ((i : ℕ) : ℤ)) 0).coeff 0 = ((i : ℕ) : K) := by
        rw [w664217]
        exact (map_intCast (WittVector.constantCoeff (p := p) (R := K)) _).trans (by push_cast; rfl)
      rw [v159054, ev, aeval_X]
      change ((w300491.map (C : K →+* v129527 K (w158898 1 (m + 1))) (w664217 p K fun _ => ((i : ℕ) : ℤ)) +
        w317477 p (w158898 1 (m + 1)) K : w300491 p (Fin 1) (v129527 K (w158898 1 (m + 1)))) 0).coeff 0 = _
      rw [Pi.add_apply, WittVector.add_coeff_zero, w300491.map, WittVector.map_coeff, hc, Polynomial.aeval_add,
        Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq,
        add_comm (C ((i : ℕ) : K))]
      rfl
    rw [AlgHom.toLinearMap_apply, w592256] at hi
    have hT : Polynomial.taylor ((i : ℕ) : K) f ≠ 0 := mt (Polynomial.taylor_eq_zero _ _).1 hf
    have w098827 : k ≤ f.rootMultiplicity ((i : ℕ) : K) := by
      rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
      have hmem : single v0 (Polynomial.taylor ((i : ℕ) : K) f).natTrailingDegree ∈
          (Polynomial.aeval (X v0 : v129527 K (w158898 1 (m + 1))) (Polynomial.taylor ((i : ℕ) : K) f)).support := by
        rw [MvPolynomial.mem_support_iff, w714700]
        exact mt Polynomial.trailingCoeff_eq_zero.1 hT
      have := ((mem_restrictSupport_iff _).1 hi) hmem
      rw [Set.mem_ofPred_eq, w923577, lt_div_iff₀ hq] at this
      exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 (by linarith))
    exact (pow_dvd_pow _ w098827).trans (Polynomial.pow_rootMultiplicity_dvd f _)
  have w728137 : ∏ i : Fin (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ k ∣ f := by
    refine Fintype.prod_dvd_of_coprime (fun a b hab => ?_) hdvd
    refine IsCoprime.pow (Polynomial.pairwise_coprime_X_sub_C (s := fun i : Fin (B + 1) => ((i : ℕ) : K))
      (fun a b h => ?_) hab)
    have := (CharP.natCast_eq_natCast K p).1 h
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega))
  have hle := Polynomial.natDegree_le_of_dvd w728137 hf
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C _).pow k] at hle
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have hle' : ((B + 1 : ℕ) : ℝ) * k ≤ f.natDegree := by exact_mod_cast hle
  have w098646 : 0 ≤ (p : ℝ) ^ m * θ := by positivity
  push_cast at hle'
  nlinarith

end w439130.w846084

module

public import P.M82919
public import P.M24581
public import P.M35620
public import P.M91662
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

namespace w920300.v335278

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace v481545

theorem w601922 (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (w856676 (L := L) v j).Finite := by
  refine ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.asIdeal).prod
    Set.finite_univ).subset ?_
  rintro ⟨Q, g⟩ ⟨hQ, w715335, -⟩
  exact ⟨⟨hQ, ⟨w715335.symm⟩⟩, Set.mem_univ _⟩

theorem w370557 [IsGalois K L] :
    Algebra.IsInvariant (𝓞 K) (𝓞 L) Gal(L/K) := by
  refine ⟨fun b hb => ?_⟩
  have w779677 := ((IsGalois.tfae (F := K) (E := L)).out 1 2).mp ‹IsGalois K L›
  have hfix : (b : L) ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(L/K)) := by
    rintro ⟨g, -⟩
    exact congrArg ((↑) : 𝓞 L → L) (hb g)
  rw [w779677, IntermediateField.mem_bot] at hfix
  obtain ⟨k, hk⟩ := hfix
  have hki : IsIntegral ℤ k := by
    have hb' : IsIntegral ℤ (b : L) := b.2
    rw [← hk] at hb'
    exact isIntegral_algebraMap_iff.mp hb'
  refine ⟨⟨k, hki⟩, RingOfIntegers.ext ?_⟩
  rw [← hk]
  rfl

theorem w635991 [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (w856676 (L := L) v j).Nonempty := by
  haveI := w370557 (K := K) (L := L)
  haveI := Algebra.IsInvariant.isIntegral (𝓞 K) (𝓞 L) Gal(L/K)
  haveI := v.isMaximal
  obtain ⟨Q, w703124, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) v.asIdeal
    (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp
        (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))]
      exact bot_le)
  haveI := w703124
  have w759951 : Q ≠ ⊥ := by
    rintro rfl
    apply v.ne_bot
    rw [← hQ]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
  haveI : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q w759951
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have hq : Q.under (𝓞 K) = v.asIdeal := hQ
  have w462571 : ∀ (n : ℕ) (y : 𝓞 L), Ideal.Quotient.mk Q ((σ ^ n) • y) =
      Ideal.Quotient.mk Q y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ n) := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      have h := hσ.mk_apply ((σ ^ n) • y)
      rw [hq] at h
      rw [pow_succ', mul_smul]
      change Ideal.Quotient.mk Q (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 L) σ ((σ ^ n) • y)) = _
      rw [h, ih, ← pow_mul, pow_succ, mul_comm]
  refine ⟨(Q, σ ^ j), w703124.isPrime, hQ, fun y => ?_⟩
  rw [← Ideal.Quotient.eq, w462571, map_pow]

theorem w905785 [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    w008144 (fun _ : Gal(L/K) => (1 : ℂ)) v j = 1 := by
  have hfin := w601922 (L := L) v j
  have w713276 := w635991 (L := L) v j
  have hpos : 0 < (w856676 (L := L) v j).ncard := (Set.ncard_pos hfin).mpr w713276
  unfold w008144
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card _ hfin]
  exact div_self (Nat.cast_ne_zero.mpr hpos.ne')

theorem w117794 {N : ℕ} (hN : 2 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun j : ℕ => (N : ℂ) ^ (-(((j : ℂ) + 1) * s)) / ((j : ℂ) + 1))
      (-Complex.log (1 - (N : ℂ) ^ (-s))) := by
  have w595136 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hz : ‖(N : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < N)) (by linarith)
  have h := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log hz)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, div_zero,
    sub_zero] at h
  convert h using 2 with j
  push_cast
  rw [← Complex.cpow_nat_mul]
  push_cast
  ring_nf

end v481545

open v481545

theorem w298242 [IsGalois K L] {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (w258296 (fun _ : Gal(L/K) => (1 : ℂ)) s) = dedekindZeta K s := by
  have hS := w133070 (fun _ : Gal(L/K) => (1 : ℂ)) hs
  have w660186 : ∀ v : HeightOneSpectrum (𝓞 K),
      ∑' j : ℕ, w365565 (fun _ : Gal(L/K) => (1 : ℂ)) s (v, j) =
        -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
    intro v
    refine Eq.trans ?_ (w117794 (w883580.w411799 K v.isPrime v.ne_bot) hs).tsum_eq
    refine tsum_congr fun j => ?_
    simp only [w365565, w905785, one_mul]
  let e : HeightOneSpectrum (𝓞 K) ≃ {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} :=
    { toFun := fun v => ⟨v.asIdeal, v.isPrime, v.ne_bot⟩
      invFun := fun P => ⟨P.1, P.2.1, P.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [w258296, hS.tsum_prod' (fun v => hS.prod_factor v), tsum_congr w660186,
    ← w883580.w346645 K hs,
    ← e.tsum_eq (fun P => -Complex.log (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s)))]
  rfl

end w920300.v335278

module

public import P.M82135
public import P.M51430
public import P.M01440

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999
open Polynomial IntermediateField

namespace v748001

def w157114 {K : Type} [Field K] [CharZero K] (Ψ : K →+* TrivSqZeroExt K K)
    (h : ∀ z, (Ψ z).fst = z) : Derivation ℚ K K :=
  Derivation.mk'
    { toFun := fun z => (Ψ z).snd
      map_add' := fun z w => by simp
      map_smul' := fun q z => by
        have hq : Ψ (q : K) = TrivSqZeroExt.inl (q : K) :=
          RingHom.congr_fun (Subsingleton.elim (Ψ.comp (Rat.castHom K))
            ((TrivSqZeroExt.inlHom K K).comp (Rat.castHom K))) q
        simp [Rat.smul_def, map_mul, hq, TrivSqZeroExt.snd_mul] }
    (fun z w => by
      simp [map_mul, TrivSqZeroExt.snd_mul, h, mul_comm])

theorem w472661 {K : Type} [Field K] [CharZero K] (Ψ : K →+* TrivSqZeroExt K K)
    (h : ∀ z, (Ψ z).fst = z) (z : K) : w157114 Ψ h z = (Ψ z).snd := rfl

theorem w019433 {K : Type} [Field K] [CharZero K] (f : w260135) (a b : ℚ) (hab : a ≠ b) (φ : E →+* K)
    (s : K) (hs : s ^ 3 * φ (ι (f - C (C b))) = φ (ι (f - C (C a))))
    (w477261 : ∀ z : K, ∃ r : E[X], r.degree < 3 ∧ z = r.eval₂ φ s)
    (hind : ∀ r : E[X], r.degree < 3 → r.eval₂ φ s = 0 → r = 0)
    (Ψ : K → K → K →+* TrivSqZeroExt K K) (hΨ : ∀ α β z, (Ψ α β z).fst = z)
    (w539238 : ∀ α β, (Ψ α β (φ (ι (C X)))).snd = α) (w124298 : ∀ α β, (Ψ α β (φ (ι X))).snd = β) :
    ∃ (P : w209440 K) (s : K), ℚ⟮P.x, P.y, s⟯ = ⊤ ∧
      FiniteDimensional ℚ⟮P.x, P.y⟯ K ∧ s ^ 3 * (P.v688623 f - b) = P.v688623 f - a ∧ ∀ (F : Type) [Field F]
        [CharZero F] (p : Fin 3 → F),
          p 2 ^ 3 * (aevalAeval (p 0) (p 1) f - b) = aevalAeval (p 0) (p 1) f - a →
          ∀ R : MvPolynomial (Fin 3) ℚ, MvPolynomial.aeval ![P.x, P.y, s] R = 0 →
            MvPolynomial.aeval p R = 0 := by
  classical
  set x := φ (ι (C X)) with hx
  set y := φ (ι X) with hy
  have w000881 : ∀ g : w260135, aevalAeval x y g = φ (ι g) := fun g =>
    RingHom.congr_fun (v581351 (g := (aevalAeval x y : w260135 →ₐ[ℚ] K).toRingHom)
      (h := φ.comp (algebraMap w260135 E)) (by simp [hx, ι]) (by simp [hy, ι])) g
  set L := ℚ⟮x, y⟯ with hL
  have hxL : x ∈ L := subset_adjoin ℚ _ (by simp)
  have hyL : y ∈ L := subset_adjoin ℚ _ (by simp)
  have w346315 : ∀ g : w260135, φ (ι g) ∈ L := by
    intro g
    have : L.val.toRingHom.comp (aevalAeval (⟨x, hxL⟩ : L) ⟨y, hyL⟩ : w260135 →ₐ[ℚ] L).toRingHom =
        φ.comp (algebraMap w260135 E) := v581351 (by simp [hx, ι]) (by simp [hy, ι])
    rw [show φ (ι g) = (φ.comp (algebraMap w260135 E)) g from rfl, ← this]
    exact SetLike.coe_mem _
  have w857003 : ∀ e : E, φ e ∈ L := by
    intro e
    obtain ⟨m, n, -, rfl⟩ := IsFractionRing.div_surjective (A := w260135) e
    rw [map_div₀]
    exact div_mem (w346315 m) (w346315 n)
  have hsum : ∀ z : K, ∃ c : ℕ → E, z = ∑ i ∈ Finset.range 3, φ (c i) * s ^ i := by
    intro z
    obtain ⟨r, hr, rfl⟩ := w477261 z
    exact ⟨r.coeff, w088762 φ s r hr⟩
  have hfin : FiniteDimensional L K := by
    refine Module.Finite.of_fg_top ⟨(Finset.range 3).image (s ^ ·), ?_⟩
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨c, rfl⟩ := hsum z
    refine Submodule.sum_mem _ fun i hi => ?_
    have : φ (c i) * s ^ i = (⟨φ (c i), w857003 (c i)⟩ : L) • s ^ i := rfl
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨i, by simpa using hi, rfl⟩
  have hindep : AlgebraicIndependent ℚ ![x, y] := by
    have h0 : AlgebraicIndependent ℚ ((Bivariate.equivMvPolynomial (R := ℚ)).symm ∘ MvPolynomial.X :
        Fin 2 → w260135) := (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map'
          (Bivariate.equivMvPolynomial (R := ℚ)).symm.injective
    have hinj : Function.Injective ((φ.comp (algebraMap w260135 E)).toRatAlgHom : w260135 →ₐ[ℚ] K) :=
      fun u v huv => IsFractionRing.injective w260135 E (φ.injective huv)
    convert h0.map' hinj using 1
    funext i
    fin_cases i <;> simp [Bivariate.equivMvPolynomial, hx, hy, ι]
  refine ⟨⟨x, y, w157114 (Ψ 1 0) (hΨ 1 0), w157114 (Ψ 0 1) (hΨ 0 1), hindep,
    fun z => (Algebra.IsAlgebraic.of_finite L K).isAlgebraic z, ?_⟩, s, ?_, hfin, ?_, ?_⟩
  · simp [w472661, w539238, w124298]
  · refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨c, rfl⟩ := hsum z
    have w642148 : L ≤ ℚ⟮x, y, s⟯ := adjoin.mono ℚ _ _ (by
      intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto)
    have hs' : s ∈ ℚ⟮x, y, s⟯ := subset_adjoin ℚ _ (by simp)
    exact sum_mem fun i _ => mul_mem (w642148 (w857003 (c i))) (pow_mem hs' i)
  · have hc : ∀ q : ℚ, φ (algebraMap w260135 E (C (C q))) = (q : K) := fun q =>
      eq_ratCast ((φ.comp (algebraMap w260135 E)).comp (C.comp C)) q
    simp only [w209440.v688623, w000881]
    simpa only [ι, map_sub, hc] using hs
  · intro F _ _ p hp R hR
    exact v748800 f a b hab φ s hs hind F p hp R hR

end v748001

theorem v738330 : v748001 := by
  intro f a b hm hd hab hs
  have w055743 : ι (f - C (C b)) ≠ 0 := by
    intro h
    have h' : f - C (C b) = 0 := IsFractionRing.injective w260135 E (by simpa [ι] using h)
    rw [sub_eq_zero] at h'
    rw [h', natDegree_C] at hd
    omega
  set u : E := ι (f - C (C a)) / ι (f - C (C b)) with hu
  set g : E[X] := X ^ 3 - C u with hg
  have w295639 : g.Monic := monic_X_pow_sub_C u (by norm_num)
  have w795580 : g.degree = 3 := degree_X_pow_sub_C (by norm_num) u
  have : Fact (Irreducible g) := ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_three
    (v748001.w503563 f a b hm hd hab hs)⟩
  have w000881 : ∀ r : E[X], r.eval₂ (AdjoinRoot.of g) (AdjoinRoot.root g) = AdjoinRoot.mk g r := by
    intro r
    rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
  have w432456 : AdjoinRoot.root g ^ 3 - AdjoinRoot.of g u = 0 := by
    calc AdjoinRoot.root g ^ 3 - AdjoinRoot.of g u
        = g.eval₂ (AdjoinRoot.of g) (AdjoinRoot.root g) := by simp [hg]
      _ = 0 := AdjoinRoot.eval₂_root g
  have hs' : AdjoinRoot.root g ^ 3 * AdjoinRoot.of g (ι (f - C (C b))) =
      AdjoinRoot.of g (ι (f - C (C a))) := by
    have hb' : AdjoinRoot.of g (ι (f - C (C b))) ≠ 0 := (_root_.map_ne_zero _).2 w055743
    rw [sub_eq_zero.1 w432456, hu, map_div₀, div_mul_cancel₀ _ hb']
  obtain ⟨Ψ, hΨ, w539238, w124298⟩ := v748001.w829844 f a b hm hd g hg
  refine ⟨AdjoinRoot g, inferInstance, inferInstance, ?_⟩
  refine v748001.w019433 f a b hab (AdjoinRoot.of g) (AdjoinRoot.root g) hs' (fun z => ?_)
    (fun r hr h => ?_) Ψ hΨ w539238 w124298
  · induction z using AdjoinRoot.induction_on with
    | ih p =>
      refine ⟨p %ₘ g, w795580 ▸ degree_modByMonic_lt p w295639, ?_⟩
      rw [w000881, AdjoinRoot.mk_eq_mk, modByMonic_eq_sub_mul_div p g, sub_sub_cancel]
      exact dvd_mul_right _ _
  · rw [w000881, AdjoinRoot.mk_eq_zero] at h
    exact eq_zero_of_dvd_of_degree_lt h (w795580 ▸ hr)

end w439130.v648205.w308999

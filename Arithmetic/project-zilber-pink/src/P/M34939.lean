import P.M56581
import P.M84164
import P.M90223
import P.M67588
import P.M60830

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w399838.C
open Matrix MvPolynomial NumberField w581521 w581521.w704916 w399838.K w399838.w060607 w399838.K.P
open w933418 (v088177)
open M (w976467)
def w001338 : Prop := ∀ R N (s : v088177) (σ B B' : Type) [CommRing B] [CommRing B'] [IsJacobsonRing B] [Algebra B B']
  [IsLocalization.Away (N : B) B'] (ρ : σ → B) (P : w544874 B s.N s.m) P' 𝒬, P.w938593 (algebraMap B B') 𝒬 P' → w146923 N R ρ P 𝒬 →
    w146923 1 R (algebraMap B B' ∘ ρ) P' 𝒬
namespace w703395
theorem v511422 {R : ℕ} {σ B : Type} [Fintype σ] [CommRing B] {ρ : σ → B} (h : w495851 R ρ) : IsJacobsonRing B := w756643 h.2.1
theorem w973498 : w001338 := fun R N s σ B B' _ _ _ _ _ ρ P P' 𝒬 ⟨w347106, _, w916319, w664350, w951289⟩ h 𝔪 hm _ => by
  obtain ⟨m1, w066881⟩ := (IsLocalization.isMaximal_iff_isMaximal_disjoint B' (N : B) 𝔪).1 hm
  obtain ⟨U, _, _, ι, g, n, υ, q, u, e, is, w837989, w729349, w044465, el, w396367⟩ := h _ m1 w066881
  obtain ⟨ι', rfl⟩ : ∃ ι' : B' →+* U, ι'.comp (algebraMap B B') = ι :=
    ⟨_, IsLocalization.Away.lift_comp (N : B) (g := ι) (by rwa [map_natCast])⟩
  have ad : P'.ad ι' = P.ad (ι'.comp (algebraMap B B')) := funext fun x => by
    simp only [w544874.ad, w916319]; rfl
  have t := fun j => (w951289 j).1
  have cn : ∀ d, P'.v748064 ι' d = P.v748064 (ι'.comp (algebraMap B B')) d := fun d => by
    simp only [w544874.v748064, t, fun j => (w951289 j).2.1]; rfl
  refine ⟨U, _, ‹_›, ι', g, n, υ, q, by rw [Nat.cast_one]; exact isUnit_one, w368920 (N : B) ι' e, ⟨?_, fun Q hQ => ?_⟩, w837989, ?_, w044465, el,
    fun b d a hd c => w396367 b d a (fun j => by rw [← hd j, t]; rfl) ⟨fun x => ?_, cn d ▸ c.2⟩⟩
  · rw [w452882, ad, w347106]; exact is.1
  · rw [w664350 Q hQ, MvPolynomial.map_map]; exact is.2 Q hQ
  · exact (IsLocalization.map_under (.powers (N : B)) B' _).symm.trans ((congrArg (Ideal.map (algebraMap B B')) w729349).trans
      (IsLocalization.map_under (.powers (N : B)) B' _))
  · have := c.1 (algebraMap B B' x)
    simp only [t, fun j => (w951289 j).2.2] at this
    exact this

open Set w581521.w934757 in
theorem w420516 (K : IntermediateField ℚ ℂ) [NumberField K] {p : ℕ} (hp : p.Prime) (n : ¬ p ∣ (discr K).natAbs) (V : ValuationSubring ℂ)
    (v : V.valuation p < 1) (a : ℂ) (u : a ∈ K) (w : V.valuation a < 1) : a / p ∈ V := by
  obtain ⟨j, hj⟩ := v236714 (α := algebraMap V ℂ) Subtype.val_injective
    ((algebraMap K ℂ).comp (algebraMap (NumberField.RingOfIntegers K) K)) fun b =>
      IsIntegrallyClosed.isIntegral_iff.1 (b.isIntegral_coe.algebraMap (B := ℂ)).tower_top
  let P := (IsLocalRing.maximalIdeal V).comap j
  have pp := Nat.prime_iff_prime_int.1 hp
  have m : ((p : ℤ) : NumberField.RingOfIntegers K) ∈ P := (V.valuation_lt_one_iff _).2 (by simpa using v)
  have := (Ideal.span_singleton_prime pp.ne_zero).2 pp
  have := (Ideal.liesOver_span_iff (P := P) (Ideal.IsPrime.ne_top inferInstance) pp).2 m
  let := Localization.AtPrime.algebraOfLiesOver (Ideal.span {(p : ℤ)}) P
  have e := ((Algebra.isUnramifiedAt_iff_map_eq ℤ (Ideal.span {(p : ℤ)}) P).1 ((NumberField.not_dvd_discr_iff_forall_mem K _
    pp).1 (fun d => n (Int.natCast_dvd.1 d)) P inferInstance m)).2
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ (P := P)
    (fun z => pp.ne_zero (Int.cast_eq_zero.1 (z.le m))) (Localization.AtPrime P)
  have un : ∀ y : P.primeCompl, IsUnit (j y) := fun y => not_not.1 y.2
  obtain ⟨b, c, c0, e'⟩ := IsFractionRing.div_surjective (NumberField.RingOfIntegers K) (⟨a, u⟩ : K)
  have c1 : (j c : ℂ) ≠ 0 := (hj c).trans_ne (by simpa using nonZeroDivisors.ne_zero c0)
  have a1 : a * j c = j b := (eq_div_iff c1).1 (((congrArg (algebraMap K ℂ) e').symm.trans (map_div₀ _ _ _)).trans
    (congrArg₂ (· / ·) (hj b).symm (hj c).symm))
  have l : ∀ {x y t}, algebraMap _ (Localization.AtPrime P) x = algebraMap _ _ y * t →
      (j x : ℂ) = j y * IsLocalization.lift un t := fun h => by
    simpa using congrArg (fun t => (IsLocalization.lift un t : ℂ)) h
  have o : ∀ t : V, a * t ≠ 1 := fun t z => w.not_ge (by
    simpa [← map_mul, z] using mul_le_mul' (le_refl (V.valuation a)) (V.valuation_le_one t))
  obtain ⟨t, h⟩ | ⟨t, h⟩ := ValuationRing.dvd_total (algebraMap _ (Localization.AtPrime P) b) (algebraMap _ _ c)
  · exact (o _ (mul_right_cancel₀ c1 (by rw [mul_right_comm, a1, ← l h, one_mul]))).elim
  have a2 : a = IsLocalization.lift un t := mul_right_cancel₀ c1 (by rw [a1, l h, mul_comm])
  have : t ∈ IsLocalRing.maximalIdeal _ := fun z => z.exists_right_inv.elim fun s y => o (IsLocalization.lift un s) (by
    rw [a2, ← MulMemClass.coe_mul, ← map_mul, y, map_one]; rfl)
  rw [← e, Ideal.map_span, image_singleton, Ideal.mem_span_singleton'] at this
  obtain ⟨s, rfl⟩ := this
  rw [div_eq_of_eq_mul (Nat.cast_ne_zero.2 hp.ne_zero) (show a = IsLocalization.lift un s * p by simpa using a2)]
  exact Subtype.property _

theorem w661304 {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) (i : Function.Injective φ) {R : ℕ} {z : K} (h : w123946 R (φ z)) : w123946 R z :=
  h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, i (((Polynomial.aeval_algHom_apply φ.toIntAlgHom z P).symm.trans k.2.2.2).trans (map_zero φ).symm)⟩
theorem v602622 {a N L : ℕ} {ζ : ℂ} (n : 0 < N) (d : ∀ x, 0 < x → x ≤ a → x ∣ N) (l : (a + 1) * (a * N) ≤ L) (l' : a + 1 ≤ L) {q : Polynomial ℚ}
    (h : q.natDegree ≤ a) (c : ∀ i, w123946 a (q.coeff i)) : w901829 L ![ζ, (N : ℂ)⁻¹] (Polynomial.aeval ζ q) := by
  have r := fun i => (v783589.w085240 a _ (w174985 (Rat.castHom ℂ) (c i))).2.2.2.2.2.2 _ rfl
  choose k hk using fun i => d _ (q.coeff i).den_pos (r i).1
  refine ⟨∑ i ∈ Finset.range (a + 1), monomial (Finsupp.single 0 i + Finsupp.single 1 1) ((q.coeff i).num * k i),
    ⟨totalDegree_finsetSum_le fun i m => (totalDegree_monomial_le _ _).trans ?_, fun m => ?_⟩, ?_⟩
  · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    have := Finset.mem_range.1 m
    simp
    omega
  · rw [coeff_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * N : ℤ) fun i _ => ?_).trans ?_)
    · rw [coeff_monomial]
      split_ifs
      · rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul (r i).2 (Nat.cast_le.2 (Nat.le_of_dvd n ⟨_, (hk i).trans (mul_comm _ _)⟩)) (by positivity) (by positivity)
      · rw [abs_zero]; positivity
    · rw [Finset.card_range, nsmul_eq_mul]
      exact_mod_cast l
  · rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le h), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have n' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.ne'
    have d' : ((q.coeff i).den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (q.coeff i).den_nz
    have e : (N : ℂ) = (q.coeff i).den * k i := by exact_mod_cast hk i
    rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Rat.smul_def, Rat.cast_def]
    simp
    field_simp
    rw [e]
    ring

theorem w692339 {F : ℕ → ℕ} (g : w265480 F) : w092158 F := fun R b => by
  obtain ⟨-, -, ζ, al, w662402, e, q, w396367⟩ := v783589.w397363 R {z | w123946 R z} b fun _ => id
  have e' : w976467 R = .adjoin ℚ {ζ} := e.symm
  have : FiniteDimensional ℚ (w976467 R) := e' ▸ IntermediateField.adjoin.finiteDimensional w662402.tower_top
  have w086941 : NumberField (w976467 R) := ⟨⟩
  obtain ⟨d1, d2⟩ := @w396367 w086941
  obtain ⟨d, d0, dl, w685942⟩ := w739387 w662402 (n := A 1 R) (B := A 1 R + 1) (by omega) (e ▸ d1) fun σ => by
    exact_mod_cast (v783589.w085240 _ _ (w174985 σ.toRingHom (w661304 (algebraMap _ ℂ) Subtype.val_injective al))).1
  have : w219439 (w975141 b) (A 1 R) 1 := ⟨le_rfl⟩
  have up : (w975141 b).v836415 9 ≤ F R := g.le R
  have h1 := (o097893 (w975141 b) (max (A 1 R) ((((2 * (A 1 R + 1)) ^ 2) ^ A 1 R) ^ A 1 R)).factorial 9).trans up
  have h2 := (o097893 (w975141 b) ((A 1 R + 1) * (A 1 R * (max (A 1 R) ((((2 * (A 1 R + 1)) ^ 2) ^ A 1 R) ^ A 1 R)).factorial)) 9).trans up
  have h3 := (o097893 (w975141 b) (A 1 R + 1) 9).trans up
  have h4 := le_max_left (A 1 R) ((((2 * (A 1 R + 1)) ^ 2) ^ A 1 R) ^ A 1 R)
  replace dl := dl.trans (le_max_right (A 1 R) _)
  generalize max (A 1 R) _ = M at h1 h2 h4 dl
  have m : ζ ∈ w976467 R := e'.ge (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  refine ⟨⟨⟨ζ, m⟩, (isIntegral_algHom_iff ((w976467 R).val.restrictScalars ℤ) (w976467 R).val.injective).1 w662402⟩, M.factorial, M.factorial_pos, h1,
    ⟨w661304 ((algebraMap (w976467 R) ℂ).comp (algebraMap _ _)) (Subtype.val_injective.comp RingOfIntegers.coe_injective)
      (w758391 al (by omega)), e'⟩, fun z hz => ?_, fun a => ?_, fun p hp l V v a u w => w420516 (w976467 R) hp (fun k => ?_) V v a u w⟩
  · obtain ⟨q, w087246, w105579, rfl⟩ := q z hz
    exact v602622 M.factorial_pos (fun x p l => Nat.dvd_factorial p (l.trans h4)) h2 h3 w087246 w105579
  · obtain ⟨k, hk⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 d0) dl))
    have := w685942 _ (e'.le (a : w976467 R).2) (a.isIntegral_coe.algebraMap (B := ℂ))
    have n' : (M.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M.factorial_ne_zero
    have k' : (M.factorial : ℂ) = d * k := by exact_mod_cast hk
    generalize ((a : w976467 R) : ℂ) = x at this ⊢
    rw [show x = k * (d * x) * (M.factorial : ℂ)⁻¹ by rw [eq_mul_inv_iff_mul_eq₀ n', k']; ring]
    exact mul_mem (mul_mem (intCast_mem _ _) (Subring.closure_mono (Set.singleton_subset_iff.2 (.inl rfl)) this))
      (Subring.subset_closure (.inr rfl))
  · have w456038 := Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero _)) k
    have w475049 : (discr (w976467 R)).natAbs ≤ A 1 R := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le d2)
    omega
end w703395
end w399838.C

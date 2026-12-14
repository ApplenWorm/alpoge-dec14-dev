module
public import P.M41487

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField Module Polynomial IntermediateField w351061 w439130.V.w618655

private theorem w755980 {p q : ℤ[X]} {D A B : ℕ} (hp : p.natDegree ≤ D)
    (hA : ∀ i, |p.coeff i| ≤ A) (hB : ∀ j, |q.coeff j| ≤ B) (n : ℕ) :
    |(p * q).coeff n| ≤ ((D + 1) * A * B : ℕ) := by
  rw [p.as_sum_range' (D + 1) (by omega), Finset.sum_mul, finsetSum_coeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i ∈ Finset.range (D + 1), ((A * B : ℕ) : ℤ) := Finset.sum_le_sum fun i _ => ?_
    _ = ((D + 1) * A * B : ℕ) := by simp [mul_assoc]
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul', abs_mul]
  split_ifs
  · push_cast
    exact mul_le_mul (hA i) (hB _) (abs_nonneg _) (Nat.cast_nonneg _)
  · simp only [abs_zero, mul_zero]
    positivity

private theorem w318038 {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) {B : ℕ}
    (hf : ∀ i ∈ s, w694128 B (f i)) : (∏ i ∈ s, f i).natDegree ≤ s.card * B ∧
      ∀ n, |(∏ i ∈ s, f i).coeff n| ≤ (((B + 1) * B) ^ s.card : ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun n => ?_⟩
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    obtain ⟨h₁, h₂⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨ha₁, ha₂⟩ := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ⟨natDegree_mul_le.trans ?_, fun n => (w755980 ha₁ ha₂ h₂ n).trans ?_⟩
    · rw [add_mul, one_mul, add_comm]
      exact Nat.add_le_add h₁ ha₁
    · rw [pow_succ']

open scoped Classical in
private theorem w010019 {F : Type} [Field F] [NumberField F] {P : F[X]}
    (hP : P.Separable) :
    (∏ p ∈ (P.aroots (AlgebraicClosure F)).toFinset.image (minpoly ℚ), p).Separable ∧
      P ∣ (∏ p ∈ (P.aroots (AlgebraicClosure F)).toFinset.image (minpoly ℚ), p).map
        (algebraMap ℚ F) := by
  classical
  let K := AlgebraicClosure F
  have hint (a : K) : IsIntegral ℚ a := isIntegral_trans (R := ℚ) (A := F) a
    (Algebra.IsIntegral.isIntegral a)
  let s := (P.aroots K).toFinset.image (minpoly ℚ)
  have hmonic : (∏ p ∈ s, p).Monic := monic_prod_of_monic _ _ fun p hp => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hp
    exact minpoly.monic (hint a)
  refine ⟨separable_prod' (fun p hp q hq hpq => ?_) (fun p hp => ?_), ?_⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hq
    rw [(minpoly.irreducible (hint a)).coprime_iff_not_dvd]
    rintro ⟨c, hc⟩
    have hb : aeval a (minpoly ℚ b) = 0 := by rw [hc, map_mul, minpoly.aeval, zero_mul]
    exact hpq (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (hint b)) hb
      (minpoly.monic (hint b))).symm
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hp
    exact (minpoly.irreducible (hint a)).separable
  · rw [← map_dvd_map' (algebraMap F K), Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    refine Splits.dvd_of_roots_le_roots (IsAlgClosed.splits _) (map_ne_zero hP.ne_zero) ?_
    rw [Multiset.le_iff_subset (nodup_roots hP.map)]
    intro a ha
    rw [mem_roots', IsRoot.def, eval_map_algebraMap]
    refine ⟨(hmonic.map _).ne_zero, ?_⟩
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Multiset.mem_toFinset.mpr ha))
      (minpoly.aeval ℚ a)

theorem w483557 : w243638 := by
  intro G G' hG w432456 w159613 g F _ _ P hF hP hsep
  classical
  let K := AlgebraicClosure F
  set m := 2 * (g + 1) * g + 1 with hm
  have hP0 : P ≠ 0 := hsep.ne_zero
  have key (a : K) (ha : a ∈ P.aroots K) : ∃ (f : ℤ[X]) (c : ℚ), c ≠ 0 ∧
      w694128 (G m) f ∧ f.map (Int.castRingHom ℚ) = C c * minpoly ℚ a := by
    have hint : IsIntegral F a := Algebra.IsIntegral.isIntegral a
    have : FiniteDimensional F F⟮a⟯ := adjoin.finiteDimensional hint
    have : FiniteDimensional ℚ F⟮a⟯ := Module.Finite.trans F _
    have : NumberField F⟮a⟯ := ⟨⟩
    have hPa : aeval (AdjoinSimple.gen F a) P = 0 := by
      apply (algebraMap F⟮a⟯ K).injective
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, map_zero]
      exact (mem_aroots.1 ha).2
    have w795580 : finrank ℚ F⟮a⟯ ≤ m := by
      rw [← Module.finrank_mul_finrank ℚ F F⟮a⟯, adjoin.finrank hint]
      have := (natDegree_le_of_dvd (minpoly.dvd F a (mem_aroots.1 ha).2) hP0).trans hP.1
      have := Nat.mul_le_mul hF this
      rw [hm]
      nlinarith
    have w774704 : ht (AdjoinSimple.gen F a) ≤ m := by
      have := w432456 F F⟮a⟯ P g g _ hP0 hP.1 hP.2 hPa
      rw [hm]
      push_cast
      linarith
    obtain ⟨f, c, hc, hf, hfc⟩ := w159613 m F⟮a⟯ _ w795580 w774704
    refine ⟨f, c, hc, hf, ?_⟩
    rw [hfc, ← minpoly.algebraMap_eq (algebraMap F⟮a⟯ K).injective, AdjoinSimple.algebraMap_gen]
  let s := (P.aroots K).toFinset.image (minpoly ℚ)
  have hrep (p : ℚ[X]) (hp : p ∈ s) : ∃ a ∈ P.aroots K, minpoly ℚ a = p := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨a, Multiset.mem_toFinset.mp ha, rfl⟩
  choose! r hr hrp using hrep
  choose! φ c hc hφ hφc using key
  have hs : s.card ≤ g := (Finset.card_image_le.trans (Multiset.toFinset_card_le _)).trans
    ((card_roots' _).trans ((natDegree_map_le).trans hP.1))
  obtain ⟨w974988, hdvd⟩ := w010019 hsep
  have w428092 : (∏ p ∈ s, φ (r p)).map (Int.castRingHom ℚ) =
      (∏ p ∈ s, p) * C (∏ p ∈ s, c (r p)) := by
    rw [Polynomial.map_prod, map_prod, mul_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hφc _ (hr p hp), hrp p hp]
  have hunit : IsUnit (C (∏ p ∈ s, c (r p))) :=
    isUnit_C.2 (Finset.prod_ne_zero_iff.2 fun p hp => hc _ (hr p hp)).isUnit
  refine ⟨∏ p ∈ s, φ (r p), ?_, ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := w318038 s (fun p => φ (r p)) fun p hp => hφ _ (hr p hp)
    have hg : g ≤ G^[2] g := hG.1.w016201 2 g
    have h1 : 1 ≤ G^[2] g := le_trans (by norm_num) (hG.1.w397981 g)
    have h2 : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.1.w397981 g)
    have h₃ : g + 1 ≤ G^[3] g := hG.1.v707039 hg h1
    have h₄ : 2 * (g + 1) ≤ G^[4] g := hG.1.v904578 (hG.1.up h2 (by norm_num)) h₃
    have h₅ : 2 * (g + 1) * g ≤ G^[5] g := hG.1.v904578 h₄ (hG.1.up hg (by norm_num))
    have w723505 : G m ≤ G^[7] g :=
      hG.1.v073861 (hG.1.v707039 h₅ (hG.1.up h1 (by norm_num)))
    have hB : (G m + 1) * G m ≤ G^[9] g :=
      hG.1.v904578 (hG.1.v707039 w723505 (hG.1.up h1 (by norm_num))) (hG.1.up w723505 (by norm_num))
    have hs' : s.card ≤ G^[8] g := hG.1.up (hs.trans hg) (by norm_num)
    refine ⟨h₁.trans (hG.le (hG.1.v904578 hs' (hG.1.up w723505 (by norm_num))) (by norm_num)),
      fun n => (h₂ n).trans ?_⟩
    exact_mod_cast hG.le (hG.1.v049081 hB (hG.1.up hs' (by norm_num))) (by norm_num)
  · rw [w428092]
    exact w974988.mul_unit hunit
  · have hcast : (Int.castRingHom F) = (algebraMap ℚ F).comp (Int.castRingHom ℚ) :=
      RingHom.ext_int _ _
    rw [hcast, ← Polynomial.map_map, w428092, Polynomial.map_mul]
    exact dvd_mul_of_dvd_left hdvd _

end w387988.w206840

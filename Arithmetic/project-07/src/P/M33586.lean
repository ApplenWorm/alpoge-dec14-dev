module
public import P.M15303
public import P.M65979
public import P.M11047

@[expose] public section

noncomputable section
namespace w387988.w530595
open NumberField Height Real Module Polynomial IntermediateField w439130.V.w618655 w351061

namespace w830581

variable {F : Type} [Field F]

lemma w799126 (v : AbsoluteValue F ℝ) (c : ℤ) : v (c : F) ≤ |(c : ℝ)| := by
  have hn : ∀ n : ℕ, v (n : F) ≤ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      exact (v.add_le _ _).trans (by rw [map_one]; linarith)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c
  · push_cast; exact (hn _).trans (le_abs_self _)
  · push_cast; rw [map_neg_eq_map, abs_neg]; exact (hn _).trans (le_abs_self _)

lemma w908925 (v : AbsoluteValue F ℝ) {σ : Type} [Fintype σ] {d : ℕ} (P : MvPolynomial σ ℤ)
    (hd : P.totalDegree ≤ d) (x : σ → F) :
    v (MvPolynomial.aeval x P) ≤ (∑ a ∈ P.support, |(P.coeff a : ℝ)|) * ∏ i, max (v (x i)) 1 ^ d := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
  refine (v.sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [v.map_mul, v.map_prod]
  have hle : ∀ i, a i ≤ d := fun i => by
    have h1 := MvPolynomial.le_totalDegree ha
    have h2 := Finsupp.le_degree i a
    rw [Finsupp.degree_eq_sum] at h2
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    omega
  gcongr
  · exact w799126 v _
  · rw [v.map_pow]
    exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
      (pow_le_pow_right₀ (le_max_right _ _) (hle _))

lemma w843095 {v : AbsoluteValue F ℝ} (w573381 : IsNonarchimedean v) {σ : Type} [Fintype σ]
    {d : ℕ} (P : MvPolynomial σ ℤ) (hd : P.totalDegree ≤ d) (x : σ → F) :
    v (MvPolynomial.aeval x P) ≤ ∏ i, max (v (x i)) 1 ^ d := by
  have hM : (1 : ℝ) ≤ ∏ i, max (v (x i)) 1 ^ d :=
    Finset.prod_induction _ (fun y => 1 ≤ y)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun _ _ => one_le_pow₀ (le_max_right _ _)
  rcases P.support.eq_empty_or_nonempty with h0 | w713276
  · rw [MvPolynomial.support_eq_empty.1 h0, map_zero, map_zero]; linarith
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (w573381.apply_sum_le_sup w713276).trans (Finset.sup'_le _ _ fun a ha => ?_)
  have hle : ∀ i, a i ≤ d := fun i => by
    have h1 := MvPolynomial.le_totalDegree ha
    have h2 := Finsupp.le_degree i a
    rw [Finsupp.degree_eq_sum] at h2
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    omega
  rw [v.map_mul, v.map_prod]
  have hc : v (algebraMap ℤ F (P.coeff a)) ≤ 1 := by
    rw [eq_intCast]
    exact w573381.apply_intCast_le_one (by simp) (map_one v) (fun _ => map_neg_eq_map v _)
  calc v (algebraMap ℤ F (P.coeff a)) * ∏ i, v (x i ^ a i) ≤ 1 * ∏ i, max (v (x i)) 1 ^ d := by
        gcongr
        rw [v.map_pow]
        exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
          (pow_le_pow_right₀ (le_max_right _ _) (hle _))
    _ = _ := one_mul _


section w854257
variable [AdmissibleAbsValues F]
open AdmissibleAbsValues Function

lemma w263608 (x : F) : (fun v : nonarchAbsVal ↦ v.val x ⊔ 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [HasFiniteMulSupport]
  refine Set.Finite.subset (hasFiniteMulSupport hx) fun v w573381 ↦ ?_
  simp only [mem_mulSupport] at w573381 ⊢
  exact fun h ↦ w573381 (by rw [h, max_self])

lemma w705222 {a : ℝ} (ha : 0 ≤ a) (d : ℕ) : max (a ^ d) 1 = max a 1 ^ d := by
  rcases le_total a 1 with h | h
  · rw [max_eq_right h, one_pow, max_eq_right (pow_le_one₀ ha h)]
  · rw [max_eq_left h, max_eq_left (one_le_pow₀ h)]

lemma w790285 {σ : Type} [Fintype σ] {d : ℕ} {h : ℝ} {P : MvPolynomial σ ℤ} (hP : v686540 d h P)
    (hh : 0 ≤ h) (x : σ → F) :
    mulHeight₁ (MvPolynomial.aeval x P) ≤ exp h ^ totalWeight F * ∏ i, mulHeight₁ (x i ^ d) := by
  have hM : ∀ v : AbsoluteValue F ℝ, 1 ≤ ∏ i, max (v (x i ^ d)) 1 := fun v ↦ Finset.prod_induction _ (fun y ↦ 1 ≤ y)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun _ _ ↦ le_max_right _ _
  have hrw : ∀ v : AbsoluteValue F ℝ, ∏ i, max (v (x i)) 1 ^ d = ∏ i, max (v (x i ^ d)) 1 := fun v ↦
    Finset.prod_congr rfl fun i _ ↦ by rw [v.map_pow, w705222 (v.nonneg _)]
  have arch : ∀ v : AbsoluteValue F ℝ, max (v (MvPolynomial.aeval x P)) 1 ≤ exp h * ∏ i, max (v (x i ^ d)) 1 := by
    intro v
    refine max_le ?_ ((hM v).trans (le_mul_of_one_le_left (by linarith [hM v]) (one_le_exp_iff.2 hh)))
    rw [← hrw]
    exact (w908925 v P hP.1 x).trans (by gcongr; exact hP.2)
  have w952183 : ∀ v : nonarchAbsVal (K := F), max (v.val (MvPolynomial.aeval x P)) 1 ≤
      ∏ i, max (v.val (x i ^ d)) 1 := by
    intro v
    refine max_le ?_ (hM v.val)
    rw [← hrw]
    exact w843095 (isNonarchimedean _ v.prop) P hP.1 x
  simp only [Height.mulHeight₁_eq, totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ fun i _ ↦ w263608 (x i ^ d), ← Multiset.prod_map_prod, ← mul_assoc,
    ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ _ ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v _ ↦ arch v
  · exact finprod_le_finprod₀ (w263608 _) (fun _ ↦ by positivity)
      (Function.HasFiniteMulSupport.prod (fun i ↦ w263608 _) _) w952183


lemma w240756 {σ : Type} [Fintype σ] {d : ℕ} {h : ℝ} {P : MvPolynomial σ ℤ}
    (hP : v686540 d h P) (hh : 0 ≤ h) (x : σ → F) :
    logHeight₁ (MvPolynomial.aeval x P) ≤ totalWeight F * h + d * ∑ i, logHeight₁ (x i) := by
  have hpos : ∀ i, 0 < mulHeight₁ (x i ^ d) := fun i ↦ mulHeight₁_pos _
  rw [logHeight₁_eq_log_mulHeight₁]
  calc log (mulHeight₁ _) ≤ log (exp h ^ totalWeight F * ∏ i, mulHeight₁ (x i ^ d)) :=
        log_le_log (mulHeight₁_pos _) (w790285 hP hh x)
    _ = _ := by
        rw [log_mul (by positivity) (Finset.prod_ne_zero_iff.2 fun i _ ↦ (hpos i).ne'), log_pow, log_exp,
          log_prod (fun i _ ↦ (hpos i).ne'), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← logHeight₁_eq_log_mulHeight₁, logHeight₁_pow]


end w854257

lemma w592948 [NumberField F] {σ : Type} [Fintype σ] {d : ℕ} {h : ℝ} {P : MvPolynomial σ ℤ}
    (hP : v686540 d h P) (hh : 0 ≤ h) (x : σ → F) :
    ht (MvPolynomial.aeval x P) ≤ h + d * ∑ i, ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have key := w240756 hP hh x
  rw [totalWeight_eq_finrank] at key
  simp only [ht, ← Finset.sum_div]
  rw [div_le_iff₀ hd, add_mul, mul_div_assoc', div_mul_cancel₀ _ hd.ne']
  linarith

instance w157698 (S : Set (AlgebraicClosure ℚ)) [Finite S] : NumberField (adjoin ℚ S) where
  to_finiteDimensional := finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x

def w895888 (x : AlgebraicClosure ℚ) : ℝ := ht (AdjoinSimple.gen ℚ x)

lemma w436466 {E : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField E] (x : E) :
    ht x = w895888 x := by
  have hle : ℚ⟮(x : AlgebraicClosure ℚ)⟯ ≤ E := adjoin_simple_le_iff.2 x.2
  let : Algebra ℚ⟮(x : AlgebraicClosure ℚ)⟯ E := (inclusion hle).toRingHom.toAlgebra
  rw [w895888, ← w387988.w428660 (L := E) (AdjoinSimple.gen ℚ (x : AlgebraicClosure ℚ))]
  rfl

lemma w578015 : w895888 0 = 0 := by
  rw [w895888, show AdjoinSimple.gen ℚ (0 : AlgebraicClosure ℚ) = 0 from Subtype.ext (AdjoinSimple.coe_gen ℚ 0)]
  simp [ht]

lemma w067298 {σ : Type} [Finite σ] (x : σ → AlgebraicClosure ℚ) :
    adjoin ℚ (Set.range fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x))) = ⊤ := by
  refine eq_top_iff.2 fun y _ ↦ ?_
  have w428092 : (adjoin ℚ (Set.range fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))).map
      (adjoin ℚ (Set.range x)).val = adjoin ℚ (Set.range x) := by
    rw [adjoin_map, ← Set.range_comp]
    rfl
  have hy : (y : AlgebraicClosure ℚ) ∈ (adjoin ℚ (Set.range fun i ↦
      (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))).map (adjoin ℚ (Set.range x)).val := by
    rw [w428092]; exact y.2
  obtain ⟨z, hz, hzy⟩ := hy
  rwa [show z = y from Subtype.ext hzy] at hz

lemma w942180 {m : ℕ} (u : Fin m → AlgebraicClosure ℚ) (t : AlgebraicClosure ℚ)
    (p : (adjoin ℚ (Set.range u))[X]) (hp : p ≠ 0) (w167635 : aeval t p = 0) :
    finrank ℚ (adjoin ℚ (Set.range u ∪ {t})) ≤ finrank ℚ (adjoin ℚ (Set.range u)) * p.natDegree := by
  rw [← adjoin_adjoin_left]
  change finrank ℚ (adjoin (adjoin ℚ (Set.range u)) {t}) ≤ _
  have hint : IsIntegral (adjoin ℚ (Set.range u)) t := (Algebra.IsIntegral.isIntegral (R := ℚ) t).tower_top
  have : FiniteDimensional (adjoin ℚ (Set.range u)) (adjoin (adjoin ℚ (Set.range u)) {t}) :=
    adjoin.finiteDimensional hint
  rw [← Module.finrank_mul_finrank ℚ (adjoin ℚ (Set.range u)), adjoin.finrank hint]
  gcongr
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ t hp w167635)

lemma w718945 {σ : Type} (E : IntermediateField ℚ (AlgebraicClosure ℚ)) (ξ : σ → E) :
    (algebraMap E (AlgebraicClosure ℚ)).comp (MvPolynomial.aeval (R := ℤ) ξ).toRingHom =
      (MvPolynomial.aeval (R := ℤ) fun i ↦ (ξ i : AlgebraicClosure ℚ)).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun r ↦ by simp) fun i ↦ ?_
  change algebraMap E (AlgebraicClosure ℚ) (MvPolynomial.aeval ξ (MvPolynomial.X i)) =
    MvPolynomial.aeval (fun i ↦ (ξ i : AlgebraicClosure ℚ)) (MvPolynomial.X i)
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  rfl

lemma w560716 [NumberField F] {n : ℕ} (hn : 0 < n) {a : F} (ha : a ≠ 0) (b : ℕ → F) (t : F)
    (hrel : a * t ^ n + ∑ i ∈ Finset.range n, b i * t ^ i = 0) :
    ht t ≤ Real.log n + ∑ i ∈ Finset.range n, ht (b i / a) := by
  have hx : t ^ n + ∑ i ∈ Finset.range n, b i / a * t ^ i = 0 := by
    have : t ^ n + ∑ i ∈ Finset.range n, b i / a * t ^ i = a⁻¹ * (a * t ^ n + ∑ i ∈ Finset.range n, b i * t ^ i) := by
      rw [mul_add, Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by field_simp
    rw [this, hrel, mul_zero]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h := w387988.w897473.w010542.w357921 hn (fun i ↦ b i / a) t hx
  rw [totalWeight_eq_finrank] at h
  unfold ht
  rw [div_le_iff₀ hd, add_mul, Finset.sum_mul]
  simp_rw [div_mul_cancel₀ _ hd.ne']
  linarith

variable (G : ℕ → ℕ)

lemma v791119 (elim : w530654 G) {m g X : ℕ} {h : ℝ} {I : Set (MvPolynomial (Fin (m + 1)) ℤ)} (hm : m + 1 ≤ g)
    (w711106 : G g ≤ X) (w048693 : g ≤ G g) (hh : 0 ≤ h) (hS : ∀ f ∈ I, v686540 g h f) (w713276 : ∃ f ∈ I, f ≠ 0)
    (hz : ∃ u : Fin (m + 1) → AlgebraicClosure ℚ, v915932 I u)
    (ih : ∀ (h' : ℝ) (I' : Set (MvPolynomial (Fin m) ℤ)), 0 ≤ h' → (∀ f ∈ I', v686540 (G g) h' f) →
      (∃ u : Fin m → AlgebraicClosure ℚ, v915932 I' u) → ∃ u : Fin m → AlgebraicClosure ℚ, v915932 I' u ∧
        finrank ℚ (adjoin ℚ (Set.range u)) ≤ X ∧ ∀ i, w895888 (u i) ≤ X * (1 + h')) :
    ∃ v : Fin (m + 1) → AlgebraicClosure ℚ, v915932 I v ∧ finrank ℚ (adjoin ℚ (Set.range v)) ≤ X * g ∧
      ∀ i, w895888 (v i) ≤ 13 * (X : ℝ) ^ 5 * (1 + h) := by
  obtain ⟨c, P, a, I', hc, ha, hlead, w795580, w639332, hI', w579418⟩ := elim g m h I (by omega) hh hS w713276
  obtain ⟨u₀, w407711⟩ := hz
  have hw : v915932 I' fun i ↦ u₀ i.succ - c i * u₀ 0 := by
    refine ((w579418 _ _).1 (u₀ 0) ?_).1
    convert w407711 using 1
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  obtain ⟨u, hu, w221256, w951930⟩ := ih _ I' (by positivity) hI' ⟨_, hw⟩
  obtain ⟨t, hvt⟩ := (w579418 _ u).2 inferInstance hu
  have w432456 := ((w579418 _ u).1 t hvt).2
  have w773064 : P.coeff P.natDegree = MvPolynomial.C a := hlead
  refine ⟨_, hvt, ?_, ?_⟩
  ·
    set K := adjoin ℚ (Set.range u)
    let w198964 : Fin m → K := fun i ↦ ⟨u i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    let p : K[X] := P.map (MvPolynomial.aeval (R := ℤ) w198964).toRingHom
    have hp : p ≠ 0 := by
      intro h0
      have := congrArg (fun q : K[X] ↦ q.coeff P.natDegree) h0
      simp only [p, coeff_map, w773064, coeff_zero] at this
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at this
      exact ha this
    have w167635 : aeval t p = 0 := by
      rw [aeval_def, eval₂_map, w718945 K w198964]
      exact w432456
    calc finrank ℚ (adjoin ℚ (Set.range (Fin.cons t fun i ↦ u i + c i * t : Fin (m + 1) → AlgebraicClosure ℚ)))
        ≤ finrank ℚ (adjoin ℚ (Set.range u ∪ {t})) := by
          refine finrank_le_of_le_right (adjoin_le_iff.2 ?_)
          rintro _ ⟨j, rfl⟩
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · exact subset_adjoin ℚ _ (Or.inr rfl)
          · simp only [Fin.cons_succ]
            exact add_mem (subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩))
              (mul_mem (_root_.natCast_mem _ _) (subset_adjoin ℚ _ (Or.inr rfl)))
      _ ≤ finrank ℚ K * p.natDegree := w942180 u t p hp w167635
      _ ≤ X * g := Nat.mul_le_mul w221256 ((natDegree_map_le).trans w795580)
  ·
    set E := adjoin ℚ (Set.range u ∪ {t})
    let w087680 : Fin m → E := fun i ↦ ⟨u i, subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩)⟩
    let w735378 : E := ⟨t, subset_adjoin ℚ _ (Or.inr rfl)⟩
    set n := P.natDegree with w910356
    let b : ℕ → E := fun i ↦ MvPolynomial.aeval w087680 (P.coeff i)
    have w872332 : b n = (a : E) := by
      show MvPolynomial.aeval w087680 (P.coeff n) = _
      rw [w773064, MvPolynomial.aeval_C, eq_intCast]
    have w000881 : P.eval₂ (MvPolynomial.aeval (R := ℤ) w087680).toRingHom w735378 = 0 := by
      apply (algebraMap E (AlgebraicClosure ℚ)).injective
      rw [hom_eval₂, w718945 E w087680, map_zero]
      exact w432456
    have hrel : (a : E) * w735378 ^ n + ∑ i ∈ Finset.range n, b i * w735378 ^ i = 0 := by
      rw [eval₂_eq_sum_range, Finset.sum_range_succ] at w000881
      rw [← w872332, add_comm]
      exact w000881
    have w931121 : (a : E) ≠ 0 := Int.cast_ne_zero.2 ha
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0] at hrel
        simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero] at hrel
        exact absurd hrel w931121
      · exact h0
    have hX1 : 1 ≤ X := by omega
    have w978978 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hgr : (g : ℝ) ≤ X := by exact_mod_cast w048693.trans w711106
    have w793207 : (G g : ℝ) ≤ X := by exact_mod_cast w711106
    have w670618 : (m : ℝ) ≤ X := by exact_mod_cast (by omega : m ≤ X)
    have hnr : (n : ℝ) ≤ X := by exact_mod_cast w795580.trans (w048693.trans w711106)
    have hk : (1 : ℝ) ≤ 1 + h := by linarith
    have hp2 : (X : ℝ) ^ 2 ≤ (X : ℝ) ^ 5 := pow_le_pow_right₀ w978978 (by norm_num)
    have w431311 : (X : ℝ) ^ 4 ≤ (X : ℝ) ^ 5 := pow_le_pow_right₀ w978978 (by norm_num)
    have hp1 : (X : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
    have w729210 : (X : ℝ) ^ 5 ≤ (X : ℝ) ^ 5 * (1 + h) := le_mul_of_one_le_right (by positivity) hk
    have w281942 : ∀ j, ht (w087680 j) ≤ 2 * (X : ℝ) ^ 2 * (1 + h) := fun j ↦ by
      rw [w436466]
      refine (w951930 j).trans ?_
      have : (G g : ℝ) * (1 + h) ≤ X * (1 + h) := by gcongr
      nlinarith
    have hsum : ∑ j, ht (w087680 j) ≤ 2 * (X : ℝ) ^ 3 * (1 + h) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ w281942 j).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (0 : ℝ) ≤ 2 * (X : ℝ) ^ 2 * (1 + h) := by positivity
      nlinarith
    have hb : ∀ i, ht (b i) ≤ 3 * (X : ℝ) ^ 4 * (1 + h) := fun i ↦ by
      refine (w592948 (w639332 i) (by positivity) w087680).trans ?_
      have h1 : (g : ℝ) * ∑ j, ht (w087680 j) ≤ X * (2 * (X : ℝ) ^ 3 * (1 + h)) :=
        mul_le_mul hgr hsum (Finset.sum_nonneg fun j _ ↦ w552000 _) (by positivity)
      have h2 : (X : ℝ) ≤ X ^ 4 := by nlinarith
      nlinarith
    have ha' : ht (a : E) ≤ 3 * (X : ℝ) ^ 4 * (1 + h) := by
      rw [← w872332]
      exact hb n
    have w021880 : ht w735378 ≤ 7 * (X : ℝ) ^ 5 * (1 + h) := by
      refine (w560716 hn w931121 b w735378 hrel).trans ?_
      have w463900 : Real.log n ≤ X := (Real.log_le_sub_one_of_pos (by exact_mod_cast hn)).trans (by linarith)
      have hs : ∑ i ∈ Finset.range n, ht (b i / a) ≤ n * (6 * (X : ℝ) ^ 4 * (1 + h)) := by
        refine (Finset.sum_le_card_nsmul _ _ (6 * (X : ℝ) ^ 4 * (1 + h)) fun i _ ↦
          (w387988.w879351 _ _).trans (by linarith [hb i, ha'])).trans ?_
        rw [Finset.card_range, nsmul_eq_mul]
      have : (n : ℝ) * (6 * (X : ℝ) ^ 4 * (1 + h)) ≤ X * (6 * (X : ℝ) ^ 4 * (1 + h)) := by gcongr
      nlinarith
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [Fin.cons_zero]
      rw [show t = ((w735378 : E) : AlgebraicClosure ℚ) from rfl, ← w436466]
      nlinarith
    · simp only [Fin.cons_succ]
      rw [show u i + c i * t = ((w087680 i + (c i : E) * w735378 : E) : AlgebraicClosure ℚ) by push_cast; rfl,
        ← w436466]
      have hc' : ht ((c i : ℕ) : E) ≤ X := by
        rw [← Int.cast_natCast, w387988.w602686]
        have hcg : ((c i : ℤ) : ℝ) ≤ X := by
          push_cast
          exact (Nat.cast_le.2 (hc i)).trans hgr
        have hpos : (0 : ℝ) < max |((c i : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
        refine (Real.log_le_sub_one_of_pos hpos).trans ?_
        rw [abs_of_nonneg (by positivity)]
        have := max_le hcg w978978
        linarith
      have w667311 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      calc ht (w087680 i + (c i : E) * w735378) ≤ ht (w087680 i) + ht ((c i : E) * w735378) + Real.log 2 := w387988.w080101 _ _
        _ ≤ ht (w087680 i) + (ht ((c i : ℕ) : E) + ht w735378) + Real.log 2 := by gcongr; exact w387988.w748277 _ _
        _ ≤ 13 * (X : ℝ) ^ 5 * (1 + h) := by
          have e1 : (X : ℝ) ^ 2 * (1 + h) ≤ (X : ℝ) ^ 5 * (1 + h) := by gcongr
          have e2 : (X : ℝ) ≤ (X : ℝ) ^ 5 := hp1.trans hp2
          have w694113 : (1 : ℝ) ≤ (X : ℝ) ^ 5 := w978978.trans e2
          linarith [w281942 i]

lemma v720589 (hG : w767388 G) (elim : w530654 G) : ∀ (m g : ℕ) (h : ℝ) (I : Set (MvPolynomial (Fin m) ℤ)),
    m ≤ g → 0 ≤ h → (∀ f ∈ I, v686540 g h f) → (∃ u : Fin m → AlgebraicClosure ℚ, v915932 I u) →
      ∃ u : Fin m → AlgebraicClosure ℚ, v915932 I u ∧ finrank ℚ (adjoin ℚ (Set.range u)) ≤ G^[3 * m + 1] g ∧
        ∀ i, w895888 (u i) ≤ G^[3 * m + 1] g * (1 + h) := by
  intro m
  induction m with
  | zero =>
    intro g h I _ _ _ hz
    obtain ⟨u, hu⟩ := hz
    refine ⟨u, hu, ?_, fun i ↦ i.elim0⟩
    rw [Set.range_eq_empty, adjoin_empty, IntermediateField.finrank_bot]
    have := hG.w877084 (3 * 0 + 1) g
    omega
  | succ m ih =>
    intro g h I hm hh hS hz
    have w313712 : 1 ≤ G^[3 * (m + 1) + 1] g := by
      have := hG.w877084 (3 * (m + 1) + 1) g
      omega
    by_cases w713276 : ∃ f ∈ I, f ≠ 0
    · have hX : G^[3 * m + 1] (G g) = G^[3 * m + 2] g := (Function.iterate_succ_apply G (3 * m + 1) g).symm
      have w711106 : G g ≤ G^[3 * m + 1] (G g) := hG.w016201 _ _
      obtain ⟨v, w573381, w795580, w774704⟩ := v791119 G elim (X := G^[3 * m + 1] (G g)) hm w711106 (hG.v269580 g).le hh hS w713276 hz
        fun h' I' hh' hS' hz' ↦ ih (G g) h' I' (by have := (hG.v269580 g).le; omega) hh' hS' hz'
      rw [hX] at w795580 w774704
      have w393345 : G^[3 * m + 2] g * g ≤ G^[3 * m + 3] g := hG.v904578 le_rfl (hG.w016201 _ _)
      have h2 : G^[3 * m + 2] g + G^[3 * m + 2] g ≤ G^[3 * m + 3] g := hG.v707039 le_rfl le_rfl
      have w911673 : 6 ≤ G^[3 * m + 3] g := by
        have := hG.up (hG.w397981 g) (by omega : 2 ≤ 3 * m + 3)
        omega
      have w462571 : (G^[3 * m + 2] g + G^[3 * m + 2] g) ^ 6 ≤ G^[3 * (m + 1) + 1] g := hG.v049081 h2 w911673
      refine ⟨v, w573381, w795580.trans (w393345.trans (hG.w324033 (by omega) le_rfl)), fun i ↦ (w774704 i).trans ?_⟩
      have hr : (13 : ℝ) * (G^[3 * m + 2] g : ℝ) ^ 5 ≤ G^[3 * (m + 1) + 1] g := by
        have h1 : (1 : ℝ) ≤ G^[3 * m + 2] g := by
          have := hG.w877084 (3 * m + 2) g
          exact_mod_cast (by omega : 1 ≤ G^[3 * m + 2] g)
        have hc : ((G^[3 * m + 2] g + G^[3 * m + 2] g) ^ 6 : ℕ) ≤ (G^[3 * (m + 1) + 1] g : ℝ) := by
          exact_mod_cast w462571
        push_cast at hc
        have h5 : (0 : ℝ) ≤ (G^[3 * m + 2] g : ℝ) ^ 5 := by positivity
        nlinarith
      gcongr
    · push Not at w713276
      have hbot : adjoin ℚ (Set.range (0 : Fin (m + 1) → AlgebraicClosure ℚ)) = ⊥ := by
        refine adjoin_eq_bot_iff.2 ?_
        rintro _ ⟨i, rfl⟩
        exact zero_mem _
      refine ⟨0, fun f hf ↦ by rw [w713276 f hf, map_zero], ?_, fun i ↦ ?_⟩
      · rw [hbot, IntermediateField.finrank_bot]
        exact w313712
      · rw [Pi.zero_apply, w578015]
        positivity

lemma w904758 {σ τ : Type} (e : σ ≃ τ) {g : ℕ} {h : ℝ} {P : MvPolynomial σ ℤ} (hP : v686540 g h P) :
    v686540 g h (MvPolynomial.rename e P) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_rename_le _ _).trans hP.1, ?_⟩
  rw [MvPolynomial.support_rename_of_injective e.injective,
    Finset.sum_image fun a _ b _ hab ↦ Finsupp.mapDomain_injective e.injective hab]
  simp_rw [MvPolynomial.coeff_rename_mapDomain _ e.injective]
  exact hP.2

end w830581

open w830581 in
theorem w774331 (G G' : ℕ → ℕ) (hG : v383889 1 G G') (facts : w897473.w171614 G) (elim : w530654 G) :
    w830581 G' := by
  intro g h σ _ I hcard hh hS hz
  classical
  obtain ⟨u₀, w407711⟩ := hz
  set m := Fintype.card σ
  let e : σ ≃ Fin m := Fintype.equivFin σ
  obtain ⟨w, hw, w795580, w774704⟩ := v720589 G hG.1 elim m g h (MvPolynomial.rename e '' I) hcard hh
    (by rintro _ ⟨f, hf, rfl⟩; exact w904758 e (hS f hf))
    ⟨u₀ ∘ e.symm, by
      rintro _ ⟨f, hf, rfl⟩
      rw [MvPolynomial.aeval_rename]
      convert w407711 f hf
      funext i
      simp⟩
  set u : σ → AlgebraicClosure ℚ := w ∘ e
  have hr : Set.range u = Set.range w := e.surjective.range_comp w
  set N := G^[3 * m + 1] g
  set E := adjoin ℚ (Set.range u)
  let w087680 : σ → E := fun i ↦ ⟨u i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hd : finrank ℚ E ≤ N := by
    show finrank ℚ (adjoin ℚ (Set.range u)) ≤ N
    rw [hr]
    exact w795580
  have hdr : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have htu : ∀ i, ht (w087680 i) ≤ N * (1 + h) := fun i ↦ by
    rw [w436466]
    exact w774704 (e i)
  have w048693 := hG.1
  have w723954 : ∀ k ≤ 3 * m + 3, G^[k] g ≤ G' g := fun k hk ↦ by
    have hsq : 3 * g + 3 ≤ (g + 2) ^ (g + 2) :=
      (by nlinarith : 3 * g + 3 ≤ (g + 2) ^ 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have w832365 : 3 * m + 3 ≤ G^[99] g :=
      (by omega : 3 * m + 3 ≤ 3 * g + 3).trans (hsq.trans ((w048693.2 g).trans (w048693.w324033 (i := 1) (j := 99) (by omega) le_rfl)))
    have := hG.2 g
    rw [Function.iterate_one] at this
    exact (w048693.w324033 hk le_rfl).trans ((w048693.w519721 (w832365.trans' le_rfl)).trans this)
  have hN1 : 1 + N ≤ G^[3 * m + 2] g := w048693.v707039 (by have := w048693.w877084 (3 * m + 1) g; omega) le_rfl
  have w495959 : G N = G^[3 * m + 2] g := (Function.iterate_succ_apply' G (3 * m + 1) g).symm
  have w728137 : G N * (1 + N) ≤ G' g := (w048693.v904578 (w495959.le) hN1).trans (w723954 _ le_rfl)
  have hNN : N * N ≤ G' g := (w048693.v904578 le_rfl le_rfl).trans (w723954 _ (by omega))
  have w762611 : N ≤ G' g := w723954 _ (by omega)
  refine ⟨E, inferInstance, inferInstance, w087680, ⟨hd.trans w762611, ?_⟩, ?_, fun i ↦ ?_⟩
  · have hdisc := (facts E).1 (Set.range w087680) (N * (1 + h)) (w067298 u) (by positivity)
      (by rintro _ ⟨i, rfl⟩; exact htu i)
    refine hdisc.trans ?_
    have w779249 : (G (finrank ℚ E) : ℝ) ≤ G N := by exact_mod_cast w048693.1 hd
    have hc : ((G N * (1 + N) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast w728137
    push_cast at hc
    have w271105 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    calc (G (finrank ℚ E) : ℝ) * (1 + N * (1 + h)) ≤ G N * ((1 + N) * (1 + h)) := by
          gcongr
          nlinarith
      _ = G N * (1 + N) * (1 + h) := by ring
      _ ≤ G' g * (1 + h) := by gcongr
  · intro f hf
    apply (algebraMap E (AlgebraicClosure ℚ)).injective
    have := congrArg (fun φ : MvPolynomial σ ℤ →+* AlgebraicClosure ℚ ↦ φ f) (w718945 E w087680)
    simp only [RingHom.comp_apply] at this
    rw [map_zero]
    refine this.trans ?_
    have h0 := hw _ ⟨f, hf, rfl⟩
    rw [MvPolynomial.aeval_rename] at h0
    exact h0
  · have h1 : logHeight₁ (w087680 i) = finrank ℚ E * ht (w087680 i) := by
      rw [ht]
      field_simp
    rw [h1]
    have hc : ((N * N : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hNN
    push_cast at hc
    have w490760 : (finrank ℚ E : ℝ) ≤ N := by exact_mod_cast hd
    calc (finrank ℚ E : ℝ) * ht (w087680 i) ≤ N * (N * (1 + h)) :=
          mul_le_mul w490760 (htu i) (w552000 _) (Nat.cast_nonneg _)
      _ = N * N * (1 + h) := by ring
      _ ≤ G' g * (1 + h) := by gcongr
end w387988.w530595

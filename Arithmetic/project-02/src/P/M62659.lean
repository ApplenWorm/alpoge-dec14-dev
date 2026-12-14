module
public import P.M99642
public import P.M83490

@[expose] public section

noncomputable section
namespace w387988.w430892.w870462
open NumberField MvPolynomial Module w351061 w439130.V w439130.V.w618655

namespace v745445

theorem w557432 {K F : Type} [Field K] [Field F] (z : v294081 K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := dif_pos hx

theorem w645840 {R L σ : Type} [CommSemiring R] [CommSemiring L] [Algebra R L] {f f' : σ → L}
    (h : ∀ i, f i = f' i) (q : MvPolynomial σ R) : aeval f q = aeval f' q := by
  rw [funext h]

theorem v767216 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 0 = 0 := by
  rw [w557432 z (zero_mem _)]
  exact map_zero z.φ

theorem v511997 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 1 = 1 := by
  rw [w557432 z (one_mem _)]
  exact map_one z.φ

theorem v939105 {K F : Type} [Field K] [Field F] (z : v294081 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [w557432 z (mul_mem hx hy), w557432 z hx, w557432 z hy, ← map_mul]
  rfl

theorem v854966 {K F : Type} [Field K] [Field F] (z : v294081 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [w557432 z (add_mem hx hy), w557432 z hx, w557432 z hy, ← map_add]
  rfl

theorem v082918 {K F ι : Type} [Field K] [Field F] (z : v294081 K F) (s : Finset ι) (x : ι → K)
    (hx : ∀ i ∈ s, x i ∈ z.A) : z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, v767216 z]
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, x j ∈ z.A := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, v854966 z (hx i (Finset.mem_insert_self i s)) (sum_mem hs),
      ih hs]

theorem w921950 {K F σ : Type} [Field K] [Field F] (z : v294081 K F) (x : σ → K) (hx : ∀ i, x i ∈ z.A)
    (μ : MvPolynomial σ ℤ) : aeval x μ ∈ z.A ∧ z.val (aeval x μ) = aeval (fun i => z.val (x i)) μ := by
  let xa : σ → z.A := fun i => ⟨x i, hx i⟩
  have h : aeval x μ = (aeval xa μ : z.A) :=
    (MvPolynomial.comp_aeval_apply (f := xa) (z.A.subtype : z.A →+* K).toIntAlgHom μ).symm
  have hm : aeval x μ ∈ z.A := h ▸ (aeval xa μ).2
  refine ⟨hm, ?_⟩
  rw [w557432 z hm]
  have h2 : (⟨aeval x μ, hm⟩ : z.A) = aeval xa μ := Subtype.ext h
  rw [h2]
  refine (MvPolynomial.comp_aeval_apply (f := xa) z.φ.toIntAlgHom μ).trans ?_
  exact w645840 (fun i => (w557432 z (hx i)).symm) μ

theorem w566604 {K F : Type} [Field K] [Field F] (z : v294081 K F) {x : K} (hx : x ∈ z.A)
    (μ : Polynomial ℤ) : Polynomial.aeval x μ ∈ z.A ∧ z.val (Polynomial.aeval x μ) = Polynomial.aeval (z.val x) μ := by
  let xa : z.A := ⟨x, hx⟩
  have h : Polynomial.aeval x μ = (Polynomial.aeval xa μ : z.A) :=
    Polynomial.aeval_algHom_apply (z.A.subtype : z.A →+* K).toIntAlgHom xa μ
  have hm : Polynomial.aeval x μ ∈ z.A := h ▸ (Polynomial.aeval xa μ).2
  refine ⟨hm, ?_⟩
  rw [w557432 z hm, w557432 z hx]
  have h2 : (⟨Polynomial.aeval x μ, hm⟩ : z.A) = Polynomial.aeval xa μ := Subtype.ext h
  rw [h2]
  exact (Polynomial.aeval_algHom_apply z.φ.toIntAlgHom xa μ).symm

theorem w219833 {C σ : Type} [Field C] [CharZero C] (K : IntermediateField ℚ C) (v : σ → K) (μ : MvPolynomial σ ℤ) :
    ((aeval v μ : K) : C) = aeval (fun i => (v i : C)) μ :=
  MvPolynomial.comp_aeval_apply (f := v) (K.val : K →+* C).toIntAlgHom μ

theorem w904455 {k L : Type} [Field k] [CommRing L] [Algebra k L] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (x : Fin (r + 1) → L) :
    aeval x (w607049.w809924 θ q) =
      aeval (fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) x) q := by
  refine (MvPolynomial.comp_aeval_apply
    (f := fun o : Option (Fin (r + 1)) => o.elim (C θ) (X : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k))
    (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] L).toRingHom.toIntAlgHom q).trans ?_
  refine w645840 (fun o => ?_) q
  cases o with
  | none => exact aeval_C x θ
  | some l => exact aeval_X x l

theorem w954305 {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) {q₀ q₁ : κ}
    (hq : q₀ ≠ q₁) : max 1 (f (t q₀)) ^ g * max 1 (f (t q₁)) ^ g ≤ w467246 f g t := by
  classical
  have h := Finset.prod_le_prod_of_subset_of_one_le₀ (f := fun q => max 1 (f (t q)) ^ g)
    (Finset.subset_univ {q₀, q₁}) (fun i _ => by positivity) (fun i _ _ => one_le_pow₀ (le_max_left _ _))
  rwa [Finset.prod_pair hq] at h

theorem w753383 {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) : 0 ≤ w467246 f g t :=
  Finset.prod_nonneg fun _ _ => by positivity

theorem w795537 {F σ : Type} [Field F] (f : AbsoluteValue F ℝ) {g : ℕ} (m : σ →₀ ℕ)
    (hm : ∑ i ∈ m.support, m i ≤ g) (x : σ → F) {T : ℝ} (hT : 1 ≤ T) (hx : ∀ i, f (x i) ≤ T) :
    f (∏ i ∈ m.support, x i ^ m i) ≤ T ^ g := by
  rw [map_prod]
  calc ∏ i ∈ m.support, f (x i ^ m i) ≤ ∏ i ∈ m.support, T ^ m i :=
        Finset.prod_le_prod₀ (fun i _ => apply_nonneg f _) fun i _ => by
          rw [map_pow]; exact pow_le_pow_left₀ (apply_nonneg f _) (hx i) _
    _ = T ^ ∑ i ∈ m.support, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ T ^ g := pow_le_pow_right₀ hT hm

theorem w371948 {F σ : Type} [Field F] [NumberField F] (v : InfinitePlace F) {g : ℕ}
    (q : MvPolynomial σ ℤ) (hq : v992012 g q) (x : σ → F) {T : ℝ} (hT : 1 ≤ T) (hx : ∀ i, v (x i) ≤ T) :
    v (aeval x q) ≤ 2 ^ g * T ^ g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  calc v (∑ m ∈ q.support, algebraMap ℤ F (q.coeff m) * ∏ i ∈ m.support, x i ^ m i)
        ≤ ∑ m ∈ q.support, v (algebraMap ℤ F (q.coeff m) * ∏ i ∈ m.support, x i ^ m i) :=
          AbsoluteValue.sum_le v.1 _ _
    _ ≤ ∑ m ∈ q.support, ((q.coeff m).natAbs : ℝ) * T ^ g := Finset.sum_le_sum fun m hm => by
        rw [map_mul]
        refine mul_le_mul (le_of_eq ?_) (w795537 v.1 m ((le_totalDegree hm).trans hq.1) x hT hx)
          (apply_nonneg v _) (by positivity)
        rw [eq_intCast, InfinitePlace.map_intCast, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
    _ = (∑ m ∈ q.support, ((q.coeff m).natAbs : ℝ)) * T ^ g := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 ^ g * T ^ g := mul_le_mul_of_nonneg_right (by exact_mod_cast hq.2) (by positivity)

theorem w961296 {F σ : Type} [Field F] [NumberField F] (w : FinitePlace F) {g : ℕ}
    (q : MvPolynomial σ ℤ) (hq : v992012 g q) (x : σ → F) {T : ℝ} (hT : 1 ≤ T) (hx : ∀ i, w (x i) ≤ T) :
    w (aeval x q) ≤ T ^ g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine w306279.w266678 w _ _ (by positivity) fun m hm => ?_
  rw [map_mul]
  calc w (algebraMap ℤ F (q.coeff m)) * w (∏ i ∈ m.support, x i ^ m i) ≤ 1 * T ^ g :=
        mul_le_mul (w306279.w439816 w isIntegral_algebraMap)
          (w795537 w.1 m ((le_totalDegree hm).trans hq.1) x hT hx) (apply_nonneg w _) zero_le_one
    _ = T ^ g := one_mul _

end v745445

open v745445

variable (S : w192698) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

theorem w193277 {F : Type} [Field F] (z : v294081 (gen (v220501 θ lam y)) F)
    (hx : ∀ b, v812463 (v220501 θ lam y) b ∈ z.A) (j : Fin N) (l : Fin (S.r + 1)) : v779970 S θ lam y j l ∈ z.A := by
  by_cases h0 : y (j, l) = 0
  · have h : v779970 S θ lam y j l = 0 := Subtype.ext h0
    rw [h]
    exact zero_mem _
  · have h := hx (Fintype.equivFin _ (some (.inr (j, l)))).succ
    convert h using 1
    apply Subtype.ext
    simp [v812463, w335607, v958394, v220501, v779970, h0]

theorem w455179 (g : ℕ) (hS : S.w534570 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (w605702 : ∀ i, w536890 g fun _ : Unit => lam i) {F : Type} [Field F] (z : v294081 (gen (v220501 θ lam y)) F)
    (w211035 : v961706 S θ lam y hθ ∈ z.A) (w128505 : ∀ ia, w114677 S θ lam y ia ∈ z.A)
    (q : Option (Fin p × Fin S.ω.g)) :
    ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ v992012 g μ ∧ aeval (fun _ => w903084 S θ lam y hθ z q) μ = 0 := by
  obtain ⟨_, hD, -⟩ := hS
  rcases q with _ | ia
  · obtain ⟨μ, hμ0, hμg, hμ⟩ := hD.2.1
    refine ⟨μ, hμ0, hμg, ?_⟩
    have hc : aeval (fun _ : Unit => v961706 S θ lam y hθ) μ = 0 := by
      apply Subtype.val_injective
      rw [w219833 (gen (v220501 θ lam y))]
      have h := MvPolynomial.comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k C).toIntAlgHom μ
      rw [hμ, map_zero] at h
      exact h.symm
    show aeval (fun _ => z.val (v961706 S θ lam y hθ)) μ = 0
    rw [← (w921950 z _ (fun _ => w211035) μ).2, hc, v767216]
  · obtain ⟨μ, hμ0, hμg, hμ⟩ := w605702 ia
    refine ⟨μ, hμ0, hμg, ?_⟩
    have hc : aeval (fun _ : Unit => w114677 S θ lam y ia) μ = 0 := by
      apply Subtype.val_injective
      rw [w219833 (gen (v220501 θ lam y))]
      have h := MvPolynomial.comp_aeval_apply (f := fun _ : Unit => lam ia) (algebraMap S.E C).toIntAlgHom μ
      rw [hμ, map_zero] at h
      exact h.symm
    show aeval (fun _ => z.val (w114677 S θ lam y ia)) μ = 0
    rw [← (w921950 z _ (fun _ => w128505 ia) μ).2, hc, v767216]

theorem w106572 (g : ℕ) (hS : S.w534570 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (o : Fin N → Fin (S.r + 1)) (hy : ∀ j, S.ω.w402805 (o j) (fun l => y (j, l))) {F : Type} [Field F]
    [NumberField F] (z : v294081 (gen (v220501 θ lam y)) F) (w211035 : v961706 S θ lam y hθ ∈ z.A)
    (hx : ∀ b, v812463 (v220501 θ lam y) b ∈ z.A) (j : Fin N) (b : Fin (S.r + 1))
    (hb : z.val (v779970 S θ lam y j b) ≠ 0) (l : Fin (S.r + 1)) (hl : l ∈ S.ω.Λ b) :
    z.val (v779970 S θ lam y j l) ≠ 0 := by
  obtain ⟨_, hD, -⟩ := hS
  have hρ := hD.2.2.2.2.2.2.1
  have hxA : ∀ l, v779970 S θ lam y j l ∈ z.A := w193277 S θ lam y z hx j
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  let pb : PowerBasis ℚ S.k := (IntermediateField.adjoin.powerBasis hint).map
    ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv)
  have w432456 : Polynomial.aeval (z.val (v961706 S θ lam y hθ)) (minpoly ℚ pb.gen) = 0 := by
    change Polynomial.aeval (z.val (v961706 S θ lam y hθ)) (minpoly ℚ θ) = 0
    obtain ⟨d, hd, hQ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ θ)
    have w769620 : Polynomial.aeval θ (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ)) = 0 :=
      IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ℚ θ)
    have w894379 : Polynomial.aeval (v961706 S θ lam y hθ)
        (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ)) = 0 := by
      apply Subtype.val_injective
      have h1 := Polynomial.aeval_algHom_apply ((gen (v220501 θ lam y)).val : gen (v220501 θ lam y) →+* C).toIntAlgHom
        (v961706 S θ lam y hθ) (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ))
      have h2 := Polynomial.aeval_algHom_apply (algebraMap S.k C).toIntAlgHom θ
        (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ))
      rw [w769620, map_zero] at h2
      exact h1.symm.trans h2
    have hQz := (w566604 z w211035
      (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ))).2
    rw [w894379, v767216] at hQz
    have h3 := hQz.symm
    rw [← Polynomial.aeval_map_algebraMap ℚ, hQ, ← algebraMap_smul ℚ d (minpoly ℚ θ), map_smul] at h3
    exact (smul_eq_zero.mp h3).resolve_left (by simpa using nonZeroDivisors.ne_zero hd)
  letI : Algebra S.k F := (pb.lift _ w432456).toRingHom.toAlgebra
  have hσ : algebraMap S.k F θ = z.val (v961706 S θ lam y hθ) := pb.lift_gen _ w432456
  have w579418 : ∀ i, aeval (fun l => z.val (v779970 S θ lam y j l)) (S.ρ i) = 0 := by
    intro i
    obtain ⟨q, -, hq⟩ := hρ i
    have w573381 := w921950 z (fun o : Option (Fin (S.r + 1)) => o.elim (v961706 S θ lam y hθ) (v779970 S θ lam y j))
      (by rintro (_ | l); exacts [w211035, hxA l]) q
    have h0 : aeval (fun o : Option (Fin (S.r + 1)) => o.elim (v961706 S θ lam y hθ) (v779970 S θ lam y j)) q = 0 := by
      apply Subtype.val_injective
      rw [w219833 (gen (v220501 θ lam y))]
      have h := (hy j).2.2 i
      rw [← hq, w904455] at h
      refine (w645840 (fun o => ?_) q).trans h
      cases o <;> rfl
    rw [← hq, w904455, hσ]
    refine (w645840 (fun o => ?_) q).trans (w573381.2.symm.trans (by rw [h0, v767216]))
    cases o <;> rfl
  have w660186 : w728480 S.ω.Λ (fun l => z.val (v779970 S θ lam y j l)) := by
    refine ⟨o j, (hy j).1, ?_⟩
    have h1 : v779970 S θ lam y j (o j) = 1 := Subtype.ext (hy j).2.1
    simp only [h1, v511997]
    exact one_ne_zero
  exact S.ω.unit F _ w579418 w660186 b hb l hl

private theorem w741199 (g : ℕ) (hS : S.w534570 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (n : Fin N → ℕ) {d : ℕ}
    (w107538 : Basis (Fin d) (gen (v220501 θ lam y)) (Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y))))
    {F : Type} [Field F] (z : v294081 (gen (v220501 θ lam y)) F)
    (hA : ∀ t ∈ v157218 S θ lam y hθ n w107538, t ∈ z.A) (hx : ∀ b, v812463 (v220501 θ lam y) b ∈ z.A)
    (j : Fin N) (b : Fin (S.r + 1)) (hb : z.val (v779970 S θ lam y j b) ≠ 0) (i : Fin p) (l : Fin (S.r + 1)) :
    ∃ qs : Fin S.ω.g → MvPolynomial (Option (Fin (S.r + 1))) ℤ, (∀ a, v992012 g (qs a)) ∧
      z.val (w537644 S θ lam y hθ j b i l) = ∑ a, w903084 S θ lam y hθ z (some (i, a)) *
        aeval (fun o : Option (Fin (S.r + 1)) => o.elim (w903084 S θ lam y hθ z none)
          fun m => z.val (v779970 S θ lam y j m) / z.val (v779970 S θ lam y j b)) (qs a) := by
  classical
  obtain ⟨_, hD, -⟩ := hS
  have hc : ∀ a, ∃ q, v992012 g q ∧ w607049.w809924 θ q = S.ω.c a b l :=
    fun a => hD.2.2.2.2.2.2.2 a b l
  choose qs hqs using hc
  refine ⟨qs, fun a => (hqs a).1, ?_⟩
  have hxA : ∀ m, v779970 S θ lam y j m ∈ z.A := w193277 S θ lam y z hx j
  have w569935 : ∀ m, w185648 S θ lam y j b m 0 ∈ z.A := fun m => hA _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (j, b, m, 0))))))))
  have w970366 : v961706 S θ lam y hθ ∈ z.A := hA _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_singleton_self _))))
  have w403622 : ∀ ia, w114677 S θ lam y ia ∈ z.A := fun ia => hA _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ ia))))
  have hpb : v779970 S θ lam y j b ≠ 0 := fun h => hb (by rw [h, v767216])
  have w984976 : ∀ m, w185648 S θ lam y j b m 0 = v779970 S θ lam y j m / v779970 S θ lam y j b := fun m => by
    simp [w185648]
  have w980278 : ∀ m, z.val (w185648 S θ lam y j b m 0) =
      z.val (v779970 S θ lam y j m) / z.val (v779970 S θ lam y j b) := by
    intro m
    refine eq_div_of_mul_eq hb ?_
    rw [← v939105 z (w569935 m) (hxA b), w984976, div_mul_cancel₀ _ hpb]
  let ex : Option (Fin (S.r + 1)) → gen (v220501 θ lam y) :=
    fun o => o.elim (v961706 S θ lam y hθ) fun m => w185648 S θ lam y j b m 0
  have w652061 : ∀ o, ex o ∈ z.A := by
    rintro (_ | m)
    exacts [w970366, w569935 m]
  have w759487 : w537644 S θ lam y hθ j b i l = ∑ a, w114677 S θ lam y (i, a) * aeval ex (qs a) := by
    apply Subtype.val_injective
    show ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m) / y (j, b)) (S.ω.c a b l) = _
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, w219833 (gen (v220501 θ lam y))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← (hqs a).2, w904455]
    refine congrArg₂ (· * ·) rfl (w645840 (fun o => ?_) _)
    cases o with
    | none => rfl
    | some m => simp [ex, w185648, v779970]
  rw [w759487, v082918 z _ _ fun a _ => mul_mem (w403622 _) (w921950 z ex w652061 _).1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [v939105 z (w403622 _) (w921950 z ex w652061 _).1, (w921950 z ex w652061 _).2]
  refine congrArg₂ (· * ·) rfl (w645840 (fun o => ?_) _)
  cases o with
  | none => rfl
  | some m => exact w980278 m

theorem w333792 (g : ℕ) (hS : S.w534570 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (n : Fin N → ℕ) {d : ℕ}
    (w107538 : Basis (Fin d) (gen (v220501 θ lam y)) (Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y))))
    {F : Type} [Field F] [NumberField F] (z : v294081 (gen (v220501 θ lam y)) F)
    (hA : ∀ t ∈ v157218 S θ lam y hθ n w107538, t ∈ z.A) (hx : ∀ b, v812463 (v220501 θ lam y) b ∈ z.A)
    (j : Fin N) (b : Fin (S.r + 1)) (hb : z.val (v779970 S θ lam y j b) ≠ 0) (v : InfinitePlace F)
    (w775088 : ∀ l, v (z.val (v779970 S θ lam y j l) / z.val (v779970 S θ lam y j b)) ≤ 1) (i : Fin p)
    (l : Fin (S.r + 1)) :
    v (z.val (w537644 S θ lam y hθ j b i l)) ≤
      S.ω.g * 2 ^ g * w467246 (fun x => v x) g (w903084 S θ lam y hθ z) := by
  obtain ⟨qs, hqs, heq⟩ := w741199 S θ lam y g hS hθ n w107538 z hA hx j b hb i l
  have hg : g ≠ 0 := by
    obtain ⟨_, hD, -⟩ := hS
    have := hD.2.2.2.1
    omega
  rw [heq]
  have hT : 1 ≤ max 1 (v (w903084 S θ lam y hθ z none)) := le_max_left _ _
  refine (AbsoluteValue.sum_le v.1 _ _).trans ((Finset.sum_le_sum
    (g := fun _ => 2 ^ g * w467246 (fun x => v x) g (w903084 S θ lam y hθ z)) fun a _ => ?_).trans (le_of_eq ?_))
  · rw [map_mul]
    refine (mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hg))
      (w371948 v (qs a) (hqs a) _ hT ?_) (apply_nonneg v _) (by positivity)).trans ?_
    · rintro (_ | m)
      · exact le_max_right _ _
      · exact (w775088 m).trans hT
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (w954305 (fun x => v x) g _ (Option.some_ne_none _))
        (by positivity)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem w048365 (g : ℕ) (hS : S.w534570 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (n : Fin N → ℕ) {d : ℕ}
    (w107538 : Basis (Fin d) (gen (v220501 θ lam y)) (Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y))))
    {F : Type} [Field F] [NumberField F] (z : v294081 (gen (v220501 θ lam y)) F)
    (hA : ∀ t ∈ v157218 S θ lam y hθ n w107538, t ∈ z.A) (hx : ∀ b, v812463 (v220501 θ lam y) b ∈ z.A)
    (j : Fin N) (b : Fin (S.r + 1)) (hb : z.val (v779970 S θ lam y j b) ≠ 0) (w : FinitePlace F)
    (w775088 : ∀ l, w (z.val (v779970 S θ lam y j l) / z.val (v779970 S θ lam y j b)) ≤ 1) (i : Fin p)
    (l : Fin (S.r + 1)) :
    w (z.val (w537644 S θ lam y hθ j b i l)) ≤ w467246 (fun x => w x) g (w903084 S θ lam y hθ z) := by
  obtain ⟨qs, hqs, heq⟩ := w741199 S θ lam y g hS hθ n w107538 z hA hx j b hb i l
  have hg : g ≠ 0 := by
    obtain ⟨_, hD, -⟩ := hS
    have := hD.2.2.2.1
    omega
  rw [heq]
  have hT : 1 ≤ max 1 (w (w903084 S θ lam y hθ z none)) := le_max_left _ _
  refine w306279.w266678 w _ _ (w753383 _ g _) fun a _ => ?_
  rw [map_mul]
  refine (mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hg))
    (w961296 w (qs a) (hqs a) _ hT ?_) (apply_nonneg w _) (by positivity)).trans
    (w954305 (fun x => w x) g _ (Option.some_ne_none _))
  rintro (_ | m)
  · exact le_max_right _ _
  · exact (w775088 m).trans hT

end w387988.w430892.w870462

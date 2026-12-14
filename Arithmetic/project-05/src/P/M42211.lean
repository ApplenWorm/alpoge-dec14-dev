module
public import P.M48503
public import P.M38419
public import P.M88644

@[expose] public section

noncomputable section
namespace w387988.w430892.w842550
open MvPolynomial w439130.V.w618655

private theorem w014352 {E K ι : Type} [CommRing E] [CommRing K] [Algebra E K] (v : ι → K)
    (p : MvPolynomial ι ℤ) : aeval v (MvPolynomial.map (algebraMap ℤ E) p) = aeval v p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]

theorem w869573 {E Ω ι κ ν : Type} [Field E] [IsAlgClosed E] [Field Ω] [Algebra E Ω] [Finite ν]
    (W : ι → Ω) (x : ι → E) (hWx : w309589 E W x) (a b : κ → MvPolynomial ι ℤ) (w : κ → Ω)
    (hb : ∀ j, aeval x (b j) ≠ 0) (hw : ∀ j, aeval W (b j) * w j = aeval W (a j)) (η : ν → Ω)
    (R : ν → Polynomial (MvPolynomial κ ℤ)) (hR : ∀ l, (R l).eval₂ (aeval w).toRingHom (η l) = 0)
    (hlead : ∀ l, aeval (fun j => aeval x (a j) / aeval x (b j)) (R l).leadingCoeff ≠ 0) :
    ∃ (A : Subalgebra E Ω) (φ : A →ₐ[E] E) (hW : ∀ i, W i ∈ A) (hw' : ∀ j, w j ∈ A) (hη : ∀ l, η l ∈ A),
      (∀ i, φ ⟨W i, hW i⟩ = x i) ∧ (∀ j, φ ⟨w j, hw' j⟩ = aeval x (a j) / aeval x (b j)) ∧
      ∀ l, (R l).eval₂ (aeval fun j => φ ⟨w j, hw' j⟩).toRingHom (φ ⟨η l, hη l⟩) = 0 := by
  classical
  let w353206 : MvPolynomial ι E →ₐ[E] E := aeval x
  let w059637 : MvPolynomial ι E →ₐ[E] Ω := aeval W
  let P : Ideal (MvPolynomial ι E) := RingHom.ker w353206.toRingHom
  haveI : P.IsPrime := RingHom.ker_isPrime _
  have hxu : ∀ s : P.primeCompl, IsUnit (w353206 s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 h)
  have w527015 : ∀ s : P.primeCompl, IsUnit (w059637 s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 (hWx _ h))
  let Lp := Localization.AtPrime P
  let w271016 : Lp →ₐ[E] Ω := IsLocalization.liftAlgHom w527015
  let lx : Lp →ₐ[E] E := IsLocalization.liftAlgHom hxu
  have w993194 : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : Ω),
      w271016 (IsLocalization.mk' Lp t s) = v ↔ w059637 t = w059637 s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  have w246520 : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : E),
      lx (IsLocalization.mk' Lp t s) = v ↔ w353206 t = w353206 s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  let w492462 : Subalgebra E Ω := w271016.range
  let rr : Lp →+* w492462 := (w271016.rangeRestrict : Lp →+* w492462)
  have w227885 : Function.Surjective rr := w271016.rangeRestrict_surjective
  let w796860 : Lp →+* E := lx
  have w441061 : RingHom.ker rr ≤ RingHom.ker w796860 := by
    intro z hz
    rw [RingHom.mem_ker] at hz ⊢
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    have h0 : w271016 (IsLocalization.mk' Lp t s) = 0 := by
      have := congrArg Subtype.val hz
      exact this
    rw [w993194, mul_zero] at h0
    exact (w246520 t s 0).2 (by rw [mul_zero]; exact hWx _ h0)
  let w787475 : w492462 →+* E := rr.liftOfSurjective w227885 ⟨w796860, w441061⟩
  have w078812 : ∀ z, w787475 (rr z) = lx z := fun z => rr.liftOfSurjective_comp_apply w227885 ⟨w796860, w441061⟩ z
  have hunit : ∀ z : w492462, w787475 z ≠ 0 → IsUnit z := by
    intro z hz
    obtain ⟨y, rfl⟩ := w227885 z
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    rw [w078812] at hz
    have ht : t ∈ P.primeCompl := fun ht =>
      hz ((w246520 t s 0).2 (by rw [mul_zero]; exact RingHom.mem_ker.1 ht))
    exact ((IsLocalization.AtPrime.isUnit_mk'_iff Lp P t s).2 ht).map rr
  have w246726 : ∀ p, (rr (algebraMap _ Lp p) : Ω) = w059637 p := fun p => IsLocalization.lift_eq _ _
  have w493489 : ∀ p, w787475 (rr (algebraMap _ Lp p)) = w353206 p := fun p => (w078812 _).trans (IsLocalization.lift_eq _ _)
  have w523364 : ∀ j, MvPolynomial.map (algebraMap ℤ E) (b j) ∈ P.primeCompl := fun j h =>
    hb j (by rw [← w014352 (E := E)]; exact RingHom.mem_ker.1 h)
  let w963894 : κ → w492462 := fun j => rr (IsLocalization.mk' Lp (MvPolynomial.map (algebraMap ℤ E) (a j)) ⟨_, w523364 j⟩)
  have w447218 : ∀ j, (w963894 j : Ω) = w j := fun j => by
    show w271016 _ = w j
    rw [w993194]
    show aeval W (MvPolynomial.map (algebraMap ℤ E) (a j)) = aeval W (MvPolynomial.map (algebraMap ℤ E) (b j)) * w j
    rw [w014352, w014352]
    exact (hw j).symm
  have w245573 : ∀ j, w787475 (w963894 j) = aeval x (a j) / aeval x (b j) := fun j => by
    rw [w078812, w246520]
    have := hb j
    show aeval x (MvPolynomial.map (algebraMap ℤ E) (a j)) = aeval x (MvPolynomial.map (algebraMap ℤ E) (b j)) * _
    rw [w014352, w014352]
    field_simp
  let w479606 : ι → w492462 := fun i => rr (algebraMap (MvPolynomial ι E) Lp (X i))
  have w638893 : ∀ i, (w479606 i : Ω) = W i := fun i => (w246726 _).trans (by simp [w059637])
  have w429299 : ∀ i, w787475 (w479606 i) = x i := fun i => (w493489 _).trans (by simp [w353206])
  let ρ : MvPolynomial κ ℤ →+* w492462 := (aeval w963894 : MvPolynomial κ ℤ →ₐ[ℤ] w492462).toRingHom
  have hρ : (algebraMap w492462 Ω).comp ρ = (aeval w).toRingHom :=
    MvPolynomial.ringHom_ext (fun n => by simp [ρ]) (fun j => by simp [ρ, w447218])
  have w133902 : w787475.comp ρ = (aeval fun j => aeval x (a j) / aeval x (b j)).toRingHom :=
    MvPolynomial.ringHom_ext (fun n => by simp [ρ]) (fun j => by simp [ρ, w245573])
  have hint : ∀ l, IsIntegral w492462 (η l) := by
    intro l
    have hu0 : w787475 (ρ (R l).leadingCoeff) ≠ 0 := by
      rw [← RingHom.comp_apply, w133902]; exact hlead l
    obtain ⟨u, hu⟩ := hunit _ hu0
    have w713276 : ρ (R l).leadingCoeff ≠ 0 := fun h => hu0 (by rw [h, map_zero])
    have hlc : ((R l).map ρ).leadingCoeff = ρ (R l).leadingCoeff :=
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ρ w713276
    refine ⟨Polynomial.C (↑u⁻¹ : w492462) * (R l).map ρ,
      Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [hlc, ← hu, Units.inv_mul]), ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_map, hρ, hR l, mul_zero]
  let S' : Subalgebra w492462 Ω := Algebra.adjoin w492462 (Set.range η)
  have hS' : ∀ y : S', IsIntegral w492462 (y : Ω) := fun y =>
    (mem_integralClosure_iff w492462 Ω).1 (Algebra.adjoin_le (Set.range_subset_iff.2 fun l =>
      (mem_integralClosure_iff w492462 Ω).2 (hint l)) y.2)
  obtain ⟨ψ, hψ, -⟩ := w387988.w430892.w100154.v973109 (R := w492462) (S := S') (F := Ω) (L := E)
    (fun _ _ h => Subtype.ext h) S'.val 1 one_ne_zero (fun y => ⟨0, by simpa using hS' y⟩) w787475 (by simp)
  let A : Subalgebra E Ω := S'.restrictScalars E
  have hcomm : ∀ e : E, ψ (algebraMap w492462 S' (algebraMap E w492462 e)) = e := fun e => by
    rw [← RingHom.comp_apply, hψ]
    have : algebraMap E w492462 e = rr (algebraMap _ Lp (C e)) := Subtype.ext (by rw [w246726]; simp [w059637])
    rw [this, w493489]
    simp [w353206]
  let f : A →+* S' := RingHom.codRestrict (A.val : A →+* Ω) S' fun z => (Subalgebra.mem_restrictScalars E).1 z.2
  have hf : ∀ z : A, (f z : Ω) = z := fun z => rfl
  have w970366 : ∀ e : E, (ψ.comp f) (algebraMap E A e) = e := fun e => by
    have h : f (algebraMap E A e) = algebraMap w492462 S' (algebraMap E w492462 e) := Subtype.ext (by
      rw [hf, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap]
      exact (IsScalarTower.algebraMap_apply E w492462 Ω e))
    rw [RingHom.comp_apply, h]
    exact hcomm e
  obtain ⟨φ, hφψ⟩ : ∃ φ : A →ₐ[E] E, ∀ (v : Ω) (h : v ∈ A), φ ⟨v, h⟩ = ψ ⟨v, h⟩ :=
    ⟨{ toRingHom := ψ.comp f, commutes' := w970366 }, fun v h => rfl⟩
  have hRS : ∀ r : w492462, (r : Ω) ∈ A := fun r => (Subalgebra.mem_restrictScalars E).2 (S'.algebraMap_mem r)
  have w712313 : ∀ i, W i ∈ A := fun i => by rw [← w638893 i]; exact hRS _
  have w056385 : ∀ j, w j ∈ A := fun j => by rw [← w447218 j]; exact hRS _
  have w355243 : ∀ l, η l ∈ A := fun l => (Subalgebra.mem_restrictScalars E).2 (Algebra.subset_adjoin ⟨l, rfl⟩)
  have w107972 : ∀ (v : Ω) (r : w492462), (r : Ω) = v → ∀ h : v ∈ A, φ ⟨v, h⟩ = w787475 r := by
    rintro v r rfl h
    have e : (⟨r, h⟩ : S') = algebraMap w492462 S' r := Subtype.ext (Subalgebra.coe_algebraMap S' r).symm
    exact (hφψ _ h).trans ((congrArg ψ e).trans (RingHom.congr_fun hψ r))
  have hφw : (fun j => φ ⟨w j, w056385 j⟩) = fun j => aeval x (a j) / aeval x (b j) :=
    funext fun j => by rw [w107972 (w j) (w963894 j) (w447218 j) (w056385 j), w245573 j]
  refine ⟨A, φ, w712313, w056385, w355243, fun i => by rw [w107972 (W i) (w479606 i) (w638893 i) (w712313 i), w429299 i],
    fun j => by rw [w107972 (w j) (w963894 j) (w447218 j) (w056385 j), w245573 j], fun l => ?_⟩
  rw [hφw, hφψ]
  let ρ' : MvPolynomial κ ℤ →+* S' := (algebraMap w492462 S').comp ρ
  have w616323 : ∀ p, (ρ' p : Ω) = aeval w p := fun p => by
    rw [RingHom.comp_apply, Subalgebra.coe_algebraMap]
    exact RingHom.congr_fun hρ p
  have h0 : (R l).eval₂ ρ' ⟨η l, w355243 l⟩ = 0 := by
    apply Subtype.ext
    have h1 := Polynomial.hom_eval₂ (R l) ρ' S'.val.toRingHom ⟨η l, w355243 l⟩
    have hc : S'.val.toRingHom.comp ρ' = (aeval w).toRingHom := RingHom.ext fun p => w616323 p
    rw [hc] at h1
    exact h1.trans (hR l)
  have h2 := Polynomial.hom_eval₂ (R l) ρ' ψ ⟨η l, w355243 l⟩
  have hc : ψ.comp ρ' = (aeval fun j => aeval x (a j) / aeval x (b j)).toRingHom :=
    RingHom.ext fun p => by
      have h3 := RingHom.congr_fun hψ (ρ p)
      have h4 := RingHom.congr_fun w133902 p
      rw [RingHom.comp_apply] at h3 h4
      rw [RingHom.comp_apply, ← h4, ← h3]
      rfl
  rw [h0, map_zero, hc] at h2
  exact h2.symm

private def w751275 {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) : κ ⊕ κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun j => m j) fun j => d - m j)

private theorem w303425 {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) : w751275 d m (Sum.inl j) = m j :=
  rfl

private theorem w012184 {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) :
    w751275 d m (Sum.inr j) = d - m j :=
  rfl

private theorem w189298 {κ : Type} [Fintype κ] (d : ℕ) : Function.Injective (w751275 (κ := κ) d) :=
  fun m m' h => Finsupp.ext fun j => by simpa [w303425] using congrArg (fun s => s (Sum.inl j)) h

private def w475112 {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) : MvPolynomial (κ ⊕ κ) ℤ :=
  ∑ m ∈ f.support, monomial (w751275 d m) (f.coeff m)

private theorem w262318 {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) (m : κ →₀ ℕ) :
    (w475112 d f).coeff (w751275 d m) = f.coeff m := by
  classical
  simp only [w475112, coeff_sum, coeff_monomial, (w189298 d).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.1 h).symm

private theorem w559420 {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) :
    ∀ s ∈ (w475112 d f).support, ∃ m ∈ f.support, w751275 d m = s := by
  classical
  intro s hs
  obtain ⟨m, hm, hs'⟩ := Finset.mem_biUnion.1 (support_sum hs)
  exact ⟨m, hm, (Finset.mem_singleton.1 (support_monomial_subset hs')).symm⟩

private theorem w770345 {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) :
    ∑ s ∈ (w475112 d f).support, ((w475112 d f).coeff s).natAbs ≤ ∑ m ∈ f.support, (f.coeff m).natAbs := by
  calc ∑ s ∈ (w475112 d f).support, ((w475112 d f).coeff s).natAbs
      ≤ ∑ s ∈ f.support.image (w751275 d), ((w475112 d f).coeff s).natAbs :=
        Finset.sum_le_sum_of_subset fun s hs => by
          obtain ⟨m, hm, rfl⟩ := w559420 d f s hs
          exact Finset.mem_image.2 ⟨m, hm, rfl⟩
    _ = ∑ m ∈ f.support, (f.coeff m).natAbs := by
        rw [Finset.sum_image fun m _ m' _ h => w189298 d h]
        simp only [w262318]

private theorem w548430 {κ : Type} [Fintype κ] {d : ℕ} {f : MvPolynomial κ ℤ} (hf : f.totalDegree ≤ d)
    {m : κ →₀ ℕ} (hm : m ∈ f.support) : ∑ j, m j ≤ d := by
  have h := (le_totalDegree hm).trans hf
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private theorem w692107 {κ : Type} [Fintype κ] {d : ℕ} {f : MvPolynomial κ ℤ} (hf : f.totalDegree ≤ d) :
    (w475112 d f).totalDegree ≤ d + Fintype.card κ * d := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type]
  simp only [id, w303425, w012184]
  refine Nat.add_le_add (w548430 hf hm) ?_
  calc ∑ j, (d - m j) ≤ ∑ _j : κ, d := Finset.sum_le_sum fun j _ => Nat.sub_le _ _
    _ = Fintype.card κ * d := by simp

private theorem w212706 {κ F : Type} [Fintype κ] [CommRing F] {d : ℕ} {f : MvPolynomial κ ℤ}
    (hf : f.totalDegree ≤ d) (A B u : κ → F) (hAB : ∀ j, A j = B j * u j) :
    aeval (Sum.elim A B) (w475112 d f) = (∏ j, B j ^ d) * aeval u f := by
  conv_rhs => rw [f.as_sum]
  rw [w475112, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have w242643 : ∀ j, m j ≤ d := fun j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (w548430 hf hm)
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type]
  simp only [w303425, w012184, Sum.elim_inl, Sum.elim_inr, hAB]
  have : (∏ j, (B j * u j) ^ m j) * ∏ j, B j ^ (d - m j) = (∏ j, B j ^ d) * ∏ j, u j ^ m j := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (w242643 j)]
  rw [this]
  ring

theorem w707602 {E Ω ι κ : Type} [Field E] [Field Ω] [Algebra E Ω] [Fintype κ] {G : ℕ → ℕ} (hG : w767388 G)
    {M g' g'' : ℕ} (hM : G (g' + g'' + Fintype.card κ) ≤ M) (W : ι → Ω) (x : ι → E)
    (w132038 : ∀ h : MvPolynomial ι ℤ, v992012 M h → aeval W h ≠ 0 → aeval x h ≠ 0) (a b : κ → MvPolynomial ι ℤ)
    (hab : ∀ j, v992012 g' (a j) ∧ v992012 g' (b j)) (w : κ → Ω) (hb : ∀ j, aeval W (b j) ≠ 0)
    (hw : ∀ j, aeval W (b j) * w j = aeval W (a j)) (f : MvPolynomial κ ℤ) (hf : v992012 g'' f)
    (hfw : aeval w f ≠ 0) : aeval (fun j => aeval x (a j) / aeval x (b j)) f ≠ 0 := by
  classical
  set c := Fintype.card κ
  set B := g' + g'' + c
  have h1 : B ≤ (B + 2) ^ B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · rw [h]; exact Nat.zero_le _
    · exact (Nat.le_add_right B 2).trans (Nat.le_self_pow (by omega) _)
  have w462571 : (B + 2) ^ (B + 2) = (B + 2) ^ B * ((B + 2) * (B + 2)) := by rw [pow_add, sq]
  have w332441 : (B + 2) ^ (B + 2) ≤ M := (hG.2 B).trans hM
  have key : (g'' + c * g'') + (g'' + c * g'') * g' ≤ M := by
    refine le_trans ?_ w332441
    rw [w462571]
    calc (g'' + c * g'') + (g'' + c * g'') * g' = g'' * ((1 + c) * (1 + g')) := by ring
      _ ≤ B * ((B + 2) * (B + 2)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (B + 2) ^ B * ((B + 2) * (B + 2)) := Nat.mul_le_mul h1 le_rfl
  have w998494 : g' ≤ M := le_trans (by omega) (h1.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans w332441))
  have hbx : ∀ j, aeval x (b j) ≠ 0 := fun j =>
    w132038 (b j) ((w951798 ι ι g' M (b j) (b j)).1 w998494 (hab j).2) (hb j)
  have hF : v992012 (g'' + c * g'') (w475112 g'' f) :=
    ⟨w692107 hf.1, (w770345 g'' f).trans
      (hf.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))⟩
  have hsum : ∀ n, v992012 g' (Sum.elim a b n) := Sum.rec (fun j => (hab j).1) (fun j => (hab j).2)
  have hH := (w951798 (κ ⊕ κ) ι (g'' + c * g'') g' (w475112 g'' f) (w475112 g'' f)).2.2.2.2.2.2.2.2.2.2.2.1
    hF (Sum.elim a b) hsum
  have hcomp : ∀ {F : Type} [CommRing F] (v : ι → F), aeval v (aeval (Sum.elim a b) (w475112 g'' f)) =
      aeval (Sum.elim (fun j => aeval v (a j)) fun j => aeval v (b j)) (w475112 g'' f) := by
    intro F _ v
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have e : (fun n => aeval v (Sum.elim a b n)) = Sum.elim (fun j => aeval v (a j)) fun j => aeval v (b j) :=
      funext fun n => by cases n <;> rfl
    rw [e]
  have w676292 : aeval W (aeval (Sum.elim a b) (w475112 g'' f)) ≠ 0 := by
    rw [hcomp, w212706 hf.1 _ _ w fun j => (hw j).symm]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hb j)) hfw
  have hxH := w132038 _ ((w951798 ι ι _ M (aeval (Sum.elim a b) (w475112 g'' f)) (aeval (Sum.elim a b) (w475112 g'' f))).1 key hH) w676292
  rw [hcomp, w212706 hf.1 _ _ (fun j => aeval x (a j) / aeval x (b j)) fun j => by
    have := hbx j; field_simp] at hxH
  exact right_ne_zero_of_mul hxH

end w387988.w430892.w842550

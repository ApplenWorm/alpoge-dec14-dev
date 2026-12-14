module
public import P.M58529
public import P.M60496
public import P.M45742
public import P.M30491

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory Filter Topology w977985

private theorem w179900 {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {n : ℕ} (f : M [⋀^Fin n]→ₗ[R] N)
    (A : Matrix (Fin n) (Fin n) R) (w : Fin n → M) :
    f (fun j => ∑ k, A j k • w k) = A.det • f w := by
  classical
  have h1 : f (fun j => ∑ k, A j k • w k) =
      ∑ p : Fin n → Fin n, (∏ j, A j (p j)) • f (fun j => w (p j)) := by
    have := (f : MultilinearMap R (fun _ : Fin n => M) N).map_sum (fun j k => A j k • w k)
    rw [AlternatingMap.coe_multilinearMap] at this
    rw [this]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (f : MultilinearMap R (fun _ : Fin n => M) N).map_smul_univ (fun j => A j (p j))
      (fun j => w (p j))
  have h2 : ∑ p : Fin n → Fin n, (∏ j, A j (p j)) • f (fun j => w (p j)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n → Fin n => Function.Bijective p),
        (∏ j, A j (p j)) • f (fun j => w (p j)) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_).symm
    have hnb : ¬ Function.Injective p := fun hi =>
      hp (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finite.injective_iff_bijective.1 hi⟩)
    rw [f.map_eq_zero_of_not_injective (fun j => w (p j))
      (fun hi => hnb (Function.Injective.of_comp (f := w) hi)), smul_zero]
  have h3 : ∑ p ∈ Finset.univ.filter (fun p : Fin n → Fin n => Function.Bijective p),
        (∏ j, A j (p j)) • f (fun j => w (p j)) =
      ∑ σ : Equiv.Perm (Fin n), (∏ j, A j (σ j)) • f (fun j => w (σ j)) :=
    Finset.sum_bij (fun p h => Equiv.ofBijective p (Finset.mem_filter.1 h).2)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by injection h)
      (fun b _ => ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.bijective⟩,
        Equiv.coe_fn_injective rfl⟩) fun _ _ => rfl
  rw [h1, h2, h3, ← Matrix.det_transpose, Matrix.det_apply', Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hp : f (fun j => w (σ j)) = Equiv.Perm.sign σ • f w := f.map_perm w σ
  rw [hp]
  simp only [Matrix.transpose_apply, Units.smul_def]
  rw [← Int.cast_smul_eq_zsmul R, smul_smul, mul_comm]

private theorem w714956 {L K : Type} [Field L] [Field K] [Algebra L K]
    [CharZero L] {g : ℕ} (x : Fin g → K) (hx : IsTranscendenceBasis L x) :
    LinearIndependent K (fun j => KaehlerDifferential.D L K (x j)) ∧
      Submodule.span K (Set.range fun j => KaehlerDifferential.D L K (x j)) = ⊤ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have := hx.isAlgebraic_field
  have : Algebra.IsSeparable (IntermediateField.adjoin L (Set.range x)) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact w313423 w037032 w770619 L K g x
    ⟨hx, inferInstance⟩

private theorem w796600 {L K : Type} [Field L] [Field K] [Algebra L K] [CharZero L]
    {g : ℕ} (x : Fin g → K) (hx : IsTranscendenceBasis L x) :
    ∃ δ : Fin g → Derivation L K K, (∀ k l, δ k (x l) = if l = k then 1 else 0) ∧
      ∀ a, KaehlerDifferential.D L K a = ∑ k, δ k a • KaehlerDifferential.D L K (x k) := by
  classical
  obtain ⟨hli, w217862⟩ := w714956 x hx
  let b := Module.Basis.mk hli w217862.ge
  have hb : ∀ k, b k = KaehlerDifferential.D L K (x k) := fun k => by
    simp [b, Module.Basis.mk_apply]
  refine ⟨fun k => (b.coord k).compDer (KaehlerDifferential.D L K), fun k l => ?_, fun a => ?_⟩
  · change b.coord k (KaehlerDifferential.D L K (x l)) = _
    rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  · change _ = ∑ k, b.coord k (KaehlerDifferential.D L K a) • _
    conv_lhs => rw [← b.sum_repr (KaehlerDifferential.D L K a)]
    simp only [Module.Basis.coord_apply, hb]

private theorem w840147 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
    (m : w219925 L K g) (δ : Fin g → Derivation L K K)
    (hδ : ∀ a, KaehlerDifferential.D L K a =
      ∑ k, δ k a • KaehlerDifferential.D L K (m.coord k : K)) (r : Fin g → K) :
    exteriorPower.ιMulti K g (fun j => KaehlerDifferential.D L K (r j)) =
      ((Matrix.of fun j k => δ k (r j)).det / (m.coeff : K)) • m.w876779 L K := by
  have hc : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have w908846 : (fun j => KaehlerDifferential.D L K (r j)) = fun j =>
      ∑ k, (Matrix.of fun j k => δ k (r j)) j k • KaehlerDifferential.D L K (m.coord k : K) := by
    funext j
    rw [hδ (r j)]
    simp only [Matrix.of_apply]
  rw [w908846, w179900, w219925.w876779, smul_smul, Algebra.algebraMap_self,
    RingHom.id_apply, div_mul_cancel₀ _ hc]
  simp only [RingHom.id_apply]

section Analytic

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F}
  {hM : 0 < M}

private def w122264 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (δ : Fin g → Derivation L (w508860 hM ρ) (w508860 hM ρ))
    (x : Fin g → w508860 hM ρ) (a : w508860 hM ρ) : Prop :=
  ∀ᶠ z in w725946 g, HasFDerivAt (w912755 i τ a)
    (∑ k, w912755 i τ (δ k a) z • fderiv ℂ (w912755 i τ (x k)) z) z

private theorem w104953 (hS : w192698 i τ ρ)
    {δ : Fin g → Derivation L (w508860 hM ρ) (w508860 hM ρ)}
    {x : Fin g → w508860 hM ρ}
    (w223827 : ∀ k l, δ k (x l) = if l = k then 1 else 0) (l : Fin g) : w122264 i τ δ x (x l) := by
  filter_upwards [w784208 (hM := hM) hS (1 : L),
    w784208 (hM := hM) hS (0 : L), w690907 hS (x l)]
    with z w922698 w333658 hd
  simp only [map_one, map_zero] at w922698 w333658
  have w220495 : ∀ k, w912755 i τ (δ k (x l)) z • fderiv ℂ (w912755 i τ (x k)) z =
      if l = k then fderiv ℂ (w912755 i τ (x k)) z else 0 := by
    intro k
    rw [w223827 k l]
    split_ifs <;> simp [w922698, w333658]
  simp_rw [w220495]
  simpa using hd.hasFDerivAt

private theorem w135298 (hS : w192698 i τ ρ)
    {δ : Fin g → Derivation L (w508860 hM ρ) (w508860 hM ρ)}
    {x : Fin g → w508860 hM ρ} (l : L) :
    w122264 i τ δ x (algebraMap L (w508860 hM ρ) l) := by
  filter_upwards [w784208 (hM := hM) hS (0 : L),
    w882264 (w784208 (hM := hM) hS l)] with z w333658 hn
  simp only [map_zero] at w333658
  simp only [Derivation.map_algebraMap, w333658, zero_smul, Finset.sum_const_zero]
  exact (hasFDerivAt_const (i l) z).congr_of_eventuallyEq hn

private theorem w805484 (hS : w192698 i τ ρ)
    {δ : Fin g → Derivation L (w508860 hM ρ) (w508860 hM ρ)}
    {x : Fin g → w508860 hM ρ} {a b : w508860 hM ρ}
    (ha : w122264 i τ δ x a) (hb : w122264 i τ δ x b) : w122264 i τ δ x (a + b) := by
  filter_upwards [ha, hb, w882264 (w051883 hS a b),
    Filter.eventually_all.2 fun k => w051883 hS (δ k a) (δ k b)] with z hza hzb hn hk
  have h := (hza.add hzb).congr_of_eventuallyEq hn
  convert h using 1
  simp only [map_add, hk, add_smul, Finset.sum_add_distrib]

private theorem w026359 (hS : w192698 i τ ρ)
    {δ : Fin g → Derivation L (w508860 hM ρ) (w508860 hM ρ)}
    {x : Fin g → w508860 hM ρ} {a b : w508860 hM ρ}
    (ha : w122264 i τ δ x a) (hb : w122264 i τ δ x b) : w122264 i τ δ x (a * b) := by
  have hk : ∀ᶠ z in w725946 g, ∀ k, w912755 i τ (δ k (a * b)) z =
      w912755 i τ a z * w912755 i τ (δ k b) z + w912755 i τ b z * w912755 i τ (δ k a) z := by
    refine Filter.eventually_all.2 fun k => ?_
    filter_upwards [w051883 hS (a * δ k b) (b * δ k a), w518967 hS a (δ k b),
      w518967 hS b (δ k a)] with z h1 h2 h3
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h1, h2, h3]
  filter_upwards [ha, hb, w882264 (w518967 hS a b), hk] with z hza hzb hn hk
  have h := (hza.mul hzb).congr_of_eventuallyEq hn
  convert h using 1
  simp only [hk, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

private theorem w077493 (hS : w192698 i τ ρ)
    {δ : Fin g → Derivation L (w508860 hM ρ) (w508860 hM ρ)}
    {x : Fin g → w508860 hM ρ} {a : w508860 hM ρ}
    (ha : w122264 i τ δ x a) : w122264 i τ δ x a⁻¹ := by
  by_cases ha0 : a = 0
  · subst ha0
    have h := w135298 (δ := δ) (x := x) hS (0 : L)
    rw [map_zero] at h
    rwa [inv_zero]
  have hk : ∀ᶠ z in w725946 g, ∀ k, w912755 i τ (δ k a⁻¹) z =
      -((w912755 i τ a z)⁻¹ ^ 2 * w912755 i τ (δ k a) z) := by
    refine Filter.eventually_all.2 fun k => ?_
    filter_upwards [w205783 hS (a⁻¹ ^ 2 * δ k a), w518967 hS (a⁻¹ ^ 2) (δ k a),
      w058991 hS a⁻¹ 2, w310312 hS a] with z h1 h2 h3 h4
    rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul, h1, h2, h3, h4]
  filter_upwards [ha, w045374 hS ha0, w882264 (w310312 hS a), hk]
    with z hza w713276 hn hk
  have h := ((hasFDerivAt_inv w713276).comp z hza).congr_of_eventuallyEq hn
  convert h using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, hk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem w787368 (hS : w192698 i τ ρ)
    {δ : Fin g → Derivation L (w508860 hM ρ) (w508860 hM ρ)}
    {x : Fin g → w508860 hM ρ} {a : w508860 hM ρ}
    (q : Polynomial (w508860 hM ρ)) (hq : ∀ n, w122264 i τ δ x (q.coeff n))
    (h0 : q.eval a = 0) (h1 : q.derivative.eval a ≠ 0) : w122264 i τ δ x a := by
  classical
  set s := Finset.range (q.natDegree + 1) with hs
  have w000881 : q.eval a = ∑ n ∈ s, q.coeff n * a ^ n := Polynomial.eval_eq_sum_range a
  have w197245 : q.derivative.eval a =
      ∑ n ∈ s, q.coeff n * (n : w508860 hM ρ) * a ^ (n - 1) := by
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range]
    intro n
    simp
  set D := ∑ n ∈ s, q.coeff n * (n : w508860 hM ρ) * a ^ (n - 1) with w134855
  have hD : D ≠ 0 := by rwa [w197245] at h1
  set u : Fin g → w508860 hM ρ := fun k => ∑ n ∈ s, a ^ n * δ k (q.coeff n)
    with w657862
  have w865852 : ∀ k, δ k a = -u k * D⁻¹ := by
    intro k
    have h := congrArg (δ k) h0
    rw [w000881, map_sum, map_zero] at h
    have w220495 : ∀ n ∈ s, δ k (q.coeff n * a ^ n) = a ^ n * δ k (q.coeff n) +
        q.coeff n * (n : w508860 hM ρ) * a ^ (n - 1) * δ k a := by
      intro n _
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl w220495, Finset.sum_add_distrib, ← Finset.sum_mul] at h
    rw [← div_eq_mul_inv, eq_div_iff hD]
    simp only [w657862]
    linear_combination h
  have e1 : ∀ᶠ w in w725946 g,
      (∑ n ∈ s, w912755 i τ (q.coeff n) w * w912755 i τ a w ^ n) = 0 := by
    filter_upwards [w784208 (hM := hM) hS 0, w462716 hS s (fun n => q.coeff n * a ^ n),
      (eventually_all_finset s).2 fun n _ => w518967 hS (q.coeff n) (a ^ n),
      (eventually_all_finset s).2 fun n _ => w058991 hS a n] with w hw0 w317757 w911705 w620232
    simp only [map_zero] at hw0
    rw [← h0, w000881, w317757] at hw0
    rw [← hw0]
    exact Finset.sum_congr rfl fun n hn => by rw [w911705 n hn, w620232 n hn]
  have w791086 := w882264 e1
  have w121947 : ∀ᶠ w in w725946 g, w912755 i τ D w =
      ∑ n ∈ s, w912755 i τ (q.coeff n) w * (n : ℂ) * w912755 i τ a w ^ (n - 1) := by
    filter_upwards [w462716 hS s (fun n => q.coeff n * (n : w508860 hM ρ) * a ^ (n - 1)),
      (eventually_all_finset s).2 fun n _ => w518967 hS (q.coeff n * (n : w508860 hM ρ)) (a ^ (n - 1)),
      (eventually_all_finset s).2 fun n _ => w518967 hS (q.coeff n) (n : w508860 hM ρ),
      (eventually_all_finset s).2 fun n _ => w784208 (hM := hM) hS (n : L),
      (eventually_all_finset s).2 fun n _ => w058991 hS a (n - 1)] with w hsum hm1 w304552 hc hp
    rw [w134855, hsum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := hc n hn
    rw [map_natCast, map_natCast] at hn'
    rw [hm1 n hn, w304552 n hn, hn', hp n hn]
  have w012213 : ∀ᶠ w in w725946 g, ∀ k, w912755 i τ (u k) w =
      ∑ n ∈ s, w912755 i τ a w ^ n * w912755 i τ (δ k (q.coeff n)) w := by
    refine eventually_all.2 fun k => ?_
    filter_upwards [w462716 hS s (fun n => a ^ n * δ k (q.coeff n)),
      (eventually_all_finset s).2 fun n _ => w518967 hS (a ^ n) (δ k (q.coeff n)),
      (eventually_all_finset s).2 fun n _ => w058991 hS a n] with w hsum hm hp
    rw [w657862]
    simp only
    rw [hsum]
    exact Finset.sum_congr rfl fun n hn => by rw [hm n hn, hp n hn]
  have w333905 : ∀ᶠ w in w725946 g, ∀ k,
      w912755 i τ (δ k a) w = -w912755 i τ (u k) w * (w912755 i τ D w)⁻¹ := by
    refine eventually_all.2 fun k => ?_
    filter_upwards [w518967 hS (-u k) D⁻¹, w205783 hS (u k), w310312 hS D]
      with w hm hn hi
    rw [w865852 k, hm, hn, hi]
  filter_upwards [w791086, w121947, w012213, w333905, w045374 hS hD, w690907 hS a,
    (eventually_all_finset s).2 fun n _ => hq n] with z w333658 w201816 hzu w761285 w260390 w775185 w904699
  set dX : Fin g → (Fin g → ℂ) →L[ℂ] ℂ := fun k => fderiv ℂ (w912755 i τ (x k)) z with w311473
  set w015032 := fderiv ℂ (w912755 i τ a) z with hda
  have hderiv : HasFDerivAt (fun w => ∑ n ∈ s, w912755 i τ (q.coeff n) w * w912755 i τ a w ^ n)
      (∑ n ∈ s, (w912755 i τ (q.coeff n) z • ((n • w912755 i τ a z ^ (n - 1)) • w015032) +
        w912755 i τ a z ^ n • ∑ k, w912755 i τ (δ k (q.coeff n)) z • dX k)) z := by
    refine HasFDerivAt.fun_sum fun n hn => ?_
    exact (w904699 n hn).mul (w775185.hasFDerivAt.pow n)
  have w579418 : HasFDerivAt (fun w => ∑ n ∈ s, w912755 i τ (q.coeff n) w * w912755 i τ a w ^ n)
      (0 : (Fin g → ℂ) →L[ℂ] ℂ) z :=
    (hasFDerivAt_const (0 : ℂ) z).congr_of_eventuallyEq w333658
  have hf' := hderiv.unique w579418
  have hgoal : (∑ k, w912755 i τ (δ k a) z • dX k) = w015032 := by
    ext v
    have w573381 := congrArg (fun f : (Fin g → ℂ) →L[ℂ] ℂ => f v) hf'
    simp only [FunLike.coe_sum, FunLike.coe_add,
      FunLike.coe_smul, FunLike.coe_zero, Finset.sum_apply,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, nsmul_eq_mul] at w573381
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, w761285, hzu, w201816]
    rw [w201816] at w260390
    set D' := ∑ n ∈ s, w912755 i τ (q.coeff n) z * (n : ℂ) * w912755 i τ a z ^ (n - 1)
    have hW : (∑ k, -(∑ n ∈ s, w912755 i τ a z ^ n * w912755 i τ (δ k (q.coeff n)) z) * D'⁻¹ *
        dX k v) = -(∑ n ∈ s, w912755 i τ a z ^ n *
          ∑ k, w912755 i τ (δ k (q.coeff n)) z * dX k v) * D'⁻¹ := by
      simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_)
      ring
    have hV : D' * w015032 v + ∑ n ∈ s, w912755 i τ a z ^ n *
        ∑ k, w912755 i τ (δ k (q.coeff n)) z * dX k v = 0 := by
      rw [← w573381, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hW]
    field_simp
    linear_combination -hV
  rw [hgoal]
  exact w775185.hasFDerivAt

private theorem w010819 [CharZero L] (hS : w192698 i τ ρ)
    {δ : Fin g → Derivation L (w508860 hM ρ) (w508860 hM ρ)}
    {x : Fin g → w508860 hM ρ}
    (w223827 : ∀ k l, δ k (x l) = if l = k then 1 else 0) (hx : IsTranscendenceBasis L x)
    (a : w508860 hM ρ) : w122264 i τ δ x a := by
  set E := IntermediateField.adjoin L (Set.range x)
  have hE : ∀ e ∈ E, w122264 i τ δ x e := by
    intro e he
    induction he using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      exact w104953 hS w223827 l
    | algebraMap l => exact w135298 hS l
    | add y z _ _ hy hz => exact w805484 hS hy hz
    | inv y _ hy => exact w077493 hS hy
    | mul y z _ _ hy hz => exact w026359 hS hy hz
  have : Algebra.IsAlgebraic E (w508860 hM ρ) := hx.isAlgebraic_field
  have : CharZero (w508860 hM ρ) :=
    charZero_of_injective_algebraMap (algebraMap L (w508860 hM ρ)).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  have : Algebra.IsSeparable E (w508860 hM ρ) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hsep : (minpoly E a).Separable := Algebra.IsSeparable.isSeparable E a
  refine w787368 hS ((minpoly E a).map (algebraMap E _)) (fun n => ?_) ?_ ?_
  · rw [Polynomial.coeff_map]
    exact hE _ (minpoly E a |>.coeff n).2
  · rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval E a
  · rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval E a)

end Analytic

theorem w130501 : w428899 := by
  intro hAn w115381 g M hM τ hτ L _ i F _ _ ρ hρ m r
  have hS : w192698 i τ ρ := ⟨hρ, fun c => differentiableOn_univ.1 (hAn g M τ hτ c).differentiableOn,
    fun Q hQ => w115381 g M τ hτ L i Q hQ⟩
  have : CharZero L := RingHom.charZero i
  obtain ⟨δ, w223827, hδ⟩ := w796600 (fun j => (m.coord j : w508860 hM ρ))
    m.isTranscendenceBasis
  set A : Matrix (Fin g) (Fin g) (w508860 hM ρ) := Matrix.of fun j k => δ k (r j) with hA
  have hc : (m.coeff : w508860 hM ρ) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  refine ⟨A.det / (m.coeff : w508860 hM ρ), w840147 m δ hδ r, ?_⟩
  apply w290909
  have hT : ∀ᶠ z in w725946 g, ∀ j, HasFDerivAt (w912755 i τ (r j))
      (∑ k, w912755 i τ (δ k (r j)) z •
        fderiv ℂ (w912755 i τ (m.coord k : w508860 hM ρ)) z) z :=
    eventually_all.2 fun j => w010819 hS w223827 m.isTranscendenceBasis (r j)
  filter_upwards [hT, w398211 hS A,
    w518967 hS (A.det / (m.coeff : w508860 hM ρ)) (m.coeff : _)]
    with z hz w557112 hmul
  rw [div_mul_cancel₀ _ hc] at hmul
  have w841431 : (Matrix.of fun j k : Fin g => fderiv ℂ (w912755 i τ (r j)) z (Pi.single k 1)) =
      (Matrix.of fun j k => w912755 i τ (A j k) z) *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (w912755 i τ (m.coord j : w508860 hM ρ)) z (Pi.single k 1)) := by
    ext j k
    simp only [Matrix.of_apply]
    rw [(hz j).fderiv]
    simp [Matrix.mul_apply, hA]
  change w912755 i τ (A.det / (m.coeff : w508860 hM ρ)) z *
      (w912755 i τ (m.coeff : w508860 hM ρ) z *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (w912755 i τ (m.coord j : w508860 hM ρ)) z (Pi.single k 1)).det) =
      (Matrix.of fun j k : Fin g => fderiv ℂ (w912755 i τ (r j)) z (Pi.single k 1)).det
  rw [w841431, Matrix.det_mul, ← mul_assoc, ← hmul, w557112]

end w439130.w611278

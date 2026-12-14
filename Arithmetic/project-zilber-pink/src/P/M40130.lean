import P.M28955

set_option autoImplicit false
noncomputable section
namespace w228282.C
open Matrix Complex w810138 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
open Finsupp (degree mapDomain)

def w907439 (r : ℕ) : w599178 r ℚ →ₗ[ℚ] w570889 r → ℚ where
  toFun := w729349
  map_add' S S' := funext fun o => by simp [w729349, add_mulVec]
  map_smul' a S := funext fun o => by simp [w729349, smul_mulVec]
def w619114 (β : w247873 g r M →₀ ℕ) : w599178 r ℚ →ₗ[ℚ] ℚ := Fintype.linearCombination ℚ (fun o => (w236842 β o : ℚ)) ∘ₗ w907439 r
theorem w598381 (β : w247873 g r M →₀ ℕ) (S : w599178 r ℚ) : w619114 β S = wt (w729349 S) β := by
  rw [w619114, LinearMap.comp_apply, Fintype.linearCombination_apply, w547725]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
theorem w794473 {β β' : w247873 g r M →₀ ℕ} : w843587 𝔲 β β' ↔ degree β = degree β' ∧ ∀ S ∈ 𝔲, w619114 β S = w619114 β' S :=
  and_congr_right' (forall₂_congr fun S _ => by rw [w598381, w598381, ← w377246, ← w377246]; rfl)
theorem w892204 (Z : w380327 g r M 𝔲) : ∃ S : Fin (Module.finrank ℚ 𝔲) → w599178 r ℚ, (∀ j, S j ∈ 𝔲) ∧
    (∀ i j, w619114 (Z.β i) (S j) - w619114 (Z.β' i) (S j) = if i = j then 1 else 0) ∧
    ∀ A ∈ 𝔲, A = ∑ j, (w619114 (Z.β j) A - w619114 (Z.β' j) A) • S j := by
  let e := (LinearMap.pi fun i => (w619114 (Z.β i) - w619114 (Z.β' i)) ∘ₗ 𝔲.subtype).linearEquivOfInjective
    ((injective_iff_map_eq_zero _).2 fun A h => Subtype.ext (Z.ind A A.2 fun i => w794473.2 ⟨Z.deg i, fun S m =>
      LinearMap.eqOn_span (by rintro _ rfl; exact sub_eq_zero.1 (congrFun h i)) m⟩)) (by simp)
  refine ⟨fun j => e.symm (Pi.single j 1), fun j => (e.symm _).2, fun i j =>
    (congrFun (e.apply_symm_apply (Pi.single j 1)) i).trans (Pi.single_apply _ _ _), fun A h => ?_⟩
  have := congrArg (fun x => 𝔲.subtype (e.symm x)) (pi_eq_sum_univ' (e ⟨A, h⟩))
  simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply] at this
  exact this
theorem w393312 (Z : w380327 g r M 𝔲) : ∃ S : Fin (Module.finrank ℚ 𝔲) → w300491 r, (∀ A, A ∈ w821985 ℂ 𝔲 ↔ ∃ a : _ → ℂ, ∑ j, a j • S j = A) ∧
    ∀ (a : _ → ℂ) i, v945348 (Z.β i) (∑ j, a j • S j) = a i + v945348 (Z.β' i) (∑ j, a j • S j) := by
  obtain ⟨S, h1, h2, h3⟩ := w892204 Z
  refine ⟨fun j => (2 : ℂ) • (S j).map Rat.cast, fun A => ⟨fun h => ?_, ?_⟩, fun a i => ?_⟩
  · refine (Submodule.mem_span_range_iff_exists_fun ℂ).1 (Submodule.span_le.2 ?_ h)
    rintro _ ⟨B, hB, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun j => (w619114 (Z.β j) B - w619114 (Z.β' j) B : ℚ) / 2, ?_⟩
    conv_rhs => rw [h3 B hB]
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rintro ⟨a, rfl⟩
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h1 j, rfl⟩))
  · simp only [map_sum, map_smul, w193530, ← w598381, sub_eq_iff_eq_add.1 (h2 _ _), smul_eq_mul]
    simp [add_div, mul_add, Finset.sum_add_distrib, apply_ite (Rat.cast : ℚ → ℂ), ite_div]
theorem w467229 (D : v974137 g r M 𝔲) (K : Subfield ℂ) {T : w300491 (g + r)} (h : T ∈ w982834 g r) {β β' : w247873 g r M →₀ ℕ}
    (k : w843587 𝔲 β β') : w097175 (co M T) β / w097175 (co M T) β' ∈ w397363 K (D.θ T) := by
  obtain ⟨γ, e, j, j', n0, k⟩ := w917188 (D.gen T h) k
  rw [← mul_div_mul_right _ _ n0, (k _).1, (k _).2, ← Finset.prod_div_distrib]
  exact prod_mem fun i _ => w178309 K (D.θ T) _ _
theorem w605797 (D : v974137 g r M 𝔲) (Z : w380327 g r M 𝔲) {K E : Subfield ℂ} {T : w300491 (g + r)} (h : T ∈ Z.v129527)
    (le : w397363 K (D.θ T) ≤ E) (m : ∀ i, w097175 (co M T) (Z.β i) / w097175 (co M T) (Z.β' i) ∈ E) (k₀ k : w247873 g r M) :
    IsAlgebraic E (co M T k / co M T k₀) := by
  obtain ⟨S, -, -, h3⟩ := w892204 Z
  obtain ⟨N, w314287, a, ha⟩ := w004446 fun j => w729349 (S j) k.1 - w729349 (S j) k₀.1
  have := le (w467229 D K h.1
    (β := Finsupp.single k N + ∑ i, ((a i).toNat • Z.β' i + (-a i).toNat • Z.β i))
    (β' := Finsupp.single k₀ N + ∑ i, ((a i).toNat • Z.β i + (-a i).toNat • Z.β' i)) (w794473.2 ⟨by
      simp only [map_add, map_sum, map_nsmul, Finsupp.degree_single, Z.deg], fun A hA => by
      have e : ∀ o, w729349 A o = ∑ j, (w619114 (Z.β j) A - w619114 (Z.β' j) A) * w729349 (S j) o := fun o => by
        have := congrFun (congrArg (w907439 r) (h3 A hA)) o
        simp only [map_sum, map_smul, Finset.sum_apply] at this
        exact this
      simp only [w598381, map_add, map_sum, map_nsmul, w452299, nsmul_eq_mul] at e ⊢
      rw [e k.1, e k₀.1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ((a j).toNat : ℚ) - (-a j).toNat = a j := by exact_mod_cast Int.toNat_sub_toNat_neg (a j)
      linear_combination (wt (w729349 A) (Z.β' j) - wt (w729349 A) (Z.β j)) * (this.trans (ha j))⟩))
  simp only [w127881, w017025, w571072, w096916] at this
  rw [mul_div_mul_comm, ← div_pow, ← Finset.prod_div_distrib] at this
  refine .of_pow w314287 (w885977 ?_)
  have n0 := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => div_ne_zero
    (mul_ne_zero (pow_ne_zero (a i).toNat (h.2 i).2) (pow_ne_zero (-a i).toNat (h.2 i).1))
    (mul_ne_zero (pow_ne_zero (a i).toNat (h.2 i).1) (pow_ne_zero (-a i).toNat (h.2 i).2))
  rw [← mul_div_cancel_right₀ (_ ^ N) n0]
  refine div_mem this (prod_mem fun i _ => ?_)
  rw [mul_div_mul_comm, ← div_pow, ← div_pow, ← inv_div (v454453 _ _ _) (v454453 Z.β' _ _)]
  exact mul_mem (pow_mem (inv_mem (m i)) _) (pow_mem (m i) _)
theorem w218645 (w419095 : ∀ S ∈ 𝔲, S.IsSymm) (c : w570889 r → w529675 g M) : ∃ Z : w380327 g r M 𝔲, ∀ T ∈ w982834 g r,
    (∀ o, co M T (o, c o) ≠ 0) → T ∈ Z.v129527 := by
  obtain ⟨ψ, hψ⟩ := (w907439 r ∘ₗ 𝔲.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun A h => Subtype.ext (w238144 (w419095 _ A.2) h))
  let e := (Module.finBasis ℚ 𝔲).equivFun
  obtain ⟨N, w314287, a, ha⟩ := w004446 fun p : _ × w570889 r => e (ψ (Pi.single p.2 1)) p.1
  refine ⟨⟨fun i => v504839 c (fun o => (a (i, o)).toNat) + Finsupp.single (none, c none) (∑ o, (-a (i, o)).toNat),
    fun i => v504839 c (fun o => (-a (i, o)).toNat) + Finsupp.single (none, c none) (∑ o, (a (i, o)).toNat),
    fun i => by simp only [w166883, map_add, map_sum, Finsupp.degree_single, add_comm], fun S m h => ?_⟩, fun T hT h => ⟨hT, fun i => ?_⟩⟩
  · refine congrArg Subtype.val ((e.map_eq_zero_iff (x := ⟨S, m⟩)).1 (funext fun i => ?_))
    have := (w794473.1 (h i)).2 S (Submodule.mem_span_singleton_self S)
    rw [w598381, w598381, map_add, map_add, w452299, w452299, show w729349 S none = 0 by simp [w729349, v821038, dotProduct],
      mul_zero, mul_zero, add_zero, add_zero, w547725, w547725, w129484, w129484, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at this
    rw [← show ψ (w729349 S) = ⟨S, m⟩ from LinearMap.congr_fun hψ ⟨S, m⟩, pi_eq_sum_univ' (w729349 S), map_sum, map_sum,
      Finset.sum_apply]
    refine (mul_eq_zero.1 (Eq.trans ?_ this)).resolve_left (Nat.cast_ne_zero.2 w314287.ne')
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    have : ((a (i, o)).toNat : ℚ) - (-a (i, o)).toNat = a (i, o) := by exact_mod_cast Int.toNat_sub_toNat_neg _
    rw [← sub_mul, this, ha, map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · constructor <;> exact (w127881 _ _ _).trans_ne (mul_ne_zero
      (w099328 _ _ _ ▸ Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)) (w096916 _ _ _ ▸ pow_ne_zero _ (h _)))
theorem w835930 (w747348 : w971503) {T : w300491 (g + r)} (h : T ∈ w982834 g r) (β : w247873 g r M →₀ ℕ) :
    AnalyticAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => w097175 (co M (Matrix.of x)) β) T := by
  simpa only [w678438, one_mul] using w239122 (f := fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x))
    (fun k => ((w747348 g r).1 T h).2.2.1 _) (monomial β 1)

theorem w200352 (l : w326116) (w747348 : w971503) (w841755 : w701186) : w283504 := by
  intro g r M c 𝒯 hg 𝔲 D
  refine ⟨?_, fun Z T hT => ?_⟩
  · choose Z w512847 using w218645 (g := g) (M := M) D.symm
    refine ⟨_, Set.finite_range Z, fun T hT => ?_⟩
    choose c hc using ((w841755 g r M c 𝒯 hg).off T hT).2
    exact ⟨_, ⟨c, rfl⟩, w512847 c T hT hc⟩
  obtain ⟨S, h1, h2⟩ := w393312 Z
  have w419095 := fun a => w173464 D.symm ((h1 _).2 ⟨a, rfl⟩)
  have key : ∀ x ∈ Z.v129527, ∀ a : _ → ℂ, x + v394629 g (∑ j, a j • S j) ∈ Z.Z ↔
      ∀ i, ex (a i) = w097175 (co M x) (Z.β' i) / w097175 (co M x) (Z.β i) := fun x h a =>
    (and_iff_right (w933235 l w747348 h.1 (w419095 a)).1).trans (funext_iff.trans (forall_congr' fun i => by
      change w097175 _ _ = w097175 _ _ ↔ _
      rw [w494767 l w747348 h.1 (w419095 a), w494767 l w747348 h.1 (w419095 a), h2, add_comm, w958366, mul_assoc,
        mul_right_inj' (w714227 _)]
      exact (eq_div_iff (h.2 i).1).symm))
  rw [w251867 l D.symm hT.1]
  refine ⟨?_, ?_, fun z => w605797 D Z hT le_rfl fun i => ?_, ?_⟩
  · rintro _ ⟨A, m, rfl⟩
    have s := w173464 D.symm m
    exact ⟨(w933235 l w747348 hT.1 s).1, fun i => ⟨(w494767 l w747348 hT.1 s _).trans_ne (mul_ne_zero (w714227 _) (hT.2 i).1),
      (w494767 l w747348 hT.1 s _).trans_ne (mul_ne_zero (w714227 _) (hT.2 i).2)⟩⟩
  · refine (Set.countable_range fun n : _ → ℤ => T + v394629 g (∑ j, (n j + log (w097175 (co M T) (Z.β' j) /
      w097175 (co M T) (Z.β j)) / (2 * Real.pi * I)) • S j)).mono ?_
    rintro _ ⟨⟨A, m, rfl⟩, z⟩
    obtain ⟨a, rfl⟩ := (h1 A).1 m
    choose n hn using fun i => w623490 (((key T hT a).1 z i).trans (w967139 (div_ne_zero (hT.2 i).2 (hT.2 i).1)).symm)
    exact ⟨n, by simp only [sub_eq_iff_eq_add.1 (hn _)]; rfl⟩
  · rw [show w097175 _ _ / w097175 _ _ = 1 from (div_eq_one_iff_eq (hT.2 i).2).2 (congrFun z.2 i)]
    exact one_mem _
  · let ρ := fun (x : Fin (g + r) → Fin (g + r) → ℂ) i =>
      w097175 (co M (Matrix.of x)) (Z.β' i) / w097175 (co M (Matrix.of x)) (Z.β i)
    have w873201 : ∀ x ∈ Z.v129527, ∀ i, ρ x i ≠ 0 := fun x h i => div_ne_zero (h.2 i).2 (h.2 i).1
    refine ⟨fun x => ∑ j, (log (ρ x j / ρ T j) / (2 * Real.pi * I) + log (ρ T j) / (2 * Real.pi * I)) •
      Matrix.of.symm (S j), Finset.analyticAt_fun_sum _ fun j _ => AnalyticAt.fun_smul (.add (.div_const (.clog
        (.div_const ((w835930 w747348 hT.1 _).div (w835930 w747348 hT.1 _) (hT.2 j).1))
        (show ρ T j / ρ T j ∈ _ by rw [div_self (w873201 T hT j)]; exact one_mem_slitPlane))) analyticAt_const) analyticAt_const, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_all.2 fun i =>
      ((w835930 w747348 hT.1 _).continuousAt.eventually_ne (hT.2 i).1).and
        ((w835930 w747348 hT.1 _).continuousAt.eventually_ne (hT.2 i).2))] with x h h'
    exact ⟨(h1 _).2 ⟨_, rfl⟩, (key x ⟨h, h'⟩ _).2 fun i => by
      rw [w958366, w967139 (div_ne_zero (w873201 x ⟨h, h'⟩ i) (w873201 T hT i)), w967139 (w873201 T hT i), div_mul_cancel₀ _ (w873201 T hT i)]
      rfl⟩

end w228282.C

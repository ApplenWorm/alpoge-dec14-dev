import Mathlib

set_option autoImplicit false
namespace w399838.M.w404568
open Polynomial
theorem v418731 {K : Type} [Field K] (O : ValuationSubring K) {p : K[X]} (n : p ≠ 0) :
    ∃ (a : K) (q : O[X]), p = C a * q.map O.subtype ∧ q.map (IsLocalRing.residue O) ≠ 0 := by
  obtain ⟨k, m, w382937⟩ := p.support.exists_max_image (fun i => O.valuation (p.coeff i)) (support_nonempty.2 n)
  have w450000 := mem_support_iff.1 m
  obtain ⟨q, e⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := O.subtype) (C (p.coeff k)⁻¹ * p)).2 fun i => ⟨⟨(p.coeff k)⁻¹ * p.coeff i, by
    rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
    refine inv_mul_le_one_of_le₀ ?_ zero_le
    by_cases z : i ∈ p.support
    exacts [w382937 i z, by simp [notMem_support_iff.1 z]]⟩, (coeff_C_mul _).symm⟩)
  refine ⟨_, q, by rw [e, ← mul_assoc, ← C_mul, mul_inv_cancel₀ w450000, C_1, one_mul], fun z => ?_⟩
  have := congrArg (coeff · k) z
  simp only [coeff_map, show q.coeff k = 1 from Subtype.ext (by simpa [w450000] using congrArg (coeff · k) e), map_one, coeff_zero] at this
  exact one_ne_zero this
theorem w131879 {K : Type} [Field K] (O : ValuationSubring K) {p h : K[X]} (m : ∀ k, (p * h).coeff k ∈ O) (i j : ℕ) : p.coeff i * h.coeff j ∈ O := by
  by_cases z : p = 0 ∨ h = 0
  · rcases z with rfl | rfl <;> simp
  obtain ⟨⟨a, q, rfl, n⟩, b, r, rfl, n'⟩ := And.intro (v418731 O (not_or.1 z).1) (v418731 O (not_or.1 z).2)
  obtain ⟨k, u⟩ := not_forall.1 (mt Polynomial.ext (Polynomial.map_mul (IsLocalRing.residue O) ▸ mul_ne_zero n n'))
  rw [coeff_map, coeff_zero] at u
  obtain ⟨t, u⟩ := ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 u).exists_right_inv
  have := mul_mem (m k) t.2
  rw [mul_mul_mul_comm, ← C_mul, ← Polynomial.map_mul, coeff_C_mul, coeff_map, mul_assoc,
    show O.subtype _ * t.1 = 1 from congrArg Subtype.val u, mul_one] at this
  rw [coeff_C_mul, coeff_C_mul, mul_mul_mul_comm, coeff_map, coeff_map]
  exact mul_mem this (mul_mem (Subtype.prop _) (Subtype.prop _))
theorem v091140 {R K : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] {x : K}
    (h : ∀ O : ValuationSubring K, (∀ a, algebraMap R K a ∈ O) → x ∈ O) : ∃ a, algebraMap R K a = x := by
  haveI : IsIntegrallyClosedIn (algebraMap R K).range K := Subring.isIntegrallyClosedIn_iff.2 fun x ⟨p, a, b⟩ => by
    obtain ⟨p, rfl, -, c⟩ := lifts_and_natDegree_eq_and_monic (mem_lifts_of_surjective (algebraMap R K).rangeRestrict_surjective p) a
    exact IsIntegrallyClosed.algebraMap_eq_of_integral ⟨p, c, (eval₂_map (algebraMap R K).rangeRestrict _ x).symm.trans b⟩
  exact (Subring.eq_iInf_of_isIntegrallyClosedIn (R := (algebraMap R K).range)).ge (Subring.mem_iInf.2 fun O => h O.1 fun a => O.2 ⟨a, rfl⟩)
theorem w377660 {R K : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] {P G : R[X]} {h : K[X]}
    (d : G.map (algebraMap R K) = P.map (algebraMap R K) * h) (i j : ℕ) : ∃ a, algebraMap R K a = algebraMap R K (P.coeff i) * h.coeff j :=
  v091140 fun O o => (congrArg (· * h.coeff j) (coeff_map (algebraMap R K) i)) ▸ w131879 O (fun k =>
    Set.mem_of_eq_of_mem ((congrArg (coeff · k) d.symm).trans (coeff_map _ k)) (o _)) i j
theorem w877798 {R K : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] {P G : R[X]} {h : K[X]}
    (d : G.map (algebraMap R K) = P.map (algebraMap R K) * h) (i : ℕ) : P ∣ C (P.coeff i) * G := by
  obtain ⟨H, q⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := algebraMap R K) (C (algebraMap R K (P.coeff i)) * h)).2 fun j =>
    (w377660 d i j).imp fun _ e => e.trans (coeff_C_mul _).symm)
  refine ⟨H, map_injective _ (IsFractionRing.injective R K) ?_⟩
  simp only [Polynomial.map_mul, q, d, map_C]
  exact mul_left_comm _ _ _
theorem w190780 {R : Type} (K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] {ε : R →+* ℂ}
    (e : Function.Injective ε) {P G : R[X]} (d : P.map ε ∣ G.map ε) (i : ℕ) : P ∣ C (P.coeff i) * G := by
  have k : ∀ Q : R[X], (Q.map (algebraMap R K)).map (IsFractionRing.lift e) = Q.map ε := fun Q =>
    Polynomial.ext fun n => by rw [coeff_map, coeff_map, coeff_map, IsFractionRing.lift_algebraMap]
  exact w877798 ((map_dvd_map' (IsFractionRing.lift (K := K) e)).1 ((k P).dvd.trans (d.trans (k G).symm.dvd))).choose_spec i
theorem w199465 {p g : ℂ[X]} {n : ℕ} (p0 : p ≠ 0) (d : p.natDegree ≤ n) (h : ∀ t, p.eval t = 0 → g.eval t = 0) : p ∣ g ^ n := by
  rw [(IsAlgClosed.splits p).eq_prod_roots, (isUnit_C.2 (leadingCoeff_ne_zero.2 p0).isUnit).mul_left_dvd]
  refine (Multiset.prod_dvd_prod_of_dvd _ (fun _ => g) fun t m => dvd_iff_isRoot.2 (h t (isRoot_of_mem_roots m))).trans ?_
  rw [Multiset.map_const', Multiset.prod_replicate]
  exact pow_dvd_pow _ ((card_roots' p).trans d)
theorem w600489 (G : ℂ[X]) (i j : ℕ) : {c | ∃ p h, p * h = G ∧ c = p.coeff i * h.coeff j}.Finite := by
  by_cases z : G = 0
  · exact (Set.finite_singleton 0).subset fun c ⟨p, h, e, q⟩ => by rcases mul_eq_zero.1 (e.trans z) with rfl | rfl <;> simp [q]
  haveI := fintypeSubtypeMonicDvd G z
  refine (Set.finite_range fun q : {q : ℂ[X] // q.Monic ∧ q ∣ G} => q.1.coeff i * (G /ₘ q.1).coeff j).subset ?_
  rintro _ ⟨p, h, rfl, rfl⟩
  have n := left_ne_zero_of_mul z
  have l := leadingCoeff_ne_zero.2 n
  have e : p * h = p * C p.leadingCoeff⁻¹ * (C p.leadingCoeff * h) := by
    rw [mul_assoc, ← mul_assoc (C _), ← C_mul, inv_mul_cancel₀ l, C_1, one_mul]
  refine ⟨⟨_, monic_mul_leadingCoeff_inv n, _, e⟩, ?_⟩
  simp only
  rw [e, mul_divByMonic_cancel_left _ (monic_mul_leadingCoeff_inv n), coeff_mul_C, coeff_C_mul, mul_assoc, inv_mul_cancel_left₀ l]
end w399838.M.w404568

module
public import P.M36517

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual.w366615
open MvPolynomial
open scoped NNReal

private theorem w234116 {R ι : Type} [CommRing R] {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (y : ι → R) : ∃ r, (∑ i ∈ s, y i) ^ p = ∑ i ∈ s, y i ^ p + p * r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [zero_pow hp.ne_zero]⟩
  | insert a s ha ih =>
    obtain ⟨r₁, hr₁⟩ := ih
    obtain ⟨r₂, hr₂⟩ := exists_add_pow_prime_eq hp (y a) (∑ i ∈ s, y i)
    refine ⟨r₁ + y a * (∑ i ∈ s, y i) * r₂, ?_⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hr₂, hr₁]
    ring

public theorem w546773 : w082085 := by
  intro F _ _ s v g T P hconst hT w613992 w639332 hunit w157548 w795580 hP
  classical
  have hp : s.p.Prime := s.prime
  have hvp : v (s.p : F) < 1 := by
    have h := hconst (s.p : w687479)
    rw [map_natCast] at h
    rw [h]
    exact s.lt
  have hmono : ∀ (m : Fin g →₀ ℕ) (a : w687479), v (aeval T (monomial m a)) ≤ s.v a := by
    intro m a
    rw [aeval_monomial, map_mul, hconst, Finsupp.prod, map_prod]
    calc s.v a * ∏ i ∈ m.support, v (T i ^ m i) ≤ s.v a * 1 := by
          gcongr
          exact Finset.prod_le_one' fun i _ => by rw [map_pow]; exact pow_le_one' (hT i) _
      _ = s.v a := mul_one _
  choose N hN w945698 using fun m => w613992 (P.coeff m) (w639332 m)
  set p := s.p with w218842
  let e : (Fin g →₀ ℕ) → w687479 := fun m => P.coeff m ^ p ^ (N m - 1)
  have w415358 : ∀ m, e m ^ p = P.coeff m ^ p ^ N m := fun m => by
    simp only [e]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (hN m)]
  have w133590 : ∀ m, s.v (e m) ≤ 1 := fun m => by
    simp only [e]
    rw [map_pow]
    exact pow_le_one' (w639332 m) _
  let U := P.support.filter fun m => s.v (P.coeff m) = 1
  let w755921 : (Fin g →₀ ℕ) → (Fin g →₀ ℕ) := fun m => Finsupp.mapRange (· / p) (Nat.zero_div p) m
  have w117673 : ∀ m ∈ U, p • w755921 m = m := by
    intro m hm
    have hm' := (Finset.mem_filter.1 hm).2
    ext j
    simp only [w755921, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
    exact Nat.mul_div_cancel' (w157548 m hm' j)
  have hinj : ∀ m ∈ U, ∀ m' ∈ U, w755921 m = w755921 m' → m = m' := by
    intro m hm m' hm' h
    rw [← w117673 m hm, ← w117673 m' hm', h]
  let Q : MvPolynomial (Fin g) w687479 := ∑ m ∈ U, monomial (w755921 m) (e m)
  have w894379 : ∀ m', Q.coeff m' = ∑ m ∈ U, if w755921 m = m' then e m else 0 := by
    intro m'
    simp only [Q, coeff_sum, coeff_monomial]
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro m'
    rw [w894379]
    refine s.v.map_sum_le fun m _ => ?_
    split_ifs
    · exact w133590 m
    · rw [map_zero]
      exact zero_le_one
  · obtain ⟨m₀, hm₀⟩ := hunit
    have w578485 : m₀ ∈ U := Finset.mem_filter.2
      ⟨mem_support_iff.2 fun h => by rw [h, map_zero] at hm₀; exact zero_ne_one hm₀, hm₀⟩
    refine ⟨w755921 m₀, ?_⟩
    rw [w894379, Finset.sum_eq_single m₀ (fun m hm w713276 => if_neg fun h => w713276 (hinj m hm m₀ w578485 h))
      (fun h => absurd w578485 h), if_pos rfl]
    simp only [e]
    rw [map_pow, hm₀, one_pow]
  · refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_lt_iff (by simpa using w795580)]
    intro m hm
    refine lt_of_le_of_lt (totalDegree_monomial_le _ _) ?_
    have w780938 : (m.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree (Finset.mem_filter.1 hm).1
    have hsum : ∑ j, m j = p * ∑ j, (m j / p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (Nat.mul_div_cancel' (w157548 m (Finset.mem_filter.1 hm).2 j)).symm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at w780938
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [w755921, Finsupp.mapRange_apply, id]
    have h2 : 2 ≤ p := hp.two_le
    by_contra hcon
    push_neg at hcon
    nlinarith
  · have w153896 : ∀ m, v (aeval T (monomial (w755921 m) (e m))) ≤ 1 := fun m => (hmono _ _).trans (w133590 m)
    let y : (Fin g →₀ ℕ) → v.integer := fun m => ⟨aeval T (monomial (w755921 m) (e m)), w153896 m⟩
    obtain ⟨r, hr⟩ := w234116 hp U y
    have hr' : (aeval T Q) ^ p = ∑ m ∈ U, aeval T (monomial (w755921 m) (e m)) ^ p + p * (r : F) := by
      have h := congrArg Subtype.val hr
      push_cast at h
      rw [show aeval T Q = ∑ m ∈ U, aeval T (monomial (w755921 m) (e m)) from map_sum _ _ _]
      exact h
    have w923446 : ∀ m ∈ U, aeval T (monomial (w755921 m) (e m)) ^ p = aeval T (monomial m (e m ^ p)) := by
      intro m hm
      rw [← map_pow, monomial_pow, w117673 m hm]
    have w077374 : aeval T P = ∑ m ∈ U, aeval T (monomial m (P.coeff m)) +
        ∑ m ∈ P.support.filter (fun m => ¬ s.v (P.coeff m) = 1), aeval T (monomial m (P.coeff m)) := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum, Finset.sum_filter_add_sum_filter_not]
    have hdiff : aeval T Q ^ p = aeval T P + ((∑ m ∈ U, aeval T (monomial m (e m ^ p - P.coeff m)) +
        -∑ m ∈ P.support.filter (fun m => ¬ s.v (P.coeff m) = 1), aeval T (monomial m (P.coeff m))) +
        p * (r : F)) := by
      rw [hr', w077374, Finset.sum_congr rfl w923446]
      simp only [map_sub, Finset.sum_sub_distrib]
      ring
    have hlt : v (aeval T Q ^ p) < 1 := by
      rw [hdiff]
      refine v.map_add_lt hP (v.map_add_lt (v.map_add_lt ?_ ?_) ?_)
      · refine v.map_sum_lt one_ne_zero fun m _ => lt_of_le_of_lt (hmono _ _) ?_
        rw [w415358]
        exact w945698 m
      · rw [Valuation.map_neg]
        refine v.map_sum_lt one_ne_zero fun m hm => lt_of_le_of_lt (hmono _ _) ?_
        exact lt_of_le_of_ne (w639332 m) (Finset.mem_filter.1 hm).2
      · rw [map_mul]
        calc v (p : F) * v (r : F) ≤ v (p : F) * 1 := by gcongr; exact r.2
          _ < 1 := by rw [mul_one]; exact hvp
    rw [map_pow] at hlt
    by_contra h
    push_neg at h
    exact absurd hlt (not_lt.2 (one_le_pow₀ h))

end w439130.w611278.Dual.w366615

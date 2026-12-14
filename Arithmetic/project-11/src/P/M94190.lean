import Mathlib

noncomputable section

namespace w403962

open NumberField

section
variable {F : Type} [Field F] [NumberField F]

private theorem w517661 (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

theorem w315641 (x : 𝓞 F) : 0 ≤ house (x : F) :=
  house_nonneg _

theorem w643845 (x y : 𝓞 F) :
    house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  push_cast
  exact house_add_le _ _

theorem w882271 (x y : 𝓞 F) :
    house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
  push_cast
  exact house_mul_le _ _

theorem w351187 (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  push_cast
  exact w517661 _

theorem w016771 : house (0 : F) = 0 := by
  simp [house]

theorem w171628 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

end

section

theorem w842730 {F : Type} [Field F] [NumberField F] (u v : F) :
    house (u - v) ≤ house u + house v := by
  simpa only [sub_eq_add_neg, w517661] using house_add_le u (-v)

theorem w605448 {F : Type} [Field F] [NumberField F] {ι : Type} (s : Finset ι)
    (f : ι → 𝓞 F) {B : ℝ} (h : ∀ i ∈ s, house ((f i : 𝓞 F) : F) ≤ B) :
    house (((∑ i ∈ s, f i : 𝓞 F)) : F) ≤ s.card * B := by
  push_cast
  refine (house_sum_le_sum_house _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul s _ B h

end

section
variable {F : Type} [Field F] [NumberField F]

theorem w773364 (n : ℕ) : house (n : F) = n := by
  simpa using house_intCast (K := F) n

theorem w140253 {x : F} (h : house x ≤ 1) : Real.log (max 1 (house x)) = 0 := by
  rw [max_eq_left h, Real.log_one]

theorem w267072 {x L : ℝ} (h : Real.log (max 1 x) ≤ L) : x ≤ Real.exp L :=
  (le_max_right 1 x).trans ((Real.log_le_iff_le_exp (by positivity)).1 h)

theorem w970215 {x : F} {B : ℝ} (hB : 0 ≤ B) (h : house x ≤ Real.exp B) :
    Real.log (max 1 (house x)) ≤ B :=
  (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp hB) h)

theorem w133091 (x y : F) :
    Real.log (max 1 (house (x * y))) ≤ Real.log (max 1 (house x)) + Real.log (max 1 (house y)) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact (house_mul_le x y).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem w044210 {ι : Type} (s : Finset ι) (f : ι → F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house (f i))) ≤ b) :
    Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ b + s.card := by
  refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by positivity)) ?_)
  calc house (∑ i ∈ s, f i) ≤ s.card * Real.exp b := by
        refine (house_sum_le_sum_house s f).trans ?_
        simpa using Finset.sum_le_card_nsmul s _ _ fun i hi ↦ w267072 (h i hi)
    _ ≤ Real.exp s.card * Real.exp b := by
        gcongr
        linarith [Real.add_one_le_exp (s.card : ℝ)]
    _ = Real.exp (b + s.card) := by rw [← Real.exp_add, add_comm]

theorem w306361 {x y : F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house x)) ≤ b)
    (hy : Real.log (max 1 (house y)) ≤ b) : Real.log (max 1 (house (x + y))) ≤ b + 2 := by
  simpa [Fin.sum_univ_two] using
    w044210 Finset.univ ![x, y] hb (by simp [Fin.forall_fin_two, hx, hy])

theorem w721728 (n : ℕ) : Real.log (max 1 (house (n : F))) ≤ n := by
  rw [w773364, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp n.cast_nonneg) (by linarith [Real.add_one_le_exp (n : ℝ)])

theorem w432915 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by
  simp [w016771]

theorem w713205 (n : ℕ) :
    Real.log (max 1 (house (((n : 𝓞 F) + 1 : 𝓞 F) : F))) ≤ n + 1 := by
  simpa using w721728 (F := F) (n + 1)

def w076739 (p : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F)

theorem w392043 (p : MvPolynomial (Fin 2) (𝓞 F)) : 0 ≤ w076739 p :=
  Finset.sum_nonneg fun _ _ ↦ house_nonneg _

theorem w787258 (p : MvPolynomial (Fin 2) (𝓞 F)) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : p.support ⊆ s) :
    w076739 p = ∑ m ∈ s, house ((p.coeff m : 𝓞 F) : F) := by
  refine Finset.sum_subset hs fun m _ hm ↦ ?_
  rw [MvPolynomial.notMem_support_iff.1 hm]
  simp [w016771]

theorem w065331 (p : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((p.coeff m : 𝓞 F) : F) ≤ w076739 p := by
  rw [w787258 p (Finset.subset_insert m p.support)]
  exact Finset.single_le_sum (f := fun m ↦ house ((p.coeff m : 𝓞 F) : F))
    (fun _ _ ↦ house_nonneg _) (Finset.mem_insert_self m _)

theorem w445239 : w076739 (0 : MvPolynomial (Fin 2) (𝓞 F)) = 0 := by
  simp [w076739]

theorem w675124 (m : Fin 2 →₀ ℕ) (c : 𝓞 F) :
    w076739 (MvPolynomial.monomial m c) = house (c : F) := by
  rw [w787258 _ MvPolynomial.support_monomial_subset, Finset.sum_singleton]
  simp

theorem w156286 : w076739 (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, w675124]
  simp [w171628]

theorem w068304 (p q : MvPolynomial (Fin 2) (𝓞 F)) :
    w076739 (p + q) ≤ w076739 p + w076739 q := by
  classical
  rw [w787258 (p + q) MvPolynomial.support_add,
    w787258 p Finset.subset_union_left,
    w787258 q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ ↦ by simpa using w643845 (p.coeff m) (q.coeff m)

theorem w068128 (p : MvPolynomial (Fin 2) (𝓞 F)) :
    w076739 (-p) = w076739 p := by
  simp only [w076739, MvPolynomial.support_neg, MvPolynomial.coeff_neg, w351187]

theorem w183030 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    w076739 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w076739 (f i) :=
  Finset.le_sum_of_subadditive _ w445239.le w068304 s f

theorem w498437 (p q : MvPolynomial (Fin 2) (𝓞 F)) :
    w076739 (p * q) ≤ w076739 p * w076739 q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  simp only [MvPolynomial.monomial_mul_monomial]
  refine (w183030 _ _).trans ?_
  rw [w076739, w076739, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ (w183030 _ _).trans ?_
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [w675124]
  exact w882271 _ _

theorem w719595 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    w076739 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w076739 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w156286
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (w498437 _ _).trans
      (mul_le_mul_of_nonneg_left ih (w392043 _))

theorem w099944 (u : ℤˣ) (p : MvPolynomial (Fin 2) (𝓞 F)) :
    w076739 (u • p) ≤ w076739 p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, w068128]

omit [NumberField F] in
theorem w776966 (p : MvPolynomial (Fin 2) (𝓞 F)) {D : ℕ}
    (hp : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ 2 := by
  calc p.support.card ≤ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m ↦ (m 0, m 1)) (fun m hm ↦ ?_) fun m _ m' _ h ↦ ?_
        · have h1 := (MvPolynomial.le_totalDegree hm).trans hp
          rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two] at h1
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · ext i
          fin_cases i
          exacts [congrArg Prod.fst h, congrArg Prod.snd h]
    _ = (D + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]

theorem w416802 (p : MvPolynomial (Fin 2) (𝓞 F)) {D : ℕ} {L : ℝ}
    (hp : p.totalDegree ≤ D)
    (hL : ∀ m, Real.log (max 1 (house ((p.coeff m : 𝓞 F) : F))) ≤ L) :
    w076739 p ≤ ((D + 1) ^ 2 : ℕ) * Real.exp L := by
  calc w076739 p ≤ p.support.card • Real.exp L :=
        Finset.sum_le_card_nsmul _ _ _ fun m _ ↦ w267072 (hL m)
    _ ≤ _ := by
        rw [nsmul_eq_mul]
        gcongr
        exact_mod_cast w776966 p hp

def w154556 (p : MvPolynomial (Fin 2) F) : ℝ := ∑ e ∈ p.support, house (p.coeff e)

theorem w179942 (p : MvPolynomial (Fin 2) F) : 0 ≤ w154556 p :=
  Finset.sum_nonneg fun _ _ ↦ house_nonneg _

theorem w708981 (p : MvPolynomial (Fin 2) F) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : p.support ⊆ s) :
    w154556 p = ∑ e ∈ s, house (p.coeff e) := by
  refine Finset.sum_subset hs fun e _ he ↦ ?_
  rw [MvPolynomial.notMem_support_iff.1 he, w016771]

theorem w312155 (p : MvPolynomial (Fin 2) F) (e : Fin 2 →₀ ℕ) :
    house (p.coeff e) ≤ w154556 p := by
  rw [w708981 p (Finset.subset_insert e p.support)]
  exact Finset.single_le_sum (f := fun e ↦ house (p.coeff e)) (fun _ _ ↦ house_nonneg _)
    (Finset.mem_insert_self e _)

theorem w056548 (e : Fin 2 →₀ ℕ) (c : F) :
    w154556 (MvPolynomial.monomial e c) = house c := by
  rw [w708981 _ MvPolynomial.support_monomial_subset, Finset.sum_singleton]
  simp

theorem w230402 (p q : MvPolynomial (Fin 2) F) :
    w154556 (p + q) ≤ w154556 p + w154556 q := by
  classical
  rw [w708981 (p + q) MvPolynomial.support_add,
    w708981 p Finset.subset_union_left,
    w708981 q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ ↦ by simpa using house_add_le (p.coeff e) (q.coeff e)

theorem w309398 : w154556 (0 : MvPolynomial (Fin 2) F) = 0 := by
  simp [w154556]

theorem w628417 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) F) :
    w154556 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w154556 (f i) :=
  Finset.le_sum_of_subadditive _ w309398.le w230402 s f

theorem w477822 (p q : MvPolynomial (Fin 2) F) :
    w154556 (p * q) ≤ w154556 p * w154556 q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  simp only [MvPolynomial.monomial_mul_monomial]
  refine (w628417 _ _).trans ?_
  rw [w154556, w154556, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ (w628417 _ _).trans ?_
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [w056548]
  exact house_mul_le _ _

theorem w744816 : w154556 (1 : MvPolynomial (Fin 2) F) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, w056548, w171628]

theorem w351759 (p : MvPolynomial (Fin 2) F) (k : ℕ) :
    w154556 (p ^ k) ≤ w154556 p ^ k := by
  induction k with
  | zero => simpa using w744816
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (w477822 _ _).trans (mul_le_mul_of_nonneg_right ih (w179942 _))

theorem w714961 (c : F) (i : Fin 2) :
    w154556 (MvPolynomial.C c * MvPolynomial.X i) = house c := by
  rw [MvPolynomial.C_mul_X_eq_monomial, w056548]

theorem w713587 (i : Fin 2) : w154556 (MvPolynomial.X i : MvPolynomial (Fin 2) F) = 1 := by
  rw [MvPolynomial.X, w056548, w171628]

theorem w907781 (j : ℕ) :
    w154556 (MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) ≤ 1 + j := by
  rw [sub_eq_add_neg, ← neg_mul, ← map_neg]
  refine (w230402 _ _).trans ?_
  rw [w713587, w714961, w517661, w773364]

theorem w344355 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ (𝓞 F)) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ i j, house ((M i j : 𝓞 F) : F) ≤ c) :
    house ((M.det : 𝓞 F) : F) ≤ (Fintype.card κ).factorial * c ^ Fintype.card κ := by
  have w557112 : ((M.det : 𝓞 F) : F) = (M.map (algebraMap (𝓞 F) F)).det := RingHom.map_det _ M
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ ↦ ?_
  rw [canonicalEmbedding.apply_at, w557112, ← place_apply]
  have := Matrix.det_le (abv := place φ) fun i j ↦ (norm_embedding_le_house _ φ).trans (h i j)
  rwa [nsmul_eq_mul] at this

theorem w911032 (x : 𝓞 F) : x ∣ ((Algebra.norm ℤ x : ℤ) : 𝓞 F) := by
  have h := Ideal.absNorm_mem (Ideal.span {x})
  rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton, ← Int.cast_natCast,
    Int.natCast_natAbs] at h
  rcases abs_choice (Algebra.norm ℤ x) with e | e <;> rw [e] at h
  · exact h
  · simpa using h.neg_right

end

end w403962

import P.M97681

noncomputable section
namespace w439130.w906888
open NumberField MvPolynomial

section Norm
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ)

private theorem w995605 : house (0 : F) = 0 := by simp [house]

private theorem w732444 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

private theorem w794007 (x : F) : house (-x) = house x := by simp [house]

private theorem w545599 {η : MvPolynomial (Fin r) F} {s : Finset (Fin r →₀ ℕ)}
    (hs : η.support ⊆ s) :
    w683979 ℓ η = ∑ μ ∈ s, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold w683979
  refine Finset.sum_subset hs fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, w995605, zero_mul]

private theorem w339589 (η : MvPolynomial (Fin r) F) : 0 ≤ w683979 ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

private theorem w442679 : w683979 ℓ (0 : MvPolynomial (Fin r) F) = 0 := by
  simp [w683979]

private theorem w485813 (η η' : MvPolynomial (Fin r) F) :
    w683979 ℓ (η + η') ≤ w683979 ℓ η + w683979 ℓ η' := by
  classical
  rw [w545599 ℓ (s := η.support ∪ η'.support) support_add,
    w545599 ℓ (s := η.support ∪ η'.support) Finset.subset_union_left,
    w545599 ℓ (s := η.support ∪ η'.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [show (η + η').coeff μ = η.coeff μ + η'.coeff μ from rfl, ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le

private theorem w797481 (η : MvPolynomial (Fin r) F) : w683979 ℓ (-η) = w683979 ℓ η := by
  simp [w683979, w794007]

private theorem w989170 {ι : Type} (t : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    w683979 ℓ (∑ i ∈ t, f i) ≤ ∑ i ∈ t, w683979 ℓ (f i) := by
  classical
  refine Finset.induction_on t (by simp [w442679]) ?_
  intro a t ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (w485813 ℓ _ _).trans (add_le_add le_rfl ih)

private theorem w424601 (μ : Fin r →₀ ℕ) (c : F) :
    w683979 ℓ (monomial μ c) = house c * Real.exp (ℓ * μ.degree) := by
  classical
  rw [w545599 ℓ (s := {μ}) support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem w072026 (η η' : MvPolynomial (Fin r) F) :
    w683979 ℓ (η * η') ≤ w683979 ℓ η * w683979 ℓ η' := by
  have w728137 : η * η' = ∑ μ ∈ η.support, ∑ ν ∈ η'.support,
      monomial (μ + ν) (η.coeff μ * η'.coeff ν) := by
    conv_lhs => rw [η.as_sum, η'.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  calc w683979 ℓ (η * η')
      ≤ ∑ μ ∈ η.support, ∑ ν ∈ η'.support,
          w683979 ℓ (monomial (μ + ν) (η.coeff μ * η'.coeff ν)) := by
        rw [w728137]
        exact (w989170 ℓ _ _).trans (Finset.sum_le_sum fun μ _ => w989170 ℓ _ _)
    _ ≤ ∑ μ ∈ η.support, ∑ ν ∈ η'.support,
          house (η.coeff μ) * Real.exp (ℓ * μ.degree) *
            (house (η'.coeff ν) * Real.exp (ℓ * ν.degree)) := by
        refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
        rw [w424601, map_add, Nat.cast_add, mul_add, Real.exp_add]
        calc house (η.coeff μ * η'.coeff ν) * (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * ν.degree))
            ≤ house (η.coeff μ) * house (η'.coeff ν) *
                (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * ν.degree)) :=
              mul_le_mul_of_nonneg_right (house_mul_le _ _) (by positivity)
          _ = _ := by ring
    _ = w683979 ℓ η * w683979 ℓ η' := by rw [w683979, w683979, Finset.sum_mul_sum]

private theorem w471545 (c : F) : w683979 ℓ (C c : MvPolynomial (Fin r) F) = house c := by
  rw [C_apply, w424601]
  simp

private theorem w273064 (i : Fin r) : w683979 ℓ (X i : MvPolynomial (Fin r) F) = Real.exp ℓ := by
  change w683979 ℓ (monomial (Finsupp.single i 1) (1 : F)) = _
  rw [w424601, Finsupp.degree_single, w732444]
  simp

private theorem w140986 : w683979 ℓ (1 : MvPolynomial (Fin r) F) = 1 := by
  rw [← C_1, w471545, w732444]

private theorem w986550 (η : MvPolynomial (Fin r) F) (n : ℕ) :
    w683979 ℓ (η ^ n) ≤ w683979 ℓ η ^ n := by
  induction n with
  | zero => simp [w140986]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (w072026 ℓ _ _).trans (mul_le_mul_of_nonneg_right ih (w339589 ℓ _))

private theorem w018285 {ι : Type} (t : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    w683979 ℓ (∏ i ∈ t, f i) ≤ ∏ i ∈ t, w683979 ℓ (f i) := by
  classical
  refine Finset.induction_on t (by simp [w140986]) ?_
  intro a t ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (w072026 ℓ _ _).trans (mul_le_mul_of_nonneg_left ih (w339589 ℓ _))

private theorem w876156 {p : MvPolynomial (Fin r) F} {z : Fin r → MvPolynomial (Fin r) F}
    {B ρ : ℝ} (hB : ∀ μ, house (p.coeff μ) ≤ B) (w401770 : 0 ≤ ρ) (w653026 : ρ ≤ 1)
    (hz : ∀ i, w683979 ℓ (z i) ≤ ρ) (w795580 : ∀ μ ∈ p.support, 2 ≤ μ.degree) :
    w683979 ℓ (aeval z p) ≤ p.support.card * (B * ρ ^ 2) := by
  rw [aeval_def, eval₂_eq', algebraMap_eq]
  refine (w989170 ℓ _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun μ hμ => ?_
  refine (w072026 ℓ _ _).trans ?_
  rw [w471545]
  have w728137 : w683979 ℓ (∏ i, z i ^ μ i) ≤ ρ ^ 2 := by
    refine (w018285 ℓ _ _).trans ?_
    calc ∏ i, w683979 ℓ (z i ^ μ i) ≤ ∏ i, ρ ^ μ i :=
          Finset.prod_le_prod₀ (fun i _ => w339589 ℓ _) fun i _ =>
            (w986550 ℓ _ _).trans (pow_le_pow_left₀ (w339589 ℓ _) (hz i) _)
      _ = ρ ^ μ.degree := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
      _ ≤ ρ ^ 2 := pow_le_pow_of_le_one w401770 w653026 (w795580 μ hμ)
  exact mul_le_mul (hB μ) w728137 (w339589 ℓ _) ((house_nonneg _).trans (hB μ))

end Norm

private theorem w797177 {R : Type} [CommRing R] {r m : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p.totalDegree < m) : (p.support.card : ℝ) ≤ (m : ℝ) ^ r := by
  have h : p.support.card ≤ (Fintype.piFinset fun _ : Fin r => Finset.range m).card := by
    refine Finset.card_le_card_of_injOn (fun μ => ⇑μ) (fun μ hμ => ?_)
      (fun μ _ ν _ hμν => DFunLike.coe_injective hμν)
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have h1 : μ.degree ≤ p.totalDegree := le_totalDegree hμ
    exact (Finsupp.le_degree i μ).trans_lt (h1.trans_lt hp)
  simp only [Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h
  exact_mod_cast h

section Ideals
variable {F : Type} [Field F] {r : ℕ}

private theorem w014079 {p : MvPolynomial (Fin r) F}
    (hp : p ∈ Ideal.span (Set.range X)) : constantCoeff p = 0 := by
  have hle : Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) ≤
      RingHom.ker constantCoeff := Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; simp)
  exact RingHom.mem_ker.1 (hle hp)

private theorem w393434 {S : Type} [CommRing S] [Algebra F S] (z : Fin r → S)
    {p : MvPolynomial (Fin r) F} (hp : p ∈ Ideal.span (Set.range X)) :
    aeval z p ∈ Ideal.span (Set.range z) := by
  have h := Ideal.mem_map_of_mem (aeval z) hp
  rw [Ideal.map_span, ← Set.range_comp] at h
  simpa [Function.comp_def] using h

private theorem w692925 {S : Type} [CommRing S] [Algebra F S] (u v : Fin r → S)
    (q : MvPolynomial (Fin r) F) : aeval u q - aeval v q ∈ Ideal.span (Set.range (u - v)) := by
  rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk F, comp_aeval_apply, comp_aeval_apply]
  refine congrArg (fun f => aeval f q) (funext fun i => ?_)
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨i, rfl⟩

private theorem w860521 {S : Type} [CommRing S] [Algebra F S] {I : Ideal S}
    (u v : Fin r → S) (hu : ∀ i, u i ∈ I) (w573381 : ∀ i, v i ∈ I) {p : MvPolynomial (Fin r) F}
    (hp : p ∈ Ideal.span (Set.range X) ^ 2) :
    aeval u p - aeval v p ∈ I * Ideal.span (Set.range (u - v)) := by
  have hI : ∀ z : Fin r → S, (∀ i, z i ∈ I) → Ideal.span (Set.range z) ≤ I :=
    fun z hz => Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hz i)
  rw [sq] at hp
  refine Submodule.mul_induction_on
    (C := fun p => aeval u p - aeval v p ∈ I * Ideal.span (Set.range (u - v))) hp
    (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · have e : aeval u (a * b) - aeval v (a * b) =
        aeval u b * (aeval u a - aeval v a) + aeval v a * (aeval u b - aeval v b) := by
      simp only [map_mul]; ring
    rw [e]
    exact add_mem (Ideal.mul_mem_mul (hI u hu (w393434 u hb)) (w692925 u v a))
      (Ideal.mul_mem_mul (hI v w573381 (w393434 v ha)) (w692925 u v b))
  · simpa only [map_add, add_sub_add_comm] using add_mem ha hb

private theorem w798182 {p : MvPolynomial (Fin r) F} (hp : w923389 2 p 0) :
    p ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) ^ 2 := by
  rw [p.as_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  have w795580 : 2 ≤ μ.degree := by
    by_contra h
    exact (mem_support_iff.mp hμ) (by simpa using hp μ (by omega))
  rw [monomial_eq]
  refine Ideal.mul_mem_left _ _ ?_
  have hmem : μ.prod (fun n e => (X n : MvPolynomial (Fin r) F) ^ e) ∈
      Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) ^ μ.degree := by
    rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun i _ =>
      Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _
  exact Ideal.pow_le_pow_right w795580 hmem

private theorem w172632 {S : Type} [CommRing S] {K M E : Ideal S} {m : ℕ}
    (h : E ≤ K ⊔ M * E) (hm : M ^ m ≤ K) : E ≤ K := by
  have key : ∀ k : ℕ, E ≤ K ⊔ M ^ k * E := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_mul]; exact le_sup_right
    | succ k ih =>
      have h1 : M * E ≤ M * (K ⊔ M ^ k * E) := Ideal.mul_mono_right ih
      have h2 : M * (K ⊔ M ^ k * E) ≤ K ⊔ M ^ (k + 1) * E := by
        rw [Ideal.mul_sup, pow_succ', mul_assoc]
        exact sup_le_sup_right Ideal.mul_le_right _
      exact h.trans (sup_le le_sup_left (h1.trans h2))
  have h3 : M ^ m * E ≤ K := le_trans Ideal.mul_le_left hm
  exact (key m).trans (sup_le le_rfl h3)

private def w577775 (i₁ i₂ : Fin r) (α : F) (h : Fin r → MvPolynomial (Fin r) F)
    (z : Fin r → MvPolynomial (Fin r) F) (i : Fin r) : MvPolynomial (Fin r) F :=
  if i = i₁ then C α⁻¹ * (X i₂ + aeval z (h i₂)) else -aeval z (h i)

private def w434300 (i₁ i₂ : Fin r) (α : F) (h : Fin r → MvPolynomial (Fin r) F) :
    ℕ → Fin r → MvPolynomial (Fin r) F
  | 0 => 0
  | k + 1 => w577775 i₁ i₂ α h (w434300 i₁ i₂ α h k)

variable {i₁ i₂ : Fin r} {α : F} {h : Fin r → MvPolynomial (Fin r) F}

private theorem w116494 (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2)
    {z : Fin r → MvPolynomial (Fin r) F} (hz : ∀ i, z i ∈ Ideal.span (Set.range X)) (i : Fin r) :
    w577775 i₁ i₂ α h z i ∈ Ideal.span (Set.range X) := by
  have hM : ∀ j, aeval z (h j) ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) :=
    fun j => Ideal.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hz k)
      (w393434 z (Ideal.pow_le_self two_ne_zero (hh j)))
  unfold w577775
  split_ifs
  · exact Ideal.mul_mem_left _ _ (add_mem (Ideal.subset_span ⟨i₂, rfl⟩) (hM i₂))
  · exact neg_mem (hM i)

private theorem w709811 (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2)
    {u v : Fin r → MvPolynomial (Fin r) F} (hu : ∀ i, u i ∈ Ideal.span (Set.range X))
    (w573381 : ∀ i, v i ∈ Ideal.span (Set.range X)) (i : Fin r) :
    w577775 i₁ i₂ α h u i - w577775 i₁ i₂ α h v i ∈
      Ideal.span (Set.range X) * Ideal.span (Set.range (u - v)) := by
  unfold w577775
  split_ifs
  · rw [← mul_sub, add_sub_add_left_eq_sub]
    exact Ideal.mul_mem_left _ _ (w860521 u v hu w573381 (hh i₂))
  · rw [show -aeval u (h i) - -aeval v (h i) = -(aeval u (h i) - aeval v (h i)) by ring]
    exact neg_mem (w860521 u v hu w573381 (hh i))

private theorem w782532 (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2) (k : ℕ) (i : Fin r) :
    w434300 i₁ i₂ α h k i ∈ Ideal.span (Set.range X) := by
  induction k generalizing i with
  | zero => simp [w434300]
  | succ k ih => exact w116494 hh ih i

private theorem w317153 (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2) (k : ℕ) :
    ∀ i, w434300 i₁ i₂ α h k i - w434300 i₁ i₂ α h (k + 1) i ∈
      Ideal.span (Set.range X) ^ (k + 1) := by
  induction k with
  | zero =>
    intro i
    simp only [w434300, Pi.zero_apply, zero_sub, zero_add, pow_one]
    exact neg_mem (w116494 hh (fun _ => zero_mem _) i)
  | succ k ih =>
    intro i
    change w577775 i₁ i₂ α h (w434300 i₁ i₂ α h k) i -
      w577775 i₁ i₂ α h (w434300 i₁ i₂ α h (k + 1)) i ∈ _
    have w477261 : Ideal.span (Set.range (w434300 i₁ i₂ α h k - w434300 i₁ i₂ α h (k + 1)))
        ≤ Ideal.span (Set.range X) ^ (k + 1) :=
      Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact ih j)
    rw [pow_succ']
    exact Ideal.mul_mono_right w477261
      (w709811 hh (w782532 hh k) (w782532 hh (k + 1)) i)

private theorem w084036 (w713276 : i₁ ≠ i₂) (hα : α ≠ 0) (k : ℕ) :
    C α * w434300 i₁ i₂ α h (k + 1) i₁ + w434300 i₁ i₂ α h (k + 1) i₂ = X i₂ := by
  change C α * w577775 i₁ i₂ α h _ i₁ + w577775 i₁ i₂ α h _ i₂ = X i₂
  simp only [w577775, w713276.symm, ↓reduceIte]
  rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hα, C_1, one_mul]
  ring

private theorem w923431 (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2) (m : ℕ)
    {i : Fin r} (hi : i ≠ i₁) :
    w434300 i₁ i₂ α h (m + 1) i + aeval (w434300 i₁ i₂ α h (m + 1)) (h i) ∈
      Ideal.span (Set.range X) ^ m := by
  have hsub := w317153 hh (i₁ := i₁) (i₂ := i₂) (α := α) (m + 1) i
  have e : w434300 i₁ i₂ α h (m + 1 + 1) i = -aeval (w434300 i₁ i₂ α h (m + 1)) (h i) := by
    change w577775 i₁ i₂ α h _ i = _
    simp only [w577775, hi, ↓reduceIte]
  rw [e, sub_neg_eq_add] at hsub
  exact Ideal.pow_le_pow_right (by omega) hsub

private theorem w306579 (w713276 : i₁ ≠ i₂) {a : Fin r → F} (hα : a i₂ ≠ 0)
    (w350689 : a i₁ = 0) (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2)
    {G : Fin r → MvPolynomial (Fin r) F}
    (hG : ∀ i, G i = X i - C (a i) * X i₁ + aeval (fun j => X j - C (a j) * X i₁) (h i))
    (m : ℕ) (i : Fin r) :
    X i - C (a i) * X i₁ - w434300 i₁ i₂ (a i₂) h (m + 1) i ∈
      Ideal.span (G '' {i₁}ᶜ) ⊔ Ideal.span (Set.range X) ^ m := by
  set y : Fin r → MvPolynomial (Fin r) F := fun j => X j - C (a j) * X i₁ with hy
  set x := w434300 i₁ i₂ (a i₂) h (m + 1) with hx
  set K := Ideal.span (G '' {i₁}ᶜ) ⊔ Ideal.span (Set.range X) ^ m with hK
  have w167360 : ∀ j, y j ∈ Ideal.span (Set.range X) := fun j =>
    sub_mem (Ideal.subset_span ⟨j, rfl⟩) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i₁, rfl⟩))
  have w275887 : ∀ j, y j - w577775 i₁ i₂ (a i₂) h y j ∈ K := by
    intro j
    by_cases hj : j = i₁
    · rw [hj]
      have hC : C (a i₂)⁻¹ * C (a i₂) = (1 : MvPolynomial (Fin r) F) := by
        rw [← C_mul, inv_mul_cancel₀ hα, C_1]
      have e : y i₁ - w577775 i₁ i₂ (a i₂) h y i₁ = -(C (a i₂)⁻¹ * G i₂) := by
        rw [hG i₂]
        simp only [hy, w577775, ↓reduceIte, w350689, map_zero, zero_mul, sub_zero]
        linear_combination (-(X i₁ : MvPolynomial (Fin r) F)) * hC
      rw [e]
      exact neg_mem (Ideal.mul_mem_left _ _
        (Ideal.mem_sup_left (Ideal.subset_span ⟨i₂, w713276.symm, rfl⟩)))
    · have e : y j - w577775 i₁ i₂ (a i₂) h y j = G j := by
        rw [hG j]
        simp only [hy, w577775, hj, ↓reduceIte, sub_neg_eq_add]
      rw [e]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨j, hj, rfl⟩)
  have hxK : ∀ j, x j - w577775 i₁ i₂ (a i₂) h x j ∈ K := fun j =>
    Ideal.mem_sup_right (Ideal.pow_le_pow_right (by omega) (w317153 hh (m + 1) j))
  have hE : Ideal.span (Set.range (y - x)) ≤ K ⊔ Ideal.span (Set.range X) *
      Ideal.span (Set.range (y - x)) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    have e : (y - x) j = (y j - w577775 i₁ i₂ (a i₂) h y j) -
        (x j - w577775 i₁ i₂ (a i₂) h x j) +
        (w577775 i₁ i₂ (a i₂) h y j - w577775 i₁ i₂ (a i₂) h x j) := by
      simp only [Pi.sub_apply]; ring
    rw [SetLike.mem_coe, e]
    exact add_mem (Ideal.mem_sup_left (sub_mem (w275887 j) (hxK j)))
      (Ideal.mem_sup_right (w709811 hh w167360 (w782532 hh (m + 1)) j))
  exact w172632 hE (le_sup_right : Ideal.span (Set.range X) ^ m ≤ K)
    (Ideal.subset_span ⟨i, rfl⟩)

end Ideals

section Main
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ)

private theorem w573530 {i₁ i₂ : Fin r} {α : F} {h : Fin r → MvPolynomial (Fin r) F}
    {A ρ : ℝ} (hα : house α⁻¹ ≤ Real.exp (-A)) (hA : 0 ≤ A) (hρ : ρ = 2 * Real.exp (ℓ - A))
    (hh : ∀ z : Fin r → MvPolynomial (Fin r) F, (∀ i, w683979 ℓ (z i) ≤ ρ) →
      ∀ i, w683979 ℓ (aeval z (h i)) ≤ ρ / 2) (k : ℕ) (i : Fin r) :
    w683979 ℓ (w434300 i₁ i₂ α h k i) ≤ ρ := by
  have w401770 : 0 ≤ ρ := by rw [hρ]; positivity
  induction k generalizing i with
  | zero => simp [w434300, w442679, w401770]
  | succ k ih =>
    have hk := hh _ ih
    change w683979 ℓ (w577775 i₁ i₂ α h (w434300 i₁ i₂ α h k) i) ≤ ρ
    unfold w577775
    split_ifs
    · have hA1 : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h2 : Real.exp (-A) * (ρ / 2) ≤ 1 * (ρ / 2) :=
        mul_le_mul_of_nonneg_right hA1 (by linarith)
      calc w683979 ℓ (C α⁻¹ * (X i₂ + aeval (w434300 i₁ i₂ α h k) (h i₂)))
          ≤ house α⁻¹ * (Real.exp ℓ + ρ / 2) := by
            refine (w072026 ℓ _ _).trans ?_
            rw [w471545]
            refine mul_le_mul_of_nonneg_left ((w485813 ℓ _ _).trans ?_) (house_nonneg _)
            rw [w273064]
            linarith [hk i₂]
        _ ≤ Real.exp (-A) * (Real.exp ℓ + ρ / 2) :=
            mul_le_mul_of_nonneg_right hα (by linarith [Real.exp_pos ℓ])
        _ = Real.exp (ℓ - A) + Real.exp (-A) * (ρ / 2) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
        _ ≤ ρ := by linarith
    · rw [w797481]
      linarith [hk i]

end Main

theorem w113506 : w184344 := by
  intro F _ _ r m s i₁ i₂ ℓ β A N w713276 hℓ hβ hA
  have hm : 1 ≤ m := by
    have := (N.w517867 i₁).2
    omega
  have w560890 : ∀ i, w923389 2 (map (algebraMap (𝓞 F) F) (N.h i)) 0 := by
    intro i μ hμ
    have := (N.w517867 i).1 μ hμ
    rw [coeff_map, this]
    simp
  have w004599 : ∀ i, map (algebraMap (𝓞 F) F) (N.h i) ∈ Ideal.span (Set.range X) ^ 2 :=
    fun i => w798182 (w560890 i)
  have w225198 : ∀ φ : F →+* ℂ, Real.exp A ≤ ‖φ ((N.a i₂ : 𝓞 F) : F)‖ :=
    fun φ => (N.w079752 (InfinitePlace.mk φ)).1
  have hα0 : ((N.a i₂ : 𝓞 F) : F) ≠ 0 := by
    intro h0
    have := w225198 (Classical.arbitrary _)
    rw [h0, map_zero, norm_zero] at this
    exact (Real.exp_pos A).not_ge this
  have w594691 : house ((N.a i₂ : 𝓞 F) : F)⁻¹ ≤ Real.exp (-A) := by
    unfold house
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun φ => ?_
    rw [canonicalEmbedding.apply_at, map_inv₀, norm_inv, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos A) (w225198 φ)
  have w350689 : ((N.a i₁ : 𝓞 F) : F) = 0 := by simp [N.first.1]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have w911476 : (0 : ℝ) ≤ m * r := by positivity
  have w354342 : (r : ℝ) * m + β + (ℓ - A) ≤ -9 := by nlinarith
  have w671926 : 0 ≤ A := by nlinarith
  have w683786 : Real.exp (-9) ≤ 1 / 10 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 9])
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 2 * Real.exp (ℓ - A) := ⟨_, rfl⟩
  have w401770 : 0 ≤ ρ := by rw [hρ]; positivity
  have w653026 : ρ ≤ 1 := by
    have : Real.exp (ℓ - A) ≤ Real.exp (-9) := Real.exp_le_exp.2 (by linarith)
    linarith
  have w670618 : (m : ℝ) ^ r ≤ Real.exp (r * m) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  have w740289 : (m : ℝ) ^ r * Real.exp β * ρ ≤ 1 / 2 := by
    calc (m : ℝ) ^ r * Real.exp β * ρ ≤ Real.exp (r * m) * Real.exp β * ρ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w670618 (Real.exp_pos β).le) w401770
      _ = 2 * Real.exp (r * m + β + (ℓ - A)) := by rw [hρ, Real.exp_add, Real.exp_add]; ring
      _ ≤ 2 * Real.exp (-9) := by gcongr
      _ ≤ 1 / 2 := by linarith
  have w827268 : ∀ z : Fin r → MvPolynomial (Fin r) F, (∀ i, w683979 ℓ (z i) ≤ ρ) →
      ∀ i, w683979 ℓ (aeval z (map (algebraMap (𝓞 F) F) (N.h i))) ≤ ρ / 2 := by
    intro z hz i
    have hB : ∀ μ, house ((map (algebraMap (𝓞 F) F) (N.h i)).coeff μ) ≤ Real.exp β :=
      fun μ => by rw [coeff_map]; exact N.h_le i μ
    have w795580 : ∀ μ ∈ (map (algebraMap (𝓞 F) F) (N.h i)).support, 2 ≤ μ.degree :=
      fun μ hμ => by
        by_contra hlt
        exact mem_support_iff.mp hμ (by simpa using w560890 i μ (by omega))
    have hcard : ((map (algebraMap (𝓞 F) F) (N.h i)).support.card : ℝ) ≤ (m : ℝ) ^ r :=
      (Nat.cast_le.2 (Finset.card_le_card (support_map_subset _ _))).trans
        (w797177 (N.w517867 i).2)
    calc w683979 ℓ (aeval z (map (algebraMap (𝓞 F) F) (N.h i)))
        ≤ (map (algebraMap (𝓞 F) F) (N.h i)).support.card * (Real.exp β * ρ ^ 2) :=
          w876156 ℓ hB w401770 w653026 hz w795580
      _ ≤ (m : ℝ) ^ r * (Real.exp β * ρ ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((m : ℝ) ^ r * Real.exp β * ρ) * ρ := by ring
      _ ≤ 1 / 2 * ρ := mul_le_mul_of_nonneg_right w740289 w401770
      _ = ρ / 2 := by ring
  have w292523 : ∀ q : MvPolynomial (Fin r) (𝓞 F),
      map (algebraMap (𝓞 F) F)
        (aeval (fun j => (X j - C (N.a j) * X i₁ : MvPolynomial (Fin r) (𝓞 F))) q) =
        aeval (fun j => X j - C ((N.a j : 𝓞 F) : F) * X i₁) (map (algebraMap (𝓞 F) F) q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, hp, aeval_X, map_X, map_sub, map_C]
  have hG : ∀ i, N.w324956 i = X i - C ((N.a i : 𝓞 F) : F) * X i₁ +
      aeval (fun j => X j - C ((N.a j : 𝓞 F) : F) * X i₁) (map (algebraMap (𝓞 F) F) (N.h i)) := by
    intro i
    rw [v092584.w324956, w423388, w292523, map_add, map_X, map_add, aeval_X]
  refine ⟨w434300 i₁ i₂ ((N.a i₂ : 𝓞 F) : F) (fun i => map (algebraMap (𝓞 F) F) (N.h i))
    (m + 1), fun i => ⟨?_, ?_, ?_⟩, ?_, fun i hi => ?_⟩
  · rw [← hρ]
    exact w573530 ℓ w594691 w671926 hρ w827268 (m + 1) i
  · exact w014079 (w782532 w004599 (m + 1) i)
  · exact w306579 (a := fun i => ((N.a i : 𝓞 F) : F)) w713276 hα0 w350689 w004599 hG m i
  · exact w084036 w713276 hα0 m
  · exact w923431 w004599 m hi

theorem w602740 : w184344 := w113506

end w439130.w906888

import Mathlib
set_option autoImplicit false

namespace w675311.K.w074002
open Matrix

theorem clear {α : Type} [Fintype α] (q : α → ℚ) (h : ∀ a, 0 ≤ q a) : ∃ (d : ℕ) (n : α → ℕ), 0 < d ∧ ∀ a, (n a : ℚ) = d * q a := by
  have h1 : ∀ a, ∃ n : ℕ, (n : ℚ) = (∏ b, (q b).den : ℕ) * q a := fun a => by
    obtain ⟨e, he⟩ : (q a).den ∣ ∏ b, (q b).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    refine ⟨e * (q a).num.toNat, ?_⟩
    have h2 : (((q a).num.toNat : ℕ) : ℚ) = ((q a).num : ℚ) := by
      have : (((q a).num.toNat : ℕ) : ℤ) = (q a).num := Int.toNat_of_nonneg (Rat.num_nonneg.2 (h a))
      exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) this
    rw [he, Nat.cast_mul, Nat.cast_mul, h2, ← Rat.den_mul_eq_num]
    ring
  choose n hn using h1
  exact ⟨∏ b, (q b).den, n, Finset.prod_pos fun b _ => (q b).den_pos, hn⟩

theorem v779970 (Ω R : Type) [Field Ω] [IsAlgClosed Ω] [CommRing R] [Nontrivial R] [Algebra Ω R] [Algebra.FiniteType Ω R] :
    Nonempty (R →ₐ[Ω] Ω) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  letI : Field (R ⧸ M) := Ideal.Quotient.field M
  have : Module.Finite Ω (R ⧸ M) := finite_of_finite_type_of_isJacobsonRing Ω (R ⧸ M)
  exact ⟨(IsAlgClosed.lift : (R ⧸ M) →ₐ[Ω] Ω).comp (Ideal.Quotient.mkₐ Ω M)⟩

theorem spec {Ω k ι : Type} [Field Ω] [IsAlgClosed Ω] [Field k] [Fintype ι] [DecidableEq ι] (φ : Ω →+* k) (l : Matrix ι ι k)
    (hl : l.det ≠ 0) : ∃ (R : Type) (_ : CommRing R) (a : Ω →+* R) (j : R →+* k) (ψ : R →+* Ω) (l' : Matrix ι ι R),
      Function.Injective j ∧ (∀ c, j (a c) = φ c) ∧ (∀ c, ψ (a c) = c) ∧ l'.map j = l ∧ (l'.map ψ).det ≠ 0 := by
  letI : Algebra Ω k := φ.toAlgebra
  let s : Set k := insert l.det⁻¹ (Set.range fun p : ι × ι => l p.1 p.2)
  have hs : s.Finite := (Set.finite_range _).insert _
  let R : Subalgebra Ω k := Algebra.adjoin Ω s
  have : Algebra.FiniteType Ω R := (Subalgebra.fg_iff_finiteType R).1 (Subalgebra.fg_def.2 ⟨s, hs, rfl⟩)
  obtain ⟨ψ⟩ := v779970 Ω R
  let l' : Matrix ι ι R := Matrix.of fun i j => ⟨l i j, Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)⟩
  have h1 : l'.map (R.val : R →+* k) = l := rfl
  refine ⟨R, inferInstance, algebraMap Ω R, (R.val : R →+* k), (ψ : R →+* Ω), l', Subtype.val_injective, fun _ => rfl,
    fun c => ψ.commutes c, h1, ?_⟩
  have h2 : l'.det * ⟨l.det⁻¹, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ = 1 := by
    apply Subtype.val_injective
    have h3 : (R.val : R →+* k) l'.det = l.det := by rw [RingHom.map_det]; rfl
    change (R.val : R →+* k) l'.det * l.det⁻¹ = 1
    rw [h3, mul_inv_cancel₀ hl]
  have h4 : (l'.map (ψ : R →+* Ω)).det = (ψ : R →+* Ω) l'.det := by rw [RingHom.map_det]; rfl
  rw [h4]
  exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, h2, map_one])

theorem v537254 {J ι : Type} [Fintype J] [Fintype ι] (w : J → ι → ℕ) (𝒮 : Set (Set J)) (w713276 : 𝒮.Nonempty)
    (w305471 : ∀ S ∈ 𝒮, ∀ [Fintype S], ∃ c : S → ℚ, (∀ s, 0 ≤ c s) ∧ ∑ s, c s = 1 ∧ ∀ t : S,
      (∑ s, c s • fun i => (w s i : ℚ)) ⬝ᵥ (∑ s, c s • fun i => (w s i : ℚ)) ≤ (∑ s, c s • fun i => (w s i : ℚ)) ⬝ᵥ fun i => (w t i : ℚ)) :
    ∃ S ∈ 𝒮, ∃ (d : ℕ) (n : ι → ℕ), 0 < d ∧ (∀ I ∈ S, ∑ i, n i ^ 2 ≤ d * ∑ i, w I i * n i) ∧ ∀ S' ∈ 𝒮,
      (∀ I ∈ S', ∑ i, n i ^ 2 ≤ d * ∑ i, w I i * n i) → ∃ c : J → ℕ, c ≠ 0 ∧
        (∀ I, ¬ (I ∈ S' ∧ d * ∑ i, w I i * n i = ∑ i, n i ^ 2) → c I = 0) ∧ ∀ i, d * ∑ I, c I * w I i = (∑ I, c I) * n i := by
  classical
  have w040689 : ∀ S ∈ 𝒮, ∃ (c : J → ℚ) (β : ι → ℚ), (∀ I, 0 ≤ c I) ∧ (∀ I ∉ S, c I = 0) ∧ ∑ I, c I = 1 ∧
      (∀ i, β i = ∑ I, c I * w I i) ∧ ∀ t ∈ S, ∑ i, β i * β i ≤ ∑ i, β i * w t i := by
    intro S hS
    obtain ⟨c, h0, h1, h2⟩ := w305471 S hS
    have key : ∀ f : J → ℚ, ∑ I, (if h : I ∈ S then c ⟨I, h⟩ else 0) * f I = ∑ s : S, c s * f s := fun f => by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun I => I ∈ S)]
      rw [Finset.sum_eq_zero (s := Finset.univ (α := {I // ¬ I ∈ S})) (fun I _ => by rw [dif_neg I.2, zero_mul]), add_zero]
      exact Finset.sum_congr rfl fun I _ => by rw [dif_pos I.2]
    refine ⟨fun I => if h : I ∈ S then c ⟨I, h⟩ else 0, ∑ s, c s • fun i => (w s i : ℚ), fun I => ?_, fun I hI => dif_neg hI, ?_,
      fun i => ?_, fun t ht => h2 ⟨t, ht⟩⟩
    · by_cases h : I ∈ S
      · simp only [h, dite_true]; exact h0 _
      · simp only [h, dite_false]; exact le_rfl
    · simpa [h1] using key fun _ => 1
    · rw [key fun I => (w I i : ℚ), Finset.sum_apply]; rfl
  choose! c β c0 cS c1 hβ hn using w040689
  obtain ⟨S, hS, hmax⟩ := Set.exists_max_image 𝒮 (fun S => ∑ i, β S i * β S i) (Set.toFinite _) w713276
  obtain ⟨d, n, hd, hdn⟩ := clear (β S) fun i => by
    rw [hβ S hS]; exact Finset.sum_nonneg fun I _ => mul_nonneg (c0 S hS I) (Nat.cast_nonneg _)
  have hd' : (0 : ℚ) < (d : ℚ) ^ 2 := by positivity
  have e1 : ((∑ i, n i ^ 2 : ℕ) : ℚ) = (d : ℚ) ^ 2 * ∑ i, β S i * β S i := by
    push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hdn]; ring
  have e2 : ∀ I, ((d * ∑ i, w I i * n i : ℕ) : ℚ) = (d : ℚ) ^ 2 * ∑ i, β S i * w I i := fun I => by
    push_cast; rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hdn]; ring
  have w694113 : ∀ I, (∑ i, n i ^ 2 ≤ d * ∑ i, w I i * n i) ↔ ∑ i, β S i * β S i ≤ ∑ i, β S i * w I i := fun I => by
    rw [← Nat.cast_le (α := ℚ), e1, e2, mul_le_mul_iff_right₀ hd']
  refine ⟨S, hS, d, n, hd, fun I hI => (w694113 I).2 (hn S hS I hI), fun S' hS' h' => ?_⟩
  have f1 : ∀ I, 0 ≤ c S' I * (∑ i, β S i * w I i - ∑ i, β S i * β S i) := fun I => by
    by_cases hI : I ∈ S'
    · exact mul_nonneg (c0 S' hS' I) (sub_nonneg.2 ((w694113 I).1 (h' I hI)))
    · rw [cS S' hS' I hI, zero_mul]
  have f2 : ∑ I, c S' I * (∑ i, β S i * w I i - ∑ i, β S i * β S i) = ∑ i, β S i * β S' i - ∑ i, β S i * β S i := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, c1 S' hS', one_mul]
    congr 1
    simp only [hβ S' hS', Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun I _ => by ring
  have w207706 : 0 ≤ ∑ i, β S i * β S' i - ∑ i, β S i * β S i := f2 ▸ Finset.sum_nonneg fun I _ => f1 I
  have w816711 : ∑ i, (β S' i - β S i) ^ 2 = ∑ i, β S' i * β S' i - 2 * ∑ i, β S i * β S' i + ∑ i, β S i * β S i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have w337210 : ∑ i, (β S' i - β S i) ^ 2 = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have := hmax S' hS'
    rw [w816711]; linarith
  have w182488 : ∀ i, β S' i = β S i := fun i =>
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 w337210 i (Finset.mem_univ i)))
  have w544219 : ∀ I, c S' I * (∑ i, β S i * w I i - ∑ i, β S i * β S i) = 0 := fun I => by
    refine (Finset.sum_eq_zero_iff_of_nonneg fun I _ => f1 I).1 ?_ I (Finset.mem_univ I)
    rw [f2]; simp only [w182488, sub_self]
  obtain ⟨D, C, hD, hC⟩ := clear (c S') (c0 S' hS')
  have g1 : ((∑ I, C I : ℕ) : ℚ) = D := by
    push_cast; simp only [hC, ← Finset.mul_sum, c1 S' hS', mul_one]
  refine ⟨C, ?_, fun I hI => ?_, fun i => ?_⟩
  · rintro rfl
    simp only [Pi.zero_apply, Finset.sum_const_zero, Nat.cast_zero] at g1
    exact hD.ne (by exact_mod_cast g1)
  · have : c S' I = 0 := by
      by_cases h : I ∈ S'
      · rcases mul_eq_zero.1 (w544219 I) with h1 | h1
        · exact h1
        · refine absurd ⟨h, ?_⟩ hI
          rw [← Nat.cast_inj (R := ℚ), e1, e2, sub_eq_zero.1 h1]
      · exact cS S' hS' I h
    have h2 := hC I
    rw [this, mul_zero] at h2
    exact_mod_cast h2
  · rw [← Nat.cast_inj (R := ℚ), Nat.cast_mul (∑ I, C I), g1, hdn, ← w182488, hβ S' hS']
    push_cast
    simp only [hC, Finset.mul_sum]
    exact Finset.sum_congr rfl fun I _ => by ring

theorem v892529 {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (I : Fin m → ι) (n : ι → ℕ) :
    ∑ s, n (I s) = ∑ i, (Finset.univ.filter fun s => I s = i).card * n i := by
  rw [← Finset.sum_fiberwise Finset.univ I]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => n i) fun s hs => by rw [(Finset.mem_filter.1 hs).2], Finset.sum_const, smul_eq_mul]

end w675311.K.w074002

import P.M29421
import P.M31320

namespace w595962

open Height Module Matrix

variable {K L κ β σ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [Fintype κ] {c : ℕ}
  {δ ω : κ → L}

section
variable [Fintype σ] [DecidableEq σ]

omit [Fintype κ] in
private theorem w479077 {G : Type} [Fintype G] (d : σ → G → ℂ) (r : σ → G → σ → ℂ) :
    (of fun t j => ∑ u, d t u * r t u j).det = ∑ U : σ → G, (∏ t, d t (U t)) * (of fun t => r t (U t)).det := by
  have e : (of fun t j => ∑ u, d t u * r t u j) = fun t => ∑ u, d t u • r t u := by
    ext t j
    simp [Finset.sum_apply]
  rw [e]
  refine ((detRowAlternating (n := σ) (R := ℂ)).toMultilinearMap.map_sum fun t u => d t u • r t u).trans
    (Finset.sum_congr rfl fun U _ => ?_)
  exact (detRowAlternating (n := σ) (R := ℂ)).toMultilinearMap.map_smul_univ (fun t => d t (U t)) fun t => r t (U t)

open Classical in
private theorem w121062 (φ : L →+* ℂ) (U : σ → L ≃ₐ[K] L) {γ : σ → κ → ℂ}
    (hγ : ∀ t (ψ : L →+* ℂ), ∑ l, γ t l * ψ (δ l) = if φ.comp (U t : L →+* L) = ψ then 1 else 0)
    (m : (σ → L ≃ₐ[K] L) → ℂ) :
    ∑ f : σ → κ, (∏ t, γ t (f t)) * ∑ W : σ → L ≃ₐ[K] L, (∏ t, φ (W t (δ (f t)))) * m W = m U := by
  have e₁ (t) (w : L ≃ₐ[K] L) : ∑ l, γ t l * φ (w (δ l)) = if U t = w then 1 else 0 := by
    refine (hγ t (φ.comp (w : L →+* L))).trans (if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ rfl rfl)
    exact AlgEquiv.ext fun x => φ.injective (RingHom.congr_fun h x)
  have e₂ (W : σ → L ≃ₐ[K] L) : ∑ f : σ → κ, ∏ t, γ t (f t) * φ (W t (δ (f t))) = if U = W then 1 else 0 := by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) fun t l => γ t l * φ (W t (δ l))]
    simp only [e₁, Fintype.prod_boole, funext_iff]
  simp only [Finset.mul_sum, ← mul_assoc, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, e₂]
  simp

omit [Fintype κ] in
private theorem w077842 (i : L →+* ℂ) (Z : (L ≃ₐ[K] L) → Matrix β σ ℂ) (f : σ → κ) (I : σ → β) :
    w368697 (of fun (v : κ × β) j => ∑ u : L ≃ₐ[K] L, i (u (δ v.1)) * Z u v.2 j) (fun t => (f t, I t)) =
      ∑ W : σ → L ≃ₐ[K] L, (∏ t, i (W t (δ (f t)))) * (of fun t => Z (W t) (I t)).det :=
  w479077 (fun t (u : L ≃ₐ[K] L) => i (u (δ (f t)))) fun t u => Z u (I t)

private theorem w577365.w801863 (h : w577365 c δ ω) (i : L →+* ℂ) (Z : (L ≃ₐ[K] L) → Matrix β σ ℂ)
    (U : σ → L ≃ₐ[K] L) (I : σ → β) : (of fun t => Z (U t) (I t)).det = ∑ f : σ → κ, (∏ t, i (U t (ω (f t)))) *
      w368697 (of fun (v : κ × β) j => ∑ u : L ≃ₐ[K] L, i (u (δ v.1)) * Z u v.2 j) fun t => (f t, I t) := by
  simp only [w077842]
  exact (w121062 i U (γ := fun t l => i (U t (ω l))) (fun t => h.sum_eq (i.comp (U t : L →+* L)))
    fun W => (of fun t => Z (W t) (I t)).det).symm

end

private theorem w346821 {ι ι' : Type} [Finite ι] [Finite ι'] {x : ι → L} {y : ι' → L} {C : ℝ}
    (hC : 1 ≤ C) (ha : ∀ (φ : L →+* ℂ) i, ‖φ (x i)‖ ≤ C * ⨆ j, ‖φ (y j)‖)
    (hn : ∀ (v : NumberField.FinitePlace L) i, v (x i) ≤ ⨆ j, v (y j)) :
    mulHeight x ≤ C ^ finrank ℚ L * mulHeight y := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_mulHeight y)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have : Nonempty ι := ⟨i⟩
  have hy : y ≠ 0 := by
    rintro rfl
    obtain ⟨φ⟩ : Nonempty (L →+* ℂ) := inferInstance
    exact hi (by simpa using ha φ i)
  rw [Height.mulHeight_eq hx, Height.mulHeight_eq hy, ← mul_assoc, ← NumberField.totalWeight_eq_finrank]
  refine mul_le_mul ?_ (finprod_le_finprod₀ (by fun_prop (disch := assumption))
    (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (by fun_prop (disch := assumption))
    fun v => ciSup_le (hn ⟨v.1, v.2⟩))
    (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (mul_nonneg (by positivity)
      (Multiset.prod_map_nonneg fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _))
  rw [← Multiset.prod_replicate, totalWeight, ← Multiset.map_const', ← Multiset.prod_map_mul]
  refine Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) fun v w573381 => ?_
  obtain ⟨φ, rfl⟩ := NumberField.mem_multisetInfinitePlace.1 w573381
  exact ciSup_le (ha φ)

theorem w577365.w263324 [Fintype σ] [DecidableEq σ] (h : w577365 c δ ω) (i : L →+* ℂ)
    {Z : (L ≃ₐ[K] L) → Matrix β σ ℂ} (ne : w368697 (Z 1) ≠ 0) :
    w368697 (of fun (v : κ × β) j => ∑ u : L ≃ₐ[K] L, i (u (δ v.1)) * Z u v.2 j) ≠ 0 := by
  refine fun e => ne (funext fun I => (h.w801863 i Z (fun _ => 1) I).trans ?_)
  simp [e]

theorem w577365.w451181 [Fintype β] [Fintype σ] [DecidableEq σ] (h : w577365 c δ ω)
    (i : L →+* ℂ) (Z : (L ≃ₐ[K] L) → Matrix β σ ℂ) {π : (σ → κ × β) → K} (hπ : v760179 (i.comp (algebraMap K L)) π
      (w368697 (of fun (v : κ × β) j => ∑ u : L ≃ₐ[K] L, i (u (δ v.1)) * Z u v.2 j))) :
    ∃ y : (σ → β) → L, v760179 i y (w368697 (Z 1)) ∧
      logHeight y ≤ finrank K L * logHeight π + (finrank ℚ L * (Fintype.card σ * (Fintype.card κ * c)) : ℕ) := by
  classical
  obtain ⟨a, a₀, ha⟩ := hπ
  let y (U : σ → L ≃ₐ[K] L) (I : σ → β) : L :=
    ∑ f : σ → κ, (∏ t, U t (ω (f t))) * algebraMap K L (π fun t => (f t, I t))
  have val (U I) : (of fun t => Z (U t) (I t)).det = a * i (y U I) := by
    rw [h.w801863, ha]
    simp only [y, map_sum, map_mul, map_prod, Finset.mul_sum, Pi.smul_apply, Function.comp_apply,
      RingHom.comp_apply, smul_eq_mul, mul_left_comm]
  have inv (f : σ → κ) (I : σ → β) : algebraMap K L (π fun t => (f t, I t)) =
      ∑ W : σ → L ≃ₐ[K] L, (∏ t, W t (δ (f t))) * y W I := by
    refine i.injective (mul_left_cancel₀ a₀ ((congrFun ha _).symm.trans ?_))
    simp only [w077842, val, map_sum, map_mul, map_prod, Finset.mul_sum, mul_left_comm]
  refine ⟨y fun _ => 1, ⟨a, a₀, funext fun I => val (fun _ => 1) I⟩, ?_⟩
  have bound : mulHeight (y fun _ => 1) ≤ Real.exp (Fintype.card σ * (Fintype.card κ * c) : ℕ) ^ finrank ℚ L *
      mulHeight fun J => algebraMap K L (π J) := by
    refine w346821 (Real.one_le_exp (Nat.cast_nonneg _)) (fun φ I => ?_) fun v I => ?_
    · obtain ⟨γ, hγ, eγ⟩ := h.bounded φ
      have e := w121062 (K := K) φ (fun _ => 1) (γ := fun _ => γ) (fun _ => eγ) fun W => φ (y W I)
      simp only [← map_prod, ← map_mul, ← map_sum, ← inv] at e
      have s₀ : 0 ≤ ⨆ J, ‖φ (algebraMap K L (π J))‖ := Real.iSup_nonneg fun _ => norm_nonneg _
      have term (f : σ → κ) : ‖(∏ t, γ (f t)) * φ (algebraMap K L (π fun t => (f t, I t)))‖ ≤
          (c : ℝ) ^ Fintype.card σ * ⨆ J, ‖φ (algebraMap K L (π J))‖ := by
        rw [norm_mul, norm_prod]
        refine mul_le_mul ?_ (Finite.le_ciSup (fun J => ‖φ (algebraMap K L (π J))‖) _) (by positivity) (by positivity)
        simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun t _ => norm_nonneg (γ (f t))) fun t _ => hγ (f t)
      rw [← e]
      refine (norm_sum_le_of_le _ fun f _ => term f).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, ← mul_assoc, Nat.cast_pow,
        ← mul_pow, Nat.cast_mul, Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) s₀
      rw [Nat.cast_mul]
      linarith [Real.add_one_le_exp ((Fintype.card κ : ℝ) * c)]
    · have s₀ : 0 ≤ ⨆ J, v (algebraMap K L (π J)) := Real.iSup_nonneg fun _ => apply_nonneg v _
      refine Finset.sum_induction _ (fun x => v x ≤ ⨆ J, v (algebraMap K L (π J)))
        (fun _ _ p q => (v.add_le _ _).trans (max_le p q)) ((map_zero v).trans_le s₀) fun f _ => ?_
      have int : IsIntegral ℤ (∏ t, ω (f t)) := IsIntegral.prod _ fun t _ => h.integral _
      have one : v (∏ t, ω (f t)) ≤ 1 := v.norm_embedding_eq _ ▸
        NumberField.FinitePlace.norm_le_one L v.maximalIdeal (⟨_, int⟩ : NumberField.RingOfIntegers L)
      rw [map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg v _) one).trans
        (Finite.le_ciSup (fun J => v (algebraMap K L (π J))) _)
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
  refine (Real.log_le_log (mulHeight_pos _) bound).trans_eq ?_
  rw [w823596.w384056.w571830, Real.log_mul (by positivity) (pow_pos (mulHeight_pos π) _).ne', Real.log_pow, Real.log_pow,
    Real.log_exp, add_comm, ← Nat.cast_mul]

end w595962

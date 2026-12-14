import P.M18722
import P.M27288
import P.M14940
import P.M22913
import P.M01556

namespace w595962

open Module Matrix NumberField NumberField.ComplexEmbedding Complex

section
variable {L : Type} [Field L] [NumberField L] {d : ℕ}

open Classical in
private structure w093434 (δ ω : Fin d → L) : Prop where
  integral : ∀ j, IsIntegral ℤ (ω j)
  dual : ∀ j y, IsIntegral ℤ y → ∃ z : ℤ, Algebra.trace ℚ L (δ j * y) = z
  sum_eq : ∀ φ ψ : L →+* ℂ, ∑ j, φ (ω j) * ψ (δ j) = if φ = ψ then 1 else 0

private theorem w862082 (x : L) : (Algebra.trace ℚ L x : ℂ) = ∑ φ : L →+* ℂ, φ x := by
  rw [← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings]
  exact (Fintype.sum_equiv (RingHom.equivRatAlgHom L ℂ) _ _ fun _ => rfl).symm

private theorem w248028 : ∃ δ ω : Fin (finrank ℚ L) → L, w093434 δ ω := by
  classical
  let e := (integralBasis L).indexEquiv (finBasis ℚ L)
  let b := (integralBasis L).reindex e
  refine ⟨b.traceDual, b, fun j => ?_, fun j y hy => ?_, fun φ ψ => ?_⟩
  · simp only [b, Basis.reindex_apply, integralBasis_apply]
    exact RingOfIntegers.isIntegral_coe _
  · have : y ∈ Submodule.span ℤ (Set.range b) := by
      simp only [b, Basis.range_reindex]
      exact (mem_span_integralBasis L).2 ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨n, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 this
    refine ⟨n j, ?_⟩
    simp [Finset.mul_sum, Basis.trace_traceDual_mul, -zsmul_eq_mul]
  · have h : (of fun j (φ : L →+* ℂ) => φ (b.traceDual j)) * (of fun (φ : L →+* ℂ) j =>
      φ (b j)) = 1 := by
      ext i j
      simp only [mul_apply, of_apply, ← map_mul, ← w862082, Basis.trace_traceDual_mul,
        one_apply, eq_comm (a := i)]
      split_ifs <;> simp
    rw [mul_eq_one_comm_of_card_eq _ _ _ (by simp [Embeddings.card])] at h
    simpa [mul_apply, one_apply] using congrFun₂ h φ ψ

private theorem w645229 {δ : Fin d → L} (h : ∀ j y, IsIntegral ℤ y → ∃ z : ℤ,
    Algebra.trace ℚ L (δ j * y) = z)
    (n : Fin d → ℤ) (y : L) (hy : IsIntegral ℤ y) :
      ∃ z : ℤ, Algebra.trace ℚ L ((∑ j, n j • δ j) * y) = z := by
  choose z hz using fun j => h j y hy
  refine ⟨∑ j, n j * z j, ?_⟩
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_zsmul, hz]
  simp

private theorem w093434.change {δ ω : Fin d → L} (h : w093434 δ ω) (U : GL (Fin d) ℤ) :
    w093434 (fun j => ∑ a, (U⁻¹).1 j a • δ a) fun j => ∑ a, U.1 a j • ω a := by
  classical
  refine ⟨fun j => IsIntegral.sum _ fun a _ => (h.integral a).zsmul _, fun j =>
    w645229 h.dual _,
    fun φ ψ => ?_⟩
  have hU : U.1.map (Int.cast : ℤ → ℂ) * (U⁻¹).1.map (Int.cast : ℤ → ℂ) = 1 := by
    refine (Matrix.map_mul (f := Int.castRingHom ℂ)).symm.trans ?_
    rw [Units.mul_inv]
    simp
  have : (fun a => φ (ω a)) ᵥ* U.1.map (Int.cast : ℤ → ℂ) ⬝ᵥ (U⁻¹).1.map (Int.cast : ℤ →
    ℂ) *ᵥ (fun a => ψ (δ a)) =
      (fun a => φ (ω a)) ⬝ᵥ fun a => ψ (δ a) := by
    rw [← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
  rw [← h.sum_eq]
  refine Eq.trans ?_ this
  simp [dotProduct, vecMul, mulVec, mul_comm]

private def w307194 (ω : Fin d → L) : Matrix ((L →+* ℂ) ⊕ (L →+* ℂ)) (Fin d) ℝ :=
  of fun s j => s.elim (fun φ => (φ (ω j)).re) fun φ => (φ (ω j)).im

private theorem w534644 (ω : Fin d → L) (x : Fin d → ℝ) :
    x ⬝ᵥ ((w307194 ω)ᵀ * w307194 ω) *ᵥ x = ∑ φ : L →+* ℂ, ‖∑ j, φ (ω j) * x j‖ ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, mulVec, w307194, Complex.sq_norm, normSq_apply, Finset.sum_add_distrib]

private theorem w093434.v177402 {δ ω : Fin d → L} (h : w093434 δ ω) (hd : d = finrank ℚ L) :
    ((w307194 ω)ᵀ * w307194 ω).PosDef := by
  classical
  have h1 : (of fun (φ : L →+* ℂ) j => φ (ω j)) * (of fun j (φ : L →+* ℂ) => φ (δ j)) = 1 := by
    ext φ ψ
    simpa [mul_apply, one_apply] using h.sum_eq φ ψ
  rw [mul_eq_one_comm_of_card_eq _ _ _ (by simp [Embeddings.card, hd])] at h1
  refine PosDef.conjTranspose_mul_self (w307194 ω) ?_
  refine (injective_iff_map_eq_zero (w307194 ω).mulVecLin).2 fun x hx => ?_
  have h2 : (of fun (φ : L →+* ℂ) j => φ (ω j)) *ᵥ (fun j => (x j : ℂ)) = 0 := by
    funext φ
    apply Complex.ext
    · simpa [w307194, mulVec, dotProduct] using congrFun hx (.inl φ)
    · simpa [w307194, mulVec, dotProduct] using congrFun hx (.inr φ)
  have h3 := congrArg ((of fun j (φ : L →+* ℂ) => φ (δ j)) *ᵥ ·) h2
  simp only [mulVec_mulVec, h1, one_mulVec, mulVec_zero] at h3
  funext j
  simpa using congrFun h3 j

private theorem w704280 (ω : Fin d → L) (U : GL (Fin d) ℤ) :
    w336057 U ((w307194 ω)ᵀ * w307194 ω) =
      (w307194 fun j => ∑ a, U.1 a j • ω a)ᵀ * w307194 fun j => ∑ a, U.1 a j • ω a := by
  have : (w307194 fun j => ∑ a, U.1 a j • ω a) = w307194 ω * U.1.map (Int.cast : ℤ → ℝ) := by
    ext (φ | φ) j <;> simp [w307194, mul_apply, mul_comm]
  rw [this, w336057, transpose_mul]
  simp only [Matrix.mul_assoc]

private theorem w093434.v032406 {δ ω : Fin d → L} (h : w093434 δ ω)
    (pos : ((w307194 ω)ᵀ * w307194 ω).PosDef) (red : w938826
      ((w307194 ω)ᵀ * w307194 ω))
    (ψ : L →+* ℂ) {x : Fin d → ℝ} {s : ℂ} (hs : ‖s‖ = 1 / 2)
    (hx : ∀ j, (x j : ℂ) = s * ψ (δ j) + (starRingEnd ℂ) s * conjugate ψ (δ j)) (j : Fin d) :
    x j ^ 2 ≤ (d + 1).factorial := by
  classical
  have diag (i : Fin d) : ((w307194 ω)ᵀ * w307194 ω) i i = ∑ φ : L →+* ℂ, ‖φ (ω i)‖ ^ 2 := by
    simp [mul_apply, w307194, Complex.sq_norm, normSq_apply, Finset.sum_add_distrib]
  have one : 1 ≤ ((w307194 ω)ᵀ * w307194 ω) j j := by
    have ne : (⟨ω j, h.integral j⟩ : 𝓞 L) ≠ 0 := fun e => by
      have e' : ω j = 0 := congrArg Subtype.val e
      simpa [diag, e'] using pos.diag_pos (i := j)
    obtain ⟨φ, hφ⟩ := exists_conjugate_one_le_norm ne
    rw [diag]
    exact (one_le_pow₀ hφ).trans
      (Finset.single_le_sum (f := fun φ : L →+* ℂ => ‖φ (ω j)‖ ^ 2) (fun _ _ => by
        positivity) (Finset.mem_univ φ))
  have term (φ : L →+* ℂ) : ‖∑ i, φ (ω i) * x i‖ ^ 2 ≤
      (if φ = ψ then 1 / 2 else 0) + if φ = conjugate ψ then 1 / 2 else 0 := by
    have e : ∑ i, φ (ω i) * x i =
        s * (if φ = ψ then 1 else 0) + (starRingEnd ℂ) s * if φ = conjugate ψ then 1 else 0 := by
      simp only [hx, ← h.sum_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have := norm_add_le (s * if φ = ψ then 1 else 0)
      ((starRingEnd ℂ) s * if φ = conjugate ψ then 1 else 0)
    rw [← e, norm_mul, norm_mul, norm_conj, hs] at this
    refine (pow_le_pow_left₀ (norm_nonneg _) this 2).trans ?_
    split_ifs <;> norm_num
  have form := red.form x
  rw [w534644] at form
  have sum : ∑ φ : L →+* ℂ, ‖∑ i, φ (ω i) * x i‖ ^ 2 ≤ 1 :=
    (Finset.sum_le_sum fun φ _ => term φ).trans (by norm_num [Finset.sum_add_distrib])
  calc x j ^ 2 ≤ ((w307194 ω)ᵀ * w307194 ω) j j * x j ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg _) one
    _ ≤ _ := Finset.single_le_sum (f := fun i => ((w307194 ω)ᵀ * w307194 ω) i i * x i ^ 2)
        (fun i _ => mul_nonneg pos.diag_pos.le (sq_nonneg _)) (Finset.mem_univ j)
    _ ≤ _ := form
    _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) sum

private theorem v720589 : ∃ δ ω : Fin (finrank ℚ L) → L, w093434 δ ω ∧
    ∀ (ψ : L →+* ℂ) j, ‖ψ (δ j)‖ ≤ (finrank ℚ L + 1).factorial := by
  obtain ⟨δ, ω, h⟩ := w248028 (L := L)
  obtain ⟨U, hU⟩ := w817220 (h.v177402 rfl)
  rw [w704280] at hU
  have h' := h.change U
  generalize (fun j => ∑ a, (U⁻¹).1 j a • δ a) = δ' at h'
  refine ⟨δ', _, h', fun ψ j => ?_⟩
  have re := h'.v032406 (h'.v177402 rfl) hU ψ (x := fun j => (ψ (δ' j)).re) (s := 1 / 2) (by simp)
    (fun j => by simp [re_eq_add_conj, map_ofNat]; ring) j
  have im := h'.v032406 (h'.v177402 rfl) hU ψ (x := fun j => (ψ (δ' j)).im) (s := -I / 2) (by simp)
    (fun j => by apply Complex.ext <;> simp [map_ofNat] <;> ring) j
  have two : (2 : ℝ) ≤ (finrank ℚ L + 1).factorial := by
    exact_mod_cast (Nat.succ_le_succ (finrank_pos (R := ℚ) (M := L))).trans
      (Nat.self_le_factorial _)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [Complex.sq_norm, normSq_apply]
  nlinarith

open Classical in
private theorem w093434.w409602 {δ ω : Fin d → L} (h : w093434 δ ω) {K : ℝ}
    (hK : ∀ (ψ : L →+* ℂ) j, ‖ψ (δ j)‖ ≤ K) (s : ℂ) (χ : L →+* ℂ) : ∃ n : Fin d → ℤ, ∀ ψ : L →+* ℂ,
      ‖ψ (∑ j, n j • δ j) - (s * (if χ = ψ then 1 else 0) + (starRingEnd ℂ) s * if conjugate χ = ψ
        then 1 else 0)‖ ≤
        d * K / 2 := by
  refine ⟨fun j => round (2 * (s * χ (ω j)).re), fun ψ => ?_⟩
  have e : ψ (∑ j, round (2 * (s * χ (ω j)).re) • δ j) -
      (s * (if χ = ψ then 1 else 0) + (starRingEnd ℂ) s * if conjugate χ = ψ then 1 else 0) =
      -∑ j, ((2 * (s * χ (ω j)).re - round (2 * (s * χ (ω j)).re) : ℝ) : ℂ) * ψ (δ j) := by
    simp only [← h.sum_eq, Finset.mul_sum, map_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib, map_zsmul, conjugate_coe_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ofReal_sub, ← add_conj, map_mul, zsmul_eq_mul, ofReal_intCast]
    ring
  rw [e, norm_neg]
  refine (norm_sum_le_of_le (n := fun _ => 1 / 2 * K) _ fun j _ => ?_).trans (by simp; linarith)
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_mul (abs_sub_round _) (hK ψ j) (norm_nonneg _) (by norm_num)

end

private theorem w079990 {E : Type} [Fintype E] [DecidableEq E] {c : E →
    E} (hc : Function.Involutive c)
    {B : Matrix E E ℂ} {T r : ℝ} (hr : 0 ≤ r) (hT : 2 * (Fintype.card E * r) + 1 ≤ T)
    (w305471 : ∀ χ ψ, ‖B χ ψ - (T * ((1 + I) / 2) * (if χ = ψ then 1 else 0) +
      (starRingEnd ℂ) (T * ((1 + I) / 2)) * if c χ = ψ then 1 else 0)‖ ≤ r) (v : E → ℂ) :
    ∃ γ : E → ℂ, ‖γ‖ ≤ 2 * ‖v‖ ∧ γ ᵥ* B = v := by
  have bound (γ : E → ℂ) : ‖γ‖ ≤ 2 * ‖γ ᵥ* B‖ := by
    have one (ψ : E) : ‖T * ((1 + I) / 2) * γ ψ + T * ((1 - I) / 2) * γ (c ψ)‖ ≤
        ‖γ ᵥ* B‖ + Fintype.card E * r * ‖γ‖ := by
      have e : T * ((1 + I) / 2) * γ ψ + T * ((1 - I) / 2) * γ (c ψ) = (γ ᵥ* B) ψ -
          ∑ χ, γ χ * (B χ ψ - (T * ((1 + I) / 2) * (if χ = ψ then 1 else 0) +
            (starRingEnd ℂ) (T * ((1 + I) / 2)) * if c χ = ψ then 1 else 0)) := by
        simp only [hc.eq_iff]
        simp [vecMul, dotProduct, mul_sub, mul_add, Finset.sum_add_distrib, map_ofNat]
        ring
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm _ _) ?_)
      refine (norm_sum_le_of_le (n := fun _ => ‖γ‖ * r) _ fun χ _ => ?_).trans (by simp; linarith)
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm _ _) (w305471 χ ψ) (norm_nonneg _) (norm_nonneg _)
    have hd : 0 ≤ Fintype.card E * r := by positivity
    have w744651 : 0 < T := by linarith
    have two : ‖γ‖ ≤ 2 * (‖γ ᵥ* B‖ + Fintype.card E * r * ‖γ‖) / T := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ψ => ?_
      have e : T * γ ψ = (1 - I) / 2 * (T * ((1 + I) / 2) * γ ψ + T * ((1 - I) / 2) * γ (c ψ)) +
          (1 + I) / 2 * (T * ((1 + I) / 2) * γ (c ψ) + T * ((1 - I) / 2) * γ (c (c ψ))) := by
        rw [hc]
        linear_combination (T * γ ψ / 2 - T * γ (c ψ) / 2) * I_sq
      have p : ‖(1 + I) / 2‖ ≤ 1 := by
        rw [norm_div, Complex.norm_ofNat, div_le_one two_pos]
        exact (norm_add_le _ _).trans (by norm_num)
      have m : ‖(1 - I) / 2‖ ≤ 1 := by
        rw [norm_div, Complex.norm_ofNat, div_le_one two_pos]
        exact (norm_sub_le _ _).trans (by norm_num)
      have := (congrArg norm e).trans_le
        (norm_add_le_of_le (norm_mul_le_of_le m (one ψ)) (norm_mul_le_of_le p (one (c ψ))))
      rw [norm_mul, norm_real, Real.norm_of_nonneg w744651.le] at this
      rw [le_div_iff₀ w744651]
      linarith
    rw [le_div_iff₀ w744651] at two
    nlinarith [norm_nonneg γ]
  have inj : Function.Injective B.vecMulLinear := (injective_iff_map_eq_zero _).2 fun γ h => by
    simpa [show γ ᵥ* B = 0 from h] using bound γ
  obtain ⟨γ, rfl⟩ := LinearMap.injective_iff_surjective.1 inj v
  exact ⟨γ, bound γ, rfl⟩

theorem w356216 (L : Type) [Field L] [NumberField L] :
    ∃ δ ω : Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L) → L,
      w577365 (w119604 (finrank ℚ L)) δ ω := by
  classical
  obtain ⟨δ, ω, h, hK⟩ := v720589 (L := L)
  have e : Fin (finrank ℚ L) ≃ (L →+* ℂ) := (Fintype.equivFinOfCardEq (Embeddings.card L ℂ)).symm
  have card : (Fintype.card (L →+* ℂ) : ℝ) = finrank ℚ L := by rw [Embeddings.card]
  have bound : (w119604 (finrank ℚ L) : ℝ) = 2 * (finrank ℚ L + 1) ^ 2 *
    (finrank ℚ L + 1).factorial := by
    simp [w119604]
  have one : (1 : ℝ) ≤ (finrank ℚ L + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  generalize ((finrank ℚ L + 1).factorial : ℝ) = K at hK bound one
  have d0 : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have w635076 : 0 ≤ finrank ℚ L * K := by positivity
  set T : ℝ := finrank ℚ L * (finrank ℚ L * K) + 1 with hT
  have w744651 : 0 ≤ T := by positivity
  choose n hn using h.w409602 hK (T * ((1 + I) / 2))
  refine ⟨Sum.elim δ fun j => ∑ a, n (e j) a • δ a, Sum.elim ω 0, ?_, ?_, ?_, fun φ ψ => ?_,
    fun φ => ?_⟩
  · rintro (j | j)
    exacts [h.integral j, isIntegral_zero]
  · rintro (j | j)
    exacts [h.dual j, w645229 h.dual _]
  · rintro φ (j | j)
    · exact (hK φ j).trans (by nlinarith)
    · have p : ‖T * ((1 + I) / 2)‖ ≤ T := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg w744651, norm_div, Complex.norm_ofNat]
        exact mul_le_of_le_one_right w744651 ((div_le_one two_pos).2 ((norm_add_le _ _).trans (by
          norm_num)))
      have q (P : Prop) [Decidable P] : ‖(if P then 1 else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> simp
      refine (norm_le_norm_sub_add _ _).trans ((add_le_add (hn (e j) φ) (norm_add_le_of_le
        (norm_mul_le_of_le p (q _)) (norm_mul_le_of_le ((norm_conj _).trans_le p) (q _)))).trans ?_)
      nlinarith
  · simpa using h.sum_eq φ ψ
  · obtain ⟨γ, hγ, hB⟩ :=
      w079990 (involutive_conjugate L) (B := of fun χ ψ => ψ (∑ a, n χ a • δ a))
      (T := T) (r := finrank ℚ L * K / 2) (by positivity) (by
        rw [card]; linarith) hn (Pi.single φ 1)
    refine ⟨Sum.elim 0 (γ ∘ e), ?_, fun ψ => ?_⟩
    · rintro (j | j)
      · simp
      · refine (norm_le_pi_norm γ _).trans (hγ.trans ?_)
        rw [Pi.norm_single, norm_one]
        nlinarith
    · have := congrFun hB ψ
      rw [Pi.single_apply, vecMul, dotProduct, ← e.sum_comp] at this
      simpa [eq_comm (a := φ)] using this

end w595962

section

open w403962.w732699
namespace w595962

open MvPolynomial Height Module

variable {g k N q q' r : ℕ} {ι : Type} {X : w544855 g k ⊤} {ψ : ι → w340506 (Fin g) →
    ℂ} {E : w340506 (Fin g) → ℂ}
  {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem w544855.w839147 {F : w340506 (Fin g) →
    ℂ} (h : w463289 X.Ω X.lattice q F) :
    w884518 (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : w882018 (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ w429632 (Fin g) :=
    ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • w099752 l = w940000 (2 • k • m) := by
    ext <;> simp [w940000, w099752, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

private theorem w544855.w368786 (h : ∀ l, w463289 X.Ω X.lattice q (ψ l))
    {Q : MvPolynomial ι ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : w463289 X.Ω X.lattice (n * q) fun a => eval (ψ · a) Q := by
  refine ⟨(w884518.eval (w := fun _ => q) (x := fun a l => ψ l a) (fun l =>
    w839147 (h l)) fun d hd => ?_).w499379,
    fun l hl => funext fun a => ?_⟩
  · rw [← hQ hd]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]
  · have e : (ψ · a) = w244397 ((q : ℝ) * w040172 (w940000 l) a) • (ψ ·
      (a + w940000 l)) :=
      funext fun b => (congrFun ((h b).2 l hl) a).symm
    rw [e, w310208 hQ, w360844, ← zpow_natCast, ← w262027]
    push_cast
    rw [mul_assoc]

theorem w544855.w040853 (h : ∀ l, w463289 X.Ω X.lattice q (ψ l))
    (hE : w463289 X.Ω X.lattice q' E)
    (E₀ : E ≠ 0) {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) (zero : ∀ a, E a ≠ 0 →
      eval (ψ · a) Q = 0) (a) :
    eval (ψ · a) Q = 0 := by
  by_contra ha
  refine (w368786 h hQ).1.v930846 X.w499241 hE.1 (Function.ne_iff.2 ⟨a, ha⟩) E₀
    (funext fun b => ?_)
  exact mul_eq_zero.2 (or_iff_not_imp_right.2 (zero b))

theorem w544855.w031822 (h : ∀ l, w463289 X.Ω X.lattice q (ψ l))
    (hE : w463289 X.Ω X.lattice q' E)
    (E₀ : E ≠ 0) {S : Set (w340506 (Fin g))} (hS : ∀ a, E a ≠ 0 → a ∈ S) :
      v834990.w400591 fun (a : S) l => ψ l a := by
  intro τ _ H hH
  have := Fintype.ofFinite τ
  choose n hn using fun t => (hH t).1
  have sec (t) := w839147 (w368786 h (hn t))
  obtain ⟨a, ha⟩ :=
    Function.ne_iff.1 ((w884518.v227210 Finset.univ fun t _ => sec t).w499379.v930846 X.w499241 hE.1
    (w884518.v364800 X.w499241 Finset.univ (fun t _ => sec t)
      fun t _ => (hH t).2.elim fun a ha => Function.ne_iff.2 ⟨a, ha⟩) E₀)
  rw [Pi.mul_apply, Finset.prod_apply] at ha
  exact ⟨⟨a, hS a (right_ne_zero_of_mul ha)⟩,
    fun t => Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul ha) t (Finset.mem_univ t)⟩

theorem w544855.w095477 (h : ∀ l, w463289 X.Ω X.lattice q (ψ l)) (q₀ : q ≠ 0)
    (f : Option (Option (Fin g)) → ι) : ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (w100696 g (2 * k * q)) ∧ ∀ a, eval ((ψ · a) ∘ f) Q = 0 := by
  have k₀ := X.ne_zero
  obtain ⟨P, hP, hi⟩ :=
    v834990.w909738 (κ := Option (Fin g)) (((g + 1) * (2 * k * q) ^ 2) ^ g)
  rw [Fintype.card_option, Fintype.card_fin] at hP
  refine v834990.w301379 _ hP hi fun hi => ?_
  have e := w884518.v728609 X.w499241 (even_two_mul k) (by positivity) (by positivity)
    (fun u => w839147 (w368786 (ψ := ψ ∘ f) (fun l => h (f l)) (hP u))) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin] at e
  refine e.not_gt (lt_of_le_of_lt ?_ (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero))
  rw [pow_succ' (_ ^ g), mul_comm (_ ^ g), ← mul_pow]
  refine Nat.pow_le_pow_left ?_ g
  generalize ((g + 1) * (2 * k * q) ^ 2) ^ g = t
  calc (g + 1) * t * q * (2 * k) ^ 2 ≤ (g + 1) * t * q ^ 2 * (2 * k) ^ 2 := by
        gcongr
        exact Nat.le_self_pow two_ne_zero q
    _ = _ := by ring

theorem w544855.w948751.w712243 (s : X.w948751 r) (r₀ : r ≠ 0) (h : ∀ l,
    w463289 X.Ω X.lattice q (ψ l))
    {Q : MvPolynomial ι ℂ} {n m : ℕ} (hQ : Q.IsHomogeneous n) (q₀ : q ≠ 0) (hn : n * q ≤ m)
      (hr : m.factorial ∣ r)
    (zero : ∀ a : w882018 (Fin g), (a : w882018 (Fin g) ⧸ X.lattice) ∈ X.v144756 →
      eval (ψ · (w940000 a)) Q = 0) (a) :
    eval (ψ · a) Q = 0 := by
  rcases eq_or_ne n 0 with rfl | n₀
  · have e (x : ι → ℂ) : eval x Q = eval 0 Q := by
      simpa using (w310208 hQ 0 x).symm
    rw [e, ← e (ψ · (w940000 0))]
    exact zero 0 fun σ => map_zero _
  obtain ⟨t, ht⟩ :=
    ((Nat.dvd_factorial (by positivity) hn).trans hr).trans (dvd_pow_self r two_ne_zero)
  have t₀ : t ≠ 0 := right_ne_zero_of_mul (ht ▸ pow_ne_zero 2 r₀)
  have form := w368786 h (hQ.pow t)
  rw [mul_right_comm, ← ht] at form
  simpa [t₀] using congrFun (s _ form fun b hb => by simp [zero b hb, t₀]) a

theorem w117552 (h : w021954 Ω) (N₀ : N ≠ 0) (hN : 8 ∣ N) {L : Type} [Field L]
    [NumberField L] {i : L →+* ℂ}
    {a : w340506 (Fin g)} (ha : w221534 a) {x y : v892385 (Fin g) N →
      L} (hx : v760179 i x (v779970 N Ω a))
    (hy : v760179 i y (w071700 N Ω)) :
      logHeight x ≤ logHeight y + ((4 ^ g + 1) * finrank ℚ L : ℕ) := by
  obtain ⟨m, l, m₀, hl⟩ := ha
  obtain ⟨κ, w568087, hκ⟩ := hx
  obtain ⟨μ, μ₀, hμ⟩ := hy
  have M₀ : N * m ≠ 0 := mul_ne_zero N₀ m₀
  have two : 2 ∣ N := Dvd.dvd.trans (by decide) hN
  have e : a = v422919 (N * m) ((N : ℤ) • l) := by
    rw [v422919, w896139, ← hl, smul_smul, smul_smul, Int.cast_natCast, mul_assoc,
      ← Nat.cast_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 M₀), one_smul]
  have root (M : ℕ) (n : ℤ) : IsOfFinOrder (w244397 (1 / M ^ 2) ^ n) := by
    rw [← w262027]
    simpa using w412826 (n * (1 / M ^ (2 : ℕ)))
  have null (c : v892385 (Fin g) 8) :
    ∃ (u : ℂ) (b : _), IsOfFinOrder u ∧ w252331 Ω c = u * (μ * i (y b)) := by
    obtain ⟨n, b, p⟩ := w480518 h N₀ hN 0 c
    have p' : w071700 8 Ω c = w244397 (1 / N ^ 2) ^ n * (μ * i (y b)) := by
      rw [hμ, v422919, w677266, smul_zero, w944069 h] at p
      simpa [w360844, w497796, w922061, w071700] using p
    refine ⟨_, b, (w412826 ((∑ i, (c.1 i * c.2 i : ℕ)) / 64)).mul (root N n), ?_⟩
    rw [mul_assoc, ← p', w010727 h, ← mul_assoc, ← w928827]
    simp [neg_div, w922061]
  choose ζ t' hζ null using null
  have key := w706390 (δ := v892385 (Fin g) 2) (ε := Unit) i i (y := x)
    (w := y)
    (fun p => w807244 h (even_iff_two_dvd.2 two) N₀ (by
      rw [hμ]; ext; simp [p])) (θ := μ⁻¹ • w071700 (N * m) Ω)
    (smul_ne_zero (inv_ne_zero μ₀) (w807244 h (even_iff_two_dvd.2 (two.mul_right m)) M₀))
      (m := 2 ^ g) (n := 1)
    (by positivity) (c := μ⁻¹ * κ) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, p⟩ := w321539 h M₀ (two.mul_right m) b
      refine ⟨fun d => u d * ζ (t d) ^ 3, s, t' ∘ t, fun d => (hu d).mul (hζ _).pow, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, null, Function.comp_apply] at p ⊢
      rw [mul_pow, mul_left_comm, p, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨n, c, p⟩ := w480518 h M₀ (dvd_mul_right N m) ((N : ℤ) • l) b
      refine ⟨fun _ => _, fun _ _ => c, fun _ => root (N * m) n, ?_⟩
      rw [← e, hκ] at p
      simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at p ⊢
      rw [mul_assoc, p, Fintype.sum_unique, Fin.prod_univ_one, mul_left_comm]
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have card : Fintype.card (v892385 (Fin g) 2) = 4 ^ g := by simp [← mul_pow]
  rw [div_le_iff₀ d₀, card, Fintype.card_unique, Nat.cast_one, one_mul, add_mul, add_mul,
    div_mul_cancel₀ _ d₀.ne'] at key
  push_cast at key ⊢
  linarith

private theorem w467519 [Fintype ι] {x : ι →
    ℚ} (ne : x ≠ 0) {H : ℕ} (low : logHeight x ≤ H) :
    ∃ (z : ι → ℤ) (c : ℚ), c ≠ 0 ∧ x = c • ((↑) ∘ z) ∧ ∀ l, |z l| ≤ 3 ^ H := by
  have := (Function.ne_iff.1 ne).nonempty
  obtain ⟨⟨d, d₀⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose w hw using hd
  obtain ⟨z, hz, gcd⟩ := Finset.extract_gcd w Finset.univ_nonempty
  have d₁ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d₀)
  have e : x = (((Finset.univ.gcd w : ℤ) : ℚ) / d) • (((↑) : ℤ → ℚ) ∘ z) := funext fun l => by
    have p : ((w l : ℤ) : ℚ) = d * x l := by simpa using hw l
    rw [hz l (Finset.mem_univ l), Int.cast_mul] at p
    rw [Pi.smul_apply, smul_eq_mul, Function.comp_apply, div_mul_eq_mul_div, p,
      mul_div_cancel_left₀ _ d₁]
  have c₀ := left_ne_zero_of_smul (e ▸ ne)
  refine ⟨z, _, c₀, e, fun l => ?_⟩
  rw [e, logHeight_smul_eq_logHeight _ c₀, logHeight_eq_log_mulHeight,
    Real.log_le_iff_le_exp (mulHeight_pos _),
    Rat.mulHeight_eq_max_abs_of_gcd_eq_one gcd, ← mul_one (H : ℝ), Real.exp_nat_mul] at low
  have p := low.trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le H)
  exact (Finite.le_ciSup (fun l => |z l|) l).trans (by exact_mod_cast p)

theorem w632496 [Fintype ι] {T : Type} [AddCommGroup T] {S : Set T} {n b H : ℕ}
    (torsion : {y : T | n • y = 0}.encard ≤ b) {x : S → ι → ℚ} (ne : ∀ s, x s ≠ 0) (low : ∀ s,
      logHeight (x s) ≤ H)
    (fibre : ∀ (s s' : S) (c : ℚ), x s = c • x s' → n • (s.1 - s'.1) = 0) :
    S.encard ≤ ((2 * 3 ^ H + 1) ^ Fintype.card ι * b : ℕ) := by
  classical
  choose z c c₀ hz bound using fun s => w467519 (ne s) (low s)
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have := hS.to_subtype
  have back (s : S) : z (Function.invFun z (z s)) = z s := Function.invFun_eq ⟨s, rfl⟩
  let B := Fintype.piFinset fun _ : ι => Finset.Icc (-3 ^ H : ℤ) (3 ^ H)
  have card : B.card = (2 * 3 ^ H + 1) ^ Fintype.card ι := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
    congr 1
    exact (congrArg Int.toNat (by push_cast; ring)).trans (Int.toNat_natCast _)
  refine (Function.Embedding.encard_le (t := (B : Set (ι → ℤ)) ×ˢ {y : T | n • y = 0})
    ⟨fun s => ⟨(z s, s.1 - (Function.invFun z (z s)).1), ?_, ?_⟩, fun s s' e => ?_⟩).trans ?_
  · exact Fintype.mem_piFinset.2 fun l => Finset.mem_Icc.2 (abs_le.1 (bound s l))
  · refine fibre s _ (c s / c (Function.invFun z (z s))) ?_
    rw [hz s, hz (Function.invFun z (z s)), back, smul_smul, div_mul_cancel₀ _ (c₀ _)]
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (congrArg Subtype.val e)
    dsimp only at e₁ e₂
    rw [e₁] at e₂
    exact Subtype.ext (sub_left_injective e₂)
  · rw [Set.encard_prod, Set.encard_coe_eq_coe_finsetCard, card, Nat.cast_mul]
    gcongr

end w595962

end

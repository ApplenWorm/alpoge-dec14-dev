import P.M03304
import P.M38827
import P.M85187

set_option autoImplicit false
noncomputable section
namespace w581521.w624951.w497977
open Matrix MvPolynomial w581521.H w581521.N w581521.N.w334136
open Finsupp (degree)

theorem w035924 {ι : Type} [Fintype ι] {f g : ι → ℤ} {a b m : ℕ} (c : Fintype.card ι ≤ m) (h : ∀ i, |f i| ≤ 2 ^ a)
    (h' : ∀ i, |g i| ≤ 2 ^ b) : |∑ i, f i * g i| ≤ 2 ^ (m + (a + b)) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 ^ (a + b)) fun i _ => ?_).trans ?_)
  · rw [abs_mul, pow_add]
    exact mul_le_mul (h i) (h' i) (abs_nonneg _) (by positivity)
  · rw [nsmul_eq_mul, pow_add _ m]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast c.trans Nat.lt_two_pow_self.le) (by positivity)

theorem w599211 {n a m : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (c : n ≤ m) (h : ∀ i j, |G i j| ≤ 2 ^ a) : |G.det| ≤ 2 ^ ((m + a) * m) := by
  have := det_le (abv := AbsoluteValue.abs) h
  rw [Fintype.card_fin, nsmul_eq_mul] at this
  refine this.trans (le_trans ?_ (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ c)))
  rw [pow_mul, pow_add, mul_pow]
  exact mul_le_mul_of_nonneg_right (by
    exact_mod_cast n.factorial_le_pow.trans (Nat.pow_le_pow_left (c.trans Nat.lt_two_pow_self.le) n)) (by positivity)

theorem w811750 {I E : Type} [Fintype I] (c : E → I → ℤ) (b : E → ℤ) {u m : ℕ} (hm : Fintype.card I ≤ m)
    (hc : ∀ α, |b α| ≤ 2 ^ u ∧ ∀ i, |c α i| ≤ 2 ^ u) (x : I → ℂ) (hx : ∀ α, ∑ i, c α i * x i = b α) :
    ∃ (Δ : ℕ) (X : I → ℤ), 0 < Δ ∧ Δ ≤ 2 ^ ((2 * m + 2 * u) * (m + 1)) ∧ (∀ i, |X i| ≤ 2 ^ ((2 * m + 2 * u) * (m + 1))) ∧
      ∀ α, ∑ i, c α i * X i = Δ * b α := by
  obtain ⟨κ, a, -, s, li⟩ := exists_linearIndependent' ℚ fun α i => (c α i : ℚ)
  haveI := li.finite
  haveI := Fintype.ofFinite κ
  have n := li.fintype_card_le_finrank.trans ((Module.finrank_pi ℚ).trans_le hm)
  have e := (Fintype.equivFin κ).symm
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix I (Fin (Fintype.card κ)) ℤ, ∀ i k, Y i k = c (a (e k)) i := ⟨of _, fun _ _ => rfl⟩
  have d0 := w810138.w527224.w788528 (K := ℚ) Y (by simp only [hY]; exact li.comp e e.injective)
  have w223984 : ∀ i k, |Y i k| ≤ 2 ^ u := fun i k => hY i k ▸ (hc _).2 i
  have g1 : ∀ k l, |(Yᵀ * Y) k l| ≤ 2 ^ (m + (u + u)) := fun k l => w035924 hm (w223984 · k) (w223984 · l)
  have w456038 := mulVec_cramer (Yᵀ * Y) fun k => b (a (e k))
  have w617143 : ∀ i, |(Y *ᵥ cramer (Yᵀ * Y) fun k => b (a (e k))) i| ≤ _ := fun i => w035924 (by simpa using n) (w223984 i) fun k =>
    w599211 (a := m + (u + u)) n fun i j => by
      rw [updateCol_apply]
      split_ifs
      exacts [(hc _).1.trans (pow_le_pow_right₀ one_le_two (by omega)), g1 i j]
  have d1 := w599211 n g1
  rw [← mulVec_mulVec] at w456038
  generalize Y *ᵥ cramer (Yᵀ * Y) (fun k => b (a (e k))) = X at w456038 w617143
  generalize (Yᵀ * Y).det = δ at d0 d1 w456038
  have l : ∀ α, Fintype.linearCombination ℚ (fun i => X i - δ * x i) (fun i => (c α i : ℚ)) =
      ((∑ i, c α i * X i - δ * b α : ℤ) : ℂ) := fun α => by
    push_cast
    rw [Fintype.linearCombination_apply, ← hx, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Int.cast_smul_eq_zsmul, zsmul_eq_mul]; ring
  refine ⟨δ.natAbs, δ.sign • X, Int.natAbs_pos.2 d0, ?_, fun i => ?_, fun α => ?_⟩
  · rw [← Int.natCast_natAbs] at d1
    exact_mod_cast d1.trans (pow_le_pow_right₀ one_le_two (by nlinarith))
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_sign_of_ne_zero d0, one_mul]
    exact (w617143 i).trans (pow_le_pow_right₀ one_le_two (by nlinarith))
  · have := (l α).symm.trans ((Submodule.span_le (p := LinearMap.ker _)).2 (by
      rintro _ ⟨k, rfl⟩
      obtain ⟨k, rfl⟩ := e.surjective k
      refine (l _).trans (Int.cast_eq_zero.2 (sub_eq_zero.2 ?_))
      simp only [← hY]
      exact congrFun w456038 k) (s.ge (Submodule.subset_span ⟨α, rfl⟩)))
    rw [← Int.sign_mul_self_eq_natAbs, mul_assoc, ← sub_eq_zero.1 (Int.cast_eq_zero.1 this), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem w313671 (K : w870640) [FiniteDimensional ℚ K] : ∃ (T : ℂ →+ ℂ) (c D₀ : ℕ), (∀ x z, (∀ τ : ℂ ≃+* ℂ, τ x = x) → T (z * x) = T z * x) ∧
    (∀ D e ω z, D ≤ 2 ^ e → w224615 K D₀ ω → w224615 K D z → ∃ m : ℤ, (m : ℂ) = (D₀ * D : ℕ) * T (ω * z) ∧ |m| ≤ 2 ^ (c + 2 * e)) ∧
    0 < D₀ ∧ ∀ z ∈ K, (∀ ω, w224615 K D₀ ω → T (ω * z) = 0) → z = 0 := by
  classical
  choose τ hτ using fun σ : K →ₐ[ℚ] ℂ => (w810138.F.w094303 K.toSubfield w361913).1 σ.toRingHom
  have B := Module.finBasis ℚ K
  obtain ⟨D₀, d0, hD⟩ := w115031 (k := K) (Finset.univ.image fun i => (B i : ℂ)) (by simp)
  obtain ⟨T, hT⟩ : ∃ T : ℂ →+ ℂ, ∀ z, T z = ∑ σ, τ σ z := ⟨∑ σ, (τ σ).toAddMonoidHom, fun z => AddMonoidHom.finsetSum_apply _ _ _⟩
  have t1 : ∀ z : K, algebraMap ℚ ℂ (Algebra.trace ℚ K z) = T z := fun z =>
    (trace_eq_sum_embeddings ℂ).trans ((hT z).trans (Finset.sum_congr rfl fun σ _ => hτ σ z)).symm
  have t2 : ∀ x z, (∀ τ : ℂ ≃+* ℂ, τ x = x) → T (z * x) = T z * x := fun x z h => by simp only [hT, map_mul, h, Finset.sum_mul]
  refine ⟨T, Fintype.card (K →ₐ[ℚ] ℂ) + 2 * D₀, D₀, t2, fun D e ω z l h h' => ?_, d0, fun z m h => ?_⟩
  · have s := h.mul h'
    have s' := (w486835 (le_refl (D₀ * D))).mul s
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ)
      ((isIntegral_algHom_iff (K.val.restrictScalars ℤ) K.val.injective (x := ⟨_, s'.1⟩)).1 s.2.1))
    have e1 : (m : ℂ) = T ((D₀ * D : ℕ) * (ω * z)) := by rw [← t1 ⟨_, s'.1⟩, ← hm]; simp
    refine ⟨m, by rw [e1, mul_comm, t2 _ _ fun τ => map_natCast τ _, mul_comm], ?_⟩
    have := (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul Finset.univ _ _ fun σ _ => s'.2.2 (τ σ))
    rw [← hT, ← e1, Complex.norm_intCast, nsmul_eq_mul] at this
    have w079641 := Nat.mul_le_mul (D₀.lt_two_pow_self).le l
    have w166225 : Fintype.card (K →ₐ[ℚ] ℂ) * (D₀ * D * (D₀ * D)) ≤ 2 ^ (Fintype.card (K →ₐ[ℚ] ℂ) + 2 * D₀ + 2 * e) :=
      (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul w079641 w079641)).trans_eq (by ring)
    rw [Finset.card_univ] at this
    have w285968 : |(m : ℝ)| ≤ 2 ^ (Fintype.card (K →ₐ[ℚ] ℂ) + 2 * D₀ + 2 * e) := this.trans (by exact_mod_cast w166225)
    exact_mod_cast w285968
  · have k : ∀ i, Algebra.traceForm ℚ K ⟨z, m⟩ (B i) = (0 : K →ₗ[ℚ] ℚ) (B i) := fun i => by
      rw [Algebra.traceForm_apply, LinearMap.zero_apply, ← map_eq_zero (algebraMap ℚ ℂ), t1, mul_comm]
      exact h _ (hD _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    exact congrArg Subtype.val ((traceForm_nondegenerate ℚ K).1 ⟨z, m⟩ fun y =>
      (LinearMap.congr_fun (B.ext k) y).trans (LinearMap.zero_apply y))

theorem small (K : w870640) [FiniteDimensional ℚ K] : ∃ c₀ : ℕ, ∀ (ι E : Type) (s : Finset ι) (c : E → ι → ℂ) (b : E → ℂ) (D e m v : ℕ)
    (x : ι → ℂ), 0 < D → D ≤ 2 ^ e → s.card ≤ m → v = (2 * m + 2 * (c₀ + 2 * e)) * (m + 1) →
    (∀ α, w224615 K D (b α) ∧ ∀ i ∈ s, w224615 K D (c α i)) → (∀ i (τ : ℂ ≃+* ℂ), τ (x i) = x i) → (∀ α, b α + ∑ i ∈ s, x i * c α i = 0) →
    ∃ (Δ : ℕ) (X : ι → ℤ), 0 < Δ ∧ Δ ≤ 2 ^ v ∧ (∀ i ∈ s, |X i| ≤ 2 ^ v) ∧ ∀ α, Δ * b α + ∑ i ∈ s, X i * c α i = 0 := by
  obtain ⟨T, c₀, D₀, t1, t2, d0, w823203⟩ := w313671 K
  refine ⟨c₀, fun ι E s c b D e m v x p l hm w573381 h hx hs => ?_⟩
  choose b' w747348 w583709 using fun a : E × {ω // w224615 K D₀ ω} => t2 D e _ _ l a.2.2 (h a.1).1.v480196
  choose c' c1 c2 using fun (a : E × {ω // w224615 K D₀ ω}) (i : s) => t2 D e _ _ l a.2.2 ((h a.1).2 i i.2)
  have k : ∀ (y : ι → ℂ) (δ : ℂ), (∀ i (τ : ℂ ≃+* ℂ), τ (y i) = y i) → (∀ τ : ℂ ≃+* ℂ, τ δ = δ) → ∀ a,
      ∑ i : s, c' a i * y i - δ * b' a = (D₀ * D : ℕ) * T (a.2 * (δ * b a.1 + ∑ i ∈ s, y i * c a.1 i)) := fun y δ h1 h2 a => by
    rw [w747348, mul_neg, map_neg, mul_add, map_add, mul_comm δ (b _), ← mul_assoc a.2.1, t1 _ _ h2, Finset.mul_sum, map_sum, mul_add,
      Finset.mul_sum, ← Finset.sum_coe_sort s, Finset.sum_congr rfl fun i _ => show c' a i * y i =
        (D₀ * D : ℕ) * T (a.2 * (y i * c a.1 i)) by rw [c1, mul_comm (y i), ← mul_assoc a.2.1, t1 _ _ (h1 i), mul_assoc]]
    ring
  obtain ⟨Δ, X, x1, w838305, w862646, w023185⟩ := w811750 c' b' (by simpa using hm) (fun a => ⟨w583709 a, c2 a⟩) (fun i => x i) fun a => by
    have := k x 1 hx (fun τ => map_one τ) a
    rwa [one_mul, one_mul, hs, mul_zero, map_zero, mul_zero, sub_eq_zero] at this
  obtain ⟨X', hX⟩ : ∃ X' : ι → ℤ, ∀ i : s, X' i = X i := ⟨_, Subtype.val_injective.extend_apply X 0⟩
  refine ⟨Δ, X', x1, by rw [w573381]; exact w838305, fun i m => by rw [w573381, hX ⟨i, m⟩]; exact w862646 _,
    fun α => w823203 _ (add_mem (mul_mem (natCast_mem K _) (h α).1.1)
    (sum_mem fun i m => mul_mem (intCast_mem K _) ((h α).2 i m).1)) fun ω o => ?_⟩
  have := k (fun i => X' i) Δ (fun i τ => map_intCast τ _) (fun τ => map_natCast τ _) (α, ⟨ω, o⟩)
  simp only [hX] at this
  rw [sub_eq_zero.2 (by exact_mod_cast w023185 _)] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 (Nat.mul_pos d0 p).ne')

variable {S S' : Type} [CommRing S] [CommRing S'] {r j D D' : ℕ} {p q : Polynomial (MvPolynomial (Fin r) S)}
def w353652 (j D : ℕ) (p : Polynomial (MvPolynomial (Fin r) S)) : Prop :=
  p.Monic ∧ p.natDegree = D ∧ ∀ e, (p.coeff e).IsHomogeneous (j * (D - e))
theorem w353652.v362421 (h : w353652 j D p) : w524790 j p := fun e => by rw [h.2.1]; exact h.2.2 e
theorem w353652.map [Nontrivial S'] (h : w353652 j D p) (g : S →+* S') : w353652 j D (p.map (MvPolynomial.map g)) :=
  ⟨h.1.map _, (h.1.natDegree_map _).trans h.2.1, fun e => by rw [Polynomial.coeff_map]; exact (h.2.2 e).map g⟩
theorem w353652.mul (h : w353652 j D p) (h' : w353652 j D' q) : w353652 j (D + D') (p * q) := by
  refine ⟨h.1.mul h'.1, by rw [h.1.natDegree_mul h'.1, h.2.1, h'.2.1], fun e => ?_⟩
  rw [Polynomial.coeff_mul]
  refine .sum _ _ _ fun x m => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 m
  by_cases a : D < x.1
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h.2.1.trans_lt a), zero_mul]; exact isHomogeneous_zero _ _ _
  by_cases b : D' < x.2
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h'.2.1.trans_lt b), mul_zero]; exact isHomogeneous_zero _ _ _
  rw [show D + D' - e = D - x.1 + (D' - x.2) by omega, mul_add]
  exact (h.2.2 _).mul (h'.2.2 _)
theorem w205692 (e : ℕ) : ((Polynomial.X ^ D : Polynomial (MvPolynomial (Fin r) S)).coeff e).IsHomogeneous (j * (D - e)) := by
  rw [Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [h, Nat.sub_self]; exact isHomogeneous_one _ _
  · exact isHomogeneous_zero _ _ _
theorem w164291 {ι : Type} (s : Finset ι) {f : ι → Polynomial (MvPolynomial (Fin r) S)} (h : ∀ i, w353652 j D (f i)) :
    w353652 j (s.card * D) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Polynomial.monic_one, by simp, fun e => by simpa using w205692 (S := S) (r := r) (j := j) (D := 0) e⟩
  | cons i s m ih => rw [Finset.prod_cons, Finset.card_cons, mul_comm (f i), Nat.succ_mul]; exact ih.mul (h i)

variable (r j D) in
def w899098 : Finset (ℕ × (Fin r →₀ ℕ)) := (Finset.range D ×ˢ w279451 r (j * D)).filter fun i => degree i.2 = j * (D - i.1)
theorem w559419 {i : ℕ × (Fin r →₀ ℕ)} : i ∈ w899098 r j D ↔ i.1 < D ∧ degree i.2 = j * (D - i.1) := by
  rw [w899098, Finset.mem_filter, Finset.mem_product, Finset.mem_range, w299174]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _))⟩, h.2⟩⟩
theorem w002451 : (w899098 r j D).card ≤ D * (j * D + 1) ^ r :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_product, Finset.card_range]; exact Nat.mul_le_mul_left _ w789014)
variable (j D) in
def lo (x : ℕ × (Fin r →₀ ℕ) → S) : Polynomial (MvPolynomial (Fin r) S) :=
  ∑ i ∈ w899098 r j D, Polynomial.monomial i.1 (monomial i.2 (x i))
theorem w790487 (x : ℕ × (Fin r →₀ ℕ) → S) (e ν) :
    ((lo j D x).coeff e).coeff ν = if (e, ν) ∈ w899098 r j D then x (e, ν) else 0 := by
  rw [lo, Polynomial.finsetSum_coeff, coeff_sum, ← Finset.sum_ite_eq' _ (e, ν) x]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases a : i.1 = e <;> by_cases b : i.2 = ν <;> simp [Polynomial.coeff_monomial, coeff_monomial, Prod.ext_iff, a, b]
theorem w236916 (x : ℕ × (Fin r →₀ ℕ) → S) (e : ℕ) (h : D ≤ e) : (lo j D x).coeff e = 0 :=
  MvPolynomial.ext _ _ fun ν => (w790487 x e ν).trans (if_neg fun m => (w559419.1 m).1.not_ge h)
theorem w953534 [Nontrivial S] (x : ℕ × (Fin r →₀ ℕ) → S) : w353652 j D (Polynomial.X ^ D + lo j D x) := by
  have d := (Polynomial.degree_lt_iff_coeff_zero _ _).2 (w236916 (j := j) (D := D) x)
  refine ⟨Polynomial.monic_X_pow_add d, (Polynomial.natDegree_add_eq_left_of_degree_lt (by
    rwa [Polynomial.degree_X_pow])).trans (Polynomial.natDegree_X_pow D), fun e => ?_⟩
  rw [Polynomial.coeff_add]
  exact (w205692 e).add fun ν h => (DFunLike.congr_fun Finsupp.degree_eq_weight_one ν).symm.trans
    (w559419.1 (not_not.1 fun m : ¬ (e, ν) ∈ _ => h ((w790487 x e ν).trans (if_neg m)))).2
theorem w353652.eq (h : w353652 j D p) : p = Polynomial.X ^ D + lo j D fun i => (p.coeff i.1).coeff i.2 := Polynomial.ext fun e => by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
  rcases lt_trichotomy e D with l | rfl | l
  · rw [if_neg l.ne, zero_add]
    refine MvPolynomial.ext _ _ fun ν => ?_
    rw [w790487]
    split_ifs with m
    exacts [rfl, (h.2.2 e).coeff_eq_zero fun c => m (w559419.2 ⟨l, c⟩)]
  · rw [if_pos rfl, w236916 _ _ le_rfl, add_zero]
    exact (congrArg p.coeff h.2.1.symm).trans h.1.coeff_natDegree
  · rw [if_neg l.ne', w236916 _ _ l.le, add_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (h.2.1.trans_lt l)]

end w581521.w624951.w497977

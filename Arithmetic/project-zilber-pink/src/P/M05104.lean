import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Complex
open scoped ComplexOrder
variable {ι m : Type} [Fintype ι] [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
theorem w058865 (a b c : Matrix m m ℂ) : ((a * b - b * a) * c).trace = (a * (b * c - c * b)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, mul_assoc, trace_mul_comm b, mul_assoc]
theorem w812100 {c : ι → ι → ι → ℝ} (w093081 : ∀ i j k, c i j k = c k i j) {X : ι → Matrix m m ℂ}
    (w059037 : ∀ i j, X i * X j - X j * X i = ∑ k, c i j k • X k) (cr : ∑ j, (X j * (X j)ᴴ - (X j)ᴴ * X j) = 0) (i j : ι) :
    ∑ k, c i j k • (X k + (X k)ᴴ) = 0 := by
  have br' : ∀ i j, (X j)ᴴ * (X i)ᴴ - (X i)ᴴ * (X j)ᴴ = ∑ k, c i j k • (X k)ᴴ := fun i j => by
    simpa [conjTranspose_sum] using congrArg conjTranspose (w059037 i j)
  obtain ⟨K, hK⟩ : ∃ K : ι → Matrix m m ℂ, ∀ j, K j = X j - (X j)ᴴ := ⟨_, fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ι → Matrix m m ℂ, ∀ j, P j = X j + (X j)ᴴ := ⟨_, fun _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ι → ι → Matrix m m ℂ, ∀ i j, T i j = K i * P j - P j * K i := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ι → ι → Matrix m m ℂ, ∀ i j, Q i j = P i * P j - P j * P i := ⟨_, fun _ _ => rfl⟩
  have w456038 : ∀ i j, K i * K j - K j * K i = 2 • ∑ k, c i j k • K k - Q i j := fun i j => by
    simp only [hQ, hK, hP, smul_sub, Finset.sum_sub_distrib, ← w059037, ← br']; noncomm_ring
  have w475049 : ∀ i j, T i j - T j i = 2 • ∑ k, c i j k • P k := fun i j => by
    simp only [hT, hK, hP, smul_add, Finset.sum_add_distrib, ← w059037, ← br']; noncomm_ring
  have w303567 : ∑ j, T j j = 0 := by
    rw [← smul_zero 2, ← cr, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [hT, hK, hP]; noncomm_ring
  have t1 : ∀ i j, (T i j)ᴴ = T i j := fun i j => by
    simp only [hT, hK, hP, conjTranspose_sub, conjTranspose_mul, conjTranspose_add, conjTranspose_conjTranspose]
    noncomm_ring
  have t2 : ∀ i j, (Q i j)ᴴ = -Q i j := fun i j => by
    simp only [hQ, hP, conjTranspose_sub, conjTranspose_mul, conjTranspose_add, conjTranspose_conjTranspose]
    noncomm_ring
  have e1 : ∀ i j, (T i j * T j i).trace = (T i i * T j j).trace - 2 • ∑ k, c k i j • (T k i * P j).trace +
      (Q i j * Q i j).trace := fun i j => by
    have : (T i j * T j i).trace = (T i i * T j j).trace - ((K i * K j - K j * K i) * Q i j).trace := by
      rw [hT i j, hT i i, w058865, w058865, w058865, ← trace_sub, hT, hT, hQ]; congr 1; noncomm_ring
    rw [this, w456038, sub_mul, trace_sub, smul_mul_assoc, trace_smul, Finset.sum_mul, trace_sum, sub_add]
    congr 3
    exact Finset.sum_congr rfl fun k _ => by rw [smul_mul_assoc, trace_smul, hT, w058865, hQ, w093081]
  have e2 : ∀ k i, 2 • ∑ j, c k i j • (T k i * P j).trace = (T k i * T k i).trace - (T k i * T i k).trace := fun k i => by
    rw [← trace_sub, ← mul_sub, w475049, mul_smul_comm, trace_smul, Finset.mul_sum, trace_sum]
    simp only [mul_smul_comm, trace_smul]
  have w694113 : ∑ i, ∑ j, 2 • ∑ k, c k i j • (T k i * P j).trace =
      ∑ i, ∑ j, (T i j * T i j).trace - ∑ i, ∑ j, (T i j * T j i).trace := by
    simp only [← Finset.sum_sub_distrib, ← e2, ← Finset.smul_sum]
    exact congrArg _ ((Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm)
  have w033666 : ∑ i, ∑ j, (T i i * T j j).trace = 0 := by
    simp only [← trace_sum, ← Finset.mul_sum, w303567, mul_zero, trace_zero, Finset.sum_const_zero]
  have w574061 : ∑ i, ∑ j, (((T i j)ᴴ * T i j).trace + ((Q i j)ᴴ * Q i j).trace) = 0 := by
    have := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => e1 i j
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, w694113, w033666] at this
    simp only [t1, t2, neg_mul, trace_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    linear_combination this
  have nn : ∀ A : Matrix m m ℂ, 0 ≤ (Aᴴ * A).trace := fun A => (posSemidef_conjTranspose_mul_self A).trace_nonneg
  have z : ∀ i j, T i j = 0 := fun i j => trace_conjTranspose_mul_self_eq_zero_iff.1 ((add_eq_zero_iff_of_nonneg (nn _) (nn _)).1
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => add_nonneg (nn _) (nn _)).1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => add_nonneg (nn _) (nn _)).1 w574061 i (Finset.mem_univ _)) j (Finset.mem_univ _))).1
  have := w475049 i j
  rw [z, z, sub_self, eq_comm, two_smul, ← two_smul ℂ, smul_eq_zero_iff_right two_ne_zero] at this
  simpa only [hP] using this

theorem w263977 {a b c d : ℝ} (h : ∀ t : ℝ, 0 ≤ t * (a + t * (b + t * (c + t * d)))) : a = 0 := by
  have q : DifferentiableAt ℝ (fun t : ℝ => a + t * (b + t * (c + t * d))) 0 := by fun_prop
  have := IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t => by simpa using h t)
    ((hasDerivAt_id (0 : ℝ)).mul q.hasDerivAt)
  simpa using this
theorem w125843 {Z : Matrix m m ℂ} (t : Z.trace = 0) (h : ∀ u v : m → ℂ, v ⬝ᵥ u = 0 → v ⬝ᵥ Z *ᵥ u = 0) : Z = 0 := by
  have o : ∀ a b, a ≠ b → Z a b = 0 := fun a b n => by
    simpa using h (Pi.single b 1) (Pi.single a 1) (by simp [n])
  have d : ∀ a b, Z b b = Z a a := fun a b => by
    by_cases n : a = b
    · rw [n]
    have := h (Pi.single a 1 + Pi.single b 1) (Pi.single a 1 - Pi.single b 1) (by simp [n, Ne.symm n])
    simp only [mulVec_add, sub_dotProduct, dotProduct_add, single_dotProduct, one_mul, mulVec_single_one, col_apply,
      Pi.add_apply, o a b n, o b a (Ne.symm n)] at this
    linear_combination -this
  ext a b
  by_cases n : a = b
  · subst n
    have : Nonempty m := ⟨a⟩
    simpa [trace, d a] using t
  · exact o a b n
def w530770 : (ι → Matrix m m ℂ) →ₗ[ℝ] (ι → Matrix m m ℂ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y => (∑ j, ((X j)ᴴ * Y j).trace).re)
    (fun _ _ _ => by simp [add_mul, Finset.sum_add_distrib]) (fun _ _ _ => by simp [Finset.mul_sum])
    (fun _ _ _ => by simp [mul_add, Finset.sum_add_distrib]) fun _ _ _ => by simp [Finset.mul_sum]
theorem w044525 (X Y : ι → Matrix m m ℂ) : w530770 X Y = w530770 Y X := by
  change (∑ j, ((X j)ᴴ * Y j).trace).re = (∑ j, ((Y j)ᴴ * X j).trace).re
  rw [← conj_re, map_sum]
  congr 2; ext j
  rw [← conjTranspose_conjTranspose (X j), ← conjTranspose_mul, trace_conjTranspose, conjTranspose_conjTranspose]; rfl
theorem w206583 (X : ι → Matrix m m ℂ) : w530770 X X = ∑ j, ∑ b, ∑ a, ‖X j a b‖ ^ 2 := by
  change (∑ j, ((X j)ᴴ * X j).trace).re = _
  simp [trace, mul_apply, Complex.sq_norm, normSq_apply]
theorem w057009 {S : Set (ι → Matrix m m ℂ)} (cl : IsClosed S) {X₀ : ι → Matrix m m ℂ} (h0 : X₀ ∈ S)
    (st : ∀ X ∈ S, ∀ g g' : Matrix m m ℂ, g * g' = 1 → (fun j => g * X j * g') ∈ S) :
    ∃ X ∈ S, ∑ j, (X j * (X j)ᴴ - (X j)ᴴ * X j) = 0 := by
  have w130284 : Continuous fun X : ι → Matrix m m ℂ => w530770 X X := by simp only [w206583]; fun_prop
  have cp : IsCompact (S ∩ {X | w530770 X X ≤ w530770 X₀ X₀}) := by
    refine (isCompact_univ_pi fun _ : ι => isCompact_univ_pi fun _ : m => isCompact_univ_pi fun _ : m =>
      isCompact_closedBall (0 : ℂ) √(w530770 X₀ X₀)).of_isClosed_subset (cl.inter (isClosed_le w130284 continuous_const))
        fun X h j _ a _ b _ => mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le (le_trans ?_ h.2))
    refine le_of_le_of_eq ?_ (w206583 X).symm
    exact ((Finset.single_le_sum (f := fun a => ‖X j a b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun b => ∑ a, ‖X j a b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b))).trans
      (Finset.single_le_sum (f := fun j => ∑ b, ∑ a, ‖X j a b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j))
  obtain ⟨X, hX, w544947⟩ := cp.exists_isMinOn ⟨X₀, h0, le_refl (w530770 X₀ X₀)⟩ w130284.continuousOn
  have mn' : ∀ Y ∈ S, w530770 X X ≤ w530770 Y Y := fun Y y => (le_total (w530770 Y Y) (w530770 X₀ X₀)).elim (fun l => w544947 ⟨y, l⟩) hX.2.trans
  have k : ∀ N : Matrix m m ℂ, N * N = 0 → (N * ∑ j, (X j * (X j)ᴴ - (X j)ᴴ * X j)).trace.re = 0 := fun N n => by
    obtain ⟨A, hA⟩ : ∃ A, A = fun j => N * X j - X j * N := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = fun j => -(N * X j * N) := ⟨_, rfl⟩
    have : 2 * w530770 A X = 0 := w263977 (b := w530770 A A + 2 * w530770 B X) (c := 2 * w530770 A B) (d := w530770 B B) fun t => by
      have := mn' _ (st X hX.1 (1 + t • N) (1 - t • N) (by
        simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, n, smul_zero, add_zero,
          add_sub_cancel_right]))
      have e : (fun j => (1 + t • N) * X j * (1 - t • N)) = X + t • A + t • t • B := by
        ext1 j
        simp only [hA, hB, Pi.add_apply, Pi.smul_apply, add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
          smul_sub, smul_neg, smul_add]
        abel
      simp only [e, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, w044525 X A, w044525 X B,
        w044525 B A] at this
      linarith
    rw [← (mul_eq_zero.1 this).resolve_left two_ne_zero, w044525, hA, Finset.mul_sum, trace_sum]
    change _ = (∑ j, ((X j)ᴴ * (N * X j - X j * N)).trace).re
    congr 2; ext j
    rw [trace_mul_comm (X j)ᴴ, w058865]
  refine ⟨X, hX.1, w125843 (by simp only [trace_sum, trace_sub, trace_mul_comm (X _), sub_self, Finset.sum_const_zero])
    fun u v h => ?_⟩
  generalize ∑ j, (X j * (X j)ᴴ - (X j)ᴴ * X j) = Z at k
  have k' : ∀ s : ℂ, (s * v ⬝ᵥ Z *ᵥ u).re = 0 := fun s => by
    have := k (s • vecMulVec u v) (by
      rw [smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec, h, zero_smul, vecMulVec_zero, smul_zero, smul_zero])
    rwa [smul_mul_assoc, trace_smul, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at this
  exact Complex.ext (by simpa using k' 1) (by simpa using k' I)

end w581521.w418758

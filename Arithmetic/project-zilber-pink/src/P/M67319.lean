import P.M86938
import P.M70457
import P.M40905
import P.M40926

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.v747052
open Matrix Finset NormedSpace Filter Topology
open W (w039537 w093127 w137743 v699051 w997872 Pair w921278 w739545 w748115 w213904)
open w926680 (w770535 w277309 w300119 w704127 w783655)
open w926680.A
variable {D : w063846} {m : ℕ} {ρ : Fin D.n → w427199 m ℚ} {ψ a : w427199 m ℚ} {z A B : w427199 m ℝ} {t : Fin 2 → w427199 D.n ℚ} {e : Fin 2 → w427199 m ℚ}
  {g h : w427199 D.n ℝ} {x y : w295602 D.n ℝ}

variable (ρ) in
def w258383 : w295602 D.n ℝ →ₗ[ℝ] w427199 m ℝ := Fintype.linearCombination ℝ fun k => w093127 (ρ k)
theorem w698773 : v647467 ρ x = w258383 ρ x := rfl
theorem w364151 (c : w427199 m ℚ) : w093127 c = w735801 c := rfl
theorem w894227 (x : w295602 D.n ℚ) : w093127 (∑ k, x k • ρ k) = v647467 ρ (w729349 x) :=
  (map_sum w735801 _ _).trans (sum_congr rfl fun _ _ => (map_smul w735801 _ _).trans (Rat.cast_smul_eq_qsmul ℝ _ _).symm)
theorem w126567 (k : Fin D.n) : v647467 ρ (Pi.single k 1) = w093127 (ρ k) := by simp [w698773, w258383]
theorem w385352 {W : Submodule ℝ (w427199 m ℝ)} (h : ∀ k, w093127 (ρ k) ∈ W) (x) : v647467 ρ x ∈ W := sum_mem fun k _ => W.smul_mem _ (h k)
theorem v653947 : Lift ρ ψ a 1 1 := ⟨by simp, by simp, by simp⟩
theorem v438869 (u : Lift ρ ψ a g A) (v : Lift ρ ψ a h B) : Lift ρ ψ a (g * h) (A * B) :=
  ⟨by rw [transpose_mul, mul_assoc Bᵀ, mul_assoc Bᵀ, ← mul_assoc _ A, u.1, ← mul_assoc, v.1], Commute.mul_left u.2.1 v.2.1,
    fun x => by rw [mul_assoc, v.2.2, ← mul_assoc, u.2.2, mulVec_mulVec, mul_assoc]⟩
theorem w542506 {R : Type} [CommRing R] {c α b : w427199 m R} (h : c * α = α * c) (k : b ∈ Algebra.adjoin R {α}) : c * b = b * c :=
  Algebra.commute_of_mem_adjoin_singleton_of_commute k h
theorem w346857 {S : Set (w427199 D.n ℝ)} (c : IsPreconnected S) (l : S ⊆ w997872 D) (o : 1 ∈ S) {O : Set (w295602 D.n ℝ)} (hO : O ∈ 𝓝 0)
    {P : w427199 D.n ℝ → Prop} (k : ∀ g ∈ S, ∀ x ∈ O, exp (ad D.L ℝ x) * g ∈ S → (P g ↔ P (exp (ad D.L ℝ x) * g))) (p : P 1) :
    ∀ g ∈ S, P g := fun g u => (c.induction₂ (fun g h => P g ↔ P h) (fun g u => by
  have i := (w239370 (l u)).1.1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((Continuous.tendsto' (f := (· * g⁻¹))
    (continuous_id.mul continuous_const) g 1 (mul_nonsing_inv g i)).eventually (w305471 hO))] with h v w
  obtain ⟨x, a, b⟩ := w (w239370 (w745806 (l v) (w167517 (l u)))).1
  obtain rfl : h = exp (ad D.L ℝ x) * g := by rw [b, nonsing_inv_mul_cancel_right _ _ i]
  exact k g u x a v) (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) o u).1 p

variable (p : Pair D m ρ ψ a z t e)
include p
theorem w159196 (x y : w295602 D.n ℝ) : v647467 ρ (ad D.L ℝ x *ᵥ y) = v647467 ρ x * v647467 ρ y - v647467 ρ y * v647467 ρ x := by
  have h : ∀ i j, w093127 (ρ i) * w093127 (ρ j) - w093127 (ρ j) * w093127 (ρ i) = ∑ k, (D.L.c i k j : ℝ) • w093127 (ρ k) := fun i j => by
    simpa only [w364151, map_sub, map_mul, map_sum, Int.cast_smul_eq_zsmul, map_zsmul] using congrArg w735801 (p.lie i j).1
  simp only [v647467, sum_mul_sum, smul_mul_smul_comm]
  rw [sum_comm (f := fun i j => (y i * x j) • _)]
  simp only [← sum_sub_distrib, mul_comm (y _), ← smul_sub, h, smul_sum, smul_smul, ad, mulVec, dotProduct, Matrix.sum_apply,
    sum_mul, sum_smul]
  refine (sum_congr rfl fun k _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun i _ => sum_comm.trans
    (sum_congr rfl fun j _ => sum_congr rfl fun k _ => congrArg (· • _) (mul_right_comm _ _ _))))
theorem w201418 : ∀ s ∈ insert a (Set.range ρ), sᵀ * ψ + ψ * s = 0 := by
  rintro _ (rfl | ⟨k, rfl⟩)
  exacts [p.cm.2.2.1, (p.lie k k).2.1]
theorem w161975 : (w093127 a)ᵀ * w093127 ψ = -(w093127 ψ * w093127 a) := eq_neg_of_add_eq_zero_left (by
  simpa only [map_add, map_mul, map_zero, w473332, w364151] using congrArg w735801 p.cm.2.2.1)
theorem w751745 (x : w295602 D.n ℝ) : (v647467 ρ x)ᵀ * w093127 ψ = -(w093127 ψ * v647467 ρ x) := by
  simp only [v647467, transpose_sum, transpose_smul, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← sum_neg_distrib, ← smul_neg]
  exact sum_congr rfl fun k _ => congrArg _ (eq_neg_of_add_eq_zero_left (by
    simpa only [map_add, map_mul, map_zero, w473332, w364151] using congrArg w735801 (p.lie k k).2.1))
theorem w220290 (x : w295602 D.n ℝ) : Commute (v647467 ρ x) (w093127 a) := Commute.sum_left _ _ _ fun k _ => Commute.smul_left
  (Commute.map (p.lie k k).2.2.symm w735801) _
theorem w913380 : IsUnit (w093127 ψ) := ((isUnit_iff_isUnit_det ψ).2 p.cm.2.1.isUnit).map w735801
theorem w890894 (u : Lift ρ ψ a g A) : A⁻¹ * A = 1 ∧ A * A⁻¹ = 1 ∧ |A⁻¹.det| = 1 := by
  have d := congrArg det u.1
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ ((isUnit_iff_isUnit_det _).1 (w913380 p)).ne_zero] at d
  have i := (left_ne_zero_of_mul_eq_one d).isUnit
  exact ⟨nonsing_inv_mul A i, mul_nonsing_inv A i, by rcases mul_self_eq_one_iff.1 d with h | h <;> simp [h]⟩
theorem w544379 {c : w427199 m ℝ} (u : Commute c (w093127 a)) (v : Commute c (v647467 ρ y)) : Commute c (w269734 ρ z y) :=
  (v.smul_right _).add_right (w542506 u p.cm.2.2.2.2.2.1)
theorem w046691 (u : Lift ρ ψ a g A) (y : w295602 D.n ℝ) : A * w269734 ρ z y = w269734 ρ z (g *ᵥ y) * A := by
  simp only [w269734, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, u.2.2, w542506 u.2.1 p.cm.2.2.2.2.2.1]
theorem w029953 (x : w295602 D.n ℝ) : Lift ρ ψ a (exp (ad D.L ℝ x)) (exp (v647467 ρ x)) := by
  have i := L.w755093 (v647467 ρ x)
  refine ⟨?_, (w220290 p x).exp_left, fun v => ?_⟩
  · rw [← exp_transpose, show (v647467 ρ x)ᵀ = w093127 ψ * -v647467 ρ x * (w093127 ψ)⁻¹ by
      rw [mul_neg, ← w751745 p, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (w913380 p))], Matrix.exp_conj _ _ (w913380 p),
      nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (w913380 p)), mul_assoc, mul_eq_one_comm.1 i, mul_one]
  have : exp (-v647467 ρ x) * v647467 ρ (exp ((1 : ℝ) • ad D.L ℝ x) *ᵥ v) * exp (v647467 ρ x) = v647467 ρ (exp ((0 : ℝ) • ad D.L ℝ x) *ᵥ v) := by
    open scoped Matrix.Norms.Operator in
    exact L.w064944 (v647467 ρ x) (φ := fun s : ℝ => v647467 ρ (exp (s • ad D.L ℝ x) *ᵥ v)) fun s => ((LinearMap.toContinuousLinearMap
      (w258383 ρ ∘ₗ (mulVecBilin ℝ ℝ).flip v)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' (ad D.L ℝ x) s)).congr_deriv
        ((congrArg (v647467 ρ) (mulVec_mulVec v (ad D.L ℝ x) (exp (s • ad D.L ℝ x))).symm).trans (w159196 p x _))
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  rw [← this, ← mul_assoc, ← mul_assoc, i, one_mul]
theorem w141235 : ∀ h ∈ w997872 D, ∃ A, Lift ρ ψ a h A := w346857 isPreconnected_connectedComponentIn subset_rfl w428869 univ_mem
  (fun g _ x _ _ => ⟨fun ⟨_, u⟩ => ⟨_, v438869 (w029953 p x) u⟩, fun ⟨_, u⟩ => ⟨_, by
    simpa only [← mul_assoc, L.w846479, mul_eq_one_comm.1 (L.w755093 (ad D.L ℝ x)), one_mul] using v438869 (w029953 p (-x)) u⟩⟩) ⟨1, v653947⟩
variable (ρ z) in
omit p in
abbrev w961203 (y : w295602 D.n ℝ) : w427199 m ℝ := exp ((Real.pi / 2) • w269734 ρ z y)
theorem w366948 (hy : y ∈ D.X) (k : v010796 ρ ψ z y) (hx : x ∈ D.X) : v010796 ρ ψ z x := by
  obtain ⟨v, -, rfl, -⟩ := w224524 hx hy
  have u := w029953 p v
  obtain ⟨i, j, -⟩ := w890894 p u
  generalize exp (v647467 ρ v) = A at u i j
  have := PosDef.conjTranspose_mul_mul_same (B := A) (show (w093127 ψ * w961203 ρ z _).PosDef from k)
    (mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ j))
  rwa [w961203, ← mul_one (w269734 ρ z _), ← j, ← mul_assoc (w269734 ρ z _), ← w046691 p u, ← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_conj _ _
    (.of_mul_eq_one _ j), conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc, ← mul_assoc, u.1, mul_assoc, i,
    mul_one] at this
theorem w175835 {c : w427199 m ℝ} (u : Commute c (w093127 a)) (v : Commute c (v647467 ρ y)) : Commute c (w961203 ρ z y) :=
  ((w544379 p u v).smul_right _).exp_right
theorem w309961 (hy : y ∈ D.X) (v : w295602 D.n ℝ) : v647467 ρ v * w961203 ρ z y = w961203 ρ z y * v647467 ρ (L.w178655 D.L y *ᵥ v) := by
  have c : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v = -(ad D.L ℝ y *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', (L.w915505 hy).1, neg_mulVec]
  have b : ∀ u, (Real.pi / 2) • w269734 ρ z y * w258383 ρ u - w258383 ρ u * (Real.pi / 2) • w269734 ρ z y = Real.pi • w258383 ρ (ad D.L ℝ y *ᵥ u) := fun u => by
    simp only [← w698773, w269734, w159196 p, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, w542506 (w220290 p u) p.cm.2.2.2.2.2.1]
    module
  let φ := fun s : ℝ => w258383 ρ v + (1 + Real.cos (Real.pi * s)) • w258383 ρ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v) -
    Real.sin (Real.pi * s) • w258383 ρ (ad D.L ℝ y *ᵥ v)
  have d : ∀ s, (-Real.sin (Real.pi * s) * (Real.pi * 1)) • w258383 ρ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v) - (Real.cos (Real.pi * s) *
      (Real.pi * 1)) • w258383 ρ (ad D.L ℝ y *ᵥ v) = (Real.pi / 2) • w269734 ρ z y * φ s - φ s * (Real.pi / 2) • w269734 ρ z y := fun s => by
    simp only [φ]
    rw [← map_smul _ (1 + _), ← map_smul _ (Real.sin _), ← map_add, ← map_sub (w258383 ρ) (v + _), b]
    simp only [mulVec_add, mulVec_sub, mulVec_smul, c, map_add, map_sub, map_smul, map_neg]
    module
  have : exp (-((Real.pi / 2) • w269734 ρ z y)) * φ 1 * exp ((Real.pi / 2) • w269734 ρ z y) = φ 0 := by
    open scoped Matrix.Norms.Operator in
    exact L.w064944 _ fun s => ((((((hasDerivAt_id s).const_mul Real.pi).cos.const_add 1).smul_const _).const_add _).fun_sub
      (((hasDerivAt_id s).const_mul Real.pi).sin.smul_const _)).congr_deriv (d s)
  simp only [φ, mul_one, mul_zero, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero, add_neg_cancel, zero_smul, add_zero,
    sub_zero, one_add_one_eq_two] at this
  rw [L.w178655, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, w698773, w698773, map_add, map_smul, ← this,
    ← mul_assoc, ← mul_assoc, L.w755093, one_mul]
theorem w681320 : w961203 ρ z y ∈ Algebra.adjoin ℝ (w735801 '' insert a (Set.range ρ)) := by
  have k : w735801 '' insert a (Set.range ρ) ⊆ Algebra.adjoin ℝ (w735801 '' insert a (Set.range ρ)) := Algebra.subset_adjoin
  generalize Algebra.adjoin ℝ (w735801 '' insert a (Set.range ρ)) = S at k
  exact exp_mem (R := ℝ) (s := S) S.toSubmodule.closed_of_finiteDimensional (S.smul_mem (add_mem (S.smul_mem
    (w385352 (W := S.toSubmodule) (fun i => k ⟨_, .inr ⟨i, rfl⟩, rfl⟩) y) _)
    (Algebra.adjoin_le (S := S) (Set.singleton_subset_iff.2 (k ⟨_, .inl rfl, rfl⟩)) p.cm.2.2.2.2.2.1)) _)
variable (k : v010796 ρ ψ z y) (s : ∀ c : w427199 m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a})
include k s
theorem w555515 (W : Submodule ℚ (w295602 m ℚ)) (u : ∀ v ∈ W, a *ᵥ v ∈ W) (v : ∀ i, ∀ v ∈ W, ρ i *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ :=
  v717013 (w201418 p) p.cm.1 (w681320 p) k p.cm.2.2.2.1 (fun c h => s c (h _ (.inl rfl)) fun i => h _ (.inr ⟨i, rfl⟩)) W
    (Set.forall_mem_insert.2 ⟨u, Set.forall_mem_range.2 v⟩)
theorem w130462 (h : A * w093127 a = w093127 a * A) : A ∈ Algebra.adjoin ℝ (w735801 '' insert a (Set.range ρ)) :=
  w534218 (w201418 p) p.cm.1 (w681320 p) k p.cm.2.2.2.1 (fun c h => s c (h _ (.inl rfl)) fun i => h _ (.inr ⟨i, rfl⟩)) h
omit p k in
theorem w433392 (u : A * w093127 a = w093127 a * A) (v : ∀ x, A * v647467 ρ x = v647467 ρ x * A) : A ∈ Algebra.adjoin ℝ {w093127 a} :=
  w921571 (W := (Algebra.adjoin ℝ {w093127 a}).toSubmodule) (S := (fun b => (b, b)) '' insert a (Set.range ρ)) (fun c h =>
    Algebra.adjoin_le (S := ((Algebra.adjoin ℝ {w093127 a}).restrictScalars ℚ).comap w735801) (Set.singleton_subset_iff.2
      (Algebra.self_mem_adjoin_singleton ℝ _)) (s c (h _ ⟨_, .inl rfl, rfl⟩) fun i => h _ ⟨_, .inr ⟨i, rfl⟩, rfl⟩))
    (Set.forall_mem_image.2 (Set.forall_mem_insert.2 ⟨u, Set.forall_mem_range.2 fun i => by simpa only [w126567, w364151] using v (Pi.single i 1)⟩))

end w581521.w569026.v747052

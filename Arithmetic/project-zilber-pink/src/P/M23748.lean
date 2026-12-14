import P.M61042
import P.M45588
import P.M59094

set_option autoImplicit false
noncomputable section
namespace w581521.w418758.w837581
open Matrix w581521.L Polynomial Submodule
open w810138 (v460876 w613553 w238469)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem w321213 {n : ℕ} (U : w508236 n) : ∃ a : Fin n → w295602 n ℤ, (∀ j, w684624 (a j) ∈ U) ∧ ∀ x ∈ U, ∑ j, x j • w684624 (a j) = x := by
  obtain ⟨p, hp⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  obtain ⟨c, hc⟩ : ∃ c : w295602 n ℤ →ₗ[ℤ] w295602 n ℚ, ∀ x, w684624 x = c x := ⟨(Algebra.linearMap ℤ ℚ).compLeft _, fun _ => rfl⟩
  obtain ⟨f, k⟩ : ∃ f : w295602 n ℤ →ₗ[ℤ] w295602 n ℚ, ∀ x, f x = 0 ↔ c x ∈ U :=
    ⟨(LinearMap.id - U.subtype ∘ₗ p).restrictScalars ℤ ∘ₗ c, fun x => sub_eq_zero.trans
      ⟨fun e => (congrArg (· ∈ U) e).mpr (p _).2, fun m => (congrArg Subtype.val (LinearMap.congr_fun hp ⟨_, m⟩)).symm⟩⟩
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨π, p1, p2⟩ : ∃ π : w295602 n ℤ →ₗ[ℤ] w295602 n ℤ, (∀ x, f (π x) = 0) ∧ ∀ x, f x = 0 → π x = x :=
    ⟨LinearMap.id - s ∘ₗ f.rangeRestrict, fun x => (map_sub f _ _).trans
      (sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))).symm),
      fun x e => sub_eq_self.2 ((congrArg s (Subtype.ext e)).trans s.map_zero)⟩
  refine ⟨fun j => π fun k => if j = k then 1 else 0, fun j => hc _ ▸ (k _).1 (p1 _), fun x m => ?_⟩
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose z hz using hd
  have e : c z = d • x := (hc z).symm.trans (funext hz)
  refine smul_right_injective _ (nonZeroDivisors.ne_zero d0) ?_
  have := (c ∘ₗ π).pi_apply_eq_sum_univ z
  rw [LinearMap.comp_apply, p2 z ((k z).2 (e ▸ zsmul_mem m d)), e] at this
  simp only [this, Finset.smul_sum, ← smul_assoc, hc]
  exact Finset.sum_congr rfl fun j _ => (congrArg (· • _) (hz j).symm).trans (Int.cast_smul_eq_zsmul ℚ _ _)
theorem w733495 {A : Type} [Ring A] {x : κ → A} (w059037 : ∀ i j, x i * x j - x j * x i ∈ span ℤ (Set.range x))
    (h : ∀ i, IsIntegral ℤ (x i)) : ∃ (F : Type) (_ : Fintype F) (w : F → A),
      ∀ a ∈ Algebra.adjoin ℤ (Set.range x), a ∈ span ℤ (Set.range w) := by
  choose p p1 p2 using h
  refine ⟨_, inferInstance, _, fun a => w020471 w059037 (e := ∑ i, (p i).natDegree) fun i => ?_⟩
  rw [← aeval_X_pow (R := ℤ), ← aeval_modByMonic_eq_self_of_root (q := p i) (hx := p2 i), aeval_eq_sum_range]
  refine sum_mem fun j m => smul_mem _ _ ?_
  have := w559528 (x := x) (R := ℤ) (List.replicate j i) (List.length_replicate.trans_le ((Finset.mem_range_succ_iff.1 m).trans
    ((natDegree_modByMonic_le _ (p1 i)).trans
      (Finset.single_le_sum (f := fun i => (p i).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))))
  rwa [List.map_replicate, List.prod_replicate] at this
theorem v121985 {x : κ → Matrix ι ι ℚ} (w059037 : ∀ i j, x i * x j - x j * x i ∈ span ℤ (Set.range x)) (h : ∀ i, IsIntegral ℤ (x i)) :
    ∃ N : ℕ, 0 < N ∧ ∀ (K : Type) [Field K] [CharZero K] (Γ : Subring K),
      ∀ o ∈ Algebra.adjoin Γ (Set.range fun i => w693447 K (x i)), (N : K) • o ∈ Γ.matrix := by
  obtain ⟨F, _, w, k⟩ := w733495 w059037 h
  obtain ⟨N, w314287, z⟩ := w181856 (Matrix.of fun (f : F × ι) j => w f.1 f.2 j)
  have z' : ∀ a ∈ span ℤ (Set.range w), w914793 ((N : ℚ) • a) := fun a m => by
    induction m using span_induction with
    | mem _ m => obtain ⟨f, rfl⟩ := m; exact fun i j => z (f, i) j
    | zero => rw [smul_zero]; exact w455226
    | add _ _ _ _ p q => rw [smul_add]; exact p.add q
    | smul c _ _ p => rw [smul_comm]; exact fun i j => zsmul_mem (p i j) c
  refine ⟨N, w314287, fun K _ _ Γ o m => ?_⟩
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at m
  induction m using span_induction with
  | mem _ m =>
    obtain ⟨o, c, rfl⟩ := (Submonoid.closure_le (S := (Algebra.adjoin ℤ (Set.range x)).toSubmonoid.map
      (Rat.castHom K).mapMatrix)).2 (Set.range_subset_iff.2 fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩) m
    exact fun i j => by simpa using (z' o (k o c)).v509008 Γ i j
  | zero => rw [smul_zero]; exact zero_mem _
  | add _ _ _ _ p q => rw [smul_add]; exact add_mem p q
  | smul c _ _ p => rw [smul_comm]; exact fun i j => Γ.mul_mem c.2 (p i j)
theorem w540010 [DecidableEq κ] {l : ℕ} [Fact l.Prime] (Ψ : Matrix ι ι ℚ_[l] →ₐ[ℚ_[l]] Matrix κ κ ℚ_[l]) (i : Function.Injective Ψ)
    {x : Matrix ι ι ℚ_[l]} (h : w497977 (Ψ x)) : w497977 x := by
  obtain ⟨f, hf⟩ := Ψ.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  choose t ht using fun p : κ × κ => w196693 (f (single p.1 p.2 1))
  obtain ⟨s, h⟩ := h
  refine ⟨∑ p, t p + s, fun k => ?_⟩
  have k' : ∀ w ∈ w635444 l, w846178 (∑ p, t p : ℕ) (f w) := fun w m => by
    rw [matrix_eq_sum_single w, w846178]; simp only [map_sum, Finset.smul_sum]
    refine sum_mem fun a _ => sum_mem fun b _ => ?_
    rw [show single a b (w a b) = w a b • single a b 1 by simp, map_smul, smul_comm]
    exact fun i j => (PadicInt.subring l).mul_mem (m a b) (w768379 (ht (a, b))
      (Nat.cast_le.2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))) i j)
  have := k' _ (h k)
  rwa [map_smul, ← map_pow, show f (Ψ (x ^ k)) = x ^ k from LinearMap.congr_fun hf _, w068781, ← Nat.cast_add] at this

variable {D : w063846} {U : w508236 D.n} {ρ : w295602 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ} {i : Matrix ι ι ℚ} {K : Type} [Field K] [CharZero K]
variable (U ρ i) in
def w239167 (m : ℕ) (Γ : Subring K) : Set (Matrix ι ι K) := insert (w693447 K i)
  ((fun x => (m : K) • w541791 ρ K x) '' {x ∈ span K ((fun (x : w295602 D.n ℚ) j => (x j : K)) '' U) | ∀ j, x j ∈ Γ})
theorem w043516 [DecidableEq κ] (f : Matrix ι ι ℚ →ₐ[ℚ] Matrix κ κ ℚ) (f' : Matrix ι ι K →ₐ[K] Matrix κ κ K)
    (h : ∀ x, w693447 K (f x) = f' (w693447 K x)) (m : ℕ) (Γ : Subring K) : w239167 U (f.toLinearMap ∘ₗ ρ) (f i) m Γ = f' '' w239167 U ρ i m Γ := by
  simp only [w239167, Set.image_insert_eq, Set.image_image, w025905 ρ f f' h, map_smul, h]
theorem w737859 (a : w295602 D.n ℤ) : ad D.L ℚ (w684624 a) = (ad D.L ℤ a).map (Int.castRingHom ℚ) := Matrix.ext fun i j => by
  simp only [ad, w684624, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul]; rfl
section
variable (s : D.Sub U) (d : D.w107538 U = U) (b : ∀ x ∈ U, ∀ z ∈ U, ρ (ad D.L ℚ x *ᵥ z) = ρ x * ρ z - ρ z * ρ x)
include s d b
theorem w642268 {a : w295602 D.n ℤ} (m : w684624 a ∈ U) : IsIntegral ℤ (((Fintype.card ι).factorial : ℚ) • ρ (w684624 a)) := by
  obtain ⟨φ, w806037⟩ : ∃ φ : Matrix ι ι ℚ →ₐ[ℚ] Matrix ι ι ℂ, Function.Injective φ :=
    ⟨(Algebra.ofId ℚ ℂ).mapMatrix, Matrix.map_injective Rat.cast_injective⟩
  have k : ∀ q : ℤ[X], ∀ x ∈ U, aeval (LinearMap.mulLeft ℂ (φ (ρ (w684624 a))) - LinearMap.mulRight ℂ (φ (ρ (w684624 a)))) q (φ (ρ x)) =
      φ (ρ (aeval (ad D.L ℚ (w684624 a)) q *ᵥ x)) := fun q => by
    induction q using Polynomial.induction_on with
    | C c => intro x _; simp only [aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, map_zsmul]; rfl
    | add p q u v => intro x h; simp only [map_add, add_mulVec, LinearMap.add_apply, u x h, v x h]
    | monomial n c u =>
      intro x h
      rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X, aeval_X, aeval_X, ← mulVec_mulVec, ← u _ (s _ m x h), b _ m x h,
        map_sub, map_mul φ, map_mul φ]; rfl
  refine (isIntegral_algHom_iff (φ.restrictScalars ℤ) w806037).1 ?_
  convert w729108 (X := φ (ρ (w684624 a))) (𝒴 := (fun x => φ (ρ x)) '' U) ((span_le (p := ((span ℂ _).restrictScalars ℚ).comap
    (φ.toLinearMap ∘ₗ ρ))).2 (by
      rintro _ ⟨x, u, z, v, rfl⟩
      exact subset_span ⟨_, ⟨x, u, rfl⟩, _, ⟨z, v, rfl⟩, by simp [b x u z v]⟩) (d.ge m)) (ad D.L ℤ a).charpoly_monic (by
      rintro _ ⟨x, h, rfl⟩
      rw [k _ x h, show ad D.L ℚ (w684624 a) = (Int.castRingHom ℚ).mapMatrix.toIntAlgHom (ad D.L ℤ a) from w737859 a,
        aeval_algHom_apply, aeval_self_charpoly]
      simp) using 1
  simp only [Nat.cast_smul_eq_nsmul, map_nsmul]; rfl
theorem w375114 (w399631 : i * i = -1) (c : ∀ x ∈ U, i * ρ x = ρ x * i) : ∃ N : ℕ, 0 < N ∧ ∀ (K : Type) [Field K] [CharZero K]
    (Γ : Subring K), ∀ o ∈ Submonoid.closure (w239167 U ρ i (Fintype.card ι).factorial Γ), (N : K) • o ∈ Γ.matrix := by
  obtain ⟨a, a1, a2⟩ := w321213 U
  have it := fun j => w642268 s d b (a1 j)
  generalize (Fintype.card ι).factorial = m at it
  obtain ⟨w, w579066, w247127⟩ : ∃ w : Option (Fin D.n) → Matrix ι ι ℚ, w none = i ∧ ∀ j, w (some j) = (m : ℚ) • ρ (w684624 (a j)) :=
    ⟨fun j => j.elim i fun j => (m : ℚ) • ρ (w684624 (a j)), rfl, fun _ => rfl⟩
  obtain ⟨N, w314287, o⟩ := v121985 (x := w) (by
    rintro (_ | j) (_ | k)
    iterate 3 simp [w579066, w247127, c _ (a1 _)]
    simp only [w247127, smul_mul_smul_comm, ← smul_sub, ← b _ (a1 j) _ (a1 k)]
    rw [← a2 _ (s _ (a1 j) _ (a1 k)), map_sum, Finset.smul_sum]
    refine sum_mem fun r _ => ?_
    convert smul_mem _ (m * (ad D.L ℤ (a j) *ᵥ a k) r) (subset_span (R := ℤ) (Set.mem_range_self (f := w) (some r))) using 1
    rw [w247127, ← Int.cast_smul_eq_zsmul ℚ, map_smul, smul_smul, smul_smul, mul_right_comm, w737859, Int.cast_mul, Int.cast_natCast]
    exact congrArg (fun t => ((m : ℚ) * t * m) • _) ((Int.castRingHom ℚ).map_mulVec _ _ r).symm)
    (Option.forall.2 ⟨.of_pow two_pos (by rw [pow_two, w579066, w399631]; exact isIntegral_one.neg), fun j => w247127 j ▸ it j⟩)
  refine ⟨N, w314287, fun K _ _ Γ x h => o K Γ x ?_⟩
  have q : ∀ j, w693447 K (w j) ∈ Algebra.adjoin Γ (Set.range fun j => w693447 K (w j)) := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  generalize Algebra.adjoin Γ (Set.range fun j => w693447 K (w j)) = A at q
  refine (Submonoid.closure_le (S := A.toSubmonoid)).2 (Set.insert_subset (w579066 ▸ q none) ?_) h
  rintro _ ⟨x, ⟨h, h'⟩, rfl⟩
  have : (m : K) • w541791 ρ K x = ∑ j, x j • w693447 K (w (some j)) := (span_le (p := LinearMap.eqLocus ((m : K) • w541791 ρ K)
    (Fintype.linearCombination K fun j => w693447 K (w (some j))))).2 (by
      rintro _ ⟨x, h, rfl⟩
      change (m : K) • w541791 ρ K (fun j => x j) = ∑ j, (x j : K) • w693447 K (w (some j))
      rw [w356792]
      conv_lhs => rw [← a2 x h, map_sum]
      ext; simp [w247127, Matrix.sum_apply, Finset.mul_sum, mul_left_comm]) h
  simp only [this]
  exact A.sum_mem fun j _ => A.smul_mem (q _) ⟨x j, h' j⟩
end
variable {g : ℕ}
theorem w629516 (K : Type) [Field K] [CharZero K] : w693447 K (J (Fin g) ℚ) = J (Fin g) K := Matrix.map_J _ (Rat.castHom K)
theorem w731729 {x : v460876 g ℚ} (h : w238469 x) : w238469 (w693447 K x) := by
  have := congrArg (Rat.castHom K).mapMatrix h
  rw [map_add, map_mul, map_mul, map_zero] at this
  rwa [w238469, ← w629516]
theorem w067346 {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {i : v460876 g ℚ} (c : w238469 i) (h : ∀ x ∈ U, w238469 (ρ x)) (m : ℕ) (Γ : Subring K) :
    ∀ z ∈ w239167 U ρ i m Γ, w238469 z := by
  rintro _ (rfl | ⟨x, a, rfl⟩)
  · exact w731729 c
  simp only [← map_smul]
  exact (span_le (p := LinearMap.ker ((LinearMap.mulRight K (J (Fin g) K) ∘ₗ (transposeLinearEquiv _ _ K K).toLinearMap +
    LinearMap.mulLeft K (J (Fin g) K)) ∘ₗ w541791 ρ K))).2 (by
      rintro _ ⟨x, a, rfl⟩
      change w238469 (w541791 ρ K _)
      rw [w356792]; exact w731729 (h x a)) (smul_mem _ _ a.1)
theorem w576080 {B B' : v460876 g ℚ} (z : w914793 B) (h : B * B' = 1) : ∃ E : w725258 (J (Fin g) ℚ) (4 * Fintype.card (w613553 g)),
    ∀ (K : Type) [Field K] [CharZero K] (Γ : Subring K) x, w693447 K B' * x * w693447 K B ∈ Γ.matrix →
      w693447 K B' * (-J (Fin g) K * xᵀ * J (Fin g) K) * w693447 K B ∈ Γ.matrix → E.Ψ K x ∈ Γ.matrix := by
  have h1 : ∀ (K : Type) [Field K] [CharZero K], w693447 K B * w693447 K B' = 1 := fun K _ _ => by rw [← w700150, h, w035830]
  have h2 : ∀ (K : Type) [Field K] [CharZero K] (x : v460876 g K), w693447 K B * (w693447 K B' * x) = x := fun K _ _ x => by
    rw [← mul_assoc, h1, one_mul]
  have h3 : ∀ x, B'ᵀ * (Bᵀ * x) = x := fun x => by rw [← mul_assoc, ← transpose_mul, h, transpose_one, one_mul]
  obtain ⟨E, e⟩ := v602423 (Bᵀ * J (Fin g) ℚ * B) (B' * (J (Fin g) ℚ)ᵀ * B'ᵀ) ((z.v159054.mul (by
    rw [← Matrix.map_J _ (Int.castRingHom ℚ)]; exact w108499 _)).mul z) (by simp [J_transpose, mul_assoc]) (by
      simp only [mul_assoc, h3]
      rw [← mul_assoc _ (J _ _), J_transpose, neg_mul, J_squared, neg_neg, one_mul, mul_eq_one_comm.1 h])
  refine ⟨⟨fun K _ _ => (E.Ψ K).comp (w608582 _ _ (h1 K) (mul_eq_one_comm.1 (h1 K))), fun K _ _ x => (E.map K _).trans
    (congrArg _ ((w700150 K _ B).trans (congrArg (· * _) (w700150 K B' x)))), fun K _ _ x y e => ?_, fun x a => E.sp _ ?_,
    fun x a => E.pos _ ?_⟩, fun K _ _ Γ x a b => e K Γ _ a fun i j => ?_⟩
  · simpa only [mul_assoc, h1, h2, mul_one] using
      congrArg (w693447 K B * · * w693447 K B') (show w693447 K B' * x * w693447 K B = w693447 K B' * y * w693447 K B from E.inj K e)
  · change (B' * x * B)ᵀ * _ + _ * (B' * x * B) = 0
    simpa only [mul_assoc, h3, show ∀ x, B * (B' * x) = x from h2 ℚ, transpose_mul, mul_add, add_mul, mul_zero, zero_mul] using
      congrArg (Bᵀ * · * B) a
  · change (-(_ * (w693447 ℝ B' * x * w693447 ℝ B))).PosDef
    convert a.conjTranspose_mul_mul_same (B := w693447 ℝ B) (mulVec_injective_of_isUnit (.of_mul_eq_one _ (h1 ℝ))) using 1
    simp only [w700150, mul_assoc, h2, mul_neg, neg_mul]; rfl
  change (_ * (w693447 K B' * x * w693447 K B) * _ : v460876 g K) i j ∈ Γ
  convert show (w693447 K B' * (-J (Fin g) K * xᵀ * J (Fin g) K) * w693447 K B)ᵀ i j ∈ Γ from b j i using 3
  simp only [w700150, mul_assoc, h2, transpose_mul, transpose_transpose, transpose_neg, ← w629516 K, J_transpose]
  simp only [w693447, ← transpose_map, J_transpose, Matrix.map_neg _ Rat.cast_neg, neg_mul, mul_neg, neg_neg]

end w581521.w418758.w837581

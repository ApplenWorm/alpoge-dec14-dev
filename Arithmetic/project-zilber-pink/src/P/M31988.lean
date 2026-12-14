import P.M86903

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w119390
open NumberField Finset
open Module (finrank)
open E (w870640)
open w209888.w119390 (w800825)
variable {K : Type} [Field K]
variable [NumberField K]

def w385141 (I : Ideal (𝓞 K)) : ℕ∞ := {J | J ∣ I}.encard
theorem w837436 (I J : Ideal (𝓞 K)) : w385141 (I * J) ≤ w385141 I * w385141 J :=
  (Set.encard_le_encard (t := (fun p : _ × _ => p.1 * p.2) '' ({A | A ∣ I} ×ˢ {B | B ∣ J})) fun _ h =>
    let ⟨x, y, a, b, e⟩ := exists_dvd_and_dvd_of_dvd_mul h
    ⟨(x, y), ⟨a, b⟩, e.symm⟩).trans ((Set.encard_image_le _ _).trans_eq Set.encard_prod)
theorem w600773 : w385141 (1 : Ideal (𝓞 K)) ≤ 1 := Set.encard_le_one_iff.2 fun _ _ a b =>
  (Ideal.isUnit_iff.1 (isUnit_of_dvd_one a)).trans (Ideal.isUnit_iff.1 (isUnit_of_dvd_one b)).symm
theorem w404615 {p : ℕ} (hp : p.Prime) (k : ℕ) (I : Ideal (𝓞 K)) : ∀ n, I.absNorm ∣ p ^ n → w385141 (I ^ k) ≤ ((k + 1) ^ n : ℕ) := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun n h => (pow_ne_zero n hp.ne_zero (by rwa [map_zero, zero_dvd_iff] at h)).elim
  | h₂ I u =>
    intro n _
    rw [Ideal.isUnit_iff.1 u, ← Ideal.one_eq_top, one_pow]
    exact w600773.trans (Nat.one_le_cast.2 (Nat.one_le_pow _ _ k.succ_pos))
  | h₃ J P _ a ih =>
    intro n h
    rw [map_mul] at h
    obtain ⟨i, -, e⟩ := (Nat.dvd_prime_pow hp).1 (dvd_of_mul_right_dvd h)
    replace h := (mul_dvd_mul_right ((dvd_pow_self p fun z => a.not_isUnit (Ideal.isUnit_iff.2
      (Ideal.absNorm_eq_one_iff.1 (by rw [e, z, pow_zero])))).trans e.symm.dvd) _).trans h
    obtain _ | n := n
    · exact (hp.not_dvd_one (dvd_of_mul_right_dvd h)).elim
    rw [pow_succ'] at h
    rw [mul_pow, pow_succ', Nat.cast_mul]
    exact (w837436 _ _).trans (mul_le_mul' ((Set.encard_le_encard (t := (P ^ ·) '' range (k + 1)) fun A c =>
      let ⟨i, u, w⟩ := (dvd_prime_pow a k).1 c
      ⟨i, mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le u)), (associated_iff_eq.1 w).symm⟩).trans ((Set.encard_image_le _ _).trans_eq
        (by rw [Set.encard_coe_eq_coe_finsetCard, card_range]))) (ih n (Nat.dvd_of_mul_dvd_mul_left hp.pos h)))
theorem w039351 (N : ℕ) (h : 0 < N) : w385141 (.span {(N : 𝓞 K)}) ≤ (N.divisors.card ^ finrank ℚ K : ℕ) := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp _ =>
    rw [Nat.cast_pow p, ← Ideal.span_singleton_pow, Nat.divisors_prime_pow hp, card_map, card_range]
    exact w404615 hp k _ _ (by rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank])
  | zero => exact h.false.elim
  | one => simpa using w600773 (K := K)
  | coprime a b a1 w747348 c u v =>
    rw [Nat.cast_mul a, ← Ideal.span_singleton_mul_span_singleton, c.card_divisors_mul, mul_pow, Nat.cast_mul]
    exact (w837436 _ _).trans (mul_le_mul' (u (by omega)) (v (by omega)))
theorem w670094 {N : ℕ} (h : 0 < N) : {α : 𝓞 K | α ∣ N * N ∧ ∀ φ : K →+* ℂ, ‖φ α‖ = N}.encard ≤
    (N.divisors.card ^ finrank ℚ K * N.divisors.card ^ finrank ℚ K * 3 ^ finrank ℚ K : ℕ) := by
  obtain ⟨g, hg⟩ : ∃ g : Ideal (𝓞 K) → 𝓞 K, ∀ α, Associated (g (.span {α})) α := ⟨Function.invFun fun α => .span {α}, fun α =>
    Ideal.span_singleton_eq_span_singleton.1 (Function.invFun_eq (f := fun α : 𝓞 K => Ideal.span {α}) ⟨α, rfl⟩)⟩
  choose u hu using hg
  have e := Ideal.absNorm_span_natCast (S := 𝓞 K) 3
  have := (Ideal.absNorm_ne_zero_iff _).1 (e.trans_ne (by positivity))
  refine (Set.encard_le_encard_of_injOn (t := {J | J ∣ .span {(N : 𝓞 K)} * .span {(N : 𝓞 K)}} ×ˢ Set.univ)
    (f := fun α => (Ideal.span {α}, Ideal.Quotient.mk (.span {((3 : ℕ) : 𝓞 K)}) (u α))) (fun α a => ⟨?_, trivial⟩)
    fun α a β b c => ?_).trans ?_
  · rw [Ideal.span_singleton_mul_span_singleton]
    exact Ideal.span_singleton_dvd_span_singleton_iff_dvd.2 a.1
  · obtain ⟨c1, c2⟩ := Prod.mk.inj c
    obtain ⟨w, c2⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 c2)
    have a1 := hu α
    rw [c1] at a1
    have k : α - β = (3 : ℕ) * (w * ↑(u β)⁻¹) * β := by
      linear_combination g (.span {β}) * c2 - a1 + (1 + (3 : ℕ) * w * ↑(u β)⁻¹) * hu β -
        (3 : ℕ) * w * g (.span {β}) * (u β).inv_mul
    generalize w * ↑(u β)⁻¹ = y at k
    refine sub_eq_zero.1 (by_contra fun n => ?_)
    have lt : ∀ z : InfinitePlace K, z y < 1 := fun z => by
      have := norm_sub_le (z.embedding α) (z.embedding β)
      rw [← map_sub, ← map_sub, k, map_mul, map_mul, map_mul, map_mul, map_natCast, map_natCast, norm_mul, norm_mul,
        Complex.norm_natCast, a.2, b.2, z.norm_embedding_eq, Nat.cast_ofNat] at this
      nlinarith [(Nat.cast_pos (α := ℝ)).2 h]
    exact (InfinitePlace.one_le_of_lt_one (w := Classical.arbitrary _) (fun z => n (by rw [k, z, mul_zero, zero_mul]))
      fun z _ => lt z).not_gt (lt _)
  rw [Set.encard_prod, Set.encard_univ, ENat.card_eq_coe_natCard, Nat.cast_mul, Nat.cast_mul, ← Submodule.cardQuot_apply,
    ← Ideal.absNorm_apply, e, RingOfIntegers.rank]
  exact mul_le_mul' ((w837436 _ _).trans (mul_le_mul' (w039351 N h) (w039351 N h))) le_rfl
theorem w104446 (j : K →+* ℂ) {N : ℕ} {x : K} (a : IsIntegral ℤ (N * j x)) (b : ∀ s : ℂ ≃+* ℂ, ‖s (j x)‖ = 1) :
    ∃ α : 𝓞 K, (α ∣ N * N ∧ ∀ φ : K →+* ℂ, ‖φ α‖ = N) ∧ j α = N * j x := by
  have i : ∀ y, IsIntegral ℤ (N * j y) → IsIntegral ℤ (N * y) := fun y c =>
    (isIntegral_algHom_iff j.toIntAlgHom j.injective).1 (by rwa [map_mul, map_natCast])
  have c : ‖j x‖ = 1 := b (.refl ℂ)
  have a' := map_isIntegral_int (starRingEnd ℂ) a
  rw [map_mul, map_natCast, ← Complex.inv_eq_conj c, ← map_inv₀] at a'
  obtain ⟨α, hα⟩ : ∃ α : 𝓞 K, algebraMap _ K α = N * x := ⟨⟨_, i x a⟩, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : 𝓞 K, algebraMap _ K β = N * x⁻¹ := ⟨⟨_, i _ a'⟩, rfl⟩
  have e : ∀ φ : K →+* ℂ, φ α = N * φ x := fun φ => by rw [RingOfIntegers.coe_eq_algebraMap, hα, map_mul, map_natCast]
  refine ⟨α, ⟨⟨β, RingOfIntegers.coe_injective ?_⟩, fun φ => ?_⟩, e j⟩
  · rw [map_mul, map_mul, map_natCast, hα, hβ, mul_mul_mul_comm, mul_inv_cancel₀ (show x ≠ 0 from fun z => by simp [z] at c),
      mul_one]
  obtain ⟨s, hs⟩ := w800825 j φ
  rw [e, norm_mul, ← hs, b, mul_one, Complex.norm_natCast]
theorem w164072 : w815190 := fun d => ⟨3 ^ d + 2 * d, fun F _ N hd h => by
  refine (Set.encard_le_encard fun χ c => ?_).trans ((Set.encard_image_le (fun α : 𝓞 F => algebraMap F ℂ α / N) _).trans
    ((w670094 h).trans (Nat.cast_le.2 ?_)))
  · exact (w104446 (algebraMap F ℂ) (x := ⟨χ, c.1⟩) c.2.1 c.2.2).imp fun α e =>
      ⟨e.1, (congrArg (· / (N : ℂ)) e.2).trans (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 h.ne'))⟩
  rw [mul_comm, ← pow_add]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_right three_pos hd).trans (Nat.le_add_right _ _))
    (Nat.pow_le_pow_right (card_pos.2 ⟨1, Nat.one_mem_divisors.2 h.ne'⟩)
      (le_trans (by omega) (Nat.le_add_left (2 * d) _)))⟩

theorem w044710 {T : Set K} (h : ⊤ ≤ Submodule.span ℚ T) {B : ℕ}
    (a : ∀ z ∈ T, IsIntegral ℤ z ∧ ∀ φ : K →+* ℂ, ‖φ z‖ ≤ B) :
    (discr K).natAbs ≤ ((finrank ℚ K).factorial * B ^ finrank ℚ K) ^ 2 := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) ℚ K, ∀ i, b i ∈ T :=
    ⟨(Module.Basis.ofSpan h).reindex ((Module.Basis.ofSpan h).indexEquiv (integralBasis K)), fun i =>
      Module.Basis.ofSpan_subset h ⟨_, (Module.Basis.reindex_apply _ _ i).symm⟩⟩
  obtain ⟨e⟩ : Nonempty (Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ (K →ₐ[ℚ] ℂ)) := Fintype.card_eq.1 (by
    rw [AlgHom.card, Module.finrank_eq_card_basis (integralBasis K)])
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ((integralBasis K).toMatrix b).det = m :=
    ⟨(Matrix.of fun i j => (RingOfIntegers.basis K).repr ⟨b j, (a _ (hb j)).1⟩ i).det, Eq.trans (congrArg _ (Matrix.ext fun i j =>
      integralBasis_repr_apply K ⟨b j, (a _ (hb j)).1⟩ i)) ((algebraMap ℤ ℚ).map_det _).symm⟩
  have m1 := Int.natAbs_pos.2 (Int.cast_ne_zero.1 (hm.symm.trans_ne
    (((integralBasis K).det_apply b).symm.trans_ne ((integralBasis K).isUnit_det b).ne_zero)))
  have c := Algebra.discr_of_matrix_vecMul (integralBasis K) ((integralBasis K).toMatrix b)
  rw [Module.Basis.toMatrix_map_vecMul, hm, ← coe_discr, ← Int.cast_pow, ← Int.cast_mul] at c
  have c' := congrArg norm (Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e)
  rw [c, map_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, Int.natAbs_mul, Int.natAbs_pow, norm_pow] at c'
  have d := pow_le_pow_left₀ (norm_nonneg (Algebra.embeddingsMatrixReindex ℚ ℂ b e).det) (Matrix.det_le
    (abv := NormedField.toAbsoluteValue ℂ) fun i j => (a _ (hb i)).2 (e j).toRingHom) 2
  rw [← c', ← Module.finrank_eq_card_basis b, nsmul_eq_mul] at d
  exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos m1)).trans (by exact_mod_cast d)
theorem w050415 {V : ℕ → Submodule ℚ K} (m : Monotone V) : ∃ k ≤ finrank ℚ K, V (k + 1) ≤ V k := by
  by_contra! h
  have : ∀ k ≤ finrank ℚ K + 1, k ≤ finrank ℚ (V k) := fun k c => by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_not_ge (m k.le_succ) (h k (by omega))))
  exact ((this _ le_rfl).trans (Submodule.finrank_le _)).not_gt (Nat.lt_succ_self _)
theorem w566004 : w164138 := fun d => ⟨(d.factorial + d * d) * 2, fun F K _ _ S H hd e l h => by
  let _ := (IntermediateField.inclusion l).toRingHom.toAlgebra
  refine (Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero F)) (Int.natAbs_dvd_natAbs.2 (discr_dvd_discr K F))).trans ?_
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Set F, ∀ k z, z ∈ T k ↔ IsIntegral ℤ z ∧ ∀ φ : F →+* ℂ, ‖φ z‖ ≤ ((H + 2) ^ k : ℕ) :=
    ⟨fun k => {z | _}, fun _ _ => Iff.rfl⟩
  have m : Monotone fun k => Submodule.span ℚ (T k) := fun i j c => Submodule.span_mono fun z a => (hT _ _).2
    (((hT _ _).1 a).imp_right fun b φ => (b φ).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) c)))
  obtain ⟨k, w456038, w475049⟩ := w050415 m
  have t := (congrArg IntermediateField.toSubalgebra e).trans
    (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun z c => (h z c).1.tower_top.isAlgebraic)
  have a : ∀ z (c : z ∈ Algebra.adjoin ℚ S), ∀ y ∈ Submodule.span ℚ (T k), (⟨z, t.ge c⟩ : F) * y ∈ Submodule.span ℚ (T k) :=
    fun z c => by
      induction c using Algebra.adjoin_induction with
      | mem z c =>
        refine fun y b => Submodule.span_le (p := (Submodule.span ℚ (T k)).comap (LinearMap.mulLeft ℚ _)).2
          (fun y b => w475049 (Submodule.subset_span ((hT _ _).2 ⟨((isIntegral_algebraMap_iff (B := ℂ)).1 (h z c).1).mul
            ((hT _ _).1 b).1, fun φ => ?_⟩))) b
        obtain ⟨s, hs⟩ := w800825 (algebraMap F ℂ) φ
        rw [LinearMap.mulLeft_apply, map_mul, norm_mul, pow_succ', Nat.cast_mul, ← hs]
        exact mul_le_mul (((h z c).2 s).trans (Nat.cast_le.2 (Nat.le_add_right _ _))) (((hT _ _).1 b).2 φ) (norm_nonneg _)
          (Nat.cast_nonneg _)
      | algebraMap q => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (Algebra.smul_def q y)).mp (Submodule.smul_mem _ q b)
      | add x z c c' u v => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (add_mul _ _ y)).mpr (add_mem (u y b) (v y b))
      | mul x z c c' u v => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (mul_assoc _ _ y)).mpr (u _ (v y b))
  refine (w044710 (T := T d) (fun z _ => m (w456038.trans hd) ((congrArg (· ∈ Submodule.span ℚ (T k)) (mul_one z)).mp
    (a z (t.le z.2) 1 (m k.zero_le (Submodule.subset_span ((hT _ _).2 ⟨isIntegral_one, by simp⟩)))))) fun z => (hT _ _).1).trans ?_
  rw [pow_mul, pow_add, pow_mul]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul ((Nat.factorial_le hd).trans (Nat.lt_pow_self (by omega)).le)
    (Nat.pow_le_pow_right (by positivity) hd)) 2⟩

end w581521.w608183.w119390

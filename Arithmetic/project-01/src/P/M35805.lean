import Mathlib
set_option autoImplicit false

noncomputable section
namespace w341306.w478749
open Module NumberField Matrix
variable {n : ℕ} (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (g : GL (Fin n) L)
def G : (Fin n → K) →+ Fin n → L := .mk' (fun φ i => ∑ l, algebraMap K L (φ l) * g.val l i) fun φ ψ => funext fun i => by simp [add_mul, Finset.sum_add_distrib]
def M : Submodule ℤ (Fin n → K) := (Submodule.pi Set.univ fun _ => Subalgebra.toSubmodule (integralClosure ℤ L)).comap (G K g).toIntLinearMap
def Q : (Fin n → K) →+ PiLp 2 fun _ : (L →+* ℂ) × Fin n => ℂ := .mk' (fun φ => WithLp.toLp 2 fun q => q.1 (G K g φ q.2)) fun φ ψ => by ext q; simp
theorem w502884 : Module.Finite ℤ (M K g) ∧ finrank ℤ (M K g) ≤ n * finrank ℚ L ∧ ∀ x : M K g, x ≠ 0 → 1 ≤ ‖Q K g x‖ := by
  let j : M K g →ₗ[ℤ] Fin n → 𝓞 L := (AddMonoidHom.mk' (fun x i => ⟨G K g x i, x.2 i trivial⟩) fun x y => funext fun i => Subtype.ext (congrFun (map_add (G K g) x.1 y.1) i)).toIntLinearMap
  have inj : Function.Injective j := fun x y e => Subtype.ext (funext fun l => (algebraMap K L).injective (congrFun
    (vecMul_injective_iff_isUnit.2 g.isUnit (funext fun i => congrArg Subtype.val (congrFun e i)) : algebraMap K L ∘ x.1 = algebraMap K L ∘ y.1) l))
  refine ⟨.of_injective j inj, (LinearMap.finrank_le_finrank_of_injective inj).trans_eq (by simp [finrank_pi_fintype, RingOfIntegers.rank]), fun x x0 => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((map_ne_zero_iff j inj).2 x0)
  obtain ⟨σ, h⟩ := exists_conjugate_one_le_norm hi
  exact h.trans (PiLp.norm_apply_le (Q K g x) (σ, i))
theorem up (φ : Fin n → K) {B : ℝ} (w858269 : 0 ≤ B) (h : ∀ (ι : L →+* ℂ) i, ‖ι (G K g φ i)‖ ≤ B) : ‖Q K g φ‖ ≤ (finrank ℚ L * n : ℕ) * B := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow]
  refine (Finset.sum_le_card_nsmul _ _ (B ^ 2) fun q _ => pow_le_pow_left₀ (norm_nonneg _) (h q.1 q.2) 2).trans ?_
  rw [Finset.card_univ, Fintype.card_prod, Embeddings.card, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_self_pow two_ne_zero _) (sq_nonneg B)
theorem w270753 {J : Type} (ℓ : J → (Fin n → K) →ₗ[ℚ] ℚ) (h : ∀ φ, (∀ j, ℓ j φ = 0) → φ = 0) : ∃ (γ : GL (Fin n) K) (a : Fin n → J), ∀ φ j, Algebra.trace ℚ K (∑ l, φ l * γ.val l j) = ℓ (a j) φ := by
  obtain ⟨x, hx⟩ : ∃ x : J → Fin n → K, ∀ j φ, Algebra.trace ℚ K (∑ l, φ l * x j l) = ℓ j φ := by
    refine ⟨fun j l => ((Algebra.traceForm ℚ K).toDual (traceForm_nondegenerate ℚ K)).symm (ℓ j ∘ₗ LinearMap.single ℚ (fun _ => K) l), fun j φ => ?_⟩
    conv_rhs => rw [← Finset.univ_sum_single φ]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_comm, ← Algebra.traceForm_apply, LinearMap.BilinForm.apply_toDual_symm_apply]; rfl
  obtain ⟨κ, a, -, sp, li⟩ := exists_linearIndependent' K x
  have top : ⊤ ≤ Submodule.span K (Set.range (x ∘ a)) := sp ▸ (by_contra fun c => by
    obtain ⟨f, w085608, l⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 (mt eq_top_iff.1 c))
    have e : ∀ v, f v = ∑ l, f (fun k => if l = k then 1 else 0) * v l := fun v => (f.pi_apply_eq_sum_univ v).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    have z := h (fun l => f fun k => if l = k then 1 else 0) fun j => by rw [← hx, ← e, l (Submodule.subset_span ⟨j, rfl⟩), map_zero]
    exact w085608 (LinearMap.ext fun v => (e v).trans (Finset.sum_eq_zero fun l _ => mul_eq_zero_of_left (congrFun z l) _)))
  let e := (Pi.basisFun K (Fin n)).indexEquiv (Basis.mk li top)
  obtain ⟨γ, hγ⟩ := (linearIndependent_cols_iff_isUnit (A := of fun l j => x (a (e j)) l)).1 (li.comp e e.injective)
  exact ⟨γ, a ∘ e, fun φ j => by rw [hγ]; exact hx _ φ⟩
theorem v757872 {m : ℕ} (b : Basis (Fin m) ℤ (M K g)) {c : ℝ} (hb : ∀ x j, |(b.repr x j : ℝ)| ≤ c * ‖Q K g x‖) : ∃ γ : GL (Fin n) K, ∀ (φ : Fin n → K) (j : Fin n),
    ((∀ i, IsIntegral ℤ (G K g φ i)) → ∃ t : ℤ, Algebra.trace ℚ K (∑ l, φ l * γ.val l j) = t) ∧ |(Algebra.trace ℚ K (∑ l, φ l * γ.val l j) : ℝ)| ≤ c * ‖Q K g φ‖ := by
  classical
  have : Algebra.IsAlgebraic ℤ L := ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ L).2 (Algebra.IsAlgebraic.isAlgebraic x)⟩
  have mu : ∀ φ, ∃ N ≠ (0 : ℤ), N • φ ∈ M K g := fun φ => (Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image (G K g φ))).imp fun N q =>
    ⟨q.1, fun i _ => (congrArg (IsIntegral ℤ) (congrFun (map_zsmul (G K g) N φ) i)).mpr (q.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
  have w942729 : ∀ x : M K g, x.1 = ∑ j, (b.repr x j : ℚ) • (b j).1 := fun x => by
    conv_lhs => rw [← b.sum_repr x]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Int.cast_smul_eq_zsmul]
  let b' : Basis (Fin m) ℚ (Fin n → K) := .mk ((LinearIndependent.iff_fractionRing ℤ ℚ).1 (b.linearIndependent.map' (M K g).subtype (M K g).ker_subtype)) fun φ _ => by
    obtain ⟨N, w314287, q⟩ := mu φ
    refine (Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 w314287 : (N : ℚ) ≠ 0)).1 ?_
    rw [Int.cast_smul_eq_zsmul, show N • φ = _ from w942729 ⟨_, q⟩]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have co : ∀ (x : M K g) j, b'.coord j x.1 = b.repr x j := fun x j => by
    rw [w942729 x, Finset.sum_congr rfl fun k _ => congrArg _ (show (b k).1 = b' k from (Basis.mk_apply (v := (M K g).subtype ∘ b) _ _ k).symm)]
    exact congrFun (b'.repr_sum_self _) j
  obtain ⟨γ, a, h⟩ := w270753 K b'.coord fun φ => b'.forall_coord_eq_zero_iff.1
  refine ⟨γ, fun φ j => ?_⟩
  rw [h]
  refine ⟨fun i => ⟨_, co ⟨φ, fun k _ => i k⟩ _⟩, ?_⟩
  obtain ⟨N, w314287, q⟩ := mu φ
  have u := hb ⟨_, q⟩ (a j)
  have v := congrArg (Rat.cast : ℚ → ℝ) (co ⟨_, q⟩ (a j))
  rw [Rat.cast_intCast, map_zsmul, zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast] at v
  rw [← v, map_zsmul, norm_zsmul ℝ, abs_mul, Real.norm_eq_abs, mul_left_comm] at u
  exact le_of_mul_le_mul_left u (abs_pos.2 (Int.cast_ne_zero.2 w314287))
theorem fin {r : ℕ} (c : ℕ → ℝ) (l : finrank ℚ L ≤ r) (b : Basis (Fin (finrank ℤ (M K g))) ℤ (M K g)) (hb : ∀ x j, |(b.repr x j : ℝ)| ≤ c (finrank ℤ (M K g)) * ‖Q K g x‖) :
    ∃ γ : GL (Fin n) K, ∀ (φ : Fin n → K) (j : Fin n), ((∀ i, IsIntegral ℤ (G K g φ i)) → ∃ t : ℤ, Algebra.trace ℚ K (∑ l, φ l * γ.val l j) = t) ∧
      ∀ B : ℝ, (∀ (ι : L →+* ℂ) i, ‖ι (G K g φ i)‖ ≤ B) → |(Algebra.trace ℚ K (∑ l, φ l * γ.val l j) : ℝ)| ≤ ((∑ m ∈ Finset.range (n * r + 1), ⌈c m⌉₊) * (r * n) : ℕ) * B := by
  obtain ⟨γ, h⟩ := v757872 K g b hb
  refine ⟨γ, fun φ j => ⟨(h φ j).1, fun B k => (h φ j).2.trans ?_⟩⟩
  have w858269 : 0 ≤ B := (norm_nonneg _).trans (k (Classical.arbitrary _) j)
  rw [Nat.cast_mul, mul_assoc]
  exact mul_le_mul ((Nat.le_ceil _).trans (Nat.cast_le.2 (Finset.single_le_sum (f := fun m => ⌈c m⌉₊) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le ((w502884 K g).2.1.trans (Nat.mul_le_mul_left n l)))))))
    ((up K g φ w858269 k).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.mul_le_mul_right n l)) w858269)) (norm_nonneg _) (Nat.cast_nonneg _)
end w341306.w478749

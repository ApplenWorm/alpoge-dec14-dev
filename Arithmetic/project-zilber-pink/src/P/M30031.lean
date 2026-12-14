import P.M22063
import P.M88342

set_option autoImplicit false
noncomputable section
namespace w581521.w248003.B
open Matrix NumberField Module L w608183.w123324
open w692049 (w793557 w277309 w962158 v080436)
open E (w870640 w767836 v734540 w722121)
open w209888 hiding v921748 v893965 w565168
open w608183 (Val w779333 v921748 w972854)
open w926680 (w871141)
open Filter Topology
variable {n l : ℕ} [Fact l.Prime]
theorem v356603 {f : ℕ → ℚ_[l]} {x : ℚ_[l]} (h : ∀ j, ‖x - f j‖ ≤ ‖(l : ℚ_[l])‖ ^ j) : Tendsto f atTop (𝓝 x) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => (norm_sub_rev _ _).trans_le (h j))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one))
theorem v379739 {T : ℕ → w427199 n ℚ_[l]} {X} (h : ∀ j, w732326 (‖(l : ℚ_[l])‖ ^ j) (X - T j)) : Tendsto T atTop (𝓝 X) :=
  tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => v356603 fun j => h j a b
theorem w504888 {T : ℕ → w427199 n ℚ_[l]} (h : ∀ i j, i ≤ j → w732326 (‖(l : ℚ_[l])‖ ^ i) (T i - T j)) : ∃ W, ∀ i, w732326 (‖(l : ℚ_[l])‖ ^ i) (W - T i) := by
  choose W t using fun a b => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun i => T i a b) _ 1 Padic.norm_p_lt_one
    fun i => by rw [dist_eq_norm, one_mul]; exact h i _ i.le_succ a b)
  exact ⟨W, fun i a b => le_of_tendsto ((t a b).sub_const _).norm (eventually_atTop.2 ⟨i, fun j e => (norm_sub_rev _ _).trans_le (h i j e a b)⟩)⟩
theorem w665164 : w413910 := fun D C k y R σ p v r₀ γ c E e x w 𝔱 δ₀ δ w042049 mk w265582 l _ o => by
  have co := (Nat.coprime_primes Fact.out v.hp.1).2 o
  have lv : ∀ j, v080436 p (3 * l ^ j) := fun j => ⟨mul_pos three_pos (pow_pos (Fact.out : l.Prime).pos j), dvd_mul_right _ _,
    ((Nat.coprime_primes Nat.prime_three v.hp.1).2 w042049.ne).mul_left (co.pow_left j)⟩
  have w110838 : ∀ j, ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ ≤ ‖(l : ℚ_[l])‖ ^ j := fun j => (w709720 (dvd_mul_left _ _)).trans_eq (by simp)
  let φ : w427199 D.n ℤ →+* w427199 D.n ℚ_[l] := (Rat.castHom _).mapMatrix.comp (Int.castRingHom ℚ).mapMatrix
  have bi : ∀ A, w779333 (w972854 l) 1 (φ A) := fun A i j => (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
  have cg : ∀ M M', v080436 p M → v080436 p M' → M ∣ M' → w779333 (w972854 l) ‖(M : ℚ_[l])‖ (φ (w M).1 - φ (w M').1) := fun M M' a b d =>
    (w545402 a.1).1 ((w265582.w555095 M a).2 M' b d) l
  have c1 := fun i j (h : i ≤ j) => w867180 (cg _ _ (lv i) (lv j) (mul_dvd_mul_left 3 (pow_dvd_pow l h))) (w110838 i)
  obtain ⟨W, hW⟩ := w504888 c1
  obtain ⟨W', hW'⟩ := w504888 (T := fun j => φ (w (3 * l ^ j))⁻¹.1) fun i j h => by
    have := ((bi (w (3 * l ^ i))⁻¹.1).mul (w612345 (c1 i j h)) one_pos.le (by positivity)).mul (bi (w (3 * l ^ j))⁻¹.1) (by positivity) one_pos.le
    rwa [one_mul, mul_one, neg_sub, mul_sub, sub_mul, mul_assoc, ← map_mul, ← map_mul φ _ (w _).1, Units.mul_inv, Units.inv_mul, map_one,
      mul_one, one_mul] at this
  have a := v379739 hW
  have g : Tendsto (fun j => φ (γ (3 * l ^ j))) atTop (𝓝 (R.ϱ l σ)) := v379739 fun j => w867180 (v := w972854 l) ((R.lim σ γ mk l).2 _ (lv j).1) (w110838 j)
  have i : W * W' = 1 := tendsto_nhds_unique (a.mul (v379739 hW')) (tendsto_const_nhds.congr fun j => by rw [← map_mul, Units.mul_inv, map_one])
  have b : ∀ {W : w427199 D.n ℚ_[l]} {A}, w732326 (‖(l : ℚ_[l])‖ ^ 0) (W - φ A) → w732326 1 W := fun {W A} h =>
    sub_add_cancel W (φ A) ▸ w779333.add (v := w972854 l) h (bi A)
  have q := fun j => w306240.1 (w645347 ((w257436 three_pos dvd_rfl).1 ⟨_, (w265582.w555095 _ (lv j)).1, rfl⟩).1 l)
  have mv : ∀ {T : ℕ → w427199 D.n ℚ_[l]} {X} (z : w295602 D.n ℚ_[l]), Tendsto T atTop (𝓝 X) → Tendsto (fun j => T j *ᵥ z) atTop (𝓝 (X *ᵥ z)) :=
    fun z h => ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp h
  refine ⟨W, fun M m => ?_, ⟨⟨.of_mul_eq_one _ i, fun z => tendsto_nhds_unique (a.mul_const _) (((((w447472 D.L ℚ_[l]).continuous_of_finiteDimensional.tendsto
    _).comp (mv z a)).mul a).congr fun j => ((q j).1 z).symm)⟩, b (hW 0), inv_eq_right_inv i ▸ b (hW' 0)⟩, fun ω h => tendsto_nhds_unique
      (a.mul_const _) ((a.const_mul _).congr fun j => (q j).2 _ (w639645 (Rat.castHom ℚ_[l]) h)), sub_eq_zero.1 (tendsto_nhds_unique
        ((a.mul_const _).sub ((g.pow _).mul a)) (v379739 fun j => ?_)), fun z h => w608183.w977758.w837870 (K := ℚ_[l]) (P := ((R.ϱ l σ).mulVecLin ∘ₗ
          W.mulVecLin).eqLocus W.mulVecLin) (fun z h => ?_) (Submodule.subset_span ⟨z, h, rfl⟩)⟩
  · have u := lv (M.factorization l)
    have u' : v080436 p (3 * l ^ M.factorization l * M) := ⟨mul_pos u.1 m.1, m.2.1.mul_left _, u.2.2.mul_left m.2.2⟩
    have s : ‖(l : ℚ_[l])‖ ^ M.factorization l = ‖(M : ℚ_[l])‖ := by rw [w873033 m.1, Padic.norm_p, inv_pow]
    have := (w779333.add (v := w972854 l) (s ▸ hW _) (w867180 (cg _ _ u u' (dvd_mul_right _ _)) ((w110838 _).trans_eq s))).add
      (w612345 (cg _ _ m u' (dvd_mul_left _ _)))
    rwa [sub_add_sub_cancel, neg_sub, sub_add_sub_cancel] at this
  · obtain ⟨s, A, h⟩ := w265582.frob.2.2.2.2.2.2.2 _ (lv j)
    have := w612345 (w867180 (w447223 ⟨s, A, (congrArg _ (add_sub_cancel_right _ 1)).trans h⟩ co) (w110838 j))
    rw [w229601, add_sub_cancel_right, ← RingHom.mapMatrix_apply, map_sub, map_mul, map_pow] at this
    rw [zero_sub, ← map_pow φ, ← map_mul φ]
    exact this
  · refine (mulVec_mulVec _ _ _).trans (sub_eq_zero.1 (tendsto_nhds_unique ((mv _ (g.mul a)).sub (mv _ a))
      (tendsto_pi_nhds.2 fun s => v356603 fun j => le_trans (le_of_eq ?_) ((w608183.w977758.v253188 (w265582.fix _ (lv j) z h s)).trans (w110838 j)))))
    rw [Pi.zero_apply, zero_sub, norm_neg, ← map_mul, mulVec_mulVec]
    simp [φ, mulVec, dotProduct, w608183.w977758.w011396]
end w581521.w248003.B

import P.M64320
import P.M26085

set_option autoImplicit false
noncomputable section
namespace w399838.w891328.w549941
open w581521
open v568754 (w403676)
open w964983 (v930430 v276258 w731612 w388141)
open w964983.P (w893910 w963817 w099627 w733844 w350410)

section
variable {D : w063846} {w : ℕ} {f : w295602 D.n ℝ → ℂ} {y : w295602 D.n ℝ} {γ δ : w473129 D.n} (cn : w731612)
include cn
theorem w183191 (h : w323984 D.L D.y₀ γ) (hy : y ∈ D.X) : v276258 D δ w f (v089970 γ y) = D.w825404 (v930430 D γ) y ^ w * v276258 D (δ * γ) w f y := by
  rw [v276258, v276258, w963817, w099627, (w733844 cn h hy).2.1, mul_pow, ← mul_div_assoc, mul_comm (D.w825404 (v930430 D γ) y ^ w),
    mul_div_mul_right _ _ (pow_ne_zero _ (w733844 cn h hy).1)]
theorem w476704 {Γ : Subgroup (w473129 D.n)} (l : w403676 D Γ w f) (m : δ ∈ Γ) (d : w323984 D.L D.y₀ δ) (h : w323984 D.L D.y₀ γ) (hy : y ∈ D.X) :
    v276258 D (δ * γ) w f y = v276258 D γ w f y := by
  rw [v276258, v276258, w963817, w099627, (w733844 cn h hy).2.1, mul_pow, l δ m _ (w893910 h hy),
    mul_div_mul_left _ _ (pow_ne_zero _ (w733844 cn d (w893910 h hy)).1)]
end

theorem v814383 {A : Type} (Y : Set A) (S : (A → ℂ) → Prop) (d : ℕ)
    (h : ∀ n (f : A → Fin n → ℂ), (∀ i, S (f · i)) → (LinearIndependent ℂ fun i (y : Y) => f y i) → n ≤ d) :
    ∃ m ≤ d, ∃ f : A → Fin m → ℂ, (∀ i, S (f · i)) ∧ ∀ φ, S φ → ∃ c : Fin m → ℂ, ∀ y ∈ Y, φ y = ∑ i, c i * f y i := by
  classical
  let T : ℕ → Prop := fun n => ∃ f : A → Fin n → ℂ, (∀ i, S (f · i)) ∧ LinearIndependent ℂ fun i (y : Y) => f y i
  obtain ⟨f, a, b⟩ : T (Nat.findGreatest T d) := Nat.findGreatest_spec d.zero_le ⟨fun _ => Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  refine ⟨_, Nat.findGreatest_le d, f, a, fun φ p => ?_⟩
  have m : (fun y : Y => φ y) ∈ Submodule.span ℂ (Set.range fun i (y : Y) => f y i) := by
    by_contra n
    have t : T (Nat.findGreatest T d + 1) := ⟨fun y => Fin.cons (φ y) (f y), fun i => Fin.cases p a i, by
      convert linearIndependent_finCons.2 ⟨b, n⟩ using 1
      funext i
      refine Fin.cases rfl (fun _ => rfl) i⟩
    obtain ⟨f', a', b'⟩ := id t
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h _ f' a' b') t
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
  exact ⟨c, fun y hy => (congrFun e ⟨y, hy⟩).symm.trans (by simp)⟩

theorem w264970 (cn : w731612) (w537118 : w388141) (lv : F.w249175) : w500266 := fun D M w d Γ le _ w899098 dim sep => by
  have w109143 : ∀ g : D.w499190 M, w323984 D.L D.y₀ g.1 := fun g => (((lv D M).1 g.1).1 g.2).1
  obtain ⟨m, w457948, f, a, b⟩ := v814383 D.X (fun φ => φ ∈ D.w414667 ∧ w403676 D Γ w φ) d fun n f a b => dim n f (fun i =>
    let ⟨⟨p, B, c, q⟩, l⟩ := a i
    ⟨⟨p, B, c, fun y hy => q y hy.1⟩, fun γ hγ _ y hy => l γ hγ y hy.1⟩) b
  let H := Γ.subgroupOf (D.w499190 M)
  let φ : D.w499190 M ⧸ H ≃ Fin (Γ.relIndex (D.w499190 M)) := Nat.equivFinOfCardPos w899098
  let U : D.w499190 M → w295602 D.n ℝ → Fin m → ℂ := fun g y i => v276258 D g⁻¹.1 w (f · i) y
  have u1 : ∀ g g' : D.w499190 M, ∀ y ∈ D.X, U g y = U g' y ↔ (g : D.w499190 M ⧸ H) = g' := fun g g' y hy => by
    rw [QuotientGroup.eq]
    refine ⟨fun e => by_contra fun n => ?_, fun e => funext fun i => ?_⟩
    · obtain ⟨ψ, p1, p2, w042049, w182631⟩ := sep _ (w893910 (w109143 g'⁻¹) hy)
      obtain ⟨c, q⟩ := b ψ ⟨p1, p2⟩
      have s : ∀ x : D.w499190 M, v276258 D x⁻¹.1 w ψ y = ∑ i, c i * U x y i := fun x => by
        simp only [U, v276258, q _ (w893910 (w109143 x⁻¹) hy), Finset.sum_div, mul_div_assoc]
      have z := w182631 _ (g⁻¹ * g').2 n
      rw [← w963817, ← Subgroup.coe_mul, mul_inv_cancel_right] at z
      have r := s g
      rw [e, ← s g', v276258, z, zero_div] at r
      exact div_ne_zero w042049 (pow_ne_zero _ (w733844 cn (w109143 g'⁻¹) hy).1) r.symm
    · have := w476704 cn (a i).2 (δ := (g⁻¹ * g').1) e (w109143 _) (w109143 g'⁻¹) hy
      rwa [← Subgroup.coe_mul, mul_inv_cancel_right] at this
  let u : w295602 D.n ℝ → Fin (Γ.relIndex (D.w499190 M)) → Fin m → ℂ := fun y q => U (φ.symm q).out y
  have inj : ∀ y ∈ D.X, Function.Injective (u y) := fun y hy q q' e => φ.symm.injective (by
    have := (u1 _ _ y hy).1 e
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this)
  have mv : ∀ (γ : D.w499190 M) q, w737117 D w u γ.1 q (φ (γ⁻¹ • φ.symm q)) := fun γ q y hy => by
    have e : U (γ⁻¹ * (φ.symm q).out) y = u y (φ (γ⁻¹ • φ.symm q)) := (u1 _ _ y hy).2 (by
      rw [QuotientGroup.out_eq', Equiv.symm_apply_apply]
      exact MulAction.Quotient.mk_smul_out H γ⁻¹ _)
    rw [← e]
    funext i
    have := w183191 cn (w := w) (f := (f · i)) (δ := (φ.symm q).out⁻¹.1) (w109143 γ) hy
    rw [← Subgroup.coe_mul, show (φ.symm q).out⁻¹ * γ = (γ⁻¹ * (φ.symm q).out)⁻¹ by rw [mul_inv_rev, inv_inv]] at this
    exact this
  have w097175 : ∀ γ : D.w499190 M, w737117 D w u γ.1 (φ (1 : D.w499190 M)) (φ (γ⁻¹ : D.w499190 M)) := fun γ => by
    have := mv γ (φ (1 : D.w499190 M))
    rwa [Equiv.symm_apply_apply, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this
  refine ⟨m, w457948, u, φ (1 : D.w499190 M), ⟨fun q i => ((w537118 D).2.2 _ w _ (w109143 _)).1 (a i).1, fun γ hγ =>
    ⟨(φ.symm.trans (MulAction.toPerm (⟨γ, hγ⟩ : D.w499190 M)⁻¹)).trans φ, mv ⟨γ, hγ⟩⟩⟩, inj, le, fun γ hγ => ⟨fun p => ?_, fun p => ?_⟩,
    fun q => ⟨_, (φ.symm q).out⁻¹.2, ?_⟩⟩
  · have := w097175 ⟨γ, hγ⟩
    rwa [show (((⟨γ, hγ⟩ : D.w499190 M)⁻¹ : D.w499190 M) : D.w499190 M ⧸ H) = (1 : D.w499190 M) from QuotientGroup.eq.2 (by rw [inv_inv, mul_one]; exact p)] at this
  · have e := smul_right_injective _ (pow_ne_zero w (w733844 cn (w109143 ⟨γ, hγ⟩) w350410).1) ((w097175 ⟨γ, hγ⟩ _ w350410).symm.trans (p _ w350410))
    have := QuotientGroup.eq.1 (φ.injective (inj _ w350410 e))
    rwa [inv_inv, mul_one] at this
  · have := w097175 (φ.symm q).out⁻¹
    rwa [inv_inv, QuotientGroup.out_eq', Equiv.apply_symm_apply] at this

end w399838.w891328.w549941

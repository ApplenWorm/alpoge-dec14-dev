import P.M11720
import P.M33808
import P.M70550
import P.M00233

set_option autoImplicit false
noncomputable section
namespace w581521.w964983.G.I
open Matrix w581521.L w581521.w926680 w581521.w926680.U Filter Topology
open W (w997872 w225675 v699051)
open NormedSpace (exp)
open N.w931005 (w374330 v401834 w790841)
open scoped N.w931005
open H (v990159 w820551 w206181)
open P (w733844 w893910 w350410)
open w632733.K (w186267 w638585 w793679 w249380 w951748 w414554)
variable {D : w063846} {M k : ℕ}
theorem v072991 (w925231 : w006228) (ir : D.w346320 D.X) (M0 : 0 < M) (w654583 : 3 ∣ M) (k : ℕ) : ∃ (r : ℕ) (z : w295602 D.n ℝ → Fin r → ℂ),
    LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.w387038 M k) z := by
  obtain ⟨μ, a, -, hs, hi⟩ := exists_linearIndependent' ℂ fun (f : {f // D.w387038 M k f}) (y : D.X) => f.1 y
  obtain ⟨r, θ, _, B⟩ := w925231 D M M0 w654583
  obtain ⟨_ | j, w271445, hj⟩ := B.full
  · cases w271445
  have : Finite μ := (isEmpty_or_nonempty μ).elim (fun _ => inferInstance) fun ⟨i₀⟩ => by
    choose Q w413276 w565278 using fun i => (hj k _).1 (add_one_mul j k ▸ w186267 (w638585 (a i₀).2 j) (a i).2)
    refine LinearIndependent.finite (R := ℂ) (f := fun i => (⟨Q i, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 (w413276 i).totalDegree_le⟩ :
      MvPolynomial.restrictTotalDegree (Fin r) ℂ k)) (linearIndependent_iff'.2 fun s g e => linearIndependent_iff'.1 hi s g ?_)
    refine (ir _ _ (a i₀).2.1.1 (w249380 s fun i _ => w793679 (g i) (a i).2).1.1 fun y m => ?_).elim (fun z => absurd
      (funext fun y : D.X => z y.1 y.2) (hi.ne_zero i₀)) fun z => funext fun y => (Finset.sum_apply _ _ _).trans (z y.1 y.2)
    have := congrArg (fun P => MvPolynomial.eval (θ y) P.1) e
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, map_sum, MvPolynomial.smul_eval, ← w565278 _ y m, mul_left_comm (g _),
      ← Finset.mul_sum, ZeroMemClass.coe_zero, map_zero] at this
    exact mul_eq_zero.2 ((mul_eq_zero.1 this).imp_left eq_zero_of_pow_eq_zero)
  let e := (Finite.equivFin μ).symm
  refine ⟨_, fun y i => (a (e i)).1 y, hi.comp e e.injective, fun i => (a _).2, fun f m => ?_⟩
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (e.surjective.range_comp _ ▸ hs.ge (Submodule.subset_span ⟨⟨f, m⟩, rfl⟩))
  exact ⟨b, fun y q => (congrFun hb ⟨y, q⟩).symm.trans (Finset.sum_apply _ _ _)⟩

theorem w701320 (w925231 : w006228) (w924829 : F.w311857) (w130284 : v783488.w832119) (w857745 : w569026.w260610) (nu : w181703) (w652651 : w047011) (w145921 : w905967) (w036286 : w767859) (up : w944365) (w571971 : w450513) :
    w926680.w412839 := fun n => by
  obtain ⟨c₂, k, w450000, w070244⟩ := w356599 w857745 nu w652651 w036286 (P.w071435 v990159 w130284) n
  obtain ⟨c₁, w145921⟩ := (w145921 n).choose_spec 1 n
  refine ⟨(1 + c₁ * c₂) * n ^ 2 + k, fun D X l sp dX M M0 w654583 => ?_⟩
  obtain ⟨𝒯, -, w145921⟩ := w145921 D X l sp dX l
  obtain ⟨Φ, w070244⟩ := w070244 D l sp
  obtain ⟨M', hM⟩ : ∃ M', M' = M * ((X + 2) ^ c₁) ^ c₂ := ⟨_, rfl⟩
  have w064955 : 0 < M' := hM ▸ by positivity
  have M2 : M ∣ M' := ⟨_, hM⟩
  obtain ⟨r, z, w174531, w617143, w020316⟩ := v072991 (D := D) w925231 ((Set.sep_eq_self_iff_mem_true.2 fun _ _ => w889875 : D.v460018 ⊤ D.y₀ = D.X) ▸
    (w924829 D ⊤ _ ⟨w350410, fun _ _ _ _ => trivial, fun _ _ => w889875⟩).2.2.2.2.2.2.2.1) w064955 (w654583.trans M2) k
  choose A hA using fun (γ : D.w499190 3) i => w020316 _ (((P.w042690 v990159 w130284 w229411 D).2.2 γ k _ (w206181 γ.2)).2.1 _ (w617143 i))
  have w271445 := fun (γ : D.w499190 3) y (m : y ∈ D.X) => pow_ne_zero k (w733844 v990159 (w206181 γ.2) m).1
  replace hA : ∀ γ : D.w499190 3, ∀ y ∈ D.X, z (v089970 γ.1 y) = D.w825404 (v930430 D γ) y ^ k • of (A γ) *ᵥ z y := fun γ y m => funext fun i =>
    ((div_eq_iff (w271445 γ y m)).1 (hA γ i y m)).trans (mul_comm _ _)
  have un : ∀ (γ : D.w499190 3) (B : w427199 r ℂ), (∀ y ∈ D.X, z (v089970 γ.1 y) = D.w825404 (v930430 D γ) y ^ k • B *ᵥ z y) → of (A γ) = B :=
    fun γ B h => Matrix.ext fun i => Fintype.linearIndependent_iffₛ.1 w174531 _ _ (funext fun y => by
      rw [Finset.sum_apply, Finset.sum_apply]
      exact congrFun (smul_right_injective _ (w271445 γ y.1 y.2) ((hA γ y.1 y.2).symm.trans (h y.1 y.2))) i)
  have u1 : ∀ γ : D.w499190 3, γ.1 ∈ D.w499190 M' → of (A γ) = 1 := fun γ a => un γ 1 fun y m => by
    rw [one_mulVec]
    exact funext fun i => (w617143 i).2 γ a y m
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.w499190 3 →* (w427199 r ℂ)ˣ, ∀ γ, (ψ γ).1 = of (A γ) := ⟨MonoidHom.toHomUnits ⟨⟨fun γ => of (A γ), u1 1 (one_mem _)⟩,
    fun γ δ => un _ _ fun y m => by
      rw [Subgroup.coe_mul, ← Y.w240270, hA γ _ (w893910 (w206181 δ.2) m), hA δ y m, B.w029762, (w733844 v990159 (w206181 δ.2) m).2.1, mul_pow,
        mulVec_smul, smul_smul, mulVec_mulVec]⟩, fun _ => rfl⟩
  have : NeZero M' := ⟨w064955.ne'⟩
  have v2 := Subgroup.index_dvd_of_le (H := ((GeneralLinearGroup.map (Int.castRingHom (ZMod M'))).comp (D.w499190 3).subtype).ker)
    (K := ψ.ker) fun γ a => Units.ext ((hψ γ).trans (u1 γ (Subgroup.subset_closure ⟨w206181 γ.2, fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun ((Matrix.map_one _ Int.cast_zero Int.cast_one).trans
        (congrArg Units.val a).symm) i) j)⟩)))
  rw [Subgroup.index_ker, Subgroup.index_ker] at v2
  have := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' v2)
  have := Fintype.ofFinite ψ.range
  replace v2 := Nat.card_eq_fintype_card.ge.trans ((Nat.le_of_dvd Nat.card_pos v2).trans ((Nat.card_le_card_of_injective
    (β := Fin D.n → Fin D.n → ZMod M') (fun g => g.1.1) fun _ _ h => Subtype.ext (Units.ext h)).trans_eq
      (show _ = M' ^ D.n ^ 2 by simp [← pow_mul, sq])))
  obtain ⟨s, C₃, w571971⟩ := w571971 r ψ.range (fun g => g.1.1) fun g => ((isUnit_iff_isUnit_det _).1 g.1.isUnit).ne_zero
  refine ⟨Fintype.card ψ.range * k, _, by positivity, ?_, fun y i => ∏ g : ψ.range, (s.equivFin.symm i).1 ⬝ᵥ g.1.1 *ᵥ z y,
    fun i => w414554 ⟨?_, fun δ a y m => ?_⟩ w654583, fun j f hf => ?_⟩
  · rw [pow_add, pow_mul, pow_add, pow_one, pow_mul]
    refine Nat.mul_le_mul (v2.trans ((Nat.pow_le_pow_right w064955 (Nat.pow_le_pow_left l 2)).trans (Nat.pow_le_pow_left ?_ _)))
      (k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) k))
    rw [hM]
    gcongr <;> omega
  · simp only [dotProduct_mulVec]
    exact (w951748 _ fun g _ => w249380 _ fun i _ => w793679 _ (w617143 i)).1
  · simp only [hA ⟨δ, a⟩ y m, mulVec_smul, dotProduct_smul, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, mulVec_mulVec, ← hψ]
    rw [← pow_mul, mul_comm k]
    exact congrArg _ (Equiv.prod_comp (.mulRight ⟨_, ⟨δ, a⟩, rfl⟩) fun g : ψ.range => (s.equivFin.symm i).1 ⬝ᵥ g.1.1 *ᵥ z y)
  have w246440 : ∀ v : w295602 r ℂ, ∃ C : ℝ, ∀ b : w295602 r ℂ, (∀ u ∈ D.X, ‖b ⬝ᵥ z u‖ ≤ ∑ T ∈ 𝒯, |Φ T u|) → ‖b ⬝ᵥ v‖ ≤ C := fun v => by
    induction (span_flip_eq_top_iff_linearIndependent.2 w174531).ge (Submodule.mem_top (x := v)) using Submodule.span_induction with
    | mem _ a => exact a.elim fun u e => e ▸ ⟨_, fun b h => h u.1 u.2⟩
    | zero => exact ⟨0, fun b _ => by simp⟩
    | add _ _ _ _ a a' => exact a.elim fun _ a => a'.elim fun _ a' => ⟨_, fun b h =>
        dotProduct_add b _ _ ▸ norm_add_le_of_le (a b h) (a' b h)⟩
    | smul c _ _ a => exact a.elim fun C a => ⟨‖c‖ * C, fun b h => by
        rw [dotProduct_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (a b h) (norm_nonneg _)⟩
  choose C₁ w246440 using w246440
  choose C₂ up using fun T => up D T M _ f M0 hf
  refine ⟨(∑ T ∈ 𝒯, |C₂ T|) * ((2 * ∑ i, |C₁ (Pi.single i 1)|) ^ Fintype.card ψ.range * (|C₃| * s.card)) ^ j, fun y m => ?_⟩
  obtain ⟨T, tm, -, t1, x, h, S⟩ := w145921 y m
  obtain ⟨E, w926895, E2, w209888⟩ := w070244 T M' y x h S (w654583.trans M2) (hM ▸ (Nat.pow_le_pow_left t1 _).trans (Nat.le_mul_of_pos_left _ M0))
  obtain ⟨b, hb⟩ := w020316 E w926895
  have w575353 : 0 ≤ w926680.w687699 D y x := div_nonneg (mul_pos (w820551 m) (w820551 S.pt.2.1.1)).le (sq_nonneg _)
  have w962180 : ∀ k f, w225675 D k f y * √(w926680.w687699 D y x ^ k) = ‖f y‖ * √(v376252 D y * w926680.w687699 D y x) ^ k := fun k f => by
    have := (w820551 m).le
    rw [w225675, mul_assoc, ← Real.sqrt_mul (by positivity), ← mul_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_pow_comm (by positivity)]
  have w456038 := (up T y x h S).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun T => |C₂ T|) (fun _ _ => abs_nonneg _) tm))
  have w475049 : ‖E y‖ ≤ (∑ i, |C₁ (Pi.single i 1)|) * ‖z y‖ := by
    rw [hb y m, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (le_trans ?_ (le_abs_self _)) (norm_le_pi_norm _ i)
    exact dotProduct_single_one b i ▸ w246440 _ b fun u a => hb u a ▸ (w209888 u a).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun T => |Φ T u|) (fun _ _ => abs_nonneg _) tm))
  have w303567 := (w571971 (z y)).trans (mul_le_mul (le_abs_self _) (s.sum_le_card_nsmul _
    ‖fun i => ∏ g : ψ.range, (s.equivFin.symm i).1 ⬝ᵥ g.1.1 *ᵥ z y‖ fun b a => (norm_le_pi_norm _ (s.equivFin ⟨b, a⟩)).trans_eq' (by
      simp only [Equiv.symm_apply_apply])) (by positivity) (abs_nonneg _))
  rw [w962180] at w456038 E2
  replace E2 := one_le_pow₀ (n := Fintype.card ψ.range * j) (E2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right w475049 (by positivity)) zero_le_two))
  rw [mul_assoc, ← mul_pow, mul_assoc, mul_assoc, ← nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul w456038 (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left w303567 (by positivity)) j) (by positivity)
    (by positivity))
  exact (le_mul_of_one_le_right (norm_nonneg _) E2).trans_eq (by ring)

end w581521.w964983.G.I

import P.M89841
import P.M86607
import P.M37438
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w678882
open MvPowerSeries IsLocalRing
theorem w202782 (w603763 : w300258) (cp : w942839) (wt : w460388) : w527651 := fun _ => ⟨1, one_pos, fun p e _ _ => by
  have hp := e.v.hp.1
  obtain ⟨-, w518100, -, w271016, -⟩ := wt.2 p e
  obtain ⟨⟨φ₁, w857491, -⟩, w384715, pS, -, uS, w766565, -⟩ := w603763 p 1 e.W e.w836620 hp w518100 w271016
  obtain ⟨O, _, ι, φ, w770264, w547643, cm, ⟨τ, hτ⟩, d1, d2, un⟩ := cp p _ φ₁ (X 0) hp pS.1 (w384715 _ w857491)
  let π : w413510 1 e.W →+* PowerSeries (ResidueField e.W) :=
    (renameEquiv _ finOneEquiv).toRingEquiv.toRingHom.comp (MvPowerSeries.map (residue e.W))
  have πX : π (X 0) = PowerSeries.X := (congrArg _ (map_X _ _)).trans (rename_X _ _)
  have πs : Function.Surjective π := (renameEquiv _ finOneEquiv).surjective.comp fun F => by
    choose c h using fun m => residue_surjective (coeff m F)
    exact ⟨c, MvPowerSeries.ext h⟩
  have w328418 : ∀ s, π s = 0 ↔ (p : w413510 1 e.W) ∣ s := fun s => ⟨fun h => map_natCast (C (σ := Fin 1) (R := e.W)) p ▸ w315291 fun m =>
    (w180904 wt _).1 ((residue_eq_zero_iff _).1 (congrArg (coeff m) ((map_eq_zero_iff _ (renameEquiv _ finOneEquiv).injective).1 h))),
    fun ⟨c, h⟩ => by
      rw [h, map_mul, map_natCast, ← map_natCast (PowerSeries.C.comp (residue e.W)), RingHom.comp_apply,
        (residue_eq_zero_iff _).2 ((w180904 wt _).2 dvd_rfl), map_zero, zero_mul]⟩
  let κ := HahnSeries.ofPowerSeries ℤ (ResidueField e.W)
  have p0 : (p : LaurentSeries (ResidueField e.W)) = 0 := by
    rw [← map_natCast (κ.comp π), RingHom.comp_apply, (w328418 _).2 dvd_rfl, map_zero]
  have x0 : κ PowerSeries.X ≠ 0 := (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 PowerSeries.X_ne_zero
  obtain ⟨ρ, hρ, -⟩ := un (LaurentSeries _) (κ.comp π) (by rw [p0, Ideal.span_singleton_zero]; infer_instance)
    (by rw [RingHom.comp_apply, πX]; exact x0.isUnit)
  have w677902 : ∀ s, ρ (ι s) = κ (π s) := RingHom.congr_fun hρ
  have w980315 : ρ τ = κ PowerSeries.X := by rw [hτ, w677902, πX]
  have w873201 : ∀ y, (p : O) ∣ y → ρ y = 0 := fun _ ⟨c, h⟩ => by rw [h, map_mul, map_natCast, p0, zero_mul]
  have st : v795985 p ι := fun s h => (w328418 s).1 (HahnSeries.ofPowerSeries_injective (((w677902 s).symm.trans (w873201 _ h)).trans (map_zero κ).symm))
  have w898706 : ∀ y, ρ y = 0 → (p : O) ∣ y := fun y h => by
    obtain ⟨a, k, q⟩ := d1 y
    have := w873201 _ q
    rw [map_sub, map_mul, h, mul_zero, zero_sub, neg_eq_zero, w677902, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective, w328418] at this
    rwa [dvd_sub_left (by simpa only [map_natCast] using map_dvd ι this), ← hτ, (τ.isUnit.pow k).dvd_mul_left] at q
  have sj : Function.Surjective ρ := fun x => by
    obtain ⟨j, f, q⟩ := IsLocalization.Away.surj (PowerSeries.X : PowerSeries (ResidueField e.W)) x
    obtain ⟨s, rfl⟩ := πs f
    refine ⟨ι s * τ⁻¹.1 ^ j, mul_right_cancel₀ (pow_ne_zero j x0) (Eq.trans ?_ q.symm)⟩
    rw [← w980315, ← map_pow, ← map_mul, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one, w677902]; rfl
  choose θ hθ using fun d : ℕ => ((w603763 p 1 _ φ₁ hp pS (w384715 _ w857491)).2.2.2.2.1 O _ w770264.2 ι (fun _ => p * τ⁻¹.1 ^ d)
    fun _ => Ideal.mem_span_singleton.2 ⟨_, rfl⟩).exists
  obtain ⟨s, hs, -⟩ := un O (ι.comp (MvPowerSeries.map e.w836620)) w770264.2 (by rw [RingHom.comp_apply, map_X, ← hτ]; exact τ.isUnit)
  have cs : (MvPowerSeries.map e.w836620).comp φ₁ = φ₁.comp (MvPowerSeries.map e.w836620) :=
    (uS _ _ w766565 (C.comp (e.w836620.comp e.w836620)) (fun i => X i ^ p) fun i => Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) _ hp.pos).unique
      ⟨RingHom.ext fun x => by simp [w857491.2.2.2], fun i => by simp [w857491.2.2.1]⟩ ⟨RingHom.ext fun x => by simp [w857491.2.2.2], fun i => by
        simp [w857491.2.2.1]⟩
  exact ⟨⟨O, ι, φ₁, φ, τ, ρ, fun d => (θ d).range, ⟨w857491, cm, hτ⟩, ⟨w770264, w547643, (show RingHom.ker ρ = _ from Ideal.ext fun y =>
      (Iff.intro (w898706 y) (w873201 y)).trans Ideal.mem_span_singleton.symm) ▸ RingHom.ker_isMaximal_of_surjective ρ sj, st⟩,
    ⟨sj, w873201 _ dvd_rfl, w980315.trans (HahnSeries.ofPowerSeries_X ..), fun y => ⟨fun ⟨f, q⟩ => (πs f).imp fun s t => w898706 _ (by
      rw [map_sub, w677902, t, ← q, sub_self]), fun ⟨s, q⟩ => ⟨π s, ((sub_eq_zero.1 ((map_sub ρ _ _).symm.trans (w873201 _ q))).trans (w677902 s)).symm⟩⟩⟩,
    fun d => ⟨θ d, (hθ d).1, (hθ d).2 0, rfl⟩, s, hs, (un O ((s.comp φ).comp ι) w770264.2 (by
      rw [RingHom.comp_apply, ← hτ]; exact τ.isUnit.map _)).unique rfl (by
        rw [RingHom.comp_assoc, hs, ← RingHom.comp_assoc, cm, RingHom.comp_assoc, ← cs, RingHom.comp_assoc, cm,
          ← RingHom.comp_assoc _ ι s, hs, RingHom.comp_assoc])⟩⟩⟩
theorem w947732 (w603763 : w300258) : w035511 := fun _ => ⟨1, one_pos, fun p e _ _ r => by
  have hp := e.v.hp.1
  obtain ⟨w518100, w271016, w539497, w464974⟩ := r.w857491.1
  obtain ⟨-, w384715, pS, -, u1, c1, -⟩ := w603763 p 1 e.W e.w836620 hp w518100 w271016
  obtain ⟨-, -, -, -, w780697, c2, -⟩ := w603763 p 2 e.W e.w836620 hp w518100 w271016
  obtain ⟨-, -, -, -, -, -, -, -, ψ, -, w823068, w174521⟩ := w603763 p 1 _ r.φ₁ hp pS (w384715 _ r.w857491.1)
  let ε := (MvPowerSeries.finSuccEquiv e.W 1).toRingEquiv
  have w939863 : ∀ c, ε (C c) = .C (C c) := finSuccEquiv_C
  have ε0 : ε (X 0) = .X := finSuccEquiv_X_zero
  have w873955 : ε (X 1) = .C (X 0) := finSuccEquiv_X_succ 0
  let φ₂ := ε.symm.toRingHom.comp (ψ.comp ε.toRingHom)
  have h2 : ∀ F, ε (φ₂ F) = ψ (ε F) := fun F => ε.apply_symm_apply _
  have w315688 : ∀ i, φ₂ (X i) = X i ^ p := Fin.forall_fin_two.2 ⟨ε.injective (by rw [h2, map_pow, ε0, w823068]),
    ε.injective (by rw [h2, map_pow, w873955, w174521, w539497, map_pow])⟩
  have w153652 : ∀ x, φ₂ (C x) = C (e.w836620 x) := fun x => ε.injective (by rw [h2, w939863, w939863, w174521, w464974])
  have m1 : ∀ i k : Fin 2, (if i = k then 0 else X 0 : w413510 1 e.W) ∈ Ideal.span (Set.range X) := fun i k => by
    split_ifs
    exacts [zero_mem _, Ideal.subset_span ⟨0, rfl⟩]
  choose w273546 w046811 w381392 using fun i => (w780697 _ _ c1 C _ (m1 i)).exists
  choose pr w932599 w034423 using fun j : Fin 2 => (u1 _ _ c2 C (fun _ => X j.rev) fun _ => Ideal.subset_span (Set.mem_range_self _)).exists
  have w064457 : ∀ i x, w273546 i (C x) = C x := fun i => RingHom.congr_fun (w046811 i)
  have w297297 : ∀ i x, pr i (C x) = C x := fun i => RingHom.congr_fun (w932599 i)
  have a0 : PowerSeries.constantCoeff.comp ε.toRingHom = w273546 0 := (w780697 _ _ c1 C _ (m1 0)).unique
    ⟨RingHom.ext fun x => by simp [w939863], Fin.forall_fin_two.2 ⟨by simp [ε0], by simp [w873955]⟩⟩ ⟨w046811 0, w381392 0⟩
  refine ⟨φ₂, w273546, pr, (PowerSeries.map r.ι).comp ε.toRingHom, ⟨w518100, w271016, w315688, w153652⟩, fun F ⟨G, q⟩ => ?_,
    RingHom.ext fun F => by rw [← a0]; rfl, fun c => by simp [w939863], fun φ' x c => RingHom.ext fun F => ?_, fun i => ⟨?_, ?_, w932599 i, fun j => ?_⟩⟩
  · have : C (p : w413510 1 e.W) ∣ (ε F : MvPowerSeries Unit _) := w315291 fun m => r.w318654.2.2.2 _ ⟨coeff m G, (congrArg (coeff m) q).trans (by
      rw [← map_natCast (C (σ := Unit) (R := r.O)) p]; exact coeff_C_mul m G _)⟩
    rw [map_natCast] at this
    simpa only [map_natCast, RingEquiv.symm_apply_apply] using map_dvd ε.symm this
  · change φ' (PowerSeries.map r.ι (ε F)) = PowerSeries.map r.ι (ε (φ₂ F))
    rw [h2]
    refine sub_eq_zero.1 (w598952 (z := PowerSeries.X) inferInstance
      (fun G => φ' (PowerSeries.map r.ι G) - PowerSeries.map r.ι (ψ G)) (fun G => ⟨PowerSeries.X ^ (p - 1), .mk fun n => PowerSeries.coeff (n + 1) G, ?_⟩) _)
    rw [mul_pow_sub_one hp.ne_zero]
    conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const G]
    simp only [map_add, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, x, c, w823068, w174521,
      show ∀ s, r.φ (r.ι s) = r.ι (r.φ₁ s) from RingHom.congr_fun r.w857491.2.1, add_sub_add_right_eq_sub, ← mul_sub]
  · refine (w780697 _ _ c1 (C.comp e.w836620) _ fun k => Ideal.pow_mem_of_mem _ (m1 i k) _ hp.pos).unique
      ⟨RingHom.ext fun x => by simp [w064457, w464974], fun k => ?_⟩ ⟨RingHom.ext fun x => by simp [w064457, w153652], fun k => by simp only [RingHom.comp_apply, w315688, map_pow, w381392]⟩
    rw [RingHom.comp_apply, w381392]
    split_ifs
    exacts [by rw [map_zero, zero_pow hp.ne_zero], w539497 0]
  · refine (w780697 _ ⊥ inferInstance (RingHom.id _) (fun _ => 0) fun _ => rfl).unique ⟨RingHom.ext fun x => by simp [w064457], fun k => ?_⟩
      ⟨RingHom.ext fun x => by simp, fun k => by simp⟩
    rw [RingHom.comp_apply, w381392]
    split_ifs <;> simp
  · refine (u1 _ _ c1 C (fun _ => if i = j.rev then 0 else X 0) fun _ => m1 _ _).unique
      ⟨RingHom.ext fun x => by simp [w064457, w297297], fun k => by rw [RingHom.comp_apply, w034423, w381392]⟩ ⟨?_, fun k => ?_⟩
    · split_ifs
      exacts [rfl, RingHom.ext fun x => by simp]
    · obtain rfl := Subsingleton.elim k 0
      fin_cases i <;> fin_cases j <;> simp [Fin.rev]⟩
end w581521.w380013.w678882

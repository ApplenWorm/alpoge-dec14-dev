import P.M35081

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w678882
open MvPowerSeries

theorem w619158 : w942839 := fun p A _ φ h hp w510753 w384715 => by
  let L := Localization.Away h
  let I : Ideal L := Ideal.span {(p : L)}
  have fg : I.FG := Submodule.fg_span_singleton _
  have w010438 : IsAdicComplete (Ideal.span {(p : AdicCompletion I L)}) (AdicCompletion I L) := by
    have := (IsAdicComplete.map_algebraMap_iff (S := AdicCompletion I L) _ _).2 (AdicCompletion.isAdicComplete (M := L) fg)
    rwa [Ideal.map_span, Set.image_singleton, map_natCast] at this
  have ev : ∀ n (a : L), AdicCompletion.evalₐ I n (algebraMap L _ a) = Ideal.Quotient.mk _ a := fun n a => AlgHom.commutes _ a
  have z0 : ∀ n (a : L), Ideal.Quotient.mk (I ^ n) a = 0 ↔ (p : L) ^ n ∣ a := fun n a => by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have den : ∀ b : AdicCompletion I L, ∃ a, (p : AdicCompletion I L) ∣ b - algebraMap L _ a := fun b => by
    obtain ⟨a, e⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ I b)
    have : b - algebraMap L _ a ∈ RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom :=
      (map_sub (AdicCompletion.evalOneₐ I) _ _).trans (sub_eq_zero.2 (e.symm.trans (AlgHom.commutes _ a).symm))
    rw [AdicCompletion.ker_evalOneₐ_eq_map _ fg, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.mem_span_singleton] at this
    exact ⟨a, this⟩
  have w601501 : ∀ n (a : L), (p : AdicCompletion I L) ^ n ∣ algebraMap L _ a → (p : L) ^ n ∣ a := fun n a ⟨c, e⟩ => (z0 n a).1 (by
    rw [← ev, e, map_mul, ← map_natCast (algebraMap L _), ← map_pow, ev, (z0 n _).2 dvd_rfl, zero_mul])
  have w258383 : ∀ a : L, p * a = 0 → a = 0 := fun a e => by
    obtain ⟨k, b, q⟩ := IsLocalization.Away.surj h a
    obtain ⟨t, w⟩ := IsLocalization.Away.exists_of_eq h (S := L) (a := p * b) (b := 0) (by
      rw [map_mul, map_natCast, ← q, ← mul_assoc, e, zero_mul, map_zero])
    have : h ^ t * b = 0 := w510753.left (show (p : A) * _ = p * 0 by rw [mul_left_comm, w, mul_zero, mul_zero])
    have u := IsLocalization.Away.algebraMap_isUnit (S := L) h
    refine ((u.pow t).mul (u.pow k)).mul_right_eq_zero.1 ?_
    rw [mul_assoc, mul_comm _ a, q, ← map_pow, ← map_mul, this, map_zero]
  have w769371 : ∀ b : AdicCompletion I L, p * b = 0 → b = 0 := fun b e => AdicCompletion.ext_evalₐ fun n => by
    obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective I L b
    have := congrArg (AdicCompletion.evalₐ I (n + 1)) e
    rw [map_mul, map_natCast, map_zero, AdicCompletion.evalₐ_mk, ← map_natCast (Ideal.Quotient.mk _), ← map_mul, z0] at this
    obtain ⟨c, q⟩ := this
    rw [AdicCompletion.evalₐ_mk, map_zero, z0, ← dvd_sub_left (b := x.val n) ⟨c, sub_eq_zero.1 (w258383 (x.val (n + 1) - _) (by
      rw [mul_sub, q]; ring))⟩]
    exact (w057660 n _ _).1 (x.2 n.le_succ)
  generalize hi : (algebraMap L (AdicCompletion I L)).comp (algebraMap A L) = i
  have ia : ∀ a, i a = algebraMap L _ (algebraMap A L a) := fun a => hi ▸ rfl
  have u : IsUnit (i h) := ia h ▸ (IsLocalization.Away.algebraMap_isUnit h).map _
  have d1 : ∀ b, ∃ a k, (p : AdicCompletion I L) ∣ i h ^ k * b - i a := fun b => by
    obtain ⟨c, e⟩ := den b
    obtain ⟨k, a, q⟩ := IsLocalization.Away.surj h c
    exact ⟨a, k, by rw [ia a, ← q, map_mul, map_pow, ← ia, mul_comm _ (i h ^ k), ← mul_sub]; exact e.mul_left _⟩
  have up : ∀ (T : Type) [CommRing T] (f : A →+* T), IsAdicComplete (Ideal.span {(p : T)}) T → IsUnit (f h) →
      ∃! g : AdicCompletion I L →+* T, g.comp i = f := fun T _ f c v => by
    have le : ∀ n, I ^ n ≤ (Ideal.span {(p : T)} ^ n).comap (IsLocalization.Away.lift h v) := fun n => by
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow, map_natCast]
      exact Ideal.mem_span_singleton_self _
    refine existsUnique_of_exists_of_unique ⟨IsAdicComplete.liftRingHom (Ideal.span {(p : T)})
      (fun n => (Ideal.quotientMap _ _ (le n)).comp (AdicCompletion.evalₐ I n).toRingHom) fun {m n} l => RingHom.ext fun b => ?_,
      RingHom.ext fun a => sub_eq_zero.1 (v750018 c fun n => ?_)⟩ fun g g' e e' => RingHom.ext fun b =>
        sub_eq_zero.1 (w598952 c (fun b => g b - g' b) (fun b => ?_) b)
    · obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective I L b
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk]
      refine Ideal.Quotient.eq.2 ?_
      rw [← map_sub]
      exact le m (by rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact (w057660 m _ _).1 (x.2 l).symm)
    · rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← Ideal.Quotient.eq, RingHom.comp_apply,
        IsAdicComplete.mk_liftRingHom, ia, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ev, Ideal.quotientMap_mk,
        IsLocalization.Away.lift_eq]
    · obtain ⟨a, k, b', q⟩ := d1 b
      obtain ⟨w, hw⟩ := (v.pow k).exists_left_inv
      have t : ∀ g : AdicCompletion I L →+* T, g.comp i = f → f h ^ k * g b - f a = p * g b' := fun g e => by
        simpa only [map_sub, map_mul, map_pow, map_natCast, ← e, RingHom.comp_apply] using congrArg g q
      exact ⟨w, b', by linear_combination w * t g e - w * t g' e' - (g b - g' b) * hw⟩
  have fr : ∀ a, (p : AdicCompletion I L) ∣ i (φ a) - i a ^ p := fun a => by
    simpa only [map_natCast, map_sub, map_pow] using map_dvd i (Ideal.mem_span_singleton.1 (w384715 a))
  obtain ⟨ψ, e, -⟩ := up _ (i.comp φ) w010438 (w329248 w010438 (u.pow p) (fr h))
  refine ⟨_, _, i, ψ, ⟨(isRegular_iff_eq_zero_of_mul.2 ⟨w769371, fun b q => w769371 b (mul_comm b _ ▸ q)⟩), w010438⟩, fun b => ?_, e, u, d1,
    fun a d => ?_, up⟩
  · obtain ⟨a, k, q⟩ := d1 b
    have q' := map_dvd ψ q
    rw [map_natCast, map_sub, map_mul, map_pow] at q'
    simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_mul, map_pow,
      show ∀ a, ψ (i a) = i (φ a) from RingHom.congr_fun e] at q q' fr ⊢
    refine (((u.map (Ideal.Quotient.mk _)).pow k).pow p).mul_left_cancel ?_
    rw [← mul_pow, q, ← fr, ← q', fr, pow_right_comm]
  · obtain ⟨c, q⟩ := w601501 1 _ (by rwa [pow_one, ← ia])
    obtain ⟨k, b, w⟩ := IsLocalization.Away.surj h c
    obtain ⟨t, y⟩ := IsLocalization.Away.exists_of_eq h (S := L) (a := h ^ k * a) (b := p * b) (by
      rw [map_mul, map_mul, map_natCast, map_pow, q, ← w]; ring)
    exact ⟨t + k, h ^ t * b, by rw [pow_add, mul_assoc, y, mul_left_comm]⟩

end w581521.w380013.w678882

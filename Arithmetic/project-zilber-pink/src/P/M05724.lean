import P.M84603
import P.M86607
import P.M43434
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393
open Matrix w380013 w380013.K w380013.A w380013.w559729 w063846
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {p : ℕ} {O K : Type} [CommRing O] [Field K]
theorem w534211 (w : w460388) (el : w760503) (w794211 : w334143) (hc : w822996) (w357546 : w153586) (w368920 : w324003) : w829230 := w581521.w380013.w786381.up ( w400162 w794211 <| w400162 hc <| w400162 w357546 <| w400162 w368920 <|
    w844077 fun D 𝒞 p _ e _ h3 _ w368920 _ w357546 _ hc _ w794211 N k M w335936 a m U φ I _ _ n a' κ V π x' g ⟨m', w655860, hm, w412269, F⟩ O K _ _ _ ρ z pa w592866 ke w530770 => by
  have w382937 : (w584435 p O).IsMaximal := ke ▸ RingHom.ker_isMaximal_of_surjective ρ w592866
  have p0 : (p : O) ∈ RingHom.ker ρ := ke.ge (Ideal.mem_span_singleton_self _)
  obtain ⟨Q, _, ι, 𝒪, w842588, w549576⟩ := w370967 pa w382937 ke
  have w454046 := w788783 w e.toLoc
  have : CharZero e.W := (e.w.V.subtype.comp e.ι).charZero
  have : CharZero Q := charZero_of_injective_ringHom (f := ι.comp (z.comp V.j))
    (w842588.comp (w992154 (w794719 w454046.2.2.1 w382937.ne_top _) w454046.2.1 pa.1))
  have : CharP K p := (CharP.charP_iff_prime_eq_zero v387606).2 ((algebraMap K (LaurentSeries K)).injective (by
    rw [map_natCast, map_zero, ← map_natCast ρ]; exact p0))
  have P := w357546 M w335936 a m a' m' N κ V _ x' _ F
  have w794211 := w794211 _ N a m a' m' κ _ V.j (π.comp I.x) x' (g * n.map V.j * I.e.map π)
  have H := ((w794211.2 P.1).2.1 V.pad).1
  obtain ⟨i, f, o, -⟩ := e.w369873.fn _ a' m'
  have f1 : x' (f i) = 1 := sub_eq_zero.1 (by
    simpa [val] using H (X (.inr (.inl (f i))) - 1) fun α y ξ w005195 Γ ⟨_, _, _, _, _, u, _⟩ => by simp [val, w078988 o u])
  obtain ⟨T, hT, t⟩ := ((hc M w335936 a m a' m' N κ).2 Q _ _ _ _ ((w794211.1 Q (ι.comp z)).1 H)).2.2 i f 𝒪 o fun r => (w549576 _).2 ⟨_, w530770 r, rfl⟩
  obtain ⟨b, w841755, c, w871141, η, η', g₁, g₂, ξ, ζ, o₁, o₂, e₁, e₂⟩ := e.w369873.w754461 _ a' m' i f o K (ρ.comp (z.comp x')) ⟨T, hT, fun l u => by
    have k : ∀ l', ∃ s, ρ (z (x' (f l'))) = w603763 K s * ρ (z (x' (f l))) := fun l' => by
      obtain ⟨r, ⟨s, h⟩, v⟩ := (w549576 _).1 ((t l u).2 l')
      refine ⟨s, ?_⟩
      rw [h, ← map_mul]
      exact congrArg ρ (w842588 (((map_mul ι _ _).trans ((eq_div_iff (t l u).1).1 v)).symm))
    refine ⟨fun h => ?_, fun l' h => ?_⟩
    · obtain ⟨s, k⟩ := k i
      rw [f1, map_one, map_one, show ρ (z (x' (f l))) = 0 from h, mul_zero] at k
      exact one_ne_zero k
    · obtain ⟨s, k⟩ := k l'
      exact (w424345 (k ▸ h)).trans_eq (congrArg _ k.symm)⟩
  let q := RingHom.quotientKerEquivOfSurjective w592866
  obtain ⟨ζ₁, ⟨w617143, w020316⟩, -⟩ := el p _ _ O η v387606 ⟨c.w589363, c.w619158⟩ (w368920 M w335936 c w871141 M w335936 a' m' η g₁ 1 ⟨1, Nat.coprime_one_left p, w150567⟩ o₁)
    (RingHom.ker ρ) (ke ▸ pa.2) p0 (z.comp x') (q.symm.toRingHom.comp ξ)
    (RingHom.ext fun r => q.symm_apply_eq.2 (RingHom.congr_fun e₁ r))
  have w802905 : w933418.w277309 (1 : w473129 D.n).1 = 1 := w086039
  obtain ⟨V', π', ζ', z', h', v1, v2, -, F'⟩ := P.2.2.2.2.2.2 b w841755 c w871141 1 (one_mem _) η g₁ η' g₂ o₁ (w802905 ▸ o₂) O z ζ₁ pa.2 w020316
  rw [w802905, w410623, one_mul, Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc, Matrix.map_map, ← RingHom.coe_comp, h'.1] at F'
  refine ⟨V', z', b, π', _, _, h', ⟨w841755, w655860, hm.comp h', ?_, F'⟩, v1, fun r => ⟨ζ r, ?_⟩⟩
  · rw [Units.val_mul, coe_units_inv]
    exact (w939312 (w179757 (w939312 (v599770 (w218499 o₂).1) (w860305 (v599770 (w218499 o₁).1))) _) (w179757 (v599770 w412269) _)).1
  · rw [← RingHom.comp_assoc, v2]
    exact (RingHom.congr_fun e₂ r).symm.trans (q.symm_apply_eq.1 (RingHom.congr_fun w617143 (η' r)).symm))
end w581521.w556393

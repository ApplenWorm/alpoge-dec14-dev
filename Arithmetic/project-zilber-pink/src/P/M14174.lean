module
public import Mathlib

@[expose] public section
namespace w357961.w560388.v353820
variable {q : ℕ} [NeZero q]

theorem w663322 {a y : ZMod q} (h : ∀ r, r * a = 0 → r * y = 0) : a ∣ y := by
  set d := a.val.gcd q
  have hd : d ∣ q := Nat.gcd_dvd_right _ _
  have hc : ∀ x : ZMod q, (((q / d) * x.val : ℕ) : ZMod q) = (q / d : ℕ) * x := fun x => by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  have h0 := h _ (by
    rw [← hc, ZMod.natCast_eq_zero_iff]
    nth_rw 1 [← Nat.div_mul_cancel hd]; exact mul_dvd_mul_left _ (Nat.gcd_dvd_left _ _))
  rw [← hc, ZMod.natCast_eq_zero_iff] at h0
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨k, hk⟩ : d ∣ y.val := Nat.dvd_of_mul_dvd_mul_left (Nat.div_pos (Nat.le_of_dvd hq hd)
    (Nat.gcd_pos_of_pos_right _ hq)) (by rwa [Nat.div_mul_cancel hd])
  have hb := congrArg (fun z : ℤ => (z : ZMod q)) (Nat.gcd_eq_gcd_ab a.val q)
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, ZMod.natCast_zmod_val,
    zero_mul, add_zero] at hb
  rw [← ZMod.natCast_zmod_val y, hk, Nat.cast_mul, hb, mul_assoc]
  exact dvd_mul_right _ _

theorem w700969 : Module.Baer (ZMod q) (ZMod q) := by
  have := IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod q)) ZMod.intCast_surjective
  intro I g
  obtain ⟨a, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
  have ha : a ∈ Ideal.span {a} := Ideal.mem_span_singleton_self a
  obtain ⟨c, hc⟩ := w663322 (y := g ⟨a, ha⟩) fun r hr => by
    rw [← smul_eq_mul, ← map_smul, show r • (⟨a, ha⟩ : Ideal.span {a}) = 0 from
      Subtype.ext hr, map_zero]
  refine ⟨LinearMap.mulRight _ c, fun x hx => ?_⟩
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  rw [LinearMap.mulRight_apply, mul_assoc, ← hc, ← smul_eq_mul, ← map_smul]; rfl

theorem w261796 {M : Type} [AddCommGroup M] [Module (ZMod q) M] {N N' : Submodule (ZMod q) M}
    (φ : M →ₗ[ZMod q] ZMod q) (h : ∀ a ∈ N ⊓ N', φ a = 0) :
    ∃ ψ : M →ₗ[ZMod q] ZMod q, (∀ a ∈ N, ψ a = φ a) ∧ ∀ a ∈ N', ψ a = 0 := by
  have hk : LinearMap.ker (N.mkQ.prod N'.mkQ) = N ⊓ N' := by simp [LinearMap.ker_prod]
  obtain ⟨Φ, hΦ⟩ := w700969.extension_property ((N ⊓ N').liftQ _ hk.ge)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ hk.le)) ((N ⊓ N').liftQ φ h)
  refine ⟨Φ ∘ₗ LinearMap.inr _ _ _ ∘ₗ N'.mkQ, fun a ha => ?_, fun a ha => by
    simp [(Submodule.Quotient.mk_eq_zero N').2 ha]; exact Φ.map_zero⟩
  have e := LinearMap.congr_fun hΦ ((N ⊓ N').mkQ a)
  simp [(Submodule.Quotient.mk_eq_zero N).2 ha] at e
  exact e

end w357961.w560388.v353820

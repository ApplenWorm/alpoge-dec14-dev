module
public import Mathlib

@[expose] public section
namespace w357961.w560388.v353820
variable {q : ℕ} [NeZero q]

theorem w663322 {a y : ZMod q} (h : ∀ r, r * a = 0 → r * y = 0) : a ∣ y := by
  obtain ⟨r, hr⟩ := Nat.gcd_dvd_right a.val q
  obtain ⟨s, hs⟩ := Nat.gcd_dvd_left a.val q
  have w575353 : r ≠ 0 := fun zero => NeZero.ne q (by rw [hr, zero, mul_zero])
  have w425014 : (r : ZMod q) * a = 0 := by
    rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact ⟨s, by rw [hs, ← mul_assoc, mul_comm r, ← hr]⟩
  have ry : a.val.gcd q * r ∣ y.val * r := by
    rw [← hr, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm, h _ w425014]
  have gcd : a ∣ (a.val.gcd q : ZMod q) := by
    have w096180 := congrArg (Int.cast : ℤ → ZMod q) (Nat.gcd_eq_gcd_ab a.val q)
    exact ⟨(a.val.gcdA q : ℤ), by simpa using w096180⟩
  simpa using gcd.trans (Nat.cast_dvd_cast (Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero w575353) ry))

theorem w700969 : Module.Baer (ZMod q) (ZMod q) := fun I g => by
  have := IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod q)) (ZMod.ringHom_surjective _)
  obtain ⟨a, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
  have mem : a ∈ Submodule.span (ZMod q) {a} := Submodule.mem_span_singleton_self a
  obtain ⟨c, hc⟩ : a ∣ g ⟨a, mem⟩ := w663322 fun r hr => by
    rw [← smul_eq_mul, ← map_smul, ← map_zero g]
    exact congrArg g (Subtype.ext hr)
  refine ⟨LinearMap.toSpanSingleton _ _ c, fun x hx => ?_⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [LinearMap.toSpanSingleton_apply, smul_assoc, smul_eq_mul a, ← hc, ← map_smul]
  rfl

theorem w261796 {M : Type} [AddCommGroup M] [Module (ZMod q) M] {N N' : Submodule (ZMod q) M}
    (φ : M →ₗ[ZMod q] ZMod q) (h : ∀ a ∈ N ⊓ N', φ a = 0) :
    ∃ ψ : M →ₗ[ZMod q] ZMod q, (∀ a ∈ N, ψ a = φ a) ∧ ∀ a ∈ N', ψ a = 0 := by
  let f : M →ₗ.[ZMod q] ZMod q := ⟨N, φ.domRestrict N⟩
  let f' : M →ₗ.[ZMod q] ZMod q := ⟨N', 0⟩
  have agree : ∀ (x : f.domain) (y : f'.domain), (x : M) = y → f x = f' y := fun x y e => h x ⟨x.2, e ▸ y.2⟩
  obtain ⟨ψ, hψ⟩ := w700969.extension_property (f.sup f' agree).domain.subtype Subtype.val_injective
    (f.sup f' agree).toFun
  have ext : ∀ a : (f.sup f' agree).domain, ψ a = f.sup f' agree a := LinearMap.congr_fun hψ
  refine ⟨ψ, fun a ha => ?_, fun a ha => ?_⟩
  · exact (ext ⟨a, (f.left_le_sup f' agree).1 ha⟩).trans ((f.left_le_sup f' agree).2 (x := ⟨a, ha⟩) rfl).symm
  · exact (ext ⟨a, (f.right_le_sup f' agree).1 ha⟩).trans ((f.right_le_sup f' agree).2 (x := ⟨a, ha⟩) rfl).symm

end w357961.w560388.v353820

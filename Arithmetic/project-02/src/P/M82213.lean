import P.M42263

noncomputable section

namespace w439130.w285463



namespace w126372

open LaurentSeries (derivative)
open scoped LaurentSeries

theorem coeff (k : Type) [Field k] (f : k⸨X⸩) (n : ℤ) :
    (derivative k f).coeff n = ((n + 1 : ℤ) : k) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

theorem coe (k : Type) [Field k] (p : PowerSeries k) :
    derivative k (p : k⸨X⸩) = ((PowerSeries.derivative (R := k) p : PowerSeries k) : k⸨X⸩) := by
  ext n
  rw [coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  by_cases h : n < 0
  · simp only [h, ite_true]
    by_cases h' : n + 1 < 0
    · simp only [h', ite_true, mul_zero]
    · have : n + 1 = 0 := by omega
      rw [this]; simp
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h)
    have h' : ¬ ((m : ℤ) + 1 < 0) := by omega
    simp only [h, h', ite_false, PowerSeries.coeff_derivative]
    have hm : ((m : ℤ) + 1).natAbs = m + 1 := by omega
    rw [hm, Int.natAbs_natCast]
    push_cast
    ring

theorem v565515 (k : Type) [Field k] (m : ℤ) (f : k⸨X⸩) :
    derivative k (HahnSeries.single m (1 : k) * f) =
      (m : k) • (HahnSeries.single (-1) (1 : k) * (HahnSeries.single m (1 : k) * f)) +
        HahnSeries.single m (1 : k) * derivative k f := by
  ext n
  simp only [coeff, HahnSeries.coeff_add', Pi.add_apply, HahnSeries.coeff_smul,
    HahnSeries.coeff_single_mul, one_mul, smul_eq_mul]
  have e1 : n - -1 - m = n + 1 - m := by ring
  have e2 : n - m + 1 = n + 1 - m := by ring
  rw [e1, e2]
  push_cast
  ring

theorem v551853 (k : Type) [Field k] (f g : k⸨X⸩) :
    derivative k (f * g) = f * derivative k g + g * derivative k f := by
  have key : ∀ (a b : ℤ) (P Q : PowerSeries k),
      derivative k ((HahnSeries.single a (1 : k) * (P : k⸨X⸩)) *
          (HahnSeries.single b (1 : k) * (Q : k⸨X⸩))) =
        (HahnSeries.single a (1 : k) * (P : k⸨X⸩)) *
            derivative k (HahnSeries.single b (1 : k) * (Q : k⸨X⸩)) +
          (HahnSeries.single b (1 : k) * (Q : k⸨X⸩)) *
            derivative k (HahnSeries.single a (1 : k) * (P : k⸨X⸩)) := by
    intro a b P Q
    have hs : (HahnSeries.single (a + b) (1 : k) : k⸨X⸩) =
        HahnSeries.single a (1 : k) * HahnSeries.single b (1 : k) := by
      rw [HahnSeries.single_mul_single, mul_one]
    have e : (HahnSeries.single a (1 : k) * (P : k⸨X⸩)) *
        (HahnSeries.single b (1 : k) * (Q : k⸨X⸩)) =
        HahnSeries.single (a + b) (1 : k) * ((P * Q : PowerSeries k) : k⸨X⸩) := by
      rw [hs, PowerSeries.coe_mul]; ring
    rw [e, v565515, v565515, v565515, coe, coe, coe,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.coe_add, PowerSeries.coe_mul,
      PowerSeries.coe_mul, PowerSeries.coe_mul, ← HahnSeries.C_mul_eq_smul,
      ← HahnSeries.C_mul_eq_smul,
      ← HahnSeries.C_mul_eq_smul, hs, Int.cast_add, map_add]
    ring
  have h := key f.order g.order f.powerSeriesPart g.powerSeriesPart
  rwa [f.single_order_mul_powerSeriesPart, g.single_order_mul_powerSeriesPart] at h

theorem w437882 (k : Type) [Field k] (c : k) (f : k⸨X⸩) :
    algebraMap k k⸨X⸩ c * f = c • f := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, PowerSeries.coe_C, HahnSeries.C_mul_eq_smul]

theorem w489237 (k : Type) [Field k] (f : k⸨X⸩) (h : f.order = 1) :
    derivative k f ≠ 0 := by
  intro h0
  have hf : f ≠ 0 := by
    rintro rfl
    simp at h
  have c := congrArg (fun g : k⸨X⸩ => g.coeff 0) h0
  simp only [coeff, HahnSeries.coeff_zero, zero_add, Int.cast_one, one_mul] at c
  exact hf (HahnSeries.coeff_order_eq_zero.mp (by rw [h]; exact c))

theorem v044035 {F K : Type} [Field F] [Field K] [Algebra F K] (j : K →ₐ[F] F⸨X⸩) (t : K)
    (hD : Function.Surjective fun s : K => s • KaehlerDifferential.D F K t)
    (hz : ∃ z, (j z).order = 1) :
    derivative F (j t) ≠ 0 ∧
      ∀ u d : K, KaehlerDifferential.D F K u = d • KaehlerDifferential.D F K t ↔
      derivative F (j u) = j d * derivative F (j t) := by
  let _ : Algebra K F⸨X⸩ := j.toRingHom.toAlgebra
  have w387345 : ∀ (a : K) (f : F⸨X⸩), a • f = j a * f := fun a f => Algebra.smul_def a f
  have hc : ∀ (c : F) (a : K), j (c • a) = c • j a := fun c a => by
    rw [Algebra.smul_def, map_mul, j.commutes, w437882]
  have _ : IsScalarTower F K F⸨X⸩ := ⟨fun c a f => by
    rw [w387345, w387345, hc, ← w437882, ← w437882, mul_assoc]⟩
  let L : K →ₗ[F] F⸨X⸩ :=
    { toFun := fun u => derivative F (j u)
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun c a => by
        rw [RingHom.id_apply, hc, map_smul] }
  let δ : Derivation F K F⸨X⸩ := Derivation.mk' L (fun a b => by
    change derivative F (j (a * b)) = a • derivative F (j b) + b • derivative F (j a)
    rw [map_mul, v551853, w387345, w387345])
  let φ := δ.liftKaehlerDifferential
  have hφ : ∀ u, φ (KaehlerDifferential.D F K u) = derivative F (j u) := fun u =>
    δ.liftKaehlerDifferential_comp_D u
  have fwd : ∀ u d : K, KaehlerDifferential.D F K u = d • KaehlerDifferential.D F K t →
      derivative F (j u) = j d * derivative F (j t) := by
    intro u d h
    rw [← hφ, h, map_smul, hφ, w387345]
  have ht : derivative F (j t) ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := hz
    obtain ⟨s, hs⟩ := hD (KaehlerDifferential.D F K z)
    have := fwd z s hs.symm
    rw [h0, mul_zero] at this
    exact w489237 F _ hz this
  refine ⟨ht, fun u d => ⟨fwd u d, fun h => ?_⟩⟩
  obtain ⟨d', hd'⟩ := hD (KaehlerDifferential.D F K u)
  have h2 := fwd u d' hd'.symm
  rw [h] at h2
  have h3 : j d = j d' := mul_right_cancel₀ ht h2
  rw [j.toRingHom.injective h3]
  exact hd'.symm

end w126372

theorem w126372 : w304553 := by
  intro g F K _ _ _ _ hK j t m hz ht _hm
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨hfin, -, hbij⟩ := g.w572472 F K hK.1
  have _ := hfin t ht
  exact w126372.v044035 j t (hbij t ⟨ht, inferInstance⟩).2 hz

end w439130.w285463

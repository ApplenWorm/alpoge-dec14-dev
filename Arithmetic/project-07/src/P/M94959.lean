module

public import P.M78254

public section

namespace w387988

open Filter Topology

private theorem w680438 {L : PeriodPair} {z w : ℂ}
    (h : L.weierstrassP z ≠ L.weierstrassP w) : z + w ∉ L.lattice := by
  intro hzw
  apply h
  have hw : w = -z + ((⟨z + w, hzw⟩ : L.lattice) : ℂ) := by simp
  rw [hw, L.weierstrassP_add_coe, L.weierstrassP_neg]

theorem w054180 : w353104 := by
  intro hderiv w081924 L z w hz hw hzw
  obtain ⟨hP, hP'⟩ := hderiv L z hz
  have hsum : HasDerivAt (fun u ↦ L.weierstrassP (u + w)) (L.derivWeierstrassP (z + w)) z :=
    (hderiv L (z + w) (w680438 hzw)).1.comp_add_const z w
  have w784412 := (hP'.sub_const (L.derivWeierstrassP w)).div (hP.sub_const (L.weierstrassP w))
    (sub_ne_zero.2 hzw)
  have hrhs := (((w784412.pow 2).div_const 4).sub hP).sub_const (L.weierstrassP w)
  have heq : (fun u ↦ w492619 L u w ^ 2 / 4 - L.weierstrassP u - L.weierstrassP w) =ᶠ[𝓝 z]
      fun u ↦ L.weierstrassP (u + w) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz,
      hP.continuousAt.eventually_ne hzw] with u hu w713276
    exact (w081924 L u w hu hw w713276).symm
  rw [hsum.unique (hrhs.congr_of_eventuallyEq heq.symm), w081924 L z w hz hw hzw]
  have h₁ := L.derivWeierstrassP_sq z hz
  have h₂ := L.derivWeierstrassP_sq w hw
  have hd := sub_ne_zero.2 hzw
  simp only [w492619, Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  generalize L.weierstrassP z = x₁, L.weierstrassP w = x₂, L.derivWeierstrassP z = y₁,
    L.derivWeierstrassP w = y₂ at *
  field_simp
  linear_combination (y₁ - y₂) * (h₂ - h₁)

end w387988

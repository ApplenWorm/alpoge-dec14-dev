import Mathlib

namespace w588922

open Module

variable {M P : Type} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] [AddCommGroup P] [Module.Free ℤ P]
  [Module.Finite ℤ P] {d d' : ℕ}

theorem w897663 {B : M →+ M →+ ℤ} (hB : ∀ x, B x x = 0 → x = 0) {U U' : M →+ M}
    (adj : ∀ x y, B (U x) y = B x (U' y)) {m : ℕ} (hm : m ≠ 0) (hU : ∀ x, U' (U x) = m • x) :
    U.range.index ^ 2 = m ^ finrank ℤ M := by
  classical
  let b := Free.chooseBasis ℤ M
  let β : LinearMap.BilinForm ℤ M :=
    LinearMap.mk₂ ℤ (fun x y => B x y) (by simp) (by simp) (by simp) (by simp)
  have hβ : (LinearMap.toMatrix₂ b b β).det ≠ 0 :=
    (LinearMap.separatingLeft_iff_det_ne_zero b).1 fun x hx => hB x (hx x)
  have h1 : β.compLeft U.toIntLinearMap = β.compRight U'.toIntLinearMap :=
    LinearMap.ext₂ fun x y => adj x y
  have h2 := congrArg (fun γ => (LinearMap.BilinForm.toMatrix b γ).det) h1
  simp only [LinearMap.BilinForm.toMatrix_compLeft, LinearMap.BilinForm.toMatrix_compRight, Matrix.det_mul,
    Matrix.det_transpose, LinearMap.det_toMatrix] at h2
  have h3 : LinearMap.det U.toIntLinearMap = LinearMap.det U'.toIntLinearMap :=
    mul_right_cancel₀ hβ (h2.trans (mul_comm _ _))
  have h4 : U'.toIntLinearMap ∘ₗ U.toIntLinearMap = (m : ℤ) • LinearMap.id :=
    LinearMap.ext fun x => by simp [hU]
  have h5 := congrArg LinearMap.det h4
  rw [LinearMap.det_comp, ← h3, LinearMap.det_smul, LinearMap.det_id, mul_one, ← sq] at h5
  have inj : Function.Injective U := (injective_iff_map_eq_zero U).2 fun x hx => by
    have := hU x
    rw [hx, map_zero, eq_comm, ← natCast_zsmul, smul_eq_zero] at this
    exact this.resolve_left (Nat.cast_ne_zero.2 hm)
  have w911673 : (LinearMap.det U.toIntLinearMap).natAbs = U.range.index :=
    Submodule.natAbs_det_equiv U.range.toIntSubmodule (AddMonoidHom.ofInjective inj)
  rw [← w911673, ← Int.natAbs_pow, h5, Int.natAbs_pow, Int.natAbs_natCast]

theorem w303945 (hr : finrank ℤ M = 2 * finrank ℤ P) (hd : d ≠ 0) (hc : d.Coprime d') {H : AddSubgroup M}
    (hi : H.index ∣ (d * d') ^ finrank ℤ P) (hH : ∀ x, d • x ∈ H) (p : M →+ P)
    (inj : ∀ v ∈ H, (∃ n, p v = d • n) → ∃ x, v = d • x) (y : P) : ∃ v ∈ H, ∃ n, p v = y + d • n := by
  let D := (nsmulAddMonoidHom (α := M) d).range
  let E := (nsmulAddMonoidHom (α := P) d).range
  have hD : D.index = d ^ finrank ℤ P * d ^ finrank ℤ P := by
    rw [AddSubgroup.index_range_nsmul, hr, two_mul, pow_add]
  have hE : Nat.card (P ⧸ E) = d ^ finrank ℤ P := AddSubgroup.index_range_nsmul P d
  have d0 : 0 < d ^ finrank ℤ P := pow_pos (Nat.pos_of_ne_zero hd) _
  have fin : Finite (P ⧸ E) := Nat.finite_of_card_ne_zero (hE ▸ d0.ne')
  have le : D ≤ H := by
    rintro _ ⟨x, rfl⟩
    exact hH x
  have h1 : H.index ∣ d ^ finrank ℤ P := by
    rw [mul_pow] at hi
    refine Nat.Coprime.dvd_of_dvd_mul_right ?_ hi
    refine Nat.Coprime.coprime_dvd_left (hD ▸ AddSubgroup.index_dvd_of_le le) ?_
    rw [← pow_add]
    exact hc.pow _ _
  let f : H →+ P ⧸ E := ((QuotientAddGroup.mk' E).comp p).comp H.subtype
  have hk : f.ker = D.addSubgroupOf H := by
    ext ⟨v, w573381⟩
    refine (QuotientAddGroup.eq_zero_iff (p v)).trans ⟨fun ⟨n, hn⟩ => ?_, fun ⟨x, hx⟩ => ⟨p x, ?_⟩⟩
    · exact (inj v w573381 ⟨n, hn.symm⟩).imp fun x hx => hx.symm
    · exact (map_nsmul p d x).symm.trans (congrArg p hx)
  have h2 : Nat.card f.range * H.index = d ^ finrank ℤ P * d ^ finrank ℤ P := by
    rw [← AddSubgroup.index_ker, hk, ← hD]
    exact AddSubgroup.relIndex_mul_index le
  have top : f.range = ⊤ := AddSubgroup.eq_top_of_le_card _ (by
    rw [hE]
    refine Nat.le_of_mul_le_mul_right (h2.ge.trans ?_) d0
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd d0 h1))
  obtain ⟨⟨v, w573381⟩, e⟩ := AddMonoidHom.range_eq_top.1 top (y : P ⧸ E)
  obtain ⟨n, hn⟩ := QuotientAddGroup.eq.1 e.symm
  exact ⟨v, w573381, n, (eq_neg_add_iff_add_eq.1 hn).symm⟩

end w588922

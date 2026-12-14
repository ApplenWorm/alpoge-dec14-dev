module
public import P.M53530

@[expose] public section

namespace w387988

open WeierstrassCurve

private lemma w692013 {G : Type} [AddCommGroup G] {p : ℕ} (hp : p.Prime) {A C : G}
    (hA : addOrderOf A = p) (hC : addOrderOf C = p) (h : A ∈ AddSubgroup.zmultiples C) :
    C ∈ AddSubgroup.zmultiples A := by
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have hm : ¬ (p : ℤ) ∣ m := by
    intro hd
    have h0 : m • C = 0 := by
      rw [← hC] at hd
      exact addOrderOf_dvd_iff_zsmul_eq_zero.mp hd
    rw [h0, addOrderOf_zero] at hA
    exact hp.one_lt.ne hA
  have hcop : IsCoprime (p : ℤ) m :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).mpr hm
  obtain ⟨u, v, huv⟩ := hcop
  have w357838 : (p : ℤ) • C = 0 := by rw [natCast_zsmul, ← hC, addOrderOf_nsmul_eq_zero]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨v, ?_⟩
  calc v • m • C = (u * p + v * m) • C := by
        rw [add_smul, mul_smul, w357838, smul_zero, zero_add, mul_smul]
    _ = C := by rw [huv, one_smul]

private lemma w836850 {G : Type} [AddCommGroup G] [DecidableEq G] {p : ℕ}
    (hp : p.Prime) {P : G} (hP : addOrderOf P = p) (x : G) :
    x ∈ (Finset.Ico 1 p).image (· • P) ↔ x ∈ AddSubgroup.zmultiples P ∧ x ≠ 0 := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_Ico] at hk
    refine ⟨AddSubgroup.nsmul_mem_zmultiples P k, fun h0 => ?_⟩
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hP] at hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  · rintro ⟨hx, h0⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have h1 := Int.emod_nonneg m hp0.ne'
    have h2 := Int.emod_lt_of_pos m hp0
    have w245098 : ((m % p).toNat : ℕ) • P = m • P := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg h1, ← hP, mod_addOrderOf_zsmul]
    refine Finset.mem_image.mpr ⟨(m % p).toNat, ?_, w245098⟩
    rw [Finset.mem_Ico]
    refine ⟨?_, by omega⟩
    by_contra hc
    have hz : (m % p).toNat = 0 := by omega
    rw [hz, zero_smul] at w245098
    exact h0 w245098.symm

open Classical in
private lemma w695575 {K : Type} [Field K] (W : WeierstrassCurve K) {p : ℕ}
    (hp : p.Prime) {P Q : W.toAffine.Point} (hP : addOrderOf P = p) (hQ : addOrderOf Q = p)
    (h : Q ∈ AddSubgroup.zmultiples P) : w546650 W p Q = w546650 W p P := by
  classical
  have w172296 : AddSubgroup.zmultiples Q = AddSubgroup.zmultiples P :=
    le_antisymm (AddSubgroup.zmultiples_le_of_mem h)
      (AddSubgroup.zmultiples_le_of_mem (w692013 hp hQ hP h))
  have himage : (Finset.Ico 1 p).image (· • Q) = (Finset.Ico 1 p).image (· • P) := by
    ext x
    rw [w836850 hp hQ, w836850 hp hP, w172296]
  have hinj : ∀ R : W.toAffine.Point, addOrderOf R = p →
      Set.InjOn (· • R) (Finset.Ico 1 p : Set ℕ) := by
    intro R hR k hk l hl w794563
    rw [Finset.coe_Ico, Set.mem_Ico] at hk hl
    exact nsmul_injOn_Iio_addOrderOf (x := R) (by rw [hR]; exact hk.2) (by rw [hR]; exact hl.2) w794563
  unfold w546650
  congr 2
  rw [← Finset.prod_image (f := fun R => w526547 W (R.xRep 0)) (hinj Q hQ),
    ← Finset.prod_image (f := fun R => w526547 W (R.xRep 0)) (hinj P hP), himage]

variable {F : Type} [Field F]

open Classical in
private lemma w104921 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : w316265 W) :
    (w465311 W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero => exact (map_one σ).symm
  | some h => simp [w465311, Affine.Point.map_some]

private lemma w054375 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (x : AlgebraicClosure F) :
    σ (w526547 (W.baseChange (AlgebraicClosure F)) x) =
      w526547 (W.baseChange (AlgebraicClosure F)) (σ x) := by
  simp [w526547, WeierstrassCurve.baseChange, map_ofNat]

private lemma w247916 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    σ (W.baseChange (AlgebraicClosure F)).Δ = (W.baseChange (AlgebraicClosure F)).Δ := by
  simp [WeierstrassCurve.baseChange]

open Classical in
private lemma w490091 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (p : ℕ) (P : w316265 W) :
    σ (w546650 (W.baseChange (AlgebraicClosure F)) p P) =
      w546650 (W.baseChange (AlgebraicClosure F)) p (w465311 W σ P) := by
  unfold w546650
  rw [map_div₀, map_pow, map_pow, map_prod, w247916]
  congr 2
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [w054375, ← w104921, map_nsmul]

open Classical in
private lemma w172735 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Function.Injective (w465311 W σ) :=
  Affine.Point.map_injective _

open Classical in
theorem w595126 : w388223 := by
  intro F _ _ W p T _ hp _ hT
  obtain ⟨w472461, w857782, w063764⟩ := hT
  have key : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (w546650 _ p (T 0) + w546650 _ p (T 1)) =
          w546650 _ p (T 0) + w546650 _ p (T 1) ∧
        σ (w546650 _ p (T 0) * w546650 _ p (T 1)) =
          w546650 _ p (T 0) * w546650 _ p (T 1) := by
    intro σ
    obtain ⟨w271445, hj0⟩ := w063764 σ 0
    obtain ⟨w630743, hj1⟩ := w063764 σ 1
    have w955860 : ∀ i, addOrderOf (w465311 W σ (T i)) = p := fun i => by
      rw [addOrderOf_injective (w465311 W σ) (w172735 W σ), w472461]
    have h0 : σ (w546650 _ p (T 0)) = w546650 _ p (T w271445) := by
      rw [w490091]
      exact w695575 _ hp (w472461 w271445) (w955860 0) hj0
    have h1 : σ (w546650 _ p (T 1)) = w546650 _ p (T w630743) := by
      rw [w490091]
      exact w695575 _ hp (w472461 w630743) (w955860 1) hj1
    have w713276 : w271445 ≠ w630743 := by
      rintro rfl
      apply w857782
      have hA := w692013 hp (w955860 0) (w472461 w271445) hj0
      have hB : w465311 W σ (T 1) ∈ AddSubgroup.zmultiples (w465311 W σ (T 0)) :=
        AddSubgroup.zmultiples_le_of_mem hA hj1
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hB
      rw [← map_zsmul] at hm
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, w172735 W σ hm⟩
    have hcases : (w271445 = 0 ∧ w630743 = 1) ∨ (w271445 = 1 ∧ w630743 = 0) := by
      fin_cases w271445 <;> fin_cases w630743 <;> simp_all
    rw [map_add, map_mul, h0, h1]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨add_comm _ _, mul_comm _ _⟩
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => (key σ).1
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => (key σ).2
  exact ⟨x, y, hx, hy⟩

end w387988

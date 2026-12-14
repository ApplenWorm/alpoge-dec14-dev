module
public import P.M33486
public import P.M58944
public import P.M78374
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

noncomputable def w568242 (k : Fin 3) (Λ : PeriodPair) (z : ℂ) : ℂ :=
  match k with
  | 0 => 12 * Λ.g₂ * (216 * Λ.g₃) * Λ.weierstrassP z / (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728)
  | 1 => (12 * Λ.g₂) ^ 2 * Λ.weierstrassP z ^ 2 / (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728)
  | 2 => 216 * Λ.g₃ * Λ.weierstrassP z ^ 3 / (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728)

theorem w248993 (k : Fin 3) (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) :
    w709496 k p v τ = w568242 k (w177084 τ) (w030968 p v τ) := by
  fin_cases k <;> rfl

private lemma w934096 (k : Fin 3) (L : PeriodPair) (z : ℂ) {l : ℂ}
    (hl : l ∈ L.lattice) : w568242 k L (z + l) = w568242 k L z := by
  have h := L.weierstrassP_add_coe z ⟨l, hl⟩
  fin_cases k <;> simp only [w568242] <;> rw [h]

private lemma w637221 {c a b a' b' : ℂ} (hc : c ≠ 0) (ha : a' = c ^ 12 * a)
    (hb : b' = c ^ 12 * b) : a' / b' = a / b := by
  rw [ha, hb, mul_div_mul_left _ _ (pow_ne_zero _ hc)]

private lemma w688565 (k : Fin 3) {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (hg₂ : L'.g₂ = c ^ 4 * L.g₂) (hg₃ : L'.g₃ = c ^ 6 * L.g₃)
    (hP : ∀ z, L'.weierstrassP z = c ^ 2 * L.weierstrassP (c * z)) (z : ℂ) :
    w568242 k L' z = w568242 k L (c * z) := by
  fin_cases k <;> simp only [w568242] <;> rw [hg₂, hg₃, hP] <;>
    exact w637221 hc (by ring) (by ring)

private lemma w716871 {τ : ℍ} {m n : ℤ} (h : (m : ℂ) + n * τ = 0) :
    m = 0 ∧ n = 0 := by
  have w588651 := congrArg Complex.im h
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, coe_im,
    coe_re, zero_mul, add_zero, zero_add, Complex.zero_im, mul_eq_zero] at w588651
  have hn : n = 0 := by
    rcases w588651 with h' | h'
    · exact_mod_cast h'
    · exact absurd h' τ.im_pos.ne'
  subst hn
  refine ⟨by simpa using h, rfl⟩

private lemma w992458 {τ : ℍ} {x : ℂ} :
    x ∈ (w177084 τ).lattice ↔ ∃ m n : ℤ, (m : ℂ) + n * τ = x := by
  rw [PeriodPair.mem_lattice]
  simp [w177084]

private lemma w168165 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ}
    (hX : w891620 X τ₁ τ₂) : (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := by
  intro h
  obtain ⟨hc, hd⟩ := w716871 (τ := τ₁) (m := X 1 1) (n := X 1 0)
    (by rw [← h]; ring)
  have w557112 := hX.1
  rw [Matrix.det_fin_two, hc, hd] at w557112
  simp at w557112

private lemma w847007 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ}
    (hX : w891620 X τ₁ τ₂) : w668754 X τ₁ = X 0 0 - X 1 0 * τ₂ := by
  rw [w668754, div_eq_iff (w168165 hX), Matrix.det_fin_two]
  push_cast
  linear_combination (-(X 1 0 : ℂ)) * hX.2

private lemma w023030 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ}
    (hX : w891620 X τ₁ τ₂) : w668754 X τ₁ * τ₁ = X 1 1 * τ₂ - X 0 1 := by
  rw [w668754, div_mul_eq_mul_div, div_eq_iff (w168165 hX),
    Matrix.det_fin_two]
  push_cast
  linear_combination (X 1 1 : ℂ) * hX.2

private lemma w835539 (p : ℕ) [Fact p.Prime] (u : ℤ) (w : Fin 2 → ZMod p)
    (τ : ℍ) : w030968 p ((u : ZMod p) • w) τ - u * w030968 p w τ ∈
      (w177084 τ).lattice := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
  have h : ∀ i, ((u * (w i).val : ℤ) : ZMod p) = ((((u : ZMod p) • w) i).val : ℤ) := fun i ↦ by
    simp
  obtain ⟨k₀, hk₀⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h 0)
  obtain ⟨k₁, hk₁⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h 1)
  have hk₀' := congrArg (Int.cast : ℤ → ℂ) hk₀
  have w107816 := congrArg (Int.cast : ℤ → ℂ) hk₁
  push_cast at hk₀' w107816
  refine w992458.2 ⟨k₀, -k₁, ?_⟩
  rw [w030968, w030968, mul_div_assoc', div_sub_div_same, eq_div_iff hp]
  push_cast
  linear_combination -hk₀' + (τ : ℂ) * w107816

private lemma w001630 {L L' : PeriodPair} {s : Finset ℂ}
    (hs : w464293 L L' s) (N : Submodule ℤ (Fin 2 → ℤ)) (φ : (Fin 2 → ℤ) →+ ℂ)
    (hφ : ∀ z, z ∈ L'.lattice ↔ ∃ w, φ w = z) (hN : ∀ w, φ w ∈ L.lattice ↔ w ∈ N) :
    s.card + 1 = Nat.card ((Fin 2 → ℤ) ⧸ N) := by
  obtain ⟨hle, hmem, hinj, hcov⟩ := hs
  set q := QuotientAddGroup.mk' L.lattice.toAddSubgroup
  set ψ := q.comp φ
  have w441061 : ψ.ker = N.toAddSubgroup := by
    ext w
    simp only [AddMonoidHom.mem_ker, ψ, AddMonoidHom.comp_apply, q, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup]
    exact hN w
  have hrange : (ψ.range : Set (ℂ ⧸ L.lattice.toAddSubgroup)) =
      ((Finset.image q (insert 0 s) : Finset (ℂ ⧸ L.lattice.toAddSubgroup)) :
        Set (ℂ ⧸ L.lattice.toAddSubgroup)) := by
    ext y
    simp only [AddMonoidHom.coe_range, Set.mem_range, Finset.coe_image, Finset.coe_insert,
      Set.mem_image, Set.mem_insert_iff, Finset.mem_coe]
    constructor
    · rintro ⟨w, rfl⟩
      rcases hcov (φ w) ((hφ _).2 ⟨w, rfl⟩) with hL | ⟨t, ht, w262778⟩
      · refine ⟨0, Or.inl rfl, ?_⟩
        simp only [ψ, q, AddMonoidHom.comp_apply, map_zero, eq_comm (a := (0 : _ ⧸ _)),
          QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        exact hL
      · refine ⟨t, Or.inr ht, ?_⟩
        simp only [ψ, q, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
        rw [neg_add_eq_sub, Submodule.mem_toAddSubgroup]
        exact w262778
    · rintro ⟨t, ht | ht, rfl⟩
      · exact ⟨0, by simp [ψ, ht]⟩
      · obtain ⟨w, hw⟩ := (hφ t).1 (hmem t ht).1
        exact ⟨w, by simp [ψ, hw]⟩
  have w773430 : Set.InjOn q (insert 0 (s : Set ℂ)) := by
    intro a ha b hb hab
    simp only [q, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq, Submodule.mem_toAddSubgroup,
      neg_add_eq_sub] at hab
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd (by simpa using hab) (hmem b hb).2
    · exact absurd (by simpa using L.lattice.neg_mem hab) (hmem a ha).2
    · exact (hinj b hb a ha hab).symm
  have h0 : (0 : ℂ) ∉ s := fun h ↦ (hmem 0 h).2 L.lattice.zero_mem
  calc s.card + 1 = (insert 0 s).card := (Finset.card_insert_of_notMem h0).symm
    _ = ((insert 0 s).image q).card := (Finset.card_image_of_injOn (by simpa using w773430)).symm
    _ = Nat.card ψ.range := by
      rw [← SetLike.coe_sort_coe, hrange, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    _ = Nat.card ((Fin 2 → ℤ) ⧸ ψ.ker) :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).toEquiv.symm
    _ = Nat.card ((Fin 2 → ℤ) ⧸ N) := by rw [w441061]; rfl

private lemma w123156 {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det ≠ 0) :
    Nat.card ((Fin 2 → ℤ) ⧸ LinearMap.range (toLin' A)) = A.det.natAbs := by
  have hinj : Function.Injective (toLin' A) := by
    refine (injective_iff_map_eq_zero _).mpr fun v w573381 ↦ ?_
    rw [toLin'_apply] at w573381
    have h := congrArg (A.adjugate *ᵥ ·) w573381
    simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at h
    exact (smul_eq_zero.mp h).resolve_left hA
  rw [← Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective _ hinj)]
  have : (LinearMap.range (toLin' A)).subtype ∘ₗ AddMonoidHom.toIntLinearMap
      ((LinearEquiv.ofInjective _ hinj : (Fin 2 → ℤ) ≃ₗ[ℤ] LinearMap.range (toLin' A)) :
        (Fin 2 → ℤ) →+ LinearMap.range (toLin' A)) = toLin' A := by
    ext v : 1
    rfl
  rw [this, LinearMap.det_toLin']

theorem w811755 {τ₁ τ₂ : ℍ} {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : w891620 X τ₁ τ₂)
    {u : ℤ} (hu : u ≠ 0) (p : ℕ) [Fact p.Prime] :
    ∃ (Λ : PeriodPair) (s : Finset ℂ), w464293 (w177084 τ₁) Λ s ∧
      s.card + 1 = u.natAbs ^ 2 * X.det.natAbs ∧
      (∀ z, z ∈ Λ.lattice ↔ (u : ℂ) * w668754 X τ₁ * z ∈ (w177084 τ₂).lattice) ∧
      ∀ k v, w709496 k p ((u : ZMod p) • (X.map ((↑) : ℤ → ZMod p) *ᵥ v)) τ₂ =
        w568242 k Λ (w030968 p v τ₁) := by
  set μ := w668754 X τ₁
  set c : ℂ := (u : ℂ) * μ with w839225
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  have hc : c ≠ 0 := mul_ne_zero hu' (w431307 hX)
  obtain ⟨Λ, hΛ, hg₂, hg₃, hP⟩ := w577245 (w177084 τ₂) hc
  have hle : (w177084 τ₁).lattice ≤ Λ.lattice := fun z hz ↦ by
    rw [hΛ, w839225, mul_assoc, ← zsmul_eq_mul]
    exact zsmul_mem (w808334 hX z hz) u
  obtain ⟨s, hs⟩ := w444162 hle
  refine ⟨Λ, s, hs, ?_, hΛ, fun k v ↦ ?_⟩
  · set A : Matrix (Fin 2) (Fin 2) ℤ := u • !![X 0 0, -X 0 1; -X 1 0, X 1 1] with hA
    have w152692 : A.det = u ^ 2 * X.det := by
      rw [hA, det_smul, det_fin_two_of, det_fin_two, Fintype.card_fin]
      ring
    let φ : (Fin 2 → ℤ) →+ ℂ := AddMonoidHom.mk' (fun w ↦ ((w 0 : ℂ) + w 1 * τ₂) / c)
      (fun a b ↦ by simp only [Pi.add_apply, Int.cast_add]; ring)
    have hφ : ∀ z, z ∈ Λ.lattice ↔ ∃ w, φ w = z := fun z ↦ by
      rw [hΛ, w992458]
      constructor
      · rintro ⟨m, n, h⟩
        refine ⟨![m, n], ?_⟩
        simp only [φ, AddMonoidHom.mk'_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [div_eq_iff hc, h, mul_comm]
      · rintro ⟨w, rfl⟩
        refine ⟨w 0, w 1, ?_⟩
        simp only [φ, AddMonoidHom.mk'_apply]
        field_simp
    have hN : ∀ w, φ w ∈ (w177084 τ₁).lattice ↔ w ∈ LinearMap.range (toLin' A) := fun w ↦ by
      rw [w992458, LinearMap.mem_range]
      simp only [φ, AddMonoidHom.mk'_apply, toLin'_apply]
      have e₁ : μ = _ := w847007 hX
      have e₂ : μ * τ₁ = _ := w023030 hX
      constructor
      · rintro ⟨a, b, h⟩
        rw [eq_div_iff hc] at h
        obtain ⟨h0, h1⟩ := w716871 (τ := τ₂)
          (m := u * (a * X 0 0 - b * X 0 1) - w 0) (n := u * (-a * X 1 0 + b * X 1 1) - w 1) (by
            push_cast
            linear_combination h - (u * a : ℂ) * e₁ - (u * b : ℂ) * e₂)
        refine ⟨![a, b], funext fun i ↦ ?_⟩
        fin_cases i <;> simp [hA, mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
      · rintro ⟨v, rfl⟩
        refine ⟨v 0, v 1, ?_⟩
        rw [eq_div_iff hc]
        simp [hA, mulVec, dotProduct, Fin.sum_univ_two, w839225]
        linear_combination ((u * v 0) : ℂ) * e₁ + (u * v 1 : ℂ) * e₂
    rw [w001630 hs _ φ hφ hN, w123156 (by
        rw [w152692]; exact mul_ne_zero (pow_ne_zero _ hu) hX.1.ne'), w152692, Int.natAbs_mul,
      Int.natAbs_pow]
  · rw [w688565 k hc hg₂ hg₃ (fun z ↦ (hP z).1), w248993]
    set w := X.map ((↑) : ℤ → ZMod p) *ᵥ v
    have hl : c * w030968 p v τ₁ - w030968 p ((u : ZMod p) • w) τ₂ ∈
        (w177084 τ₂).lattice := by
      have h1 := w957323 hX p v
      have h2 := w835539 p u w τ₂
      have h3 := sub_mem (zsmul_mem h1 u) h2
      rw [zsmul_eq_mul] at h3
      convert h3 using 1
      rw [w839225]
      ring
    rw [← w934096 k _ _ hl]
    congr 1
    ring

end w387988.v622112

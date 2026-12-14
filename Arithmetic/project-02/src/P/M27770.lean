import P.M83051

namespace w439130.w902588

open scoped Classical

namespace w412794

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

private theorem w940792 (φ : w205338 k F F') (P : w877358 k F) (a : F) :
    φ.σ a ∈ (P.v412612 φ).R ↔ a ∈ P.R := by
  change φ.σ a ∈ P.R.comap φ.σ.symm.toRingHom ↔ _
  rw [ValuationSubring.mem_comap]
  simp

private def w587300 (φ : w205338 k F F') (P : w877358 k F) :
    P.R ≃+* (P.v412612 φ).R where
  toFun x := ⟨φ.σ x, (w940792 φ P x).mpr x.2⟩
  invFun y := ⟨φ.σ.symm y, by
    have hy := y.2
    change (y : F') ∈ P.R.comap φ.σ.symm.toRingHom at hy
    rw [ValuationSubring.mem_comap] at hy
    simpa using hy⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

private theorem w793511 (φ : w205338 k F F') (P : w877358 k F) (a : F) :
    (P.v412612 φ).w600707 (φ.σ a) = P.w600707 a := by
  unfold w877358.w600707
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  have w462571 : ∀ ha : a ∈ P.R, (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ n ↔
      w587300 φ P ⟨a, ha⟩ ∈ IsLocalRing.maximalIdeal (P.v412612 φ).R ^ n := by
    intro ha
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal (w587300 φ P), ← Ideal.map_pow]
    exact Ideal.apply_mem_of_equiv_iff.symm
  constructor
  · rintro ⟨h, hn⟩
    have ha : a ∈ P.R := (w940792 φ P a).mp h
    exact ⟨ha, (w462571 ha).mpr hn⟩
  · rintro ⟨ha, hn⟩
    exact ⟨(w940792 φ P a).mpr ha, (w462571 ha).mp hn⟩

private theorem w952791 (φ : w205338 k F F') (P : w877358 k F) (a : F) :
    (P.v412612 φ).v121985 (φ.σ a) = P.v121985 a := by
  unfold w877358.v121985
  rw [show (φ.σ a)⁻¹ = φ.σ a⁻¹ from (map_inv₀ φ.σ a).symm, w793511, w793511]
  simp only [w940792]

private theorem w113062 (φ : w205338 k F F') (P : w877358 k F) (n : ℤ) (a : F) :
    (P.v412612 φ).v494659 n (φ.σ a) ↔ P.v494659 n a := by
  unfold w877358.v494659
  rw [w952791]
  simp

private theorem w204124 [w030724 k F] (hM : w458836) (hA : w290944) (hC : w620385)
    (P : w877358 k F) {a : F} {c d : k} (hc : P.v494659 1 (a - algebraMap k F c))
    (hd : P.v494659 1 (a - algebraMap k F d)) : c = d := by
  have h := P.w305260 hM hA hd hc
  have h2 : a - algebraMap k F d - (a - algebraMap k F c) = algebraMap k F (c - d) := by
    rw [map_sub]; ring
  rw [h2] at h
  exact sub_eq_zero.mp (P.w493646 hC h)

private theorem w123139 [w030724 k F] (hM : w458836) (hA : w290944) (hC : w620385)
    (φ : w205338 k F F') (P : w877358 k F) (a : F) :
    (P.v412612 φ).val (φ.σ a) = φ.τ (P.val a) := by
  have hcong : ∀ c : k, (P.v412612 φ).v494659 1 (φ.σ a - algebraMap k F' c) ↔
      P.v494659 1 (a - algebraMap k F (φ.τ.symm c)) := by
    intro c
    have hs : φ.σ a - algebraMap k F' c = φ.σ (a - algebraMap k F (φ.τ.symm c)) := by
      rw [map_sub, φ.comm, RingEquiv.apply_symm_apply]
    rw [hs, w113062]
  unfold w877358.val
  by_cases h : ∃ c : k, P.v494659 1 (a - algebraMap k F c)
  · have h' : ∃ c : k, (P.v412612 φ).v494659 1 (φ.σ a - algebraMap k F' c) := by
      obtain ⟨c, hc⟩ := h
      exact ⟨φ.τ c, (hcong _).mpr (by simpa using hc)⟩
    rw [dite_eq_left h, dite_eq_left h',
      w204124 hM hA hC P (Classical.choose_spec h) ((hcong _).mp (Classical.choose_spec h'))]
    simp
  · have h' : ¬∃ c : k, (P.v412612 φ).v494659 1 (φ.σ a - algebraMap k F' c) :=
      fun ⟨c, hc⟩ => h ⟨_, (hcong c).mp hc⟩
    rw [dite_eq_right h, dite_eq_right h', map_zero]

end w412794

theorem w365173 : w046363 := by
  intro hM hA hC _ k F F' _ _ _ _ _ _ φ P f
  exact ⟨w412794.w952791 φ P f, w412794.w123139 hM hA hC φ P f⟩

end w439130.w902588

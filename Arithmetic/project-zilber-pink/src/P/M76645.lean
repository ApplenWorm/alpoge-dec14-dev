import Mathlib
import P.M61624

set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix

section w453070
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K]

theorem w188363 {h y : w295602 n K} {i : ℤ} : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y :=
  Module.End.mem_eigenspace_iff

theorem w951121 {h y z : w295602 n K} {i j : ℤ} (hy : y ∈ wt L h i) (hz : z ∈ wt L h j) :
    ad L K z *ᵥ y ∈ wt L h (j + i) := by
  rw [w188363] at hy hz ⊢
  rw [w581521.L.v511422, hz, hy, w581521.L.w758509, Matrix.smul_mulVec, Matrix.mulVec_smul, Int.cast_add, add_smul]

theorem w622735 {h y : w295602 n K} {c : ℕ} {i : ℤ} (w512847 : w873665 L c h) (hi : i ∉ Set.Icc (-c : ℤ) c)
    (hy : y ∈ wt L h i) : y = 0 := by
  have hd : Disjoint (wt L h i) (⨆ j ∈ Set.Icc (-c : ℤ) c, wt L h j) := by
    have hle : (⨆ j ∈ Set.Icc (-c : ℤ) c, wt L h j) ≤
        ⨆ μ ∈ {μ : K | μ ≠ (i : K)}, Module.End.eigenspace (ad L K h).mulVecLin μ := by
      refine iSup₂_le fun j hj => ?_
      have w713276 : (j : K) ≠ (i : K) := fun e => hi ((Int.cast_injective e) ▸ hj)
      exact le_iSup₂_of_le (f := fun μ (_ : μ ∈ {μ : K | μ ≠ (i : K)}) =>
        Module.End.eigenspace (ad L K h).mulVecLin μ) (j : K) w713276 le_rfl
    exact ((Module.End.eigenspaces_iSupIndep _).disjoint_biSup (x := (i : K))
      (y := {μ : K | μ ≠ (i : K)}) (by simp)).mono_right hle
  have hb : wt L h i = ⊥ := by
    have := hd
    unfold w873665 at w512847
    rw [w512847, disjoint_top] at this
    exact this
  rw [hb] at hy
  exact (Submodule.mem_bot K).1 hy

theorem w508520 {h : w295602 n K} {c : ℕ} (w512847 : w873665 L c h) {A B : w427199 n K}
    (hAB : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h i, A *ᵥ y = B *ᵥ y) : A = B := by
  have hk : ⊤ ≤ LinearMap.ker (A.mulVecLin - B.mulVecLin) := by
    unfold w873665 at w512847
    rw [← w512847]
    exact iSup₂_le fun i hi y hy => by simp [sub_eq_zero, hAB i hi y hy]
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  have := hk (Submodule.mem_top (x := v))
  simpa [sub_eq_zero] using this

def w116444 (A : w427199 n K) (c : K) : w427199 n K := 1 + c • A + (2⁻¹ : K) • (c • A) ^ 2

theorem w750434 (A : w427199 n K) (c : K) (v : w295602 n K) :
    w116444 A c *ᵥ v = v + c • (A *ᵥ v) + (2⁻¹ * c ^ 2) • (A *ᵥ A *ᵥ v) := by
  rw [w116444, smul_pow, add_mulVec, add_mulVec, one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, pow_two A, ← mulVec_mulVec, smul_smul]

theorem w497814 {A : w427199 n K} (h3 : A ^ 3 = 0) (c : K) : IsNilpotent.exp (c • A) = w116444 A c := by
  have w977972 : (c • A) ^ 3 = 0 := by rw [smul_pow, h3, smul_zero]
  have hq : ∀ M : w427199 n K, (2⁻¹ : ℚ) • M = (2⁻¹ : K) • M := fun M => by
    ext i j; simp [Rat.smul_def]
  rw [IsNilpotent.exp_eq_sum w977972, w116444]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, one_smul, hq]

theorem w245162 {A : w427199 n K} {u : w295602 n K} (h : A *ᵥ u = 0) (c : K) : w116444 A c *ᵥ u = u := by
  rw [w750434, h, mulVec_zero, smul_zero, smul_zero, add_zero, add_zero]

theorem w910389 {A Q : w427199 n K} (h : A * Q = 0) (c : K) : w116444 A c * Q = Q := by
  simp only [w116444, add_mul, one_mul, smul_mul_assoc, smul_pow, pow_two, mul_assoc, h, mul_zero, smul_zero,
    add_zero]

theorem w938899 {P A : w427199 n K} (h : Commute P A) (c : K) : Commute P (w116444 A c) := by
  unfold w116444
  exact ((Commute.one_right _).add_right (h.smul_right c)).add_right (((h.smul_right c).pow_right 2).smul_right _)

section str
variable {X Y : w427199 n K} {u0 u1 w780697 : w295602 n K}

theorem w984368 (h0 : X *ᵥ u0 = 0) (h1 : X *ᵥ u1 = (2 : K) • u0) (h2 : X *ᵥ w780697 = (2 : K) • u1) (c a b d : K) :
    w116444 X c *ᵥ (a • u0 + b • u1 + d • w780697) = (a + 2 * c * b + 2 * c ^ 2 * d) • u0 + (b + 2 * c * d) • u1 + d • w780697 := by
  rw [w750434]
  simp only [mulVec_add, mulVec_smul, h0, h1, h2, smul_zero, zero_add, add_zero]
  module

theorem w719581 (h0 : Y *ᵥ u0 = u1) (h1 : Y *ᵥ u1 = w780697) (h2 : Y *ᵥ w780697 = 0) (c a b d : K) :
    w116444 Y c *ᵥ (a • u0 + b • u1 + d • w780697) = a • u0 + (b + c * a) • u1 + (d + c * b + 2⁻¹ * c ^ 2 * a) • w780697 := by
  rw [w750434]
  simp only [mulVec_add, mulVec_smul, h0, h1, h2, smul_zero, zero_add, add_zero]
  module

theorem w533335 (h0 : X *ᵥ u0 = 0) (h1 : X *ᵥ u1 = u0) (c a b : K) :
    w116444 X c *ᵥ (a • u0 + b • u1) = (a + c * b) • u0 + b • u1 := by
  rw [w750434]
  simp only [mulVec_add, mulVec_smul, h0, h1, smul_zero, zero_add, add_zero]
  module

theorem w197640 (h0 : Y *ᵥ u0 = u1) (h1 : Y *ᵥ u1 = 0) (c a b : K) :
    w116444 Y c *ᵥ (a • u0 + b • u1) = a • u0 + (b + c * a) • u1 := by
  rw [w750434]
  simp only [mulVec_add, mulVec_smul, h0, h1, smul_zero, zero_add, add_zero]
  module

def w662155 (X Y : w427199 n K) (μ : K) : w427199 n K :=
  w116444 X μ * w116444 Y (-μ⁻¹) * w116444 X μ * w116444 X (-1) * w116444 Y 1 * w116444 X (-1)

theorem w855949 (w966046 : X *ᵥ u0 = 0) (hX1 : X *ᵥ u1 = (2 : K) • u0) (hX2 : X *ᵥ w780697 = (2 : K) • u1)
    (w597482 : Y *ᵥ u0 = u1) (w722820 : Y *ᵥ u1 = w780697) (w594193 : Y *ᵥ w780697 = 0) {μ : K} (hμ : μ ≠ 0) (a b d : K) :
    w662155 X Y μ *ᵥ (a • u0 + b • u1 + d • w780697) = (μ ^ 2 * a) • u0 + b • u1 + (μ⁻¹ ^ 2 * d) • w780697 := by
  simp only [w662155, ← mulVec_mulVec, w984368 w966046 hX1 hX2, w719581 w597482 w722820 w594193]
  match_scalars <;> field_simp <;> ring

theorem w557799 (w966046 : X *ᵥ u0 = 0) (hX1 : X *ᵥ u1 = u0) (w597482 : Y *ᵥ u0 = u1) (w722820 : Y *ᵥ u1 = 0)
    {μ : K} (hμ : μ ≠ 0) (a b : K) :
    w662155 X Y μ *ᵥ (a • u0 + b • u1) = (μ * a) • u0 + (μ⁻¹ * b) • u1 := by
  simp only [w662155, ← mulVec_mulVec, w533335 w966046 hX1, w197640 w597482 w722820]
  match_scalars <;> field_simp <;> ring

theorem w984483 {u : w295602 n K} (hX : X *ᵥ u = 0) (hY : Y *ᵥ u = 0) (μ : K) : w662155 X Y μ *ᵥ u = u := by
  simp only [w662155, ← mulVec_mulVec, w245162 hX, w245162 hY]
end str

section w881442
variable {x E F : w295602 n K} (w512847 : w873665 L 2 x) (hE : E ∈ wt L x 2) (hF : F ∈ wt L x (-2))
  (hEF : ad L K E *ᵥ F = x)

include hEF in
theorem w695482 (v : w295602 n K) :
    ad L K E *ᵥ ad L K F *ᵥ v = ad L K F *ᵥ ad L K E *ᵥ v + ad L K x *ᵥ v := by
  rw [w581521.L.v511422, hEF, add_comm]

include w512847 in
theorem w175232 {y : w295602 n K} {i : ℤ} (hi : 2 < i ∨ i < -2) (hy : y ∈ wt L x i) : y = 0 :=
  w622735 w512847 (fun h => by obtain ⟨h1, h2⟩ := h; push_cast at h1 h2; omega) hy

include w512847 hE in
theorem w625902 : ad L K E ^ 3 = 0 := w508520 w512847 fun i hi y hy => by
  obtain ⟨h1, h2⟩ := hi
  push_cast at h1
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
  exact w175232 w512847 (i := 2 + (2 + (2 + i))) (by omega) (w951121 (w951121 (w951121 hy hE) hE) hE)

include w512847 hF in
theorem w855918 : ad L K F ^ 3 = 0 := w508520 w512847 fun i hi y hy => by
  obtain ⟨h1, h2⟩ := hi
  push_cast at h2
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
  exact w175232 w512847 (i := -2 + (-2 + (-2 + i))) (by omega) (w951121 (w951121 (w951121 hy hF) hF) hF)

include w512847 hE hF hEF in
theorem w178204 {u : w295602 n K} (hu : u ∈ wt L x 2) : ad L K E *ᵥ u = 0 ∧ ad L K E *ᵥ ad L K F *ᵥ u = (2 : K) • u ∧
    ad L K E *ᵥ ad L K F *ᵥ ad L K F *ᵥ u = (2 : K) • ad L K F *ᵥ u ∧ ad L K F *ᵥ ad L K F *ᵥ ad L K F *ᵥ u = 0 := by
  have a : ad L K E *ᵥ u = 0 := w175232 w512847 (i := 2 + 2) (by norm_num) (w951121 hu hE)
  have b : ad L K E *ᵥ ad L K F *ᵥ u = (2 : K) • u := by
    rw [w695482 hEF, a, mulVec_zero, zero_add, w188363.1 hu]; norm_num
  refine ⟨a, b, ?_, w175232 w512847 (i := -2 + (-2 + (-2 + 2))) (by norm_num)
    (w951121 (w951121 (w951121 hu hF) hF) hF)⟩
  rw [w695482 hEF, b, mulVec_smul, w188363.1 (w951121 hu hF)]; norm_num

include w512847 hE hF hEF in
theorem w058062 {u : w295602 n K} (hu : u ∈ wt L x 1) : ad L K E *ᵥ u = 0 ∧ ad L K E *ᵥ ad L K F *ᵥ u = u ∧
    ad L K F *ᵥ ad L K F *ᵥ u = 0 := by
  have a : ad L K E *ᵥ u = 0 := w175232 w512847 (i := 2 + 1) (by norm_num) (w951121 hu hE)
  refine ⟨a, ?_, w175232 w512847 (i := -2 + (-2 + 1)) (by norm_num) (w951121 (w951121 hu hF) hF)⟩
  rw [w695482 hEF, a, mulVec_zero, zero_add, w188363.1 hu, Int.cast_one, one_smul]

include w512847 hF hEF in
theorem w680420 {z : w295602 n K} (hz : z ∈ wt L x (-2)) (w861617 : ad L K E *ᵥ z = 0) : z = 0 := by
  have h0 : ad L K F *ᵥ z = 0 := w175232 w512847 (i := -2 + -2) (by norm_num) (w951121 hz hF)
  have h := w695482 hEF z
  rw [h0, mulVec_zero, w861617, mulVec_zero, zero_add, w188363.1 hz] at h
  have h' := h.symm
  rw [smul_eq_zero] at h'
  exact h'.resolve_left (by norm_num)

include w512847 hE hF hEF in
theorem w800578 {μ : K} (hμ : μ ≠ 0) {i : ℤ} (hi : i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ)) {y : w295602 n K}
    (hy : y ∈ wt L x i) : w662155 (ad L K E) (ad L K F) μ *ᵥ y = μ ^ i • y := by
  obtain ⟨h1, h2⟩ := hi
  push_cast at h1 h2
  interval_cases i
  ·
    have w298432 : ad L K F *ᵥ y = 0 := w175232 w512847 (i := -2 + -2) (by norm_num) (w951121 hy hF)
    have e1 : ad L K F *ᵥ ad L K E *ᵥ y = (2 : K) • y := by
      have h := w695482 hEF y
      rw [w298432, mulVec_zero, w188363.1 hy] at h
      have h3 := h.symm
      simp only [Int.cast_neg, Int.cast_ofNat, neg_smul, add_neg_eq_zero] at h3
      exact h3
    have hw : ad L K E *ᵥ y ∈ wt L x 0 := by simpa using w951121 hy hE
    have e2 : ad L K F *ᵥ ad L K E *ᵥ ad L K E *ᵥ y = (2 : K) • ad L K E *ᵥ y := by
      have h := w695482 hEF (ad L K E *ᵥ y)
      rw [e1, w188363.1 hw, Int.cast_zero, zero_smul, add_zero, mulVec_smul] at h
      exact h.symm
    obtain ⟨u, hu⟩ : ∃ u, u = (4⁻¹ : K) • ad L K E *ᵥ ad L K E *ᵥ y := ⟨_, rfl⟩
    have hu2 : u ∈ wt L x 2 := by
      rw [hu]; exact Submodule.smul_mem _ _ (by simpa using w951121 (w951121 hy hE) hE)
    have w003997 : ad L K F *ᵥ ad L K F *ᵥ u = y := by
      rw [hu, mulVec_smul, mulVec_smul, e2, mulVec_smul, e1, smul_smul, smul_smul]; norm_num
    obtain ⟨a, b, c, d⟩ := w178204 w512847 hE hF hEF hu2
    have := w855949 a b c rfl rfl d hμ 0 0 1
    simp only [zero_smul, zero_add, one_smul, mul_one, mul_zero, w003997] at this
    rw [this]; simp [_root_.zpow_neg, _root_.inv_pow]
  ·
    have w298432 : ad L K F *ᵥ y = 0 := w175232 w512847 (i := -2 + -1) (by norm_num) (w951121 hy hF)
    have hu1 : ad L K E *ᵥ y ∈ wt L x 1 := by simpa using w951121 hy hE
    have w003997 : ad L K F *ᵥ ad L K E *ᵥ y = y := by
      have h := w695482 hEF y
      rw [w298432, mulVec_zero, w188363.1 hy] at h
      have h3 := h.symm
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, add_neg_eq_zero] at h3
      exact h3
    obtain ⟨a, b, c⟩ := w058062 w512847 hE hF hEF hu1
    have := w557799 a b rfl c hμ 0 1
    simp only [zero_smul, zero_add, one_smul, mul_one, mul_zero, w003997] at this
    rw [this, _root_.zpow_neg_one]
  ·
    have hu2 : (2⁻¹ : K) • ad L K E *ᵥ y ∈ wt L x 2 := Submodule.smul_mem _ _ (by simpa using w951121 hy hE)
    obtain ⟨u, hu⟩ : ∃ u, u = (2⁻¹ : K) • ad L K E *ᵥ y := ⟨_, rfl⟩
    rw [← hu] at hu2
    obtain ⟨a, b, c, d⟩ := w178204 w512847 hE hF hEF hu2
    obtain ⟨r, hr⟩ : ∃ r, r = y - ad L K F *ᵥ u := ⟨_, rfl⟩
    have hr0 : r ∈ wt L x 0 := by
      rw [hr]; exact sub_mem hy (by simpa using w951121 hu2 hF)
    have w978978 : ad L K E *ᵥ r = 0 := by
      rw [hr, mulVec_sub, b, hu, smul_smul]; norm_num
    have w939600 : ad L K F *ᵥ r = 0 := by
      refine w680420 w512847 hF hEF (by simpa using w951121 hr0 hF) ?_
      rw [w695482 hEF, w978978, mulVec_zero, w188363.1 hr0, Int.cast_zero, zero_smul, add_zero]
    have w590547 : y = ad L K F *ᵥ u + r := by rw [hr]; abel
    have := w855949 a b c rfl rfl d hμ 0 1 0
    simp only [zero_smul, zero_add, add_zero, one_smul, mul_zero] at this
    rw [w590547, mulVec_add, this, w984483 w978978 w939600, _root_.zpow_zero, one_smul]
  ·
    obtain ⟨a, b, c⟩ := w058062 w512847 hE hF hEF hy
    have := w557799 a b rfl c hμ 1 0
    simp only [zero_smul, add_zero, one_smul, mul_one, mul_zero] at this
    rw [this, _root_.zpow_one]
  ·
    obtain ⟨a, b, c, d⟩ := w178204 w512847 hE hF hEF hy
    have := w855949 a b c rfl rfl d hμ 1 0 0
    simp only [zero_smul, add_zero, one_smul, mul_one, mul_zero] at this
    rw [this]; norm_num
end w881442

theorem w146740 {E : w295602 n K} {Z : w427199 n K} (hz : Z ∈ w481399 L K) (w332046 : Z *ᵥ E = E) :
    ad L K E * Z = ad L K E := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
  have h1 : ad L K E * Z = Z * ad L K E := (hz E).symm
  have h2 : ad L K E *ᵥ v = Z *ᵥ ad L K E *ᵥ v := by
    calc ad L K E *ᵥ v = -(ad L K v *ᵥ E) := w581521.L.w605519 E v
      _ = -(ad L K v *ᵥ Z *ᵥ E) := by rw [w332046]
      _ = -(Z *ᵥ ad L K v *ᵥ E) := by rw [mulVec_mulVec, ← hz v, ← mulVec_mulVec]
      _ = Z *ᵥ ad L K E *ᵥ v := by rw [w581521.L.w605519 E v, mulVec_neg]
  rw [mulVec_mulVec, h1, ← mulVec_mulVec, ← h2]
end w453070

theorem w435311 (w217802 : w643235) : w700140 := by
  intro c
  obtain ⟨C, hC⟩ := w217802 c
  refine ⟨0, fun _ _ => ⟨0, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB
  obtain ⟨w690464, -, hex⟩ := hC n L ℚ_[l] (w972854 l) (l ^ β) d.ok.1
  have ty := d.ty.1
  obtain ⟨-, w238992, w392273, hEF, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, w515585, w023467⟩ := ty.w084346
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨μ, w795119⟩ : ∃ μ : ℚ_[l], μ = (l : ℚ_[l]) ^ a := ⟨_, rfl⟩
  have hμ : μ ≠ 0 := by rw [w795119]; exact pow_ne_zero _ hl
  have w209888 := w625902 hZ2 w238992
  have w931733 := w855918 hZ2 w392273
  have w269027 : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = w116444 (ad L ℚ_[l] d.E) c ∧ w213904 L (c • d.E) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.E)) := ⟨3, by rw [w581521.L.w758509, smul_pow, w209888, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, w581521.L.w758509, w497814 w209888], hg⟩
  have w983202 : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = w116444 (ad L ℚ_[l] d.F) c ∧ w213904 L (c • d.F) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.F)) := ⟨3, by rw [w581521.L.w758509, smul_pow, w931733, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, w581521.L.w758509, w497814 w931733], hg⟩
  choose w495287 w201905 using w269027
  choose w428499 w168782 using w983202
  have w694725 : ∀ c, (w495287 c).1 = w116444 (ad L ℚ_[l] d.E) c := fun c => (w201905 c).1
  have w704305 : ∀ c, (w428499 c).1 = w116444 (ad L ℚ_[l] d.F) c := fun c => (w168782 c).1
  have w597002 : ∀ c, w495287 c ∈ w896646 L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (w201905 c).2⟩
  have mF : ∀ c, w428499 c ∈ w896646 L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (w168782 c).2⟩
  have hT : d.t₀ = w495287 μ * w428499 (-μ⁻¹) * w495287 μ * w495287 (-1) * w428499 1 * w495287 (-1) := by
    refine Units.ext ?_
    simp only [Units.val_mul, w694725, w704305]
    refine w508520 hZ2 fun i hi y hy => ?_
    rw [d.tt.2.2 i y hy]
    change _ = w662155 (ad L _ d.E) (ad L _ d.F) μ *ᵥ y
    rw [w800578 hZ2 w238992 w392273 hEF hμ hi hy, w795119, ← _root_.zpow_natCast, ← _root_.zpow_mul]
  have w770321 : t ∈ w896646 L ℚ_[l] := by
    rw [d.tt.2.1 hB, hT]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (w597002 _) (mF _)) (w597002 _)) (w597002 _)) (mF _)) (w597002 _)
  obtain ⟨s, hs⟩ : ∃ s, s = w495287 1 * w428499 (-1) * w495287 1 := ⟨_, rfl⟩
  have hsG : s ∈ G L ℚ_[l] := w690464 (by rw [hs]; exact mul_mem (mul_mem (w597002 _) (mF _)) (w597002 _))
  have w202965 : s.1 = w116444 (ad L ℚ_[l] d.E) 1 * w116444 (ad L ℚ_[l] d.F) (-1) * w116444 (ad L ℚ_[l] d.E) 1 := by
    rw [hs]; simp only [Units.val_mul, w694725, w704305]
  have w495200 : ad L ℚ_[l] d.E *ᵥ d.x = -((2 : ℚ_[l]) • d.E) := by
    rw [w581521.L.w605519, w188363.1 w238992]; norm_num
  have hXE : ad L ℚ_[l] d.E *ᵥ d.E = 0 := w581521.L.w567354 _
  have w108896 : ad L ℚ_[l] d.F *ᵥ d.x = (2 : ℚ_[l]) • d.F := by
    rw [w581521.L.w605519, w188363.1 w392273]; norm_num
  have hYE : ad L ℚ_[l] d.F *ᵥ d.E = -d.x := by rw [w581521.L.w605519, hEF]
  have w929447 : ad L ℚ_[l] d.F *ᵥ d.F = 0 := w581521.L.w567354 _
  have hsx : s.1 *ᵥ d.x = -d.x := by
    have s1 : w116444 (ad L ℚ_[l] d.E) 1 *ᵥ d.x = d.x - (2 : ℚ_[l]) • d.E := by
      rw [w750434]; simp only [w495200, hXE, mulVec_neg, mulVec_smul, smul_zero, neg_zero]; module
    have s2 : w116444 (ad L ℚ_[l] d.F) (-1) *ᵥ (d.x - (2 : ℚ_[l]) • d.E) = -d.x - (2 : ℚ_[l]) • d.E := by
      rw [w750434]; simp only [mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul, w108896, hYE, w929447, smul_zero]; module
    have w624511 : w116444 (ad L ℚ_[l] d.E) 1 *ᵥ (-d.x - (2 : ℚ_[l]) • d.E) = -d.x := by
      rw [w750434]; simp only [mulVec_sub, mulVec_neg, mulVec_smul, w495200, hXE, smul_zero, neg_zero, sub_zero]; module
    rw [w202965, ← mulVec_mulVec, ← mulVec_mulVec, s1, s2, w624511]
  have hHs : w581521.L.w954675 L s.1 := hsG.1.1
  have w221939 : ∀ {i : ℤ} {y : w295602 n ℚ_[l]}, y ∈ wt L d.x i → s.1 *ᵥ y ∈ wt L d.x (-i) := fun {i y} hy => by
    have e := congrArg (· *ᵥ y) (hHs d.x)
    simp only [← mulVec_mulVec, hsx, w581521.L.w846479, neg_mulVec, w188363.1 hy, mulVec_smul] at e
    rw [w188363, Int.cast_neg, neg_smul, e, neg_neg]
  have w393951 : ad L ℚ_[l] d.E *ᵥ d.h = 0 := by rw [w581521.L.w605519, w188363.1 w515585]; simp
  have w450578 : ad L ℚ_[l] d.F *ᵥ d.h = 0 := by rw [w581521.L.w605519, w188363.1 w023467]; simp
  have w800729 : s.1 *ᵥ d.h = d.h := by
    rw [w202965, ← mulVec_mulVec, ← mulVec_mulVec, w245162 w393951, w245162 w450578, w245162 w393951]
  have w597125 : s ∈ v817048 d.h := ⟨w800729, by
    change (s⁻¹).1 *ᵥ d.h = d.h
    conv_lhs => rw [← w800729]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]⟩
  have w893964 : d.e₁ *ᵥ d.E = d.E := by
    rw [← ty.mem.2.1, mulVec_mulVec, d.cut.2.2.1]
  have w249255 : d.e₁ *ᵥ d.F = d.F := by
    rw [← ty.mem.2.2.1, mulVec_mulVec, d.cut.2.2.1]
  have hXe : ad L ℚ_[l] d.E * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, w146740 d.cut.1 w893964, sub_self]
  have w356727 : ad L ℚ_[l] d.F * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, w146740 d.cut.1 w249255, sub_self]
  have w210690 : s.1 * (1 - d.e₁) = 1 - d.e₁ := by
    rw [w202965, mul_assoc, mul_assoc, w910389 hXe, w910389 w356727, w910389 hXe]
  have hsδ : s ∈ v888293 {δ.1} := (d.ww.2.2 s hsG).1 w210690 w597125
  have w169195 : w581521.L.w954675 L w.1 := d.ww.1.1.1
  have w105981 : w.1 *ᵥ d.E = d.E := by rw [← ty.mem.2.1, mulVec_mulVec, d.ww.2.1]
  have w631577 : w.1 *ᵥ d.F = d.F := by rw [← ty.mem.2.2.1, mulVec_mulVec, d.ww.2.1]
  have w167091 : Commute w.1 (ad L ℚ_[l] d.E) := by
    show w.1 * ad L ℚ_[l] d.E = ad L ℚ_[l] d.E * w.1
    rw [w169195 d.E, w105981]
  have w381114 : Commute w.1 (ad L ℚ_[l] d.F) := by
    show w.1 * ad L ℚ_[l] d.F = ad L ℚ_[l] d.F * w.1
    rw [w169195 d.F, w631577]
  have hws : Commute w.1 s.1 := by
    rw [w202965]; exact ((w938899 w167091 1).mul_right (w938899 w381114 (-1))).mul_right (w938899 w167091 1)
  have w157203 : s ∈ v888293 {δ.1, w.1} := by
    obtain ⟨h1, h2⟩ := hsδ
    have w860464 : (s : w427199 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h1
    have h2' : ((s⁻¹ : GL (Fin n) ℚ_[l]) : w427199 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h2
    refine ⟨show (s : w427199 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_,
      show ((s⁻¹ : GL (Fin n) ℚ_[l]) : w427199 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_⟩
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 w860464 _ (Set.mem_singleton _)
      · exact hws.eq
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h2' _ (Set.mem_singleton _)
      · exact hws.units_inv_right.eq
  refine ⟨w770321, s, ⟨hsG, w157203⟩, ?_⟩
  rw [d.tt.2.1 hB, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  refine Units.ext ?_
  simp only [Units.val_mul]
  refine w508520 hZ2 fun i _ y hy => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, d.tt.2.2 i y hy, mulVec_smul, mulVec_smul, d.tt.2.2 (-i) _ (w221939 hy),
    smul_smul, ← _root_.zpow_add₀ hl, show (a : ℤ) * i + a * -i = 0 by ring, _root_.zpow_zero, one_smul]

theorem w448008 (w217802 : w643235) : w700140 := w435311 w217802

end w581521.w608183

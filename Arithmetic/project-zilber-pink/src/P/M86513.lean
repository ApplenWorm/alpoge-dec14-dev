import P.M67109
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R]
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ}

theorem w254373 (ν) (u : Rˣ) (i) : H.w857491 ν u * ad H.L R (Pi.single i 1) = ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) : R) • (ad H.L R (Pi.single i 1) * H.w857491 ν u) := by
  rw [w689330]
  ext a b
  by_cases e : H.L.c i a b = 0
  · simp [w555103.w857491, e]
  · simp [w555103.w857491, H.w779923 _ _ _ e, _root_.zpow_add, mul_comm, mul_left_comm]
theorem w869895 (ν) (u : Rˣ) : w954675 H.L (H.w857491 ν u) := w033987 fun i => by
  rw [w254373, w555103.w857491, diagonal_mulVec_single, ← smul_eq_mul _ (1 : R), Pi.single_smul, w758509, smul_mul_assoc]
theorem w019502 (ν) (u v : Rˣ) : H.w857491 ν u * H.w857491 ν v = H.w857491 ν (u * v) := by simp [w555103.w857491, _root_.mul_zpow]
theorem w571527 (ν μ) (u : Rˣ) : H.w857491 ν u * H.w857491 μ u = H.w857491 (ν + μ) u := by simp [w555103.w857491, _root_.zpow_add]
theorem w880083 (ν) : H.w857491 ν (1 : Rˣ) = 1 := by simp [w555103.w857491]
theorem w287013 {g : w427199 n R} {c : R} (h : g * ad H.L R (Pi.single i 1) = c • (ad H.L R (Pi.single j 1) * g)) (a : R) : g * x H i a = x H j (c * a) * g := by
  simp only [x, pow_two, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc g, h, mul_assoc _ g,
    smul_smul, mul_assoc (ad H.L R (Pi.single j 1))]
  congr 2 <;> ring_nf
theorem w382173 (ν) (u : Rˣ) (i) (a : R) : H.w857491 ν u * x H i a = x H i ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) * a) * H.w857491 ν u :=
  w287013 (w254373 ν u i) a

theorem v219263 {X Y : w427199 n R} {h μ a b u w : R} (hh : 2 * h = 1) (hu : u = 1 + μ * a * b)
    (hw : u * w = 1) {v : w295602 n R} (k : ℕ) (hk : k ≤ 2) (x0 : X *ᵥ v = 0) (x1 : X *ᵥ Y *ᵥ v = (k * μ) • v)
    (w838305 : X *ᵥ Y *ᵥ Y *ᵥ v = ((2 * k - 2) * μ) • Y *ᵥ v) (w223984 : k = 0 → Y *ᵥ v = 0) (y2 : k ≤ 1 → Y *ᵥ Y *ᵥ v = 0) :
    (1 + a • X + (h * a ^ 2) • X ^ 2) *ᵥ (1 + b • Y + (h * b ^ 2) • Y ^ 2) *ᵥ v =
      u ^ k • (1 + (b * w) • Y + (h * (b * w) ^ 2) • Y ^ 2) *ᵥ v := by
  simp only [pow_two X, pow_two Y, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_add,
    mulVec_smul, x0, x1, w838305, mulVec_zero, smul_zero, add_zero]
  interval_cases k
  · simp [w223984 rfl]
  · simp only [y2 le_rfl]
    match_scalars <;> first | linear_combination -hu | linear_combination (-b) * hw
  · match_scalars
    · linear_combination (-u - 1 - μ * a * b) * hu + (μ * a * b) ^ 2 * (2 * h + 1) * hh
    · linear_combination (-b) * hu - b * u * hw + a * b ^ 2 * μ * hh
    · linear_combination (-h * b ^ 2 * (u * w + 1)) * hw
variable (H R ν) in
def w654877 (k : ℤ) : Submodule R (w295602 n R) := .pi {a | H.wt a ⬝ᵥ ν ≠ k} ⊥
theorem w053976 {k d : ℤ} {v : w295602 n R} (h : v ∈ w654877 H R ν k) (e : H.wt i ⬝ᵥ ν = d) : ad H.L R (Pi.single i 1) *ᵥ v ∈ w654877 H R ν (k + d) :=
  fun a ha => show _ ⬝ᵥ _ = (0 : R) from Finset.sum_eq_zero fun b _ => by
    by_cases c : H.wt b ⬝ᵥ ν = k
    · exact mul_eq_zero_of_left (w911262 (S := {H.wt i}) rfl a b fun f => ha (by
        rw [sub_eq_iff_eq_add.1 f, add_dotProduct, e, c, add_comm])) _
    · exact mul_eq_zero_of_right _ (h b c)
theorem w159138 {k : ℤ} {v : w295602 n R} (h : v ∈ w654877 H R ν k) (f : ℤ → R) : (diagonal fun a => f (H.wt a ⬝ᵥ ν)) *ᵥ v = f k • v :=
  funext fun a => by
    by_cases c : H.wt a ⬝ᵥ ν = k
    · simp [mulVec_diagonal, c]
    · simp [mulVec_diagonal, show v a = 0 from h a c]
theorem w333735 (i) : ad H.L R (Pi.single i 1) *ᵥ Pi.single i 1 = 0 := funext fun a => by
  have := H.L.alt i i a
  simp [w689330, show H.L.c i a i = 0 by omega]
theorem w051010 (s) : Pi.single s (1 : R) ∈ w654877 H R ν (H.wt s ⬝ᵥ ν) := fun _ f => Pi.single_eq_of_ne (fun g => f (by rw [g])) _
theorem w129986.v480196 (c : w129986 H i j m ν) : H.wt j = -H.wt i := eq_neg_of_add_eq_zero_right c.w224517
theorem w129986.v579514 (c : w129986 H i j m ν) : H.wt i ≠ 0 := fun f => by simpa [f] using c.two
theorem w129986.w367541 (c : w129986 H i j m ν) : H.wt j ⬝ᵥ ν = -2 := by rw [c.v480196, neg_dotProduct, c.two]
theorem w129986.v314753 (c : w129986 H i j m ν) : H.wt j ≠ 0 := fun f => by simpa [f] using c.w367541
theorem w129986.z (c : w129986 H i j m ν) {k v} (h : v ∈ w654877 H R ν k) (f : k < -2 ∨ 2 < k) : v = 0 := funext fun a => h a fun g => by
  have := c.w236842 a; omega
theorem w129986.w162415 (c : w129986 H i j m ν) (γ : w161820 H R) {μ : R} (w066881 : 2 * μ = m) {k v} (h : v ∈ w654877 H R ν k) :
    ad H.L R (Pi.single i 1) *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = ad H.L R (Pi.single j 1) *ᵥ ad H.L R (Pi.single i 1) *ᵥ v + (k * μ) • v := by
  rw [← sub_eq_iff_eq_add', mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, ← w159138 h fun k => k * μ, w689330, w689330]
  congr 1
  ext s t
  have := congrArg (Int.cast : ℤ → R) (congrFun₂ c.w059037 s t)
  refine γ.two.mul_left_cancel ?_
  by_cases f : s = t <;> simpa [f, Matrix.mul_apply, ← w066881, mul_comm, mul_left_comm, mul_assoc, -zsmul_eq_mul] using this
theorem w161820.v229546 (γ : w161820 H R) {a : R} (h : IsUnit a) : ∃ μ : R, 2 * μ = a ∧ IsUnit μ :=
  ⟨Ring.inverse 2 * a, by rw [← mul_assoc, Ring.mul_inverse_cancel _ γ.two, one_mul], γ.two.ringInverse.mul h⟩
theorem w129986.v122109 (c : w129986 H i j m ν) (γ : w161820 H R) (hm : IsUnit (m : R)) (a b : R) (u : Rˣ) (e : 2 * u.1 = 2 + m * a * b) :
    x H i a * x H j b = x H j (b * u⁻¹.1) * H.w857491 ν u * x H i (a * u⁻¹.1) := by
  have hh := Ring.mul_inverse_cancel _ γ.two
  have hi := c.v579514
  have w367541 := c.w367541
  have hj := c.v314753
  obtain ⟨μ, w066881, mu⟩ := γ.v229546 hm
  have z : ∀ {k v}, v ∈ w654877 H R ν k → k < -2 ∨ 2 < k → v = 0 := c.z
  have w059037 : ∀ {k v}, v ∈ w654877 H R ν k → ad H.L R (Pi.single i 1) *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = ad H.L R (Pi.single j 1) *ᵥ ad H.L R (Pi.single i 1) *ᵥ v + (k * μ) • v := c.w162415 γ w066881
  have top : ∀ (k : ℕ) {v}, k ≤ 2 → v ∈ w654877 H R ν k → ad H.L R (Pi.single i 1) *ᵥ v = 0 →
      (x H i a * x H j b) *ᵥ v = (x H j (b * u⁻¹.1) * H.w857491 ν u * x H i (a * u⁻¹.1)) *ᵥ v := fun k v hk h x0 => by
    have h1 := w053976 h w367541
    have x1 := w059037 h
    have w838305 := w059037 h1
    rw [x0, mulVec_zero, zero_add] at x1
    rw [x1, mulVec_smul, ← add_smul] at w838305
    have y2 : k ≤ 1 → ad H.L R (Pi.single j 1) *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = 0 := fun f => z (w053976 h1 w367541) (by omega)
    have := v219263 (X := ad H.L R (Pi.single i 1)) (Y := ad H.L R (Pi.single j 1)) (a := a) (b := b) hh
      (γ.two.mul_left_cancel (by rw [e, ← w066881]; ring)) u.mul_inv k hk x0 (by simpa using x1)
      (w838305.trans (by congr 1; push_cast; ring)) (fun f => (γ.two.mul mu).neg.smul_eq_zero.1 (by
        rw [y2 (by omega), mulVec_zero, f] at w838305; rw [w838305]; congr 1; push_cast; ring)) y2
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, show x H i (a * u⁻¹.1) *ᵥ v = v by
      simp [x, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, x0], w555103.w857491, w159138 h fun k => ((u ^ k : Rˣ) : R), mulVec_smul]
    simpa only [x, zpow_natCast, Units.val_pow_eq_pow_val] using this
  have p1 := (γ.w335191 hi a).mul (γ.w335191 hj b)
  have p2 := ((γ.w335191 hj (b * u⁻¹.1)).mul (w869895 ν u)).mul (γ.w335191 hi (a * u⁻¹.1))
  have sg : ∀ s, Pi.single s (1 : R) ∈ w654877 H R ν (H.wt s ⬝ᵥ ν) := w051010
  have fj : (x H i a * x H j b) *ᵥ Pi.single j 1 = (x H j (b * u⁻¹.1) * H.w857491 ν u * x H i (a * u⁻¹.1)) *ᵥ Pi.single j 1 := by
    have s0 := w367541 ▸ sg j
    have s1 := w053976 s0 c.two
    have s2 := w053976 s1 c.two
    have w277002 := w059037 s0
    have w747348 := w059037 s1
    rw [w333735, mulVec_zero, eq_comm, add_eq_zero_iff_eq_neg] at w277002
    rw [w277002, mulVec_neg, mulVec_smul, eq_comm, ← eq_sub_iff_add_eq] at w747348
    have d := fun k v (h : v ∈ w654877 H R ν k) => w159138 h fun k => ((u ^ k : Rˣ) : R)
    simp only [← mulVec_mulVec, x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), one_mulVec, w333735, mulVec_zero, smul_zero,
      add_zero, mulVec_add, mulVec_smul, w555103.w857491, d _ _ s0, d _ _ s1, d _ _ s2, w277002, w747348, mulVec_neg, mulVec_sub]
    have hw := u.mul_inv
    have hu : u.1 = 1 + μ * a * b := γ.two.mul_left_cancel (by rw [e, ← w066881]; ring)
    norm_num only
    rw [zpow_zero, _root_.zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_one]
    generalize u⁻¹.1 = w at *
    generalize Ring.inverse (2 : R) = h at *
    match_scalars <;> grind
  generalize x H i a * x H j b = P at *
  generalize x H j (b * u⁻¹.1) * H.w857491 ν u * x H i (a * u⁻¹.1) = Q at *
  have w807418 : ∀ {v}, P *ᵥ v = Q *ᵥ v → P *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = Q *ᵥ ad H.L R (Pi.single j 1) *ᵥ v := fun h => by rw [p1.w059037, p2.w059037, fj, h]
  have cn : ∀ {t : R} {v}, IsUnit t → P *ᵥ t • v = Q *ᵥ t • v → P *ᵥ v = Q *ᵥ v := fun f h =>
    f.smul_left_cancel.1 (by rwa [mulVec_smul, mulVec_smul] at h)
  have t2 := fun v (h : v ∈ w654877 H R ν 2) => top 2 le_rfl h (z (w053976 h c.two) (by omega))
  have t1 := fun v (h : v ∈ w654877 H R ν 1) => top 1 one_le_two h (z (w053976 h c.two) (by omega))
  have t0 : ∀ v ∈ w654877 H R ν 0, P *ᵥ v = Q *ᵥ v := fun v h => by
    have h2 := w053976 h c.two
    have := top 0 zero_le_two (sub_mem (Submodule.smul_mem _ (2 * μ) h) (w053976 h2 w367541)) (by
      rw [mulVec_sub, w059037 h2, z (w053976 h2 c.two) (by omega), mulVec_smul]; simp)
    rw [mulVec_sub, mulVec_sub, w807418 (t2 _ h2), sub_left_inj] at this
    exact cn (γ.two.mul mu) this
  have w482155 : ∀ {k v}, v ∈ w654877 H R ν k → k < 0 → IsUnit ((k : R) * μ) → P *ᵥ ad H.L R (Pi.single i 1) *ᵥ v = Q *ᵥ ad H.L R (Pi.single i 1) *ᵥ v → P *ᵥ v = Q *ᵥ v :=
    fun h f g t => cn g (by
      have := w059037 h
      rw [z (w053976 h w367541) (by omega), mulVec_zero, eq_comm, add_eq_zero_iff_neg_eq] at this
      rw [← this, mulVec_neg, mulVec_neg, w807418 t])
  refine Matrix.ext_of_mulVec_single fun s => ?_
  have h := sg s
  obtain ⟨l1, w079641⟩ := c.w236842 s
  generalize H.wt s ⬝ᵥ ν = k at *
  interval_cases k
  exacts [w482155 h (by omega) (by simpa using (γ.two.mul mu).neg) (t0 _ (w053976 h c.two)),
    w482155 h (by omega) (by simpa using mu) (t1 _ (w053976 h c.two)), t0 _ h, t1 _ h, t2 _ h]

end w581521.w476069

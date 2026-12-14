import Mathlib
import P.M39599
import P.M91952
import P.M84747
set_option autoImplicit false
noncomputable section
namespace w581521.w248003
open Matrix
open w209888 (w490593 w732326)

theorem w152332 {n : ℕ} (N : ℕ) (A B : w427199 n ℤ) :
    w217210 N A B ↔ (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  constructor
  · intro h; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]; simpa [Matrix.sub_apply] using h i j
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm] at this; simpa [Matrix.sub_apply] using this

theorem w950115 (D : w063846) (M : ℕ) (γ : w473129 D.n) (h : γ ∈ D.w499190 M) :
    (∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) ∧ w217210 M γ.1 1 := by
  unfold w063846.w499190 at h
  induction h using Subgroup.closure_induction with
  | mem x hx => exact ⟨hx.1.1, hx.2⟩
  | one => exact ⟨fun x => by simp, fun i j => by simp⟩
  | mul x y _ _ hx hy =>
    refine ⟨fun a => ?_, ?_⟩
    · rw [Units.val_mul, Matrix.mul_assoc, hy.1 a, ← Matrix.mul_assoc, hx.1, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    · rw [w152332] at hx hy ⊢
      rw [Units.val_mul, map_mul, hx.2, hy.2, map_one, mul_one]
  | inv x _ hx =>
    refine ⟨fun a => ?_, ?_⟩
    · have h1 := hx.1 ((x⁻¹).1 *ᵥ a)
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at h1
      have h2 : (x⁻¹).1 * x.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h3 : x.1 * (x⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc (x⁻¹).1 * ad D.L ℤ a = (x⁻¹).1 * (ad D.L ℤ a * x.1) * (x⁻¹).1 := by
            rw [Matrix.mul_assoc (x⁻¹).1, Matrix.mul_assoc (ad D.L ℤ a), h3, Matrix.mul_one]
        _ = (x⁻¹).1 * (x.1 * ad D.L ℤ ((x⁻¹).1 *ᵥ a)) * (x⁻¹).1 := by rw [h1]
        _ = ad D.L ℤ ((x⁻¹).1 *ᵥ a) * (x⁻¹).1 := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    · rw [w152332] at hx ⊢
      have h2 : (x⁻¹).1 * x.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have := congrArg (Int.castRingHom (ZMod M)).mapMatrix h2
      rw [map_mul, hx.2, map_one, mul_one] at this; rw [map_one]; exact this

theorem w878112 {n : ℕ} (S : w427199 n ℤ) (m : ℕ) (h3 : ¬ 3 ∣ m)
    (hS : (Int.castRingHom (ZMod 3)).mapMatrix S = (m : ZMod 3) • (1 : w427199 n (ZMod 3))) : S.det ≠ 0 := by
  intro h0
  have h1 : ((S.det : ℤ) : ZMod 3) = ((m : ZMod 3)) ^ n := by
    have := RingHom.map_det (Int.castRingHom (ZMod 3)) S
    rw [hS, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at this
    simpa using this
  rw [h0, Int.cast_zero] at h1
  have hm : (m : ZMod 3) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact h3
  exact pow_ne_zero n hm h1.symm

theorem w127144 {n : ℕ} (A S : w427199 n ℤ) (hd : S.det ≠ 0) (h : A * S = 0) : A = 0 := by
  have : A * (S * S.adjugate) = 0 := by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at this
  exact (smul_eq_zero.mp this).resolve_left hd

theorem w905494 {n : ℕ} (Y : w427199 n (ZMod 3)) : (3 : ℤ) • Y = 0 := by
  have h : (3 : ZMod 3) = 0 := rfl
  ext i j; simp [zsmul_eq_mul, h]

theorem w390099 {n : ℕ} (δ : w473129 n) (h1 : w217210 3 δ.1 1) (h3 : δ ^ 3 = 1) : δ = 1 := by
  obtain ⟨B, hB⟩ : ∃ B : w427199 n ℤ, δ.1 = 1 + (3 : ℤ) • B := by
    refine ⟨Matrix.of fun i j => (δ.1 - 1) i j / 3, ?_⟩
    ext i j
    have := Int.mul_ediv_cancel' (h1 i j)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Nat.cast_ofNat] at this ⊢
    rw [this, Matrix.sub_apply]; ring
  have w573381 : δ.1 ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, h3, Units.val_one]
  rw [hB] at w573381
  have hE : B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) = 0 := by
    have w004267 : (9 : ℤ) • (B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2)) = (1 + (3 : ℤ) • B) ^ 3 - 1 := by noncomm_ring
    rw [w573381, sub_self] at w004267
    exact (smul_eq_zero.mp w004267).resolve_left (by norm_num)
  have hd : (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2 : w427199 n ℤ).det ≠ 0 := by
    apply w878112 _ 1 (by norm_num)
    rw [map_add, map_add, map_zsmul, map_zsmul, w905494, w905494, map_one]; simp
  have hB0 := w127144 _ _ hd hE
  apply Units.ext; rw [hB, hB0]; simp

theorem w385569 {n : ℕ} (γ : w473129 n) (h1 : w217210 3 γ.1 1) : ∀ m : ℕ, 0 < m → γ ^ m = 1 → γ = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hγ
    by_cases h3 : 3 ∣ m
    · obtain ⟨m', rfl⟩ := h3
      have hδ : γ ^ m' = 1 := by
        apply w390099
        · rw [w152332] at h1 ⊢; rw [Units.val_pow_eq_pow_val, map_pow, h1, map_one, one_pow]
        · rw [← pow_mul, mul_comm]; exact hγ
      exact ih m' (by omega) (by omega) hδ
    · have hS := mul_geom_sum γ.1 m
      rw [← Units.val_pow_eq_pow_val, hγ, Units.val_one, sub_self] at hS
      have hd := w878112 (∑ i ∈ Finset.range m, γ.1 ^ i) m h3 (by
        rw [w152332, map_one] at h1
        rw [map_sum]; simp only [map_pow, h1, one_pow, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul])
      exact Units.ext (sub_eq_zero.mp (w127144 _ _ hd hS))

theorem w736736 {n : ℕ} (L : w148367 n) (R : Type) [CommRing R] (x z : w295602 n R) :
    ad L R (x + z) = ad L R x + ad L R z := by
  unfold ad; simp [add_smul, Finset.sum_add_distrib]

theorem w910479 {n : ℕ} (L : w148367 n) (R : Type) [CommRing R] (t : R) (x : w295602 n R) :
    ad L R (t • x) = t • ad L R x := by
  unfold ad; simp [Finset.smul_sum, smul_smul]

theorem w735317 {n : ℕ} (L : w148367 n) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : w295602 n R) :
    ad L S (f ∘ a) = f.mapMatrix (ad L R a) := by
  unfold ad; ext i j
  simp [Matrix.sum_apply, map_sum, Matrix.smul_apply, Matrix.map_apply, RingHom.mapMatrix_apply]

def w144019 {n : ℕ} (L : w148367 n) (R : Type) [CommRing R] : w295602 n R →ₗ[R] w427199 n R where
  toFun := ad L R
  map_add' := w736736 L R
  map_smul' := w910479 L R

theorem w025645 {n : ℕ} (L : w148367 n) (R : Type) [CommRing R] (γ : w427199 n ℤ)
    (h : ∀ x, γ * ad L ℤ x = ad L ℤ (γ *ᵥ x) * γ) (x : w295602 n R) :
    (Int.castRingHom R).mapMatrix γ * ad L R x =
      ad L R ((Int.castRingHom R).mapMatrix γ *ᵥ x) * (Int.castRingHom R).mapMatrix γ := by
  set g := (Int.castRingHom R).mapMatrix γ with hg
  have key : (LinearMap.mulLeft R g).comp (w144019 L R) =
      (LinearMap.mulRight R g).comp ((w144019 L R).comp (Matrix.mulVecLin g)) := by
    apply (Pi.basisFun R (Fin n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      Matrix.mulVecLin_apply, w144019, LinearMap.coe_mk, AddHom.coe_mk]
    have e : (Pi.single i 1 : w295602 n R) = (Int.castRingHom R) ∘ (Pi.single i 1 : w295602 n ℤ) := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_apply, hj]
    have e2 : g *ᵥ ((Int.castRingHom R) ∘ (Pi.single i 1 : w295602 n ℤ)) = (Int.castRingHom R) ∘ (γ *ᵥ Pi.single i 1) := by
      ext j; rw [Function.comp_apply, RingHom.map_mulVec]; rfl
    rw [e, e2, w735317, w735317, hg, ← map_mul, h, map_mul]
  have := congrArg (fun φ => φ x) key
  simpa [w144019] using this

theorem w417173 {n : ℕ} (L : w148367 n) (R : Type) [CommRing R] (x z : w295602 n R) :
    x ⬝ᵥ (w825663 L R *ᵥ z) = (ad L R x * ad L R z).trace := by
  have ht : ∀ i j, ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map Int.cast).trace = ((L.c i * L.c j).trace : R) := by
    intro i j
    change ((Int.castRingHom R).mapMatrix (L.c i) * (Int.castRingHom R).mapMatrix (L.c j)).trace = _
    rw [← map_mul]; simp [Matrix.trace, Matrix.diag, map_sum, RingHom.mapMatrix_apply]
  unfold w825663 ad
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, ht]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

theorem w850668 (D : w063846) (δ : w473129 D.n) (hA : ∀ x, δ.1 * ad D.L ℤ x = ad D.L ℤ (δ.1 *ᵥ x) * δ.1)
    (y : w295602 D.n ℝ) (hy : v089970 δ y = y) (x : w295602 D.n ℝ) :
    ((Int.castRingHom ℝ).mapMatrix δ.1 *ᵥ x) ⬝ᵥ (D.w569409 y *ᵥ ((Int.castRingHom ℝ).mapMatrix δ.1 *ᵥ x)) =
      x ⬝ᵥ (D.w569409 y *ᵥ x) := by
  set g := (Int.castRingHom ℝ).mapMatrix δ.1 with hg
  set gi := (Int.castRingHom ℝ).mapMatrix (δ⁻¹).1 with hgi
  have h1 : g * gi = 1 := by rw [hg, hgi, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have w180920 := w025645 D.L ℝ δ.1 hA
  have hgy : g *ᵥ y = y := hy
  have hcomm : g * ad D.L ℝ y = ad D.L ℝ y * g := by rw [w180920, hgy]
  have hconj : ∀ v, ad D.L ℝ (g *ᵥ v) = g * ad D.L ℝ v * gi := by
    intro v; rw [w180920, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hB : ∀ u v, (g *ᵥ u) ⬝ᵥ (w825663 D.L ℝ *ᵥ (g *ᵥ v)) = u ⬝ᵥ (w825663 D.L ℝ *ᵥ v) := by
    intro u v
    rw [w417173, w417173, hconj, hconj]
    have : g * ad D.L ℝ u * gi * (g * ad D.L ℝ v * gi) = g * (ad D.L ℝ u * ad D.L ℝ v * gi) := by
      have h2 : gi * g = 1 := mul_eq_one_comm.mp h1
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc gi g, h2, Matrix.one_mul]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc (ad D.L ℝ u * ad D.L ℝ v) gi g, mul_eq_one_comm.mp h1, Matrix.mul_one]
  have w009678 : g * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) = (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) * g := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, pow_two,
      ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  unfold w063846.w569409
  simp only [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec]
  rw [show (1 + (2:ℝ) • ad D.L ℝ y ^ 2) *ᵥ (g *ᵥ x) = g *ᵥ ((1 + (2:ℝ) • ad D.L ℝ y ^ 2) *ᵥ x) by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, w009678], hB]

theorem w463249 {n : ℕ} (P : w427199 n ℝ) (hP : P.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : w295602 n ℝ, c * ‖x‖ ^ 2 ≤ x ⬝ᵥ (P *ᵥ x) := by
  have w894379 : Continuous fun x : w295602 n ℝ => x ⬝ᵥ (P *ᵥ x) := by fun_prop
  have hpos : ∀ x : w295602 n ℝ, x ≠ 0 → 0 < x ⬝ᵥ (P *ᵥ x) := fun x hx => by
    simpa using hP.dotProduct_mulVec_pos hx
  have hhom : ∀ (t : ℝ) (x : w295602 n ℝ), (t • x) ⬝ᵥ (P *ᵥ (t • x)) = t ^ 2 * (x ⬝ᵥ (P *ᵥ x)) := by
    intro t x; rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  by_cases w713276 : (Metric.sphere (0 : w295602 n ℝ) 1).Nonempty
  · obtain ⟨x₀, hx₀, w159613⟩ := (isCompact_sphere (0 : w295602 n ℝ) 1).exists_isMinOn w713276 w894379.continuousOn
    have w867179 : x₀ ≠ 0 := by
      intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hx₀; norm_num at hx₀
    refine ⟨_, hpos x₀ w867179, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : w295602 n ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have := w159613 hu
      simp only [Set.mem_setOf_eq] at this
      rw [hhom] at this
      have e : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      calc x₀ ⬝ᵥ (P *ᵥ x₀) * ‖x‖ ^ 2 ≤ (‖x‖⁻¹ ^ 2 * (x ⬝ᵥ (P *ᵥ x))) * ‖x‖ ^ 2 := by gcongr
        _ = x ⬝ᵥ (P *ᵥ x) := by field_simp
  · refine ⟨1, one_pos, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · exfalso; apply w713276; refine ⟨‖x‖⁻¹ • x, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']

theorem w318930 {n : ℕ} (γ : w473129 n) (B : ℕ) (hB : ∀ k : ℕ, ∀ i j, |((γ ^ k).1 i j)| ≤ B) :
    ∃ m, 0 < m ∧ γ ^ m = 1 := by
  have hS : (Set.range (fun f : Fin n → Fin n → Finset.Icc (-(B : ℤ)) B => (Matrix.of fun i j => (f i j : ℤ) : w427199 n ℤ))).Finite :=
    Set.finite_range _
  obtain ⟨a, b, hab, he⟩ := hS.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => (γ ^ k).1)
    (fun k => Set.mem_range.mpr ⟨fun i j => ⟨(γ ^ k).1 i j, Finset.mem_Icc.mpr (abs_le.mp (hB k i j))⟩, by ext; simp⟩)
  refine ⟨b - a, by omega, ?_⟩
  have h : γ ^ a = γ ^ b := Units.ext he
  rw [← Nat.add_sub_cancel' hab.le, pow_add] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem w765954 (D : w063846) (γ : w473129 D.n) (hγ : γ ∈ D.w499190 3) (y : w295602 D.n ℝ) (hy : y ∈ D.X) (h : v089970 γ y = y) :
    γ = 1 := by
  have h3 := (w950115 D 3 γ hγ).2
  have w557215 : y ∈ w715738 D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨c, hc, hQ⟩ := w463249 (D.w569409 y) w557215.2
  have w462571 : ∀ k : ℕ, v089970 (γ ^ k) y = y := by
    intro k; induction k with
    | zero => simp [v089970]
    | succ k ih =>
      have h' : γ.1.map (Int.castRingHom ℝ) *ᵥ y = y := h
      have ih' : (γ ^ k).1.map (Int.castRingHom ℝ) *ᵥ y = y := ih
      rw [pow_succ]; unfold v089970
      show ((γ ^ k).1 * γ.1).map (Int.castRingHom ℝ) *ᵥ y = y
      rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, h', ih']
  set T : ℝ := ∑ j, (Pi.single j 1 : w295602 D.n ℝ) ⬝ᵥ (D.w569409 y *ᵥ Pi.single j 1) / c
  have hb : ∀ k : ℕ, ∀ i j, |((γ ^ k).1 i j)| ≤ ⌈T⌉₊ := by
    intro k i j
    have hl := (w950115 D 3 (γ ^ k) (Subgroup.pow_mem _ hγ k)).1
    have hq := w850668 D (γ ^ k) hl y (w462571 k) (Pi.single j 1)
    set v := (Int.castRingHom ℝ).mapMatrix (γ ^ k).1 *ᵥ Pi.single j 1
    have w731994 : v i = ((γ ^ k).1 i j : ℝ) := by simp [v, Matrix.mulVec_single, RingHom.mapMatrix_apply]
    have h1 := hQ v
    rw [hq] at h1
    have w865778 : |v i| ≤ ‖v‖ := by have := norm_le_pi_norm v i; rwa [Real.norm_eq_abs] at this
    have hj : (Pi.single j 1 : w295602 D.n ℝ) ⬝ᵥ (D.w569409 y *ᵥ Pi.single j 1) / c ≤ T := by
      apply Finset.single_le_sum (f := fun j => (Pi.single j 1 : w295602 D.n ℝ) ⬝ᵥ (D.w569409 y *ᵥ Pi.single j 1) / c)
        (fun j _ => div_nonneg (le_of_lt (by
          have := hQ (Pi.single j 1); have hp := w463249 (D.w569409 y) w557215.2
          exact lt_of_lt_of_le (mul_pos hc (by simp)) this)) hc.le) (Finset.mem_univ j)
    have hsq : ((γ ^ k).1 i j : ℝ) ^ 2 ≤ T := by
      rw [← w731994]
      calc v i ^ 2 = |v i| ^ 2 := (sq_abs _).symm
        _ ≤ ‖v‖ ^ 2 := by gcongr
        _ ≤ _ := by rw [le_div_iff₀ hc]; linarith
        _ ≤ T := hj
    have hz : |((γ ^ k).1 i j)| ≤ ((γ ^ k).1 i j) ^ 2 := by
      by_cases ha : (γ ^ k).1 i j = 0
      · simp [ha]
      · have := Int.one_le_abs ha; nlinarith [sq_abs ((γ ^ k).1 i j)]
    have w484762 : (|((γ ^ k).1 i j)| : ℝ) ≤ ⌈T⌉₊ := by
      calc (|((γ ^ k).1 i j)| : ℝ) ≤ (((γ ^ k).1 i j) ^ 2 : ℤ) := by exact_mod_cast hz
        _ ≤ T := by push_cast; exact hsq
        _ ≤ ⌈T⌉₊ := Nat.le_ceil T
    exact_mod_cast w484762
  obtain ⟨m, hm, w418518⟩ := w318930 γ _ hb
  exact w385569 γ h3 m hm w418518

section canon
variable {D : w063846} (C : D.v410370)

theorem w460913 {n : ℕ} (N : ℕ) (A B : w427199 n ℤ) (hA : w217210 N A 1) (hB : w217210 N B 1) : w217210 N (A * B) 1 := by
  rw [w152332] at *; rw [map_mul, hA, hB, map_one, mul_one]

theorem w807249 {n : ℕ} (N M : ℕ) (h : N ∣ M) (A B : w427199 n ℤ) (hA : w217210 M A B) : w217210 N A B :=
  fun i j => dvd_trans (Int.natCast_dvd_natCast.mpr h) (hA i j)

theorem w756457 {n : ℕ} (N : ℕ) (A B E : w427199 n ℤ) (h1 : w217210 N A B) (h2 : w217210 N B E) : w217210 N A E := by
  rw [w152332] at *; rw [h1, h2]

theorem w049839 {n : ℕ} (N : ℕ) (A B : w427199 n ℤ) (h1 : w217210 N A B) : w217210 N B A := by
  rw [w152332] at *; rw [h1]

theorem w948044 (M : ℕ) (h : 3 ∣ M) : D.w499190 M ≤ D.w499190 3 := by
  unfold w063846.w499190; apply Subgroup.closure_mono
  intro γ hγ; exact ⟨hγ.1, w807249 3 M h _ _ hγ.2⟩

theorem w567199 (γ : w473129 D.n) (y : w295602 D.n ℝ) : v089970 γ⁻¹ (v089970 γ y) = y := by
  unfold v089970
  show (γ⁻¹).1.map (Int.castRingHom ℝ) *ᵥ (γ.1.map (Int.castRingHom ℝ) *ᵥ y) = y
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one] <;> simp

theorem w272275 {κ : Type} (x : κ → ℂ) (hx : x ≠ 0) (σ : ℂ ≃+* ℂ)
    (hσ : ∀ i j, σ (x i / x j) = x i / x j) : w810138.w478944 x (fun i => σ (x i)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have w115057 : σ (x j) ≠ 0 := by simpa using hj
  refine ⟨σ (x j) / x j, div_ne_zero w115057 hj, ?_⟩
  funext i
  have h := hσ i j
  rw [map_div₀] at h
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp at h ⊢
  linear_combination h

theorem w309663 {κ : Type} (x y z : κ → ℂ) (h1 : w810138.w478944 x y) (h2 : w810138.w478944 y z) : w810138.w478944 x z := by
  obtain ⟨s, hs, rfl⟩ := h1; obtain ⟨t, ht, rfl⟩ := h2
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

theorem w723712 (σ : ℂ ≃+* ℂ) (y : w295602 D.n ℝ) (u u' : ℕ → w427199 D.n ℤ) (hu : C.w180751 σ y y u)
    (hu' : C.w180751 σ y y u') (N : ℕ) (hN : 0 < N) : w217210 N (u N) (u' N) := by
  obtain ⟨u'', h'', hinv⟩ := C.inv σ y y u' hu'
  have hm := C.mul σ σ.symm y y y u u'' hu h''
  rw [RingEquiv.self_trans_symm] at hm
  have hy := (C.wf _ _ _ _ hu).1
  obtain ⟨γ, hγ, w187941, hcg⟩ := (C.one y hy y _).mp hm
  have h1 : γ = 1 := w765954 D γ hγ y hy w187941.symm
  subst h1
  have e1 := hcg N hN; have e2 := hinv N hN
  rw [w152332] at e1 e2 ⊢
  rw [map_mul, Units.val_one] at e1; rw [map_mul, map_one] at e2
  have w694113 := mul_eq_one_comm.mp e2
  calc (Int.castRingHom (ZMod N)).mapMatrix (u N) = (Int.castRingHom (ZMod N)).mapMatrix (u' N) *
        ((Int.castRingHom (ZMod N)).mapMatrix (u'' N) * (Int.castRingHom (ZMod N)).mapMatrix (u N)) := by
          rw [← mul_assoc, w694113, one_mul]
    _ = _ := by rw [e1, map_one, mul_one]

theorem w595563 (σ : ℂ ≃+* ℂ) (y : w295602 D.n ℝ) (hy : y ∈ D.X) (M : ℕ) (hM : 0 < M) (h3 : 3 ∣ M)
    (hζ : σ (C.ζ M) = C.ζ M) (hr : ∀ i j, σ (C.θ M y i / C.θ M y j) = C.θ M y i / C.θ M y j) :
    ∃ u, C.w180751 σ y y u ∧ w217210 M (u M) 1 := by
  obtain ⟨hex, hconj⟩ := C.ex M σ hM h3 hζ
  obtain ⟨y', u, hu, hcg⟩ := hex y hy
  have hc := hconj y y' u hu hcg
  have hb := (C.base M hM h3).1
  have hθ : C.θ M y ≠ 0 := hb.model.ne y hy
  have hp : w810138.w478944 (C.θ M y) (C.θ M y') := w309663 _ _ _ (w272275 _ hθ σ hr) hc.2.2
  obtain ⟨γ, hγ, hy'⟩ := (hb.sep y hy y' hc.2.1).mp hp
  have w544585 : γ⁻¹ ∈ D.w499190 3 := w948044 M h3 (Subgroup.inv_mem _ hγ)
  have hr' : C.w180751 (RingEquiv.refl ℂ) y' y (fun _ => (γ⁻¹).1) :=
    (C.one y' hc.2.1 y _).mpr ⟨γ⁻¹, w544585, by rw [hy', w567199], fun N _ => fun i j => by simp⟩
  have hm := C.mul σ (RingEquiv.refl ℂ) y y' y u _ hu hr'
  have e : σ.trans (RingEquiv.refl ℂ) = σ := RingEquiv.ext fun _ => rfl
  rw [e] at hm
  exact ⟨_, hm, w460913 M _ _ (w950115 D M _ (Subgroup.inv_mem _ hγ)).2 hcg⟩

theorem w035088 (k : E.w870640) (σ : w239167 k) (a : ℂ) (ha : a ∈ k) : σ.1 a = a := by
  have := (mem_fixingSubgroup_iff w509195).mp σ.2 a ha
  exact this

theorem w550785 (k : E.w870640) (y : w295602 D.n ℝ) (hk : C.w231743 k y) (σ : w239167 k) : ∃ u, C.w180751 σ.1 y y u ∧ w217210 3 (u 3) 1 :=
  w595563 C σ.1 y hk.1 3 (by norm_num) dvd_rfl (w035088 k σ _ hk.2.2.1)
    (fun i j => w035088 k σ _ (hk.2.2.2 i j))

end canon

section padic
variable {l : ℕ} [Fact l.Prime]

abbrev w322141 (l : ℕ) [Fact l.Prime] (j : ℕ) : ℤ_[l] →+* ℤ_[l] ⧸ Ideal.span {(l : ℤ_[l]) ^ j} :=
  Ideal.Quotient.mk _

theorem w679625 (j : ℕ) (a b : ℤ_[l]) : w322141 l j a = w322141 l j b ↔ ‖a - b‖ ≤ (l : ℝ) ^ (-(j : ℤ)) := by
  rw [Ideal.Quotient.eq, PadicInt.norm_le_pow_iff_mem_span_pow]

theorem w561787 (j : ℕ) (a b : ℤ) (h : ((l ^ j : ℕ) : ℤ) ∣ a - b) : w322141 l j (a : ℤ_[l]) = w322141 l j b := by
  rw [w679625, ← Int.cast_sub, PadicInt.norm_int_le_pow_iff_dvd]; exact_mod_cast h

theorem w920070 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt

theorem w319548 (a : ℤ_[l]) (h : ∀ j, w322141 l j a = w322141 l j 0) : a = 0 := by
  have hb : ∀ j : ℕ, ‖a‖ ≤ ((l : ℝ)⁻¹) ^ j := fun j => by
    have := (w679625 j a 0).mp (h j); rw [sub_zero] at this; rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this
  have ht : Filter.Tendsto (fun j : ℕ => ((l : ℝ)⁻¹) ^ j) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ w920070)
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht hb)

theorem w026528 {n : ℕ} (A B : w427199 n ℤ_[l]) (h : ∀ j, (w322141 l j).mapMatrix A = (w322141 l j).mapMatrix B) :
    A = B := by
  ext a b; rw [← sub_eq_zero]; apply w319548; intro j; rw [map_sub, map_zero, sub_eq_zero]
  exact congrFun (congrFun (h j) a) b

theorem w329540 {n : ℕ} (j : ℕ) (A B : w427199 n ℤ) (h : w217210 (l ^ j) A B) :
    (w322141 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix A) =
      (w322141 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix B) := by
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
  apply w561787; simpa [Matrix.sub_apply] using h a b

theorem w801005 (s : ℕ → ℤ) (hs : ∀ j j', j ≤ j' → ((l ^ j : ℕ) : ℤ) ∣ s j' - s j) :
    ∃ z : ℤ_[l], ∀ j, w322141 l j z = w322141 l j (s j) := by
  have hc : CauchySeq (fun j => (s j : ℤ_[l])) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (w920070 (l := l)))
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_eq_norm, ← Int.cast_sub]
    have : ‖((s m - s N : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(N : ℤ)) :=
      PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast hs N m hm)
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this; linarith
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z, fun j => (w679625 j _ _).mpr ?_⟩
  have ht : Filter.Tendsto (fun m => ‖(s m : ℤ_[l]) - s j‖) Filter.atTop (nhds ‖z - s j‖) :=
    (hz.sub_const _).norm
  apply le_of_tendsto ht
  rw [Filter.eventually_atTop]; refine ⟨j, fun m hm => ?_⟩
  rw [← Int.cast_sub]; exact PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast hs j m hm)

theorem w880729 {n : ℕ} (v : ℕ → w427199 n ℤ) (w573381 : ∀ j j', j ≤ j' → w217210 (l ^ j) (v j) (v j')) :
    ∃ Z : w427199 n ℤ_[l], ∀ j, (w322141 l j).mapMatrix Z = (w322141 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix (v j)) := by
  have H : ∀ a b, ∃ z : ℤ_[l], ∀ j, w322141 l j z = w322141 l j (v j a b) := fun a b =>
    w801005 (fun j => v j a b) (fun j j' h => by
      have := w573381 j j' h a b; rw [Matrix.sub_apply] at this; rw [dvd_sub_comm]; exact this)
  choose Z w512847 using H
  refine ⟨Matrix.of Z, fun j => ?_⟩
  ext a b; simpa [RingHom.mapMatrix_apply] using w512847 a b j

theorem w173887 (N : ℕ) (hN : 0 < N) : ∃ e : ℕ, e ∣ e ∧ l ^ e ∣ N ∧
    ∀ x : ℤ_[l], ‖x‖ ≤ (l : ℝ) ^ (-(e : ℤ)) → ‖(x : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖ := by
  obtain ⟨e, t, ht, hNe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' l (Fact.out : l.Prime).ne_one
  refine ⟨e, dvd_rfl, ⟨t, hNe⟩, fun x hx => ?_⟩
  have w147913 : ‖(t : ℤ_[l])‖ = 1 := by
    have h1 : ¬ ‖((t : ℤ) : ℤ_[l])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]; exact_mod_cast ht
    have h2 := PadicInt.norm_le_one (t : ℤ_[l])
    rw [Int.cast_natCast] at h1; linarith [not_lt.mp h1]
  have : ‖(N : ℤ_[l])‖ = (l : ℝ) ^ (-(e : ℤ)) := by
    rw [hNe, Nat.cast_mul, norm_mul, w147913, mul_one, Nat.cast_pow, PadicInt.norm_p_pow]
  rw [← PadicInt.norm_def, ← PadicInt.coe_natCast, ← PadicInt.norm_def, this]; exact hx

end padic

section w162415
variable {n : ℕ} (L : w148367 n)

def w645328 (R : Type) [CommRing R] (g : w427199 n R) (i : Fin n) : Prop :=
  g * ad L R (Pi.single i 1) = ad L R (g *ᵥ Pi.single i 1) * g

theorem w549905 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : Fin n) :
    f ∘ (Pi.single i 1 : w295602 n R) = Pi.single i 1 := by
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem w383260 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : w427199 n R) (v : w295602 n R) :
    f ∘ (M *ᵥ v) = f.mapMatrix M *ᵥ (f ∘ v) := funext fun i => RingHom.map_mulVec f M v i

theorem w418369 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : w427199 n R) (i : Fin n) :
    f.mapMatrix (g * ad L R (Pi.single i 1)) = f.mapMatrix (ad L R (g *ᵥ Pi.single i 1) * g) ↔
      w645328 L S (f.mapMatrix g) i := by
  unfold w645328
  rw [map_mul, map_mul, ← w735317, ← w735317, w383260, w549905]

theorem w018751 (R : Type) [CommRing R] (g : w427199 n R) (hb : ∀ i, w645328 L R g i) (x : w295602 n R) :
    g * ad L R x = ad L R (g *ᵥ x) * g := by
  have key : (LinearMap.mulLeft R g).comp (w144019 L R) =
      (LinearMap.mulRight R g).comp ((w144019 L R).comp (Matrix.mulVecLin g)) := by
    apply (Pi.basisFun R (Fin n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      Matrix.mulVecLin_apply, w144019, LinearMap.coe_mk, AddHom.coe_mk]
    exact hb i
  have := congrArg (fun φ => φ x) key
  simpa [w144019] using this
end w162415

section build
variable {D : w063846} (C : D.v410370) (k : E.w870640) (y : w295602 D.n ℝ) (hk : C.w231743 k y)

def w764765 (σ : w239167 k) : ℕ → w427199 D.n ℤ := Classical.choose (w550785 C k y hk σ)

theorem w176331 (σ : w239167 k) : C.w180751 σ.1 y y (w764765 C k y hk σ) :=
  (Classical.choose_spec (w550785 C k y hk σ)).1

theorem w046464 (l : ℕ) [Fact l.Prime] (σ : w239167 k) :
    ∀ j j', j ≤ j' → w217210 (l ^ j) (w764765 C k y hk σ (l ^ j)) (w764765 C k y hk σ (l ^ j')) := fun j j' h =>
  (C.wf _ _ _ _ (w176331 C k y hk σ)).2.2.2.1 (l ^ j) (l ^ j')
    (pow_pos (Fact.out : l.Prime).pos _) (pow_dvd_pow l h)

def w414761 (l : ℕ) [Fact l.Prime] (σ : w239167 k) : w427199 D.n ℤ_[l] :=
  Classical.choose (w880729 (fun j => w764765 C k y hk σ (l ^ j)) (w046464 C k y hk l σ))

theorem w996128 {n : ℕ} (l j : ℕ) [Fact l.Prime] (A : w427199 n ℤ) :
    (w322141 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix A) =
      ((w322141 l j).comp (Int.castRingHom ℤ_[l])).mapMatrix A := by
  ext a b; rfl

theorem w415908 (l : ℕ) [Fact l.Prime] (σ : w239167 k) (u : ℕ → w427199 D.n ℤ) (hu : C.w180751 σ.1 y y u) (j : ℕ) :
    (w322141 l j).mapMatrix (w414761 C k y hk l σ) = (w322141 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix (u (l ^ j))) := by
  have hs := (Classical.choose_spec (w880729 (fun j => w764765 C k y hk σ (l ^ j)) (w046464 C k y hk l σ))) j
  exact hs.trans (w329540 j _ _ (w723712 C σ.1 y _ _ (w176331 C k y hk σ) hu (l ^ j) (pow_pos (Fact.out : l.Prime).pos _)))

theorem w666116 (l : ℕ) [Fact l.Prime] (σ τ : w239167 k) :
    w414761 C k y hk l (σ * τ) = w414761 C k y hk l σ * w414761 C k y hk l τ := by
  have hm : C.w180751 (σ * τ).1 y y (fun N => w764765 C k y hk σ N * w764765 C k y hk τ N) :=
    C.mul τ.1 σ.1 y y y _ _ (w176331 C k y hk τ) (w176331 C k y hk σ)
  apply w026528; intro j
  rw [w415908 C k y hk l _ _ hm j]; simp only [map_mul]
  rw [w415908 C k y hk l σ _ (w176331 C k y hk σ) j, w415908 C k y hk l τ _ (w176331 C k y hk τ) j]

theorem w873761 (l : ℕ) [Fact l.Prime] : w414761 C k y hk l 1 = 1 := by
  have hm : C.w180751 (1 : w239167 k).1 y y (fun _ => 1) :=
    (C.one y hk.1 y _).mpr ⟨1, Subgroup.one_mem _, by simp [v089970], fun N _ => fun i j => by simp⟩
  apply w026528; intro j
  rw [w415908 C k y hk l _ _ hm j]; simp

theorem w490166 (l : ℕ) [Fact l.Prime] (σ : w239167 k) (i : Fin D.n) : w645328 D.L ℤ_[l] (w414761 C k y hk l σ) i := by
  unfold w645328
  apply w026528; intro j
  rw [w418369, w415908 C k y hk l σ _ (w176331 C k y hk σ) j, w996128, ← w418369, ← w996128,
    ← w996128]
  exact w329540 j _ _ ((C.wf _ _ _ _ (w176331 C k y hk σ)).2.2.2.2 (l ^ j)
    (pow_pos (Fact.out : l.Prime).pos _) (Pi.single i 1)).1

def w933079 (l : ℕ) [Fact l.Prime] : w239167 k →* w427199 D.n ℚ_[l] where
  toFun σ := (PadicInt.Coe.ringHom).mapMatrix (w414761 C k y hk l σ)
  map_one' := by simp only [w873761, map_one]
  map_mul' σ τ := by simp only [w666116, map_mul]

theorem w410971 (l : ℕ) [Fact l.Prime] (σ : w239167 k) (a b : Fin D.n) :
    w933079 C k y hk l σ a b = ((w414761 C k y hk l σ a b : ℤ_[l]) : ℚ_[l]) := rfl

theorem w724467 (l : ℕ) [Fact l.Prime] (σ : w239167 k) : w490593 D.L (w933079 C k y hk l σ) := by
  have h1 : w933079 C k y hk l σ * w933079 C k y hk l σ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h2 : w933079 C k y hk l σ⁻¹ * w933079 C k y hk l σ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  refine ⟨⟨⟨⟨_, _, h1, h2⟩, rfl⟩, fun x => ?_⟩, fun a b => ?_, fun a b => ?_⟩
  · apply w018751
    intro i
    exact (w418369 D.L PadicInt.Coe.ringHom _ i).mp (congrArg _ (w490166 C k y hk l σ i))
  · rw [w410971, ← PadicInt.norm_def]; exact PadicInt.norm_le_one _
  · rw [Matrix.inv_eq_right_inv h1, w410971, ← PadicInt.norm_def]; exact PadicInt.norm_le_one _

theorem w265993 (l : ℕ) [Fact l.Prime] (σ : w239167 k) (u : ℕ → w427199 D.n ℤ) (hu : C.w180751 σ.1 y y u) (N : ℕ) (hN : 0 < N) :
    w732326 ‖(N : ℚ_[l])‖ (w933079 C k y hk l σ - E.v734540 (l := l) (w692049.w277309 (u N))) := by
  obtain ⟨e, -, hle, hnorm⟩ := w173887 (l := l) N hN
  intro a b
  have w023342 : (w933079 C k y hk l σ - E.v734540 (l := l) (w692049.w277309 (u N)) : w427199 D.n ℚ_[l]) a b =
      ((w414761 C k y hk l σ a b - ((u N a b : ℤ) : ℤ_[l]) : ℤ_[l]) : ℚ_[l]) := by
    rw [Matrix.sub_apply, w410971]
    simp [E.v734540, w692049.w277309, Matrix.map_apply]
  rw [w023342]
  apply hnorm
  have h1 : ‖w414761 C k y hk l σ a b - ((u (l ^ e) a b : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(e : ℤ)) := by
    have := congrFun (congrFun (w415908 C k y hk l σ u hu e) a) b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
    exact (w679625 e _ _).mp this
  have h2 : ‖((u (l ^ e) a b - u N a b : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(e : ℤ)) := by
    rw [PadicInt.norm_int_le_pow_iff_dvd]
    have := (C.wf _ _ _ _ hu).2.2.2.1 (l ^ e) N hN hle a b
    rw [Matrix.sub_apply] at this; exact_mod_cast this
  have : w414761 C k y hk l σ a b - ((u N a b : ℤ) : ℤ_[l]) =
      (w414761 C k y hk l σ a b - ((u (l ^ e) a b : ℤ) : ℤ_[l])) + ((u (l ^ e) a b - u N a b : ℤ) : ℤ_[l]) := by
    push_cast; ring
  rw [this]
  exact (PadicInt.nonarchimedean _ _).trans (max_le h1 h2)

end build

section w955998

theorem w103835 {D : w063846} : Countable (w473129 D.n) := by
  have : Countable (w427199 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  exact Function.Injective.countable (f := Units.val) fun a b h => Units.ext h

theorem w674776 (k : E.w870640) (σ : w509195) (h : ∀ a ∈ k, σ a = a) : σ ∈ w239167 k :=
  (mem_fixingSubgroup_iff w509195).mpr fun a ha => h a ha

theorem w715870 {D : w063846} (C : D.v410370) (k : E.w870640) (y : w295602 D.n ℝ) (hk : C.w231743 k y) (N : ℕ) (hN : 0 < N) :
    ∃ k' : E.w870640, FiniteDimensional ℚ k' ∧ ∀ σ ∈ w239167 k', ∃ u, C.w180751 σ y y u ∧ w217210 N (u N) 1 := by
  have hM : 0 < 3 * N := by omega
  have h3 : 3 ∣ 3 * N := dvd_mul_right 3 N
  have hy := hk.1
  have hb := C.base (3 * N) hM h3
  have hx : C.θ (3 * N) y ≠ 0 := hb.1.model.ne y hy
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hx
  replace hc₀ : C.θ (3 * N) y c₀ ≠ 0 := hc₀
  haveI : FiniteDimensional ℚ k := hk.2.1
  have w694545 : IsIntegral ℚ (C.ζ (3 * N)) := hb.2.isIntegral
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({C.ζ (3 * N)} : Set ℂ)) :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact w694545)
  set E' : E.w870640 := k ⊔ IntermediateField.adjoin ℚ ({C.ζ (3 * N)} : Set ℂ) with w745764
  haveI w522038 : FiniteDimensional ℚ E' := IntermediateField.finiteDimensional_sup _ _
  have w029414 : ∀ a ∈ k, a ∈ E' := fun a ha => (le_sup_left : k ≤ E') ha
  have w569504 : C.ζ (3 * N) ∈ E' :=
    (le_sup_right : IntermediateField.adjoin ℚ ({C.ζ (3 * N)} : Set ℂ) ≤ E') (IntermediateField.subset_adjoin _ _ rfl)
  haveI w613851 : Countable E' := (Module.finBasis ℚ E').equivFun.injective.countable
  have w725415 : Countable E'.toSubfield := w613851
  haveI := w103835 (D := D)
  have w004307 := w810138.F.w774639 w810138.F.w094303
  set ρ : Fin (C.r (3 * N)) → ℂ := fun c => C.θ (3 * N) y c / C.θ (3 * N) y c₀ with hρ
  have w168412 : ∀ c, {z | ∃ σ : ℂ ≃+* ℂ, (∀ e ∈ E'.toSubfield, σ e = e) ∧ z = σ (ρ c)}.Countable := by
    intro c
    apply (Set.countable_range (fun γ : w473129 D.n => C.θ (3 * N) (v089970 γ y) c / C.θ (3 * N) (v089970 γ y) c₀)).mono
    rintro z ⟨σ, hσ, rfl⟩
    have w547779 : (σ : w509195) ∈ w239167 k := w674776 k σ fun a ha => hσ a (w029414 a ha)
    obtain ⟨u₀, w407711, -⟩ := w550785 C k y hk ⟨σ, w547779⟩
    have hζ : σ (C.ζ (3 * N)) = C.ζ (3 * N) := hσ _ w569504
    obtain ⟨hex, hconj⟩ := C.ex (3 * N) σ hM h3 hζ
    obtain ⟨y', u, hu, hcg⟩ := hex y hy
    have hc := hconj y y' u hu hcg
    obtain ⟨v, w573381, -⟩ := C.inv σ y y u₀ w407711
    have hm := C.mul σ.symm σ y y y' v u w573381 hu
    rw [RingEquiv.symm_trans_self] at hm
    obtain ⟨γ, -, w187941, -⟩ := (C.one y hy y' _).mp hm
    refine ⟨γ, ?_⟩
    obtain ⟨s, hs, hθ⟩ := hc.2.2
    show C.θ (3 * N) (v089970 γ y) c / C.θ (3 * N) (v089970 γ y) c₀ = σ (ρ c)
    rw [← w187941, hθ]
    simp only [Pi.smul_apply, smul_eq_mul, hρ, map_div₀]
    exact mul_div_mul_left _ _ hs
  have hint : ∀ c, IsIntegral ℚ (ρ c) := by
    intro c
    have h1 : IsAlgebraic E'.toSubfield (ρ c) := (w004307 E'.toSubfield w725415).2.1 _ (w168412 c)
    have h2 : IsAlgebraic E' (ρ c) := h1
    haveI : Algebra.IsIntegral ℚ E' := Algebra.IsIntegral.of_finite ℚ E'
    exact isIntegral_trans (R := ℚ) (A := E') _ h2.isIntegral
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range ρ)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro z ⟨c, rfl⟩; exact hint c)
  refine ⟨E' ⊔ IntermediateField.adjoin ℚ (Set.range ρ), IntermediateField.finiteDimensional_sup _ _, fun σ hσ => ?_⟩
  have hfix : ∀ a ∈ E' ⊔ IntermediateField.adjoin ℚ (Set.range ρ), σ a = a := fun a ha =>
    (mem_fixingSubgroup_iff w509195).mp hσ a ha
  have hfE : ∀ a ∈ E', σ a = a := fun a ha => hfix a ((le_sup_left : E' ≤ _) ha)
  have w475551 : ∀ c, σ (ρ c) = ρ c := fun c =>
    hfix _ ((le_sup_right : IntermediateField.adjoin ℚ (Set.range ρ) ≤ _) (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩))
  have hr : ∀ i j, σ (C.θ (3 * N) y i / C.θ (3 * N) y j) = C.θ (3 * N) y i / C.θ (3 * N) y j := by
    intro i j
    have e : C.θ (3 * N) y i / C.θ (3 * N) y j = ρ i / ρ j := by
      simp only [hρ]; rw [div_div_div_cancel_right₀ hc₀]
    rw [e, map_div₀, w475551, w475551]
  obtain ⟨u, hu, hcg⟩ := w595563 C σ y hy (3 * N) hM h3 (hfE _ w569504) hr
  refine ⟨u, hu, ?_⟩
  have hw := (C.wf _ _ _ _ hu).2.2.2.1 N (3 * N) hM (dvd_mul_left N 3)
  exact w756457 N _ _ _ hw (w807249 N (3 * N) (dvd_mul_left N 3) _ _ hcg)

end w955998

def w610211 {D : w063846} (C : D.v410370) (k : E.w870640) (y : w295602 D.n ℝ) (hk : C.w231743 k y) : w878481 C k y where
  ϱ l _ := w933079 C k y hk l
  ex σ := ⟨_, w176331 C k y hk σ⟩
  lim σ u hu l _ := ⟨w724467 C k y hk l σ, fun N hN => w265993 C k y hk l σ u hu N hN⟩
  w955998 N hN := w715870 C k y hk N hN

theorem w666213 : w109693 := fun _ C k y hk => ⟨w610211 C k y hk⟩

end w581521.w248003

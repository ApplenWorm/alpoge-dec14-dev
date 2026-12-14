import Mathlib
import P.M96860
import P.M91952
import P.M84747

set_option autoImplicit false
noncomputable section
namespace w581521.w851932
open Matrix w063846
open Top (w559729)


theorem w583456 {n N : ℕ} {A B : w427199 n ℤ} :
    w217210 N A B ↔ (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  constructor
  · intro h
    ext i j
    have := h i j
    rw [Matrix.sub_apply] at this
    simpa [RingHom.mapMatrix_apply] using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (dvd_sub_comm.1 this)
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
    rw [Matrix.sub_apply]
    exact dvd_sub_comm.1 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this)

theorem w439546 {n : ℕ} {X S : w427199 n ℤ} (h : X * S = 0) (d : S.det ≠ 0) : X = 0 := by
  have e : X * (S * S.adjugate) = 0 := by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at e
  ext i j
  have := congrFun (congrFun e i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_eq_zero] at this
  exact this.resolve_left d

theorem w388610 {n : ℕ} (X : w427199 n ℤ) (p : ℕ) (hp : p.Prime) (h3 : w217210 3 X 0) (h : (X + 1) ^ p = 1) : X = 0 := by
  set φ := (Int.castRingHom (ZMod 3)).mapMatrix (m := Fin n)
  have hX : φ X = 0 := by rw [← map_zero φ]; exact w583456.1 h3
  by_cases w042049 : p = 3
  · subst w042049
    obtain ⟨B, rfl⟩ : ∃ B : w427199 n ℤ, X = (3 : ℤ) • B := ⟨Matrix.of fun i j => X i j / 3, by
      ext i j
      have := h3 i j
      rw [Matrix.sub_apply, Matrix.zero_apply, sub_zero] at this
      have h' : (3 : ℤ) ∣ X i j := by exact_mod_cast this
      simpa using (Int.mul_ediv_cancel' h').symm⟩
    have e : (9 : ℤ) • (B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2)) = 0 := by
      rw [← sub_eq_zero.2 h]
      noncomm_ring
    have e' : B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) = 0 := by
      ext i j
      have := congrFun (congrFun e i) j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_eq_zero] at this
      simpa using this
    have hB : B = 0 := by
      refine w439546 e' fun d => ?_
      have : φ (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) = 1 := by
        have w209388 : ∀ M : w427199 n (ZMod 3), (3 : ℤ) • M = 0 := fun M => by
          ext i j
          simp only [Matrix.smul_apply, Matrix.zero_apply, zsmul_eq_mul]
          rw [show ((3 : ℤ) : ZMod 3) = 0 from rfl, zero_mul]
        simp only [map_add, map_one, map_zsmul, map_pow, w209388, add_zero]
      have d' := congrArg (Int.castRingHom (ZMod 3)) d
      rw [RingHom.map_det, this, Matrix.det_one, map_zero] at d'
      exact one_ne_zero d'
    simp [hB]
  · let S : w427199 n ℤ := ∑ m ∈ Finset.range p, X ^ m * ((p.choose (m + 1) : ℕ) : w427199 n ℤ)
    have hS : X * S = 0 := by
      have e := (Commute.one_right X).add_pow p
      rw [Finset.sum_range_succ'] at e
      simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, h] at e
      have e2 : ∑ m ∈ Finset.range p, X ^ (m + 1) * ((p.choose (m + 1) : ℕ) : w427199 n ℤ) = 0 := by
        simpa using e.symm
      rw [← e2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_succ', Matrix.mul_assoc]
    refine w439546 hS fun d => ?_
    have w511682 : φ S = ((p : ℕ) : w427199 n (ZMod 3)) := by
      simp only [S, map_sum, map_mul, map_pow, map_natCast, hX]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [zero_pow hb]
      · intro h0; exact absurd (Finset.mem_range.2 hp.pos) h0
    have d' := congrArg (Int.castRingHom (ZMod 3)) d
    rw [RingHom.map_det, w511682, map_zero, ← Matrix.diagonal_natCast, Matrix.det_diagonal, Finset.prod_const] at d'
    have : ((p : ℕ) : ZMod 3) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro w444877
      exact w042049 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 w444877).symm
    exact pow_ne_zero _ this d'

theorem w693948 {n : ℕ} (γ : GL (Fin n) ℤ) (h3 : w217210 3 γ.1 1) (hf : IsOfFinOrder γ) : γ = 1 := by
  by_contra w713276
  have ho : orderOf γ ≠ 1 := fun h => w713276 (orderOf_eq_one_iff.1 h)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd ho
  have hδ : orderOf (γ ^ (orderOf γ / p)) = p := orderOf_pow_orderOf_div hf.orderOf_pos.ne' hpd
  have w915672 : ∀ k : ℕ, w217210 3 (γ ^ k).1 1 := fun k => by
    rw [w583456, Units.val_pow_eq_pow_val, map_pow, w583456.1 h3, map_one, one_pow]
  have := w388610 ((γ ^ (orderOf γ / p)).1 - 1) p hp (fun i j => by simpa using w915672 _ i j)
    (by
      have hq := pow_orderOf_eq_one (γ ^ (orderOf γ / p))
      rw [hδ] at hq
      rw [sub_add_cancel, ← Units.val_pow_eq_pow_val, hq, Units.val_one])
  have h1 : γ ^ (orderOf γ / p) = 1 := Units.ext (by simpa [sub_eq_zero] using this)
  rw [h1, orderOf_one] at hδ
  exact hp.one_lt.ne hδ

theorem w737350 {n : ℕ} (Q : w427199 n ℝ) (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : w295602 n ℝ, c * ‖x‖ ^ 2 ≤ x ⬝ᵥ (Q *ᵥ x) := by
  set f : w295602 n ℝ → ℝ := fun x => x ⬝ᵥ (Q *ᵥ x) with hfd
  have hf : Continuous f := by fun_prop
  have hom : ∀ (a : ℝ) x, f (a • x) = a ^ 2 * f x := by
    intro a x; simp only [f, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  by_cases hS : (Metric.sphere (0 : w295602 n ℝ) 1).Nonempty
  · obtain ⟨x₀, hx₀, w159613⟩ := (isCompact_sphere (0 : w295602 n ℝ) 1).exists_isMinOn hS hf.continuousOn
    have x0 : x₀ ≠ 0 := by rintro rfl; simp at hx₀
    have c0 : 0 < f x₀ := by simpa [f] using hQ.dotProduct_mulVec_pos x0
    refine ⟨f x₀, c0, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp [f]
    · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hm := isMinOn_iff.1 w159613 (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
      rw [hom] at hm
      calc f x₀ * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ ^ 2 * f x * ‖x‖ ^ 2 := by gcongr
        _ = f x := by field_simp
  · refine ⟨1, one_pos, fun x => ?_⟩
    have : x = 0 := by
      by_contra hx
      exact hS ⟨‖x‖⁻¹ • x, by simp [norm_smul, (norm_pos_iff.2 hx).ne']⟩
    subst this; simp [f]

theorem w234245 {n : ℕ} (Q : w427199 n ℝ) (hQ : Q.PosDef) :
    {A : w427199 n ℤ | ∀ z : w295602 n ℝ, (A.map (Int.castRingHom ℝ) *ᵥ z) ⬝ᵥ (Q *ᵥ (A.map (Int.castRingHom ℝ) *ᵥ z)) =
      z ⬝ᵥ (Q *ᵥ z)}.Finite := by
  obtain ⟨c, c0, hc⟩ := w737350 Q hQ
  set K : ℝ := ∑ j : Fin n, |(Pi.single j (1 : ℝ) : w295602 n ℝ) ⬝ᵥ (Q *ᵥ Pi.single j 1)| / c
  set B : ℤ := (⌈K⌉₊ : ℤ)
  refine (Set.finite_Icc (α := Fin n → Fin n → ℤ) (fun _ _ => -B) (fun _ _ => B)).subset fun (A : w427199 n ℤ) hA => ?_
  have w236842 : ∀ i j, |A i j| ≤ B := by
    intro i j
    have hcol := hA (Pi.single j 1)
    rw [Matrix.mulVec_single_one] at hcol
    have h1 : c * ‖(A.map (Int.castRingHom ℝ)).col j‖ ^ 2 ≤ |(Pi.single j (1 : ℝ) : w295602 n ℝ) ⬝ᵥ (Q *ᵥ Pi.single j 1)| :=
      (hc _).trans (hcol.le.trans (le_abs_self _))
    have h2 : ‖(A.map (Int.castRingHom ℝ)).col j‖ ^ 2 ≤ K := by
      refine ((le_div_iff₀' c0).2 h1).trans ?_
      exact Finset.single_le_sum (f := fun j : Fin n => |(Pi.single j (1 : ℝ) : w295602 n ℝ) ⬝ᵥ (Q *ᵥ Pi.single j 1)| / c)
        (fun j _ => div_nonneg (abs_nonneg _) c0.le) (Finset.mem_univ j)
    have h3 : ((A i j : ℝ)) ^ 2 ≤ K := by
      refine le_trans ?_ h2
      have := norm_le_pi_norm ((A.map (Int.castRingHom ℝ)).col j) i
      simp only [Matrix.col_apply, Matrix.map_apply, eq_intCast, Real.norm_eq_abs] at this
      calc ((A i j : ℝ)) ^ 2 = |(A i j : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ _ := by gcongr
    have h4 : (|A i j| : ℝ) ≤ K := by
      rcases eq_or_ne (A i j) 0 with h0 | h0
      · rw [h0]; simp; exact le_trans (sq_nonneg _) (h0 ▸ h3)
      · have : (1 : ℝ) ≤ |(A i j : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        calc (|A i j| : ℝ) = |(A i j : ℝ)| := by push_cast; rfl
          _ ≤ |(A i j : ℝ)| ^ 2 := by nlinarith
          _ = (A i j : ℝ) ^ 2 := sq_abs _
          _ ≤ K := h3
    have : (|A i j| : ℝ) ≤ (B : ℝ) := h4.trans (by simp [B]; exact Nat.le_ceil K)
    exact_mod_cast this
  exact ⟨fun i j => (abs_le.1 (w236842 i j)).1, fun i j => (abs_le.1 (w236842 i j)).2⟩

theorem w047162 {n : ℕ} (a b : w473129 n) (y : w295602 n ℝ) : v089970 (a * b) y = v089970 a (v089970 b y) := by
  show ((a.1 * b.1).map (Int.castRingHom ℝ)) *ᵥ y = (a.1.map (Int.castRingHom ℝ)) *ᵥ ((b.1.map (Int.castRingHom ℝ)) *ᵥ y)
  rw [Matrix.map_mul, Matrix.mulVec_mulVec]

theorem w862887 {n : ℕ} (y : w295602 n ℝ) : v089970 (1 : w473129 n) y = y := by
  show ((1 : w427199 n ℤ).map (Int.castRingHom ℝ)) *ᵥ y = y
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem w957494 {n : ℕ} {L : w148367 n} {J₀ : w295602 n ℝ} : w323984 L J₀ 1 := by
  refine ⟨fun x => by simp, ?_⟩
  rw [show v089970 (1 : w473129 n) = id from funext w862887, Set.image_id]

theorem w968018 {n : ℕ} {L : w148367 n} {J₀ : w295602 n ℝ} {a b : w473129 n} (ha : w323984 L J₀ a) (hb : w323984 L J₀ b) :
    w323984 L J₀ (a * b) := by
  refine ⟨fun x => ?_, ?_⟩
  · show a.1 * b.1 * ad L ℤ x = ad L ℤ ((a.1 * b.1) *ᵥ x) * (a.1 * b.1)
    calc a.1 * b.1 * ad L ℤ x = a.1 * (b.1 * ad L ℤ x) := Matrix.mul_assoc _ _ _
      _ = a.1 * (ad L ℤ (b.1 *ᵥ x) * b.1) := by rw [hb.1]
      _ = (a.1 * ad L ℤ (b.1 *ᵥ x)) * b.1 := (Matrix.mul_assoc _ _ _).symm
      _ = (ad L ℤ (a.1 *ᵥ (b.1 *ᵥ x)) * a.1) * b.1 := by rw [ha.1]
      _ = ad L ℤ ((a.1 * b.1) *ᵥ x) * (a.1 * b.1) := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rw [show v089970 (a * b) = v089970 a ∘ v089970 b from funext (w047162 a b), Set.image_comp, hb.2, ha.2]

theorem w101548 {n : ℕ} {L : w148367 n} {J₀ : w295602 n ℝ} {a : w473129 n} (ha : w323984 L J₀ a) : w323984 L J₀ a⁻¹ := by
  refine ⟨fun x => ?_, ?_⟩
  · have e := ha.1 ((a⁻¹ : w473129 n).1 *ᵥ x)
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at e
    calc (a⁻¹ : w473129 n).1 * ad L ℤ x = (a⁻¹ : w473129 n).1 * ad L ℤ x * (a.1 * (a⁻¹ : w473129 n).1) := by
          rw [Units.mul_inv, Matrix.mul_one]
      _ = (a⁻¹ : w473129 n).1 * (ad L ℤ x * a.1) * (a⁻¹ : w473129 n).1 := by simp only [Matrix.mul_assoc]
      _ = (a⁻¹ : w473129 n).1 * (a.1 * ad L ℤ ((a⁻¹ : w473129 n).1 *ᵥ x)) * (a⁻¹ : w473129 n).1 := by rw [e]
      _ = ad L ℤ ((a⁻¹ : w473129 n).1 *ᵥ x) * (a⁻¹ : w473129 n).1 := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [← ha.2] at hw
      obtain ⟨v, w573381, rfl⟩ := hw
      rwa [← w047162, inv_mul_cancel, w862887]
    · intro hz
      refine ⟨v089970 a z, ?_, ?_⟩
      · rw [← ha.2]; exact ⟨z, hz, rfl⟩
      · rw [← w047162, inv_mul_cancel, w862887]

theorem w667983 {n N : ℕ} {A B : w427199 n ℤ} (ha : w217210 N A 1) (hb : w217210 N B 1) : w217210 N (A * B) 1 :=
  w583456.2 (by rw [map_mul, w583456.1 ha, w583456.1 hb, map_one, one_mul])

theorem w798003 {n M M' : ℕ} {A B : w427199 n ℤ} (hd : M ∣ M') (h : w217210 M' A B) : w217210 M A B :=
  fun i j => dvd_trans (Int.natCast_dvd_natCast.2 hd) (h i j)

theorem w853940 {D : w063846} {M : ℕ} {γ : w473129 D.n} (h : γ ∈ D.w499190 M) : w323984 D.L D.y₀ γ ∧ w217210 M γ.1 1 := by
  have h' : γ ∈ Subgroup.closure {γ : w473129 D.n | w323984 D.L D.y₀ γ ∧ w217210 M γ.1 1} := h
  clear h
  induction h' using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨w957494, fun i j => by simp⟩
  | mul x y _ _ hx hy => exact ⟨w968018 hx.1 hy.1, w667983 hx.2 hy.2⟩
  | inv x _ hx =>
    refine ⟨w101548 hx.1, w583456.2 ?_⟩
    calc (Int.castRingHom (ZMod M)).mapMatrix (x⁻¹ : w473129 D.n).1
        = (Int.castRingHom (ZMod M)).mapMatrix (x⁻¹ : w473129 D.n).1 * (Int.castRingHom (ZMod M)).mapMatrix x.1 := by
          rw [w583456.1 hx.2, map_one, mul_one]
      _ = (Int.castRingHom (ZMod M)).mapMatrix 1 := by rw [← map_mul, Units.inv_mul]

theorem w251716 {D : w063846} {M : ℕ} {γ : w473129 D.n} (h1 : w323984 D.L D.y₀ γ) (h2 : w217210 M γ.1 1) : γ ∈ D.w499190 M :=
  Subgroup.subset_closure ⟨h1, h2⟩

theorem w498242 {D : w063846} {γ : w473129 D.n} (h : w323984 D.L D.y₀ γ) {y : w295602 D.n ℝ} (hy : y ∈ D.X) : v089970 γ y ∈ D.X := by
  show v089970 γ y ∈ v202846 D.L D.y₀
  rw [← h.2]; exact ⟨y, hy, rfl⟩

theorem w613609 {n : ℕ} (L : w148367 n) (x : w295602 n ℤ) : ad L ℤ x = ∑ i, x i • L.c i := by
  simp only [ad]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

theorem w852880 {n : ℕ} (L : w148367 n) (g : w427199 n ℤ) (h : ∀ x, g * ad L ℤ x = ad L ℤ (g *ᵥ x) * g) (x : w295602 n ℝ) :
    g.map (Int.castRingHom ℝ) * ad L ℝ x = ad L ℝ (g.map (Int.castRingHom ℝ) *ᵥ x) * g.map (Int.castRingHom ℝ) := by
  set w011638 := g.map (Int.castRingHom ℝ) with w939040
  set w229224 : Fin n → w427199 n ℝ := fun i => (L.c i).map (Int.castRingHom ℝ) with hcR
  have w544752 : ∀ z : w295602 n ℝ, ad L ℝ z = ∑ i, z i • w229224 i := fun z => rfl
  have hb : ∀ i, g * L.c i = (∑ k, g k i • L.c k) * g := fun i => by
    have e := h (Pi.single i 1)
    have e1 : ad L ℤ (Pi.single i 1) = L.c i := by
      rw [w613609]; simp [Pi.single_apply]
    have e2 : g *ᵥ Pi.single i 1 = fun k => g k i := by
      funext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [e1, e2, w613609] at e
    exact e
  have w457901 : ∀ i, w011638 * w229224 i = (∑ k, (g k i : ℝ) • w229224 k) * w011638 := fun i => by
    have e := congrArg (Int.castRingHom ℝ).mapMatrix (hb i)
    simp only [map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply] at e
    simp only [w939040, hcR, e, ← Int.cast_smul_eq_zsmul ℝ]
  calc w011638 * ad L ℝ x = ∑ i, x i • (w011638 * w229224 i) := by
        rw [w544752, Finset.mul_sum]; simp only [Matrix.mul_smul]
    _ = ∑ i, x i • ((∑ k, (g k i : ℝ) • w229224 k) * w011638) := by simp only [w457901]
    _ = ∑ k, ∑ i, (x i * (g k i : ℝ)) • (w229224 k * w011638) := by
        simp only [Finset.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
    _ = (∑ k, (w011638 *ᵥ x) k • w229224 k) * w011638 := by
        simp only [Finset.sum_mul, Matrix.smul_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, w939040, Matrix.map_apply, eq_intCast]
        refine Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    _ = ad L ℝ (w011638 *ᵥ x) * w011638 := by rw [w544752]

theorem w468585 {n : ℕ} (L : w148367 n) (i j : Fin n) :
    ((L.c i).map (Int.cast : ℤ → ℝ) * (L.c j).map (Int.cast : ℤ → ℝ)).trace = (((L.c i * L.c j).trace : ℤ) : ℝ) := by
  show ((L.c i).map (Int.castRingHom ℝ) * (L.c j).map (Int.castRingHom ℝ)).trace = _
  rw [← Matrix.map_mul]
  simp [Matrix.trace, Matrix.diag]

theorem w448601 {n : ℕ} (L : w148367 n) (u w : w295602 n ℝ) : u ⬝ᵥ (w825663 L ℝ *ᵥ w) = (ad L ℝ u * ad L ℝ w).trace := by
  calc u ⬝ᵥ (w825663 L ℝ *ᵥ w) = ∑ i, ∑ j, u i * w j * (((L.c i * L.c j).trace : ℤ) : ℝ) := by
        simp only [dotProduct, Matrix.mulVec, w825663, Matrix.of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = (ad L ℝ u * ad L ℝ w).trace := by
        simp only [ad, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.trace_smul, smul_eq_mul, w468585]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem w042777 {n : ℕ} (L : w148367 n) (y : w295602 n ℝ) (g gi : w427199 n ℝ) (h1 : g * gi = 1) (h2 : gi * g = 1)
    (ha : ∀ x, g * ad L ℝ x = ad L ℝ (g *ᵥ x) * g) (hy : g *ᵥ y = y) (z : w295602 n ℝ) :
    (g *ᵥ z) ⬝ᵥ (-(w825663 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2)) *ᵥ (g *ᵥ z)) =
      z ⬝ᵥ (-(w825663 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2)) *ᵥ z) := by
  set B := (1 + (2 : ℝ) • ad L ℝ y ^ 2) with w259668
  have hc : Commute g (ad L ℝ y) := by have := ha y; rw [hy] at this; exact this
  have hB : Commute g B := (Commute.one_right g).add_right ((hc.pow_right 2).smul_right 2)
  have w437290 : ∀ w, ad L ℝ (g *ᵥ w) = g * ad L ℝ w * gi := fun w => by
    rw [ha w, Matrix.mul_assoc, h1, Matrix.mul_one]
  have key : ∀ u w : w295602 n ℝ, (g *ᵥ u) ⬝ᵥ (w825663 L ℝ *ᵥ (g *ᵥ w)) = u ⬝ᵥ (w825663 L ℝ *ᵥ w) := fun u w => by
    rw [w448601, w448601, w437290, w437290]
    calc (g * ad L ℝ u * gi * (g * ad L ℝ w * gi)).trace = (g * (ad L ℝ u * ad L ℝ w) * gi).trace := by
          congr 1
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc gi g, h2, Matrix.one_mul]
      _ = (ad L ℝ u * ad L ℝ w).trace := by rw [Matrix.trace_mul_cycle, h2, Matrix.one_mul]
  simp only [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec]
  rw [show B *ᵥ (g *ᵥ z) = g *ᵥ (B *ᵥ z) by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB.eq], key]

theorem w107026 {D : w063846} {y : w295602 D.n ℝ} (hy : y ∈ D.X) {γ : w473129 D.n} (hγ : γ ∈ D.w499190 3) (hf : v089970 γ y = y) :
    γ = 1 := by
  have w557215 : y ∈ w715738 D.L := connectedComponentIn_subset _ _ hy
  have hQ : (-(w825663 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))).PosDef := w557215.2
  have hmem : ∀ k : ℕ, (γ ^ k).1 ∈ {A : w427199 D.n ℤ | ∀ z : w295602 D.n ℝ, (A.map (Int.castRingHom ℝ) *ᵥ z) ⬝ᵥ
      ((-(w825663 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))) *ᵥ (A.map (Int.castRingHom ℝ) *ᵥ z)) =
      z ⬝ᵥ ((-(w825663 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))) *ᵥ z)} := by
    intro k
    have w715245 : v089970 (γ ^ k) y = y := by
      induction k with
      | zero => rw [pow_zero]; exact w862887 y
      | succ k ih => rw [pow_succ, w047162, hf, ih]
    have hk := w853940 (pow_mem hγ k)
    intro z
    refine w042777 D.L y _ (((γ ^ k)⁻¹ : w473129 D.n).1.map (Int.castRingHom ℝ)) ?_ ?_ (w852880 D.L _ hk.1.1) w715245 z
    · rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have key : ∀ a b : ℕ, a < b → γ ^ a = γ ^ b → IsOfFinOrder γ := fun a b hab e =>
    isOfFinOrder_iff_pow_eq_one.2 ⟨b - a, Nat.sub_pos_of_lt hab, by
      rw [← Nat.add_sub_cancel' hab.le, pow_add] at e
      exact (mul_left_cancel (e.symm.trans (mul_one _).symm))⟩
  have hfin : IsOfFinOrder γ := by
    by_contra hno
    have inj : Function.Injective fun k : ℕ => (γ ^ k).1 := by
      intro a b hab
      have e : γ ^ a = γ ^ b := Units.ext hab
      by_contra w713276
      rcases Nat.lt_or_gt_of_ne w713276 with h | h
      · exact hno (key a b h e)
      · exact hno (key b a h e.symm)
    exact Set.infinite_of_injective_forall_mem inj hmem (w234245 _ hQ)
  exact w693948 γ (w853940 hγ).2 hfin

theorem w269430 {κ : Type} {a b c : κ → ℂ} (h1 : w810138.w478944 a b) (h2 : w810138.w478944 b c) : w810138.w478944 a c := by
  obtain ⟨s, hs, rfl⟩ := h1
  obtain ⟨t, ht, rfl⟩ := h2
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

theorem w344207 {κ : Type} {a b : κ → ℂ} (h : w810138.w478944 a b) (i j : κ) : b i / b j = a i / a j := by
  obtain ⟨s, hs, rfl⟩ := h
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ hs

theorem w237845 {κ : Type} (x : κ → ℂ) (σ : w509195) (h : ∀ i j, σ (x i / x j) = x i / x j) :
    w810138.w478944 x (fun i => σ (x i)) := by
  by_cases hx : ∃ j, x j ≠ 0
  · obtain ⟨j, hj⟩ := hx
    have w115057 : σ (x j) ≠ 0 := (map_ne_zero σ).2 hj
    refine ⟨σ (x j) / x j, div_ne_zero w115057 hj, funext fun i => ?_⟩
    have e := h i j
    rw [map_div₀, div_eq_div_iff w115057 hj] at e
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination e
  · simp only [not_exists, not_not] at hx
    refine ⟨1, one_ne_zero, funext fun i => ?_⟩
    simp [hx i]

theorem w371815 {D : w063846} (C : D.v410370) {σ : w509195} {y : w295602 D.n ℝ} {u u' : ℕ → w427199 D.n ℤ}
    (hu : C.w180751 σ y y u) (hu' : C.w180751 σ y y u') {N : ℕ} (hN : 0 < N) : w217210 N (u N) (u' N) := by
  have hy := (C.wf σ y y u hu).1
  obtain ⟨u₁, h1, w860464⟩ := C.inv σ y y u hu
  have hm := C.mul σ.symm σ y y y u₁ u' h1 hu'
  rw [show σ.symm.trans σ = RingEquiv.refl ℂ from RingEquiv.ext fun a => σ.apply_symm_apply a] at hm
  obtain ⟨γ, hγ, w584796, w891441⟩ := (C.one y hy y _).1 hm
  have w591162 := w107026 hy hγ w584796.symm
  subst w591162
  have e1 : w217210 N (u' N * u₁ N) 1 := w891441 N hN
  have e2 : w217210 N (u₁ N * u N) 1 := w860464 N hN
  rw [w583456] at e1 e2 ⊢
  calc (Int.castRingHom (ZMod N)).mapMatrix (u N)
      = (Int.castRingHom (ZMod N)).mapMatrix (u' N * u₁ N) * (Int.castRingHom (ZMod N)).mapMatrix (u N) := by
        rw [e1, map_one, one_mul]
    _ = (Int.castRingHom (ZMod N)).mapMatrix (u' N) * (Int.castRingHom (ZMod N)).mapMatrix (u₁ N * u N) := by
        rw [map_mul, map_mul, mul_assoc]
    _ = (Int.castRingHom (ZMod N)).mapMatrix (u' N) := by rw [e2, map_one, mul_one]

theorem w674309 {D : w063846} (C : D.v410370) {k : w559729} {y : w295602 D.n ℝ} (w660186 : C.w231743 k y) {M : ℕ} (hM : 0 < M) (h3 : 3 ∣ M)
    {σ : w509195} (hk : v050344 k σ) (hζ : σ (C.ζ M) = C.ζ M) :
    ∃ γ ∈ D.w499190 3, ∃ u, C.w180751 σ y (v089970 γ y) u ∧ w217210 M (u M) 1 ∧
      w810138.w478944 (fun i => σ (C.θ M y i)) (C.θ M (v089970 γ y)) := by
  obtain ⟨hy, -, w903506, hr⟩ := w660186
  obtain ⟨y', u, hm, hc⟩ := (C.ex M σ hM h3 hζ).1 y hy
  have hconj := (C.ex M σ hM h3 hζ).2 y y' u hm hc
  have hc3 : w217210 3 (u 3) 1 := (C.wf σ y y' u hm).2.2.1
  have w129708 := (C.ex 3 σ (by norm_num) dvd_rfl (hk _ w903506)).2 y y' u hm hc3
  have hp3 : w810138.w478944 (C.θ 3 y) (C.θ 3 y') :=
    w269430 (w237845 (C.θ 3 y) σ fun i j => hk _ (hr i j)) w129708.2.2
  obtain ⟨γ, hγ, rfl⟩ := ((C.base 3 (by norm_num) dvd_rfl).1.sep y hy y' hconj.2.1).1 hp3
  exact ⟨γ, hγ, u, hm, hc, hconj.2.2⟩

theorem w560029 {D : w063846} (C : D.v410370) {M : ℕ} (hM : 0 < M) (h3 : 3 ∣ M) {y : w295602 D.n ℝ} (hy : y ∈ D.X)
    {γ γ₀ : w473129 D.n} (hγ : γ ∈ D.w499190 3) (w730233 : γ₀ ∈ D.w499190 3) (he : w217210 M γ.1 γ₀.1) (i j : Fin (C.r M)) :
    C.θ M (v089970 γ y) i / C.θ M (v089970 γ y) j = C.θ M (v089970 γ₀ y) i / C.θ M (v089970 γ₀ y) j := by
  have hδ : γ * γ₀⁻¹ ∈ D.w499190 M := w251716 (w853940 (mul_mem hγ (inv_mem w730233))).1 (w583456.2 (by
      rw [Units.val_mul, map_mul, w583456.1 he, ← map_mul, Units.mul_inv]))
  have hx₀ : v089970 γ₀ y ∈ D.X := w498242 (w853940 w730233).1 hy
  have hx : v089970 γ y ∈ D.X := w498242 (w853940 hγ).1 hy
  have w484628 := ((C.base M hM h3).1.sep _ hx₀ _ hx).2 ⟨γ * γ₀⁻¹, hδ, by rw [← w047162, inv_mul_cancel_right]⟩
  exact w344207 w484628 i j

theorem w944285 {D : w063846} (C : D.v410370) {k : w559729} {y : w295602 D.n ℝ} (w660186 : C.w231743 k y) {M : ℕ} (hM : 0 < M) (h3 : 3 ∣ M)
    (i j : Fin (C.r M)) : IsIntegral ℚ (C.θ M y i / C.θ M y j) := by
  have hy := w660186.1
  haveI : FiniteDimensional ℚ k := w660186.2.1
  have hζ : IsIntegral ℚ (C.ζ M) := (C.base M hM h3).2.isIntegral
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {C.ζ M}) := IntermediateField.adjoin.finiteDimensional hζ
  set k' : w559729 := k ⊔ IntermediateField.adjoin ℚ {C.ζ M} with hk'
  haveI : FiniteDimensional ℚ k' := inferInstance
  haveI : NeZero M := ⟨hM.ne'⟩
  classical
  let g : w427199 D.n (ZMod M) → ℂ := fun c => if h : ∃ γ ∈ D.w499190 3, (Int.castRingHom (ZMod M)).mapMatrix γ.1 = c then
      C.θ M (v089970 h.choose y) i / C.θ M (v089970 h.choose y) j else 0
  have w168412 : {z | ∃ σ : ℂ ≃+* ℂ, (∀ e ∈ k'.toSubfield, σ e = e) ∧ z = σ (C.θ M y i / C.θ M y j)} ⊆ Set.range g := by
    rintro z ⟨σ, hσ, rfl⟩
    have hk : v050344 k σ := fun a ha => hσ a (le_sup_left (a := k) ha)
    have w077230 : σ (C.ζ M) = C.ζ M :=
      hσ _ (le_sup_right (a := k) (IntermediateField.mem_adjoin_simple_self ℚ (C.ζ M)))
    obtain ⟨γ, hγ, u, -, -, w484628⟩ := w674309 C w660186 hM h3 hk w077230
    have hex : ∃ γ' ∈ D.w499190 3, (Int.castRingHom (ZMod M)).mapMatrix γ'.1 = (Int.castRingHom (ZMod M)).mapMatrix γ.1 :=
      ⟨γ, hγ, rfl⟩
    refine ⟨(Int.castRingHom (ZMod M)).mapMatrix γ.1, ?_⟩
    simp only [g, dif_pos hex]
    rw [w560029 C hM h3 hy hex.choose_spec.1 hγ (w583456.2 hex.choose_spec.2) i j, w344207 w484628 i j, map_div₀]
  have w810971 : Countable k'.toSubfield := (Module.finBasis ℚ k').equivFun.injective.countable
  have halg := (w810138.F.w774639 w810138.F.w094303 k'.toSubfield w810971).2.1 _ ((Set.finite_range g).countable.mono w168412)
  have hint : IsIntegral k' (C.θ M y i / C.θ M y j) := IsAlgebraic.isIntegral halg
  exact isIntegral_trans _ hint

theorem w346708 {D : w063846} (C : D.v410370) {k : w559729} {y : w295602 D.n ℝ} (w660186 : C.w231743 k y) {M : ℕ} (hM : 0 < M) :
    ∃ E : w559729, FiniteDimensional ℚ E ∧ ∀ σ u, v050344 E σ → C.w180751 σ y y u → w217210 M (u M) 1 := by
  have hM' : 0 < 3 * M := by omega
  have h3 : 3 ∣ 3 * M := dvd_mul_right 3 M
  have hy := w660186.1
  set S : Set ℂ := insert (C.ζ (3 * M)) (Set.range fun w842588 : Fin (C.r (3 * M)) × Fin (C.r (3 * M)) =>
    C.θ (3 * M) y w842588.1 / C.θ (3 * M) y w842588.2) with hS
  haveI : Finite S := ((Set.finite_range _).insert _).to_subtype
  refine ⟨IntermediateField.adjoin ℚ S, IntermediateField.finiteDimensional_adjoin ?_, fun σ u hE hu => ?_⟩
  · rintro x (rfl | ⟨w842588, rfl⟩)
    · exact (C.base _ hM' h3).2.isIntegral
    · exact w944285 C w660186 hM' h3 w842588.1 w842588.2
  · have hζ : σ (C.ζ (3 * M)) = C.ζ (3 * M) := hE _ (IntermediateField.subset_adjoin ℚ S (Set.mem_insert _ _))
    have hr : ∀ i j, σ (C.θ (3 * M) y i / C.θ (3 * M) y j) = C.θ (3 * M) y i / C.θ (3 * M) y j := fun i j =>
      hE _ (IntermediateField.subset_adjoin ℚ S (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩))
    obtain ⟨y', u', hm, hc⟩ := (C.ex _ σ hM' h3 hζ).1 y hy
    have hconj := (C.ex _ σ hM' h3 hζ).2 y y' u' hm hc
    have hp : w810138.w478944 (C.θ (3 * M) y) (C.θ (3 * M) y') := w269430 (w237845 _ σ hr) hconj.2.2
    obtain ⟨γ, hγ, rfl⟩ := ((C.base _ hM' h3).1.sep y hy y' hconj.2.1).1 hp
    have hl := w853940 hγ
    have w544585 : γ ∈ D.w499190 3 := w251716 hl.1 (w798003 h3 hl.2)
    have hb : C.w180751 (RingEquiv.refl ℂ) (v089970 γ y) y (fun _ => (γ⁻¹ : w473129 D.n).1) :=
      (C.one _ hconj.2.1 y _).2 ⟨γ⁻¹, inv_mem w544585, by rw [← w047162, inv_mul_cancel, w862887],
        fun N _ i j => by simp⟩
    have hmm := C.mul σ (RingEquiv.refl ℂ) y (v089970 γ y) y u' _ hm hb
    rw [show σ.trans (RingEquiv.refl ℂ) = σ from RingEquiv.ext fun _ => rfl] at hmm
    have e1 : w217210 M (u M) ((γ⁻¹ : w473129 D.n).1 * u' M) := w371815 C hu hmm hM
    have e2 : w217210 M (γ⁻¹ : w473129 D.n).1 1 := w798003 (dvd_mul_left M 3) (w853940 (inv_mem hγ)).2
    have w694113 : w217210 M (u' M) 1 := by
      have w := (C.wf σ y (v089970 γ y) u' hm).2.2.2.1 M (3 * M) hM' (dvd_mul_left M 3)
      rw [w583456] at w ⊢
      rw [w]
      exact w583456.1 (w798003 (dvd_mul_left M 3) hc)
    rw [w583456] at e1 ⊢
    rw [e1, map_mul, w583456.1 e2, w583456.1 w694113, map_one, one_mul]

theorem w654779 : w383877 := fun _ C _ _ w660186 _ hM =>
  ⟨fun _ _ _ hu hu' => w371815 C hu hu' hM, w346708 C w660186 hM⟩

end w581521.w851932

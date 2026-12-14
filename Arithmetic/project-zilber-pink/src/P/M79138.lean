import Mathlib
import P.M25747

set_option autoImplicit false

noncomputable section
namespace w581521.w260135
open Matrix

section
variable {n : ℕ} (L : w148367 n)

theorem w180913 (R : Type) [CommRing R] (i j : Fin n) :
    trace ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)) =
      (((L.c i * L.c j).trace : ℤ) : R) := by
  simp [Matrix.trace, Matrix.mul_apply]

theorem w117996 (R : Type) [CommRing R] (x : w295602 n R) (k : Fin n) :
    (w825663 L R *ᵥ x) k = trace ((L.c k).map (Int.cast : ℤ → R) * ad L R x) := by
  have : ad L R x = ∑ j, x j • (L.c j).map (Int.cast : ℤ → R) := rfl
  rw [this, Finset.mul_sum, Matrix.trace_sum]
  simp only [mulVec, dotProduct, w825663, Matrix.of_apply, Matrix.mul_smul, Matrix.trace_smul, w180913, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem w428500 (R : Type) [CommRing R] (x y : w295602 n R) :
    x ⬝ᵥ w825663 L R *ᵥ y = trace (ad L R x * ad L R y) := by
  have : ad L R x = ∑ k, x k • (L.c k).map (Int.cast : ℤ → R) := rfl
  rw [this, Finset.sum_mul, Matrix.trace_sum]
  simp only [dotProduct, w117996, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem w523000 (R : Type) [CommRing R] : w825663 L R = (w825663 L ℤ).map (Int.castRingHom R) := by
  ext i j; simp [w825663]

theorem w159967 (J : w295602 n ℝ) (w513829 : J ∈ w715738 L) : (w825663 L ℤ).det ≠ 0 := by
  intro h0
  have h1 : (w825663 L ℝ).det = 0 := by
    rw [w523000, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  have h2 := w513829.2.det_pos
  rw [det_neg, det_mul, h1] at h2
  simp at h2

theorem w093193 (hdk : (w825663 L ℤ).det ≠ 0) : (w825663 L ℂ).det = ((w825663 L ℤ).det : ℂ) := by
  rw [w523000, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp

theorem w311607 (hdk : (w825663 L ℤ).det ≠ 0) (x : w295602 n ℂ) (hx : ad L ℂ x = 0) : x = 0 := by
  have hk : (w825663 L ℂ).det ≠ 0 := by rw [w093193 L hdk]; exact_mod_cast hdk
  apply Matrix.eq_zero_of_mulVec_eq_zero hk
  funext k; simp [w117996, hx]

def w512649 (R : Type) [CommRing R] : w295602 n R →ₗ[R] w427199 n R where
  toFun := ad L R
  map_add' x y := by simp [ad, add_smul, Finset.sum_add_distrib]
  map_smul' s x := by simp [ad, Finset.smul_sum, smul_smul]

theorem w962566 (x : w295602 n ℂ) :
    ((w825663 L ℤ).det : ℂ) • x = ((w825663 L ℤ).adjugate.map (Int.castRingHom ℂ)) *ᵥ (w825663 L ℂ *ᵥ x) := by
  have h1 : ((w825663 L ℤ).adjugate.map (Int.castRingHom ℂ)) * w825663 L ℂ = ((w825663 L ℤ).det : ℂ) • (1 : w427199 n ℂ) := by
    rw [w523000 L ℂ, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
      Matrix.adjugate_mul, ← RingHom.map_det]; simp
  rw [Matrix.mulVec_mulVec, h1, Matrix.smul_mulVec, Matrix.one_mulVec]

end

theorem w600148 {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → w427199 n ℂ}
    (he : CompleteOrthogonalIdempotents e) (t : ι → ℂ) (χ : ι) (q : Polynomial ℤ) :
    e χ * Polynomial.aeval (∑ ψ, t ψ • e ψ) q = Polynomial.aeval (t χ) q • e χ := by
  have hA : e χ * (∑ ψ, t ψ • e ψ) = t χ • e χ := by
    simp [Finset.mul_sum, mul_smul_comm, he.toOrthogonalIdempotents.mul_eq]
  induction q using Polynomial.induction_on with
  | C a =>
    have h1 : Polynomial.aeval (∑ ψ, t ψ • e ψ) (Polynomial.C a) = (a : w427199 n ℂ) := by simp
    have h2 : Polynomial.aeval (t χ) (Polynomial.C a) = (a : ℂ) := by simp
    rw [h1, h2, ← zsmul_eq_mul', Int.cast_smul_eq_zsmul]
  | add p q hp hq => rw [map_add, map_add, mul_add, hp, hq, add_smul]
  | monomial m a ih =>
    have e1 : Polynomial.C a * Polynomial.X ^ (m + 1) = (Polynomial.C a * Polynomial.X ^ m) * Polynomial.X := by ring
    rw [e1, map_mul (Polynomial.aeval (∑ ψ, t ψ • e ψ)) (Polynomial.C a * Polynomial.X ^ m) Polynomial.X,
      map_mul (Polynomial.aeval (t χ)) (Polynomial.C a * Polynomial.X ^ m) Polynomial.X, ← mul_assoc, ih, Polynomial.aeval_X, Polynomial.aeval_X, smul_mul_assoc, hA, smul_smul]

theorem w944270 {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → w427199 n ℂ}
    (he : CompleteOrthogonalIdempotents e) (c : ℕ) (A : w427199 n ℂ) (hA : A ∈ Submodule.span ℂ (Set.range e))
    (w512847 : w873665 c A) : ∃ a : ι → ℤ, A = ∑ χ, (a χ : ℂ) • e χ ∧ ∀ χ, |a χ| ≤ c := by
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hA
  unfold w873665 at w512847
  have key : ∀ χ, ∃ a : ℤ, |a| ≤ c ∧ t χ • e χ = (a : ℂ) • e χ := by
    intro χ
    by_cases h0 : e χ = 0
    · exact ⟨0, by simp, by simp [h0]⟩
    have h1 := w600148 he t χ (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C i))
    rw [w512847, mul_zero, eq_comm, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · simp only [map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_int_eq, eq_intCast, map_intCast] at h1
      obtain ⟨i, hi, w802658⟩ := Finset.prod_eq_zero_iff.1 h1
      exact ⟨i, abs_le.2 (Finset.mem_Icc.1 hi), by rw [sub_eq_zero.1 w802658]⟩
    · exact absurd h1 h0
  choose a ha using key
  exact ⟨a, Finset.sum_congr rfl fun χ _ => (ha χ).2, fun χ => (ha χ).1⟩

theorem w101320 {n : ℕ} {e : w427199 n ℂ} (h : IsIdempotentElem e) :
    ∃ r : ℕ, trace e = r ∧ (r = 0 → e = 0) := by
  have hi : IsIdempotentElem (Matrix.toLin' e) := by
    unfold IsIdempotentElem; rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h.eq]
  refine ⟨Module.finrank ℂ (LinearMap.range (Matrix.toLin' e)), ?_, fun h0 => ?_⟩
  · rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hi).trace]
  · rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    exact Matrix.toLin'.map_eq_zero_iff.1 h0

theorem w438921 (q : ℚ) (h : ∀ (l : ℕ) [Fact l.Prime], padicNorm l q ≤ 1) : ∃ z : ℤ, q = z := by
  by_contra hq
  have hd : q.den ≠ 1 := fun h1 => hq ⟨q.num, (Rat.coe_int_num_of_den_eq_one h1).symm⟩
  obtain ⟨l, hl, w760782⟩ := Nat.exists_prime_and_dvd hd
  haveI := Fact.mk hl
  have h2 : padicNorm l (q.num : ℚ) < 1 := by
    rw [← Rat.mul_den_eq_num, padicNorm.mul]
    calc padicNorm l q * padicNorm l (q.den : ℚ) ≤ 1 * padicNorm l (q.den : ℚ) :=
          mul_le_mul_of_nonneg_right (h l) (padicNorm.nonneg _)
      _ < 1 := by rw [one_mul]; exact (padicNorm.nat_lt_one_iff _).2 w760782
  have h3 := (padicNorm.int_lt_one_iff _).1 h2
  have h4 : l ∣ q.num.natAbs := Int.natCast_dvd.1 h3
  exact hl.ne_one (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h4 q.reduced) w760782)

section
variable {n : ℕ} (L : w148367 n)

theorem w945485 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {e : ι → w427199 n ℂ}
    (he : CompleteOrthogonalIdempotents e) (r : ι → ℕ) (hr : ∀ χ, trace (e χ) = r χ)
    (w : κ → w295602 n ℂ) (a : κ → ι → ℤ) (ha : ∀ i, ad L ℂ (w i) = ∑ χ, (a i χ : ℂ) • e χ) (i j : κ) :
    w i ⬝ᵥ w825663 L ℂ *ᵥ w j = ((∑ χ, a i χ * a j χ * (r χ : ℤ) : ℤ) : ℂ) := by
  have hmul : ∀ χ ψ, trace (e χ * e ψ) = if χ = ψ then (r χ : ℂ) else 0 := by
    intro χ ψ; rw [he.toOrthogonalIdempotents.mul_eq]; split_ifs <;> simp [hr]
  rw [w428500, ha, ha, Finset.sum_mul, Matrix.trace_sum]
  push_cast
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, hmul, smul_eq_mul]
  simp [mul_comm, mul_left_comm, mul_assoc]

theorem w905162 {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → w427199 n ℂ}
    (he : CompleteOrthogonalIdempotents e) (r : ι → ℕ) (hr : ∀ χ, trace (e χ) = r χ) : ∑ χ, r χ = n := by
  have : ((∑ χ, r χ : ℕ) : ℂ) = n := by
    push_cast; simp_rw [← hr]; rw [← Matrix.trace_sum, he.complete, Matrix.trace_one]; simp
  exact_mod_cast this

theorem w035216 {ι κ : Type} [Fintype ι] [DecidableEq ι] {e : ι → w427199 n ℂ}
    (he : CompleteOrthogonalIdempotents e) (r : ι → ℕ) (hr : ∀ χ, trace (e χ) = r χ)
    (c : ℕ) (a : κ → ι → ℤ) (hac : ∀ i χ, |a i χ| ≤ c) (i j : κ) :
    |∑ χ, a i χ * a j χ * (r χ : ℤ)| ≤ ((c ^ 2 * n : ℕ) : ℤ) := by
  calc |∑ χ, a i χ * a j χ * (r χ : ℤ)| ≤ ∑ χ, |a i χ * a j χ * (r χ : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ χ, (c : ℤ) ^ 2 * (r χ : ℤ) := Finset.sum_le_sum fun χ _ => by
        rw [abs_mul, abs_mul, Nat.abs_cast, pow_two]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hac i χ) (hac j χ) (abs_nonneg _) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
    _ = ((c ^ 2 * n : ℕ) : ℤ) := by
        rw [← Finset.mul_sum, ← Nat.cast_sum, w905162 he r hr]; push_cast; ring

theorem w234706 (hdk : (w825663 L ℤ).det ≠ 0) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {e : ι → w427199 n ℂ} (r : ι → ℕ) (hr0 : ∀ χ, r χ = 0 → e χ = 0)
    (w : κ → w295602 n ℂ) (hw : LinearIndependent ℂ w) (a : κ → ι → ℤ)
    (ha : ∀ i, ad L ℂ (w i) = ∑ χ, (a i χ : ℂ) • e χ) :
    (Matrix.of fun i j : κ => ∑ χ, a i χ * a j χ * (r χ : ℤ)).det ≠ 0 := by
  intro h0
  set G := Matrix.of fun i j : κ => ∑ χ, a i χ * a j χ * (r χ : ℤ) with hG
  have hq : (G.map (Int.castRingHom ℚ)).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  obtain ⟨v, w961853, w573381⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hq
  have hsq : ∑ χ, (r χ : ℚ) * (∑ i, v i * a i χ) ^ 2 = 0 := by
    have h1 : v ⬝ᵥ (G.map (Int.castRingHom ℚ)) *ᵥ v = 0 := by rw [w573381, dotProduct_zero]
    rw [← h1]
    simp only [dotProduct, mulVec, Matrix.map_apply, hG, Matrix.of_apply, pow_two, Finset.mul_sum, Finset.sum_mul,
      eq_intCast, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun χ _ => ?_
    ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun χ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)).1 hsq
  have w437290 : ad L ℂ (∑ i, (v i : ℂ) • w i) = 0 := by
    have h2 : ad L ℂ (∑ i, (v i : ℂ) • w i) = ∑ i, (v i : ℂ) • ad L ℂ (w i) := by
      change w512649 L ℂ (∑ i, (v i : ℂ) • w i) = ∑ i, (v i : ℂ) • w512649 L ℂ (w i)
      rw [map_sum]; simp only [map_smul]
    rw [h2]
    simp only [ha, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun χ _ => ?_
    rw [← Finset.sum_smul]
    rcases mul_eq_zero.1 (hz χ (Finset.mem_univ _)) with h3 | h3
    · rw [hr0 χ (by exact_mod_cast h3), smul_zero]
    · have h4 : (∑ i, (v i : ℂ) * (a i χ : ℂ)) = ((∑ i, v i * a i χ : ℚ) : ℂ) := by push_cast; rfl
      rw [h4, pow_eq_zero_iff (by norm_num) |>.1 h3, Rat.cast_zero, zero_smul]
  have h5 := Fintype.linearIndependent_iff.1 hw (fun i => (v i : ℂ)) (w311607 L hdk _ w437290)
  exact w961853 (funext fun i => by exact_mod_cast h5 i)

theorem w040108 (V : w508236 n) (hnd : ∀ v ∈ V, (∀ x ∈ V, v ⬝ᵥ w825663 L ℚ *ᵥ x = 0) → v = 0) (a : w295602 n ℚ) :
    ∃ p ∈ V, ∀ x ∈ V, (a - p) ⬝ᵥ w825663 L ℚ *ᵥ x = 0 := by
  let B : V →ₗ[ℚ] Module.Dual ℚ V := LinearMap.mk₂ ℚ (fun v x : V => (v : w295602 n ℚ) ⬝ᵥ w825663 L ℚ *ᵥ (x : w295602 n ℚ))
    (fun _ _ _ => by simp [add_dotProduct]) (fun _ _ _ => by simp [smul_dotProduct])
    (fun _ _ _ => by simp [mulVec_add, dotProduct_add]) (fun _ _ _ => by simp [mulVec_smul, dotProduct_smul])
  have hinj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v w573381
    exact (Submodule.coe_eq_zero).1 (hnd v v.2 fun x hx => by simpa [B] using LinearMap.congr_fun w573381 ⟨x, hx⟩)
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).1 hinj
  let φ : Module.Dual ℚ V :=
    { toFun := fun x => a ⬝ᵥ w825663 L ℚ *ᵥ (x : w295602 n ℚ)
      map_add' := fun _ _ => by simp [mulVec_add, dotProduct_add]
      map_smul' := fun _ _ => by simp [mulVec_smul, dotProduct_smul] }
  obtain ⟨p, hp⟩ := hsurj φ
  refine ⟨p, p.2, fun x hx => ?_⟩
  have h1 := LinearMap.congr_fun hp ⟨x, hx⟩
  simp only [B, φ, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk] at h1
  rw [sub_dotProduct, h1, sub_self]

theorem w229197 (u x : w295602 n ℚ) :
    v337716 (w729349 u) ⬝ᵥ w825663 L ℂ *ᵥ v337716 (w729349 x) = ((u ⬝ᵥ w825663 L ℚ *ᵥ x : ℚ) : ℂ) := by
  simp [dotProduct, mulVec, w825663, v337716, w729349]

theorem w589492 (V : w508236 n) (u : w295602 n ℚ) (hu : ∀ x ∈ V, u ⬝ᵥ w825663 L ℚ *ᵥ x = 0) :
    ∀ z ∈ v015092 V, v337716 (w729349 u) ⬝ᵥ w825663 L ℂ *ᵥ z = 0 := by
  intro z hz
  unfold v015092 at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    rw [w229197, hu x hx, Rat.cast_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [mulVec_add, dotProduct_add, hx, hy, add_zero]
  | smul s x _ hx => rw [mulVec_smul, dotProduct_smul, hx, smul_zero]

theorem w451966 {κ : Type} [Fintype κ] [DecidableEq κ] (w : κ → w295602 n ℂ) (u : w295602 n ℂ)
    (hu : u ∈ Submodule.span ℂ (Set.range w)) :
    (Matrix.of fun i j => w i ⬝ᵥ w825663 L ℂ *ᵥ w j).det • u =
      ∑ j, (((Matrix.of fun i j => w i ⬝ᵥ w825663 L ℂ *ᵥ w j)ᵀ).adjugate *ᵥ
        fun i => u ⬝ᵥ w825663 L ℂ *ᵥ w i) j • w j := by
  obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hu
  set G := Matrix.of fun i j => w i ⬝ᵥ w825663 L ℂ *ᵥ w j with hG
  have hg : (fun i => (∑ j, s j • w j) ⬝ᵥ w825663 L ℂ *ᵥ w i) = Gᵀ *ᵥ s := by
    funext i
    rw [sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
    simp only [mulVec, dotProduct, Matrix.transpose_apply, hG, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hg, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec,
    Matrix.one_mulVec, Finset.smul_sum]
  simp [smul_smul]

end

def w964644 {n : ℕ} (L : w148367 n) (c : ℕ) : ℕ := n.factorial * (c ^ 2 * n + 1) ^ n * (w825663 L ℤ).det.natAbs

section
variable {n : ℕ} (L : w148367 n)

theorem w862622 (hdk : (w825663 L ℤ).det ≠ 0) {κ : Type} [Fintype κ] [DecidableEq κ]
    (w : κ → w295602 n ℂ) (w985113 : Matrix κ κ ℤ)
    (hG : (Matrix.of fun i j => w i ⬝ᵥ w825663 L ℂ *ᵥ w j) = w985113.map (Int.castRingHom ℂ))
    (V : w508236 n) (w754122 : Submodule.span ℂ (Set.range w) = v015092 V) (hwV : ∀ i, w i ∈ v015092 V)
    (c : ℕ) (w395399 : ∀ i, w873665 c (ad L ℂ (w i))) (b : ℕ) (O : ValuationSubring ℂ) (e : Fin n → w427199 n ℂ)
    (he : CompleteOrthogonalIdempotents e) (w578394 : ∀ χ, w853093 O ((b : ℂ) • e χ))
    (w217862 : ∀ s ∈ v015092 V, ad L ℂ s ∈ Submodule.span ℂ (Set.range e))
    (a0 : w295602 n ℤ) (p : w295602 n ℚ) (hpV : p ∈ V) (hp : ∀ x ∈ V, (w684624 a0 - p) ⬝ᵥ w825663 L ℚ *ᵥ x = 0) (k : Fin n) :
    ((((w985113.det * (w825663 L ℤ).det * (b : ℤ) ^ 2 : ℤ) : ℚ) * p k : ℚ) : ℂ) ∈ O := by
  choose a ha _ using fun i => w944270 he c _ (w217862 _ (hwV i)) (w395399 i)
  have w126618 : ∀ i r s, (b : ℂ) * ad L ℂ (w i) r s ∈ O := by
    intro i r s
    rw [ha i]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine sum_mem fun χ _ => ?_
    have h1 := w578394 χ r s
    simp only [Matrix.smul_apply, smul_eq_mul] at h1
    rw [mul_left_comm]
    exact mul_mem (intCast_mem _ _) h1
  have w257862 : ∀ i m, (b : ℂ) * (w825663 L ℂ *ᵥ w i) m ∈ O := by
    intro i m
    rw [w117996]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    refine sum_mem fun r _ => sum_mem fun s _ => ?_
    rw [mul_left_comm]
    exact mul_mem (by simp only [Matrix.map_apply]; exact intCast_mem _ _) (w126618 i s r)
  have w322930 : ∀ i m, ((b : ℂ) * (w825663 L ℤ).det) * w i m ∈ O := by
    intro i m
    have h1 := congr_fun (w962566 L (w i)) m
    set kw := w825663 L ℂ *ᵥ w i with w368782
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.map_apply, eq_intCast] at h1
    rw [mul_assoc, h1, Finset.mul_sum]
    refine sum_mem fun t _ => ?_
    rw [mul_left_comm]
    exact mul_mem (intCast_mem _ _) (w257862 i t)
  have hu : v337716 (w729349 p) ∈ Submodule.span ℂ (Set.range w) := by
    rw [w754122]; exact Submodule.subset_span ⟨p, hpV, rfl⟩
  have h1 := w451966 L w (v337716 (w729349 p)) hu
  have w557112 : (w985113.map (Int.castRingHom ℂ)).det = (w985113.det : ℂ) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp
  have hadj : ((w985113.map (Int.castRingHom ℂ))ᵀ).adjugate = (w985113ᵀ.adjugate).map (Int.castRingHom ℂ) := by
    rw [← Matrix.transpose_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]
  rw [hG, w557112, hadj] at h1
  set g := fun i => v337716 (w729349 p) ⬝ᵥ w825663 L ℂ *ᵥ w i with w799495
  have w964395 : ∀ i, (b : ℂ) * g i ∈ O := by
    intro i
    have h1 := w589492 L V (w684624 a0 - p) hp (w i) (hwV i)
    have h2 : v337716 (w729349 (w684624 a0 - p)) = v337716 (w729349 (w684624 a0)) - v337716 (w729349 p) := by funext m; simp [v337716, w729349]
    rw [h2, sub_dotProduct, sub_eq_zero] at h1
    simp only [w799495]
    rw [← h1]
    simp only [dotProduct, Finset.mul_sum]
    refine sum_mem fun m _ => ?_
    have h3 : v337716 (w729349 (w684624 a0)) m = (a0 m : ℂ) := by simp [v337716, w729349, w684624]
    rw [h3, mul_left_comm]
    exact mul_mem (intCast_mem _ _) (w257862 i m)
  have h2 := congr_fun h1 k
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mulVec, dotProduct, Matrix.map_apply, eq_intCast] at h2
  have hp' : v337716 (w729349 p) k = (p k : ℂ) := by simp [v337716, w729349]
  rw [hp'] at h2
  have h3 : ((((w985113.det * (w825663 L ℤ).det * (b : ℤ) ^ 2 : ℤ) : ℚ) * p k : ℚ) : ℂ) =
      ∑ j, ∑ i, ((w985113ᵀ.adjugate j i : ℤ) : ℂ) * ((b : ℂ) * g i) * (((b : ℂ) * (w825663 L ℤ).det) * w j k) := by
    calc _ = ((w825663 L ℤ).det : ℂ) * (b : ℂ) ^ 2 * ((w985113.det : ℂ) * (p k : ℂ)) := by
          clear * -
          generalize w985113.det = x
          generalize (w825663 L ℤ).det = y
          push_cast
          ring
      _ = _ := by
        rw [h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
  rw [h3]
  exact sum_mem fun j _ => sum_mem fun i _ => mul_mem (mul_mem (intCast_mem _ _) (w964395 i)) (w322930 j k)

theorem w668381 (x : ℤ) (b b' : ℕ) :
    (((x * x).natAbs * b ^ 2 * b' ^ 2 : ℕ) : ℚ) = ((x * (b : ℤ) ^ 2 : ℤ) : ℚ) * ((x * (b' : ℤ) ^ 2 : ℤ) : ℚ) := by
  have h := Int.natAbs_of_nonneg (mul_self_nonneg x)
  have h2 : (((x * x).natAbs : ℕ) : ℚ) = (x : ℚ) * x := by
    rw [← Int.cast_natCast, h]; push_cast; ring
  push_cast; rw [h2]; ring

theorem w714382 (hdk : (w825663 L ℤ).det ≠ 0) (V : w508236 n) (c : ℕ)
    (hV : v015092 V ≤ Submodule.span ℂ {z | z ∈ v015092 V ∧ w873665 c (ad L ℂ z)}) (b₁ b₂ : ℕ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hl : ∀ (l : ℕ) [Fact l.Prime], ∃ b, (b = b₁ ∨ b = b₂) ∧ ∃ O : ValuationSubring ℂ,
      (∀ q : ℚ, (q : ℂ) ∈ O → padicNorm l q ≤ 1) ∧ ∃ e : Fin n → w427199 n ℂ, CompleteOrthogonalIdempotents e ∧
        (∀ χ, w853093 O ((b : ℂ) • e χ)) ∧ ∀ s ∈ v015092 V, ad L ℂ s ∈ Submodule.span ℂ (Set.range e)) :
    ∃ N : ℕ, 0 < N ∧ N ≤ w964644 L c ^ 2 * b₁ ^ 2 * b₂ ^ 2 ∧ ∀ a, ∃ b, w684624 b ∈ V ∧
      ∀ x ∈ V, ((N : ℚ) • w684624 a - w684624 b) ⬝ᵥ w825663 L ℚ *ᵥ x = 0 := by
  classical
  obtain ⟨B, hBt, w626435, w711618⟩ := exists_linearIndependent ℂ {z | z ∈ v015092 V ∧ w873665 c (ad L ℂ z)}
  have w648258 : Submodule.span ℂ B = v015092 V := by
    rw [w626435]; exact le_antisymm (Submodule.span_le.2 fun z hz => hz.1) hV
  haveI : Fintype B := w711618.setFinite.fintype
  let w : B → w295602 n ℂ := Subtype.val
  have w754122 : Submodule.span ℂ (Set.range w) = v015092 V := by rw [Subtype.range_coe]; exact w648258
  have hwV : ∀ i, w i ∈ v015092 V := fun i => (hBt i.2).1
  have w395399 : ∀ i, w873665 c (ad L ℂ (w i)) := fun i => (hBt i.2).2
  have hcard : Fintype.card B ≤ n := by simpa using w711618.fintype_card_le_finrank
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨-, -, -, -, e0, he0, -, w941567⟩ := hl 2
  choose a0 ha0 w288949 using fun i => w944270 he0 c _ (w941567 _ (hwV i)) (w395399 i)
  choose r hr hr0 using fun χ => w101320 (he0.idem χ)
  set w985113 : Matrix B B ℤ := Matrix.of fun i j => ∑ χ, a0 i χ * a0 j χ * (r χ : ℤ) with w137131
  have hG : (Matrix.of fun i j => w i ⬝ᵥ w825663 L ℂ *ᵥ w j) = w985113.map (Int.castRingHom ℂ) := by
    ext i j; simp only [Matrix.of_apply, Matrix.map_apply, w137131, eq_intCast]; exact w945485 L he0 r hr w a0 ha0 i j
  have w413371 : w985113.det ≠ 0 := w234706 L hdk r hr0 w w711618 a0 ha0
  have w912953 : w985113.det.natAbs ≤ n.factorial * (c ^ 2 * n + 1) ^ n := by
    have h1 := Matrix.det_le (abv := AbsoluteValue.abs) (A := w985113) (x := ((c ^ 2 * n : ℕ) : ℤ))
      fun i j => w035216 he0 r hr c a0 w288949 i j
    have h2 : (Fintype.card B).factorial * (c ^ 2 * n) ^ Fintype.card B ≤ n.factorial * (c ^ 2 * n + 1) ^ n :=
      Nat.mul_le_mul (Nat.factorial_le hcard)
        ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hcard))
    have h3 : (w985113.det.natAbs : ℤ) ≤ ((Fintype.card B).factorial * (c ^ 2 * n) ^ Fintype.card B : ℕ) := by
      rw [Int.natCast_natAbs]; simpa [nsmul_eq_mul] using h1
    exact Int.ofNat_le.1 (h3.trans (Int.ofNat_le.2 h2))
  have w591501 : (Matrix.of fun i j => w i ⬝ᵥ w825663 L ℂ *ᵥ w j).det = (w985113.det : ℂ) := by
    rw [hG, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp
  have hnd : ∀ v ∈ V, (∀ x ∈ V, v ⬝ᵥ w825663 L ℚ *ᵥ x = 0) → v = 0 := by
    intro v w573381 hvx
    have hu : v337716 (w729349 v) ∈ Submodule.span ℂ (Set.range w) := by
      rw [w754122]; exact Submodule.subset_span ⟨v, w573381, rfl⟩
    have h1 := w451966 L w (v337716 (w729349 v)) hu
    have hz : (fun i => v337716 (w729349 v) ⬝ᵥ w825663 L ℂ *ᵥ w i) = 0 := funext fun i => w589492 L V v hvx _ (hwV i)
    rw [hz, mulVec_zero, w591501] at h1
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, smul_eq_zero, Int.cast_eq_zero, w413371, false_or] at h1
    funext m
    have := congr_fun h1 m
    simpa [v337716, w729349] using this
  have hx0 : w985113.det * (w825663 L ℤ).det ≠ 0 := mul_ne_zero w413371 hdk
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (w985113.det * (w825663 L ℤ).det * (w985113.det * (w825663 L ℤ).det)).natAbs * b₁ ^ 2 * b₂ ^ 2 :=
    ⟨_, rfl⟩
  refine ⟨N, ?_, ?_, fun a => ?_⟩
  · have : 0 < (w985113.det * (w825663 L ℤ).det * (w985113.det * (w825663 L ℤ).det)).natAbs := Int.natAbs_pos.2 (mul_ne_zero hx0 hx0)
    rw [hN]; positivity
  · rw [hN]; unfold w964644
    rw [Int.natAbs_mul, Int.natAbs_mul]
    calc _ = (w985113.det.natAbs * (w825663 L ℤ).det.natAbs) ^ 2 * b₁ ^ 2 * b₂ ^ 2 := by ring
      _ ≤ _ := by gcongr
  · obtain ⟨p, hpV, hp⟩ := w040108 L V hnd (w684624 a)
    have w854262 : ∀ k, ∃ z : ℤ, (N : ℚ) * p k = z := by
      intro k
      apply w438921
      intro l _
      obtain ⟨b, hb, O, hO, e, he, w578394, w217862⟩ := hl l
      have h1 := hO _ (w862622 L hdk w w985113 hG V w754122 hwV c w395399 b O e he w578394 w217862 a p hpV hp k)
      have h2 : ∃ b' : ℕ, (N : ℚ) = ((w985113.det * (w825663 L ℤ).det * (b : ℤ) ^ 2 : ℤ) : ℚ) *
          ((w985113.det * (w825663 L ℤ).det * (b' : ℤ) ^ 2 : ℤ) : ℚ) := by
        rw [hN]
        rcases hb with rfl | rfl
        · exact ⟨b₂, w668381 _ _ _⟩
        · exact ⟨b₁, by rw [w668381, mul_comm]⟩
      obtain ⟨b', hb'⟩ := h2
      rw [hb', mul_right_comm, padicNorm.mul]
      calc _ ≤ (1 : ℚ) * 1 := mul_le_mul h1 (padicNorm.of_int _) (padicNorm.nonneg _) zero_le_one
        _ = 1 := one_mul 1
    choose z hz using w854262
    have hcz : w684624 z = (N : ℚ) • p := funext fun k => by simp [w684624, ← hz k]
    refine ⟨z, ?_, fun x hx => ?_⟩
    · rw [hcz]; exact V.smul_mem _ hpV
    · rw [hcz, ← smul_sub, smul_dotProduct, hp x hx, smul_zero]

end

theorem w868152 (S : w911996) : w190504 S := by
  intro w662960 w030044 w775401 D U₀ w829616
  obtain ⟨c0, hc0⟩ := w030044 D
  obtain ⟨w130284, hct⟩ := w775401 D U₀ w829616
  have hdk := w159967 D.L D.y₀ D.mem
  refine ⟨2 * w964644 D.L c0 + 4 * w130284, fun y hy k η w660186 w094721 => ?_⟩
  obtain ⟨p, b, s, hp, -, hb, hpb, -, hP⟩ := hct y hy k η w660186 w094721 1
  obtain ⟨p', b', s', hp', hpp', hb', w991977, -, hP'⟩ := hct y hy k η w660186 w094721 p
  have hV := (hc0 y w660186.1).2.2.1
  have hl : ∀ (l : ℕ) [Fact l.Prime], ∃ w128421, (w128421 = b ∨ w128421 = b') ∧ ∃ O : ValuationSubring ℂ,
      (∀ q : ℚ, (q : ℂ) ∈ O → padicNorm l q ≤ 1) ∧ ∃ e : Fin D.n → w427199 D.n ℂ, CompleteOrthogonalIdempotents e ∧
        (∀ χ, w853093 O ((w128421 : ℂ) • e χ)) ∧ ∀ s ∈ v015092 (w476996 y), ad D.L ℂ s ∈ Submodule.span ℂ (Set.range e) := by
    intro l _
    obtain ⟨P⟩ := (w662960 l).1
    have hO : ∀ q : ℚ, (q : ℂ) ∈ P.O → padicNorm l q ≤ 1 := by
      intro q hq
      have h1 := (P.int (q : ℚ_[l])).1 (by rwa [map_ratCast])
      rw [Padic.eq_padicNorm] at h1
      exact_mod_cast h1
    by_cases w159769 : l = p
    · obtain ⟨e, ⟨he, w578394, 𝔱, -, -, w217862⟩, -⟩ := hP' l P (fun h => hpp' (h.symm.trans w159769))
      exact ⟨b', Or.inr rfl, P.O, hO, e, he, w578394, fun s hs => w217862 s (Submodule.mem_sup_right hs)⟩
    · obtain ⟨e, ⟨he, w578394, 𝔱, -, -, w217862⟩, -⟩ := hP l P w159769
      exact ⟨b, Or.inl rfl, P.O, hO, e, he, w578394, fun s hs => w217862 s (Submodule.mem_sup_right hs)⟩
  obtain ⟨N, w595136, w729679, w495186⟩ := w714382 D.L hdk (w476996 y) c0 hV b b' hb hb' hl
  refine ⟨N, ⟨w595136, w495186⟩, ?_⟩
  have hη : 0 ≤ η := w094721.1
  have hX2 : (2 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)); linarith
  have w817308 : ∀ (q w128421 : ℕ), q.Prime → (q : ℝ) * w128421 ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ w130284 →
      (w128421 : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ w130284 := by
    intro q w128421 hq h
    refine le_trans ?_ h
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
    nlinarith [Nat.cast_nonneg (α := ℝ) w128421]
  have hK : (w964644 D.L c0 : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ w964644 D.L c0 := by
    calc (w964644 D.L c0 : ℝ) ≤ 2 ^ w964644 D.L c0 := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hX2 _
  calc (N : ℝ) ≤ (w964644 D.L c0 : ℝ) ^ 2 * (b : ℝ) ^ 2 * (b' : ℝ) ^ 2 := by exact_mod_cast w729679
    _ ≤ (((Module.finrank ℚ k : ℝ) + η + 2) ^ w964644 D.L c0) ^ 2 * (((Module.finrank ℚ k : ℝ) + η + 2) ^ w130284) ^ 2 *
        (((Module.finrank ℚ k : ℝ) + η + 2) ^ w130284) ^ 2 := by
        gcongr
        · exact w817308 p b hp (by exact_mod_cast hpb)
        · exact w817308 p' b' hp' (by exact_mod_cast w991977)
    _ = ((Module.finrank ℚ k : ℝ) + η + 2) ^ (2 * w964644 D.L c0 + 4 * w130284) := by ring

end w581521.w260135

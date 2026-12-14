import P.M61512
import P.M43568

set_option autoImplicit false
noncomputable section
namespace w581521.E.w590302
open Matrix Filter Topology IsUltrametricDist w581521.L
open w581521.R (w139207 w174673)
open w810138 (w163463 w654877)
open scoped Kronecker
variable {n : ℕ} {L : w148367 n} {l : ℕ}

section
variable {R R' : Type} [CommRing R] [CommRing R'] {S : Subring R} {ι κ μ : Type}
variable (S) in
def w231743 (A : Matrix ι κ R) : Prop := ∀ i j, A i j ∈ S
theorem w231743.mul [Fintype κ] {A : Matrix ι κ R} {B : Matrix κ μ R} (h : w231743 S A) (h' : w231743 S B) : w231743 S (A * B) := fun i j =>
  S.sum_mem fun k _ => S.mul_mem (h i k) (h' k j)
theorem w231743.v159054 {A : Matrix ι κ R} (h : w231743 S A) : w231743 S Aᵀ := fun i j => h j i
theorem w231743.smul {A : Matrix ι κ R} (h : w231743 S A) {c : R} (m : c ∈ S) : w231743 S (c • A) := fun i j => S.mul_mem m (h i j)
theorem w231743.int (A : Matrix ι κ ℤ) : w231743 S (A.map (Int.cast : ℤ → R)) := fun _ _ => intCast_mem S _
variable (R) in
abbrev v930430 : w427199 n ℤ →+* w427199 n R := (Int.castRingHom R).mapMatrix
theorem w669053 (d : ℤ) (A : w427199 n ℤ) : v930430 R (d • A) = (d : R) • v930430 R A :=
  (map_zsmul _ d A).trans (Int.cast_smul_eq_zsmul R d _).symm
variable (L) in
def w996675 (T : w295602 n ℤ) (e e' : w427199 n R) : (Fin n × Fin n × Fin n) ⊕ Fin n → R :=
  Sum.elim (fun p => (e' * w139207 L R * (e ⊗ₖ e)) p.1 p.2) (e' *ᵥ fun i => (T i : R))
variable {T : w295602 n ℤ} {e e' g g' : w427199 n R}
theorem w808579 (h : w231743 S e) (h' : w231743 S e') (p) : w996675 L T e e' p ∈ S := by
  rcases p with p | p
  · exact ((h'.mul (B := w139207 L R) fun _ _ => intCast_mem S _).mul (B := e ⊗ₖ e) fun _ _ => S.mul_mem (h _ _) (h _ _)) _ _
  · show ∑ k, e' p k * (T k : R) ∈ S
    exact S.sum_mem fun k _ => S.mul_mem (h' p k) (intCast_mem S _)
theorem w182145 (f : R →+* R') (p) : f (w996675 L T e e' p) = w996675 L T (f.mapMatrix e) (f.mapMatrix e') p := by
  rcases p with p | p <;> simp [w996675, mul_apply, w139207, mulVec, dotProduct]
theorem w498550 (a : w954675 L g) (i : g' * g = 1) (t : (g *ᵥ fun i => (T i : R)) = fun i => (T i : R)) :
    w996675 L T (g * e) (e' * g') = w996675 L T e e' := by
  have t' : (g' *ᵥ fun i => (T i : R)) = fun i => (T i : R) := by
    conv_lhs => rw [← t, mulVec_mulVec, i, one_mulVec]
  rw [w996675, w996675, mul_kronecker_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (e' * g'), ← w174673.1 a, ← Matrix.mul_assoc,
    Matrix.mul_assoc e' g', i, Matrix.mul_one, ← mulVec_mulVec, t']
theorem w603211 (i : e * e' = 1) (i' : g * g' = 1) (h : w996675 L T e e' = w996675 L T g g') :
    w954675 L (g * e') ∧ ((g * e') *ᵥ fun i => (T i : R)) = fun i => (T i : R) := by
  have h1 : e' * w139207 L R * (e ⊗ₖ e) = g' * w139207 L R * (g ⊗ₖ g) := Matrix.ext fun p q => congrFun h (.inl (p, q))
  have h2 : (e' *ᵥ fun i => (T i : R)) = g' *ᵥ fun i => (T i : R) := funext fun p => congrFun h (.inr p)
  refine ⟨w174673.2 ?_, by rw [← mulVec_mulVec, h2, mulVec_mulVec, i', one_mulVec]⟩
  have h3 := congrArg (fun X => g * (X * (e' ⊗ₖ e'))) h1
  simp only [Matrix.mul_assoc, ← mul_kronecker_mul, i, one_kronecker_one, Matrix.mul_one] at h3
  rw [Matrix.mul_assoc, h3, ← Matrix.mul_assoc, i', Matrix.one_mul]
theorem w473014 (f : R →+* R') (h : w954675 L g) : w954675 L (f.mapMatrix g) := w174673.2 (by
  ext k p; simpa [mul_apply, w139207] using congrArg f (congrFun (congrFun (w174673.1 h) k) p))
theorem w011938 (h : w954675 L g) (k : ℕ) : w954675 L (g ^ k) := by
  induction k with
  | zero => intro x; simp
  | succ k ih => rw [pow_succ]; exact ih.mul h
theorem w786718 {x : w295602 n R} (h : g *ᵥ x = x) (k : ℕ) : g ^ k *ᵥ x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, ih]
theorem inv_pow' {Q : w427199 n R} (h : gᵀ * Q * g = Q) (k : ℕ) : (g ^ k)ᵀ * Q * g ^ k = Q := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, transpose_mul, ← mul_assoc, mul_assoc gᵀ, mul_assoc gᵀ, ih, h]
end

theorem w581550 (X : w427199 n ℤ) {d : ℤ} (h : d ≠ 0) : ∃ E P P' R S : w427199 n ℤ, E = X * P + d • P' ∧ X = E * R ∧ d • 1 = E * S := by
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℤ (w295602 n ℤ), ∀ x, x ∈ N ↔ ∃ a b, x = X *ᵥ a + d • b :=
    ⟨LinearMap.range (X.mulVecLin.coprod (d • LinearMap.id)), fun x =>
      ⟨fun ⟨p, e⟩ => ⟨p.1, p.2, e.symm.trans (by simp)⟩, fun ⟨a, b, e⟩ => ⟨(a, b), by simp [e]⟩⟩⟩
  have r : Module.finrank ℤ N = n := by
    refine le_antisymm (N.finrank_le.trans_eq (by simp)) (le_of_eq_of_le (by simp) (LinearMap.finrank_le_finrank_of_injective
      (f := (d • (LinearMap.id : w295602 n ℤ →ₗ[ℤ] w295602 n ℤ)).codRestrict N fun x => (hN _).2 ⟨0, x, by simp⟩) fun x y e => ?_))
    exact smul_right_injective _ h (congrArg Subtype.val e)
  let b := Module.finBasisOfFinrankEq ℤ N r
  have k : ∀ Y : w427199 n ℤ, (∀ j, (fun i => Y i j) ∈ N) → ∃ R, Y = (of fun i j => (b j).1 i) * R := fun Y m =>
    ⟨of fun i j => b.repr ⟨_, m j⟩ i, Matrix.ext fun i j => by
      have := congrArg (LinearMap.proj i ∘ₗ N.subtype) (b.sum_repr ⟨_, m j⟩)
      rw [map_sum] at this
      exact this.symm.trans (Finset.sum_congr rfl fun k _ => mul_comm (b.repr ⟨_, m j⟩ k) ((b k).1 i))⟩
  obtain ⟨R, hR⟩ := k X fun j => (hN _).2 ⟨Pi.single j 1, 0, by ext i; simp⟩
  obtain ⟨S, hS⟩ := k (d • 1) fun j => (hN _).2 ⟨0, Pi.single j 1, by ext i; simp [one_apply, Pi.single_apply]⟩
  choose p p' hp using fun j => (hN _).1 (b j).2
  exact ⟨_, of fun i j => p j i, of fun i j => p' j i, R, S, Matrix.ext fun i j => congrFun (hp j) i, hR, hS⟩

variable (l) in
def w447730 : Subring ℚ where
  carrier := {x | ∃ (j : ℕ) (z : ℤ), (l : ℚ) ^ j * x = z}
  mul_mem' := by
    rintro a b ⟨j, z, e⟩ ⟨j', z', e'⟩
    exact ⟨j + j', z * z', by push_cast; rw [← e, ← e']; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro a b ⟨j, z, e⟩ ⟨j', z', e'⟩
    exact ⟨j + j', l ^ j' * z + l ^ j * z', by push_cast; rw [← e, ← e']; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro a ⟨j, z, e⟩
    exact ⟨j, -z, by push_cast; rw [← e]; ring⟩

def w053045 : Subring (ℕ → ℚ) where
  carrier := {f | ∃ C : ℝ, ∀ k, |(f k : ℝ)| ≤ C}
  mul_mem' := by
    rintro a b ⟨C, e⟩ ⟨C', e'⟩
    exact ⟨C * C', fun k => by
      rw [Pi.mul_apply, Rat.cast_mul, abs_mul]; exact mul_le_mul (e k) (e' k) (abs_nonneg _) ((abs_nonneg _).trans (e k))⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨C, e⟩ ⟨C', e'⟩
    exact ⟨C + C', fun k => by rw [Pi.add_apply, Rat.cast_add]; exact (abs_add_le _ _).trans (add_le_add (e k) (e' k))⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro a ⟨C, e⟩
    exact ⟨C, by simpa using e⟩

abbrev v083616 (K : Type) [Field K] [CharZero K] : w427199 n ℚ →+* w427199 n K := (Rat.castHom K).mapMatrix
section
variable {K : Type} [Field K] [CharZero K]
theorem w743660 (A : w427199 n ℤ) : v083616 K (v930430 ℚ A) = v930430 K A := by ext i j; simp
theorem w315169 (c : ℚ) (A : w427199 n ℚ) : v083616 K (c • A) = (c : K) • v083616 K A := by ext i j; simp
theorem w680019 (A : w427199 n ℚ) : v083616 K Aᵀ = (v083616 K A)ᵀ := rfl
end

theorem w375114 {G H : w427199 n ℝ} {c d : ℝ} {χ : Fin n → ℝ} (hc : 0 < c) (w : w654877 c G χ) (d0 : d ≠ 0) (e : G * H = d • 1)
    (h1 : ∀ i, G i i ≠ 0 → 1 ≤ |G i i|) (h2 : ∀ i, H i i ≠ 0 → 1 ≤ |H i i|) (i : Fin n) :
    c ≤ χ i ∧ c * (c * G i i) ≤ |d| := by
  obtain ⟨-, w247127, w187560, w850106⟩ := w
  have k : ∀ (m : Fin n → ℝ) j, c * (χ j * m j ^ 2) ≤ m ⬝ᵥ G *ᵥ m := fun m j => le_trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => χ j * m j ^ 2) (fun j _ => mul_nonneg (w247127 j).le (sq_nonneg _)) (Finset.mem_univ j))
    hc.le) (w850106 m)
  have a1 : c * χ i ≤ G i i := by simpa using k (Pi.single i 1) i
  have a2 := h1 i ((mul_pos hc (w247127 i)).trans_le a1).ne'
  have a3 := w187560 i i
  have w747348 : (G *ᵥ fun j => H j i) = fun j => (d • (1 : w427199 n ℝ)) j i := funext fun j => congrFun (congrFun e j) i
  have w583709 : ∀ j, c * (χ j * H j i ^ 2) ≤ H i i * d := fun j => by
    have := k (fun j => H j i) j
    rw [w747348] at this
    simpa [dotProduct, one_apply] using this
  have w462446 : H i i ≠ 0 := fun z => d0 (by
    have : (fun j => H j i) = 0 := funext fun j => by
      have := w583709 j
      rw [z, zero_mul, ← mul_assoc] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (nonpos_of_mul_nonpos_right this (mul_pos hc (w247127 j))) (sq_nonneg _))
    rw [this, mulVec_zero] at w747348
    simpa using (congrFun w747348 i).symm)
  have w810668 := h2 i w462446
  have w623347 : c * χ i * |H i i| ^ 2 ≤ |d| * |H i i| ^ 2 := by
    have := (w583709 i).trans (le_abs_self _)
    rw [abs_mul, ← sq_abs] at this
    nlinarith [mul_le_mul_of_nonneg_left w810668 (mul_nonneg (abs_nonneg d) (abs_nonneg (H i i)))]
  have w355749 := le_of_mul_le_mul_right w623347 (by positivity)
  refine ⟨by nlinarith, le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ a3) hc.le) w355749⟩
  exact mul_le_mul_of_nonneg_left (le_abs_self _) hc.le

variable [Fact l.Prime]

theorem w573527 {x : ℚ} (h : x ∈ w447730 l) (d : ‖(x : ℚ_[l])‖ ≤ 1) : ∃ z : ℤ, x = z := by
  obtain ⟨j, z, e⟩ := h
  have e1 : (z : ℚ_[l]) = (l : ℚ_[l]) ^ j * x := by exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[l]) e.symm
  obtain ⟨w, rfl⟩ := w269440 (l := l) (z := z) (j := j) (by
    rw [e1, norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) d)
  refine ⟨w, mul_left_cancel₀ (pow_ne_zero j (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) ?_⟩
  rw [e]; push_cast; rfl

theorem w777762 {A : w427199 n ℚ_[l]} : ‖A‖ ≤ 1 ↔ w231743 (PadicInt.subring l) A := w968726 zero_le_one
theorem nz (A : w427199 n ℤ) : ‖v930430 ℚ_[l] A‖ ≤ 1 := w777762.2 (w231743.int A)
theorem v207317 {A : w427199 n ℚ} (h : w231743 (w447730 l) A) (d : ‖v083616 ℚ_[l] A‖ ≤ 1) (i : Fin n) (z : v083616 ℝ A i i ≠ 0) : 1 ≤ |v083616 ℝ A i i| := by
  obtain ⟨w, e⟩ := w573527 (h i i) (w777762.1 d i i)
  have : v083616 ℝ A i i = w := by simp [e]
  rw [this] at z ⊢
  exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 z)

structure w196953 (g g' : w427199 n ℚ_[l]) (e e' : w427199 n ℚ) : Prop where
  inv : e * e' = 1
  s : w231743 (w447730 l) e
  s' : w231743 (w447730 l) e'
  b : ‖g' * v083616 ℚ_[l] e‖ ≤ 1
  b' : ‖v083616 ℚ_[l] e' * g‖ ≤ 1

theorem w502884 {g g' : w427199 n ℚ_[l]} (i : g' * g = 1) : ∃ e e', w196953 g g' e e' := by
  obtain ⟨m, h1, h2⟩ := ((v952861 (l := l) ‖g‖ one_pos).and (v952861 (l := l) ‖g'‖ one_pos)).exists
  rw [← norm_pow, ← norm_smul] at h1 h2
  obtain ⟨t, ht⟩ : ∃ t : ℚ_[l], t = (l : ℚ_[l]) ^ m := ⟨_, rfl⟩
  have t0 : t ≠ 0 := ht ▸ pow_ne_zero m w702372
  have q0 : (l : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have w504903 : 0 < ‖t * t‖ := norm_pos_iff.2 (mul_ne_zero t0 t0)
  rw [← ht] at h1 h2
  have ap : ∀ i j, ∃ z : ℤ, ‖(z : ℚ_[l]) - (t • g) i j‖ ≤ ‖t * t‖ := fun i j => by
    obtain ⟨z, hz⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨_, w777762.1 h1.le i j⟩ : ℤ_[l]) w504903
    refine ⟨z, ?_⟩
    have hz' : dist ((t • g) i j) ((z : ℤ_[l]) : ℚ_[l]) < ‖t * t‖ := hz
    rw [dist_comm, dist_eq_norm, PadicInt.coe_intCast] at hz'
    exact hz'.le
  choose X hX using ap
  obtain ⟨E, P, P', R, S, e1, e2, w694113⟩ := w581550 (of X) (d := l ^ m * l ^ m) (by exact_mod_cast mul_ne_zero q0 q0)
  obtain ⟨Y, w223984, y2⟩ : ∃ Y : w427199 n ℚ_[l], ‖Y‖ ≤ 1 ∧ v930430 ℚ_[l] (of X) = t • g + (t * t) • Y :=
    ⟨(t * t)⁻¹ • (v930430 ℚ_[l] (of X) - t • g), by
      rw [norm_smul, norm_inv, inv_mul_le_iff₀ w504903, mul_one]
      exact (w968726 w504903.le).2 hX, by rw [smul_inv_smul₀ (mul_ne_zero t0 t0), add_sub_cancel]⟩
  have w136914 : (((l : ℚ) ^ m)⁻¹ • v930430 ℚ E) * (((l : ℚ) ^ m)⁻¹ • v930430 ℚ S) = 1 := by
    rw [smul_mul_smul_comm, ← map_mul, ← w694113, w669053, map_one, smul_smul]
    push_cast
    rw [← mul_inv, inv_mul_cancel₀ (mul_ne_zero q0 q0), one_smul]
  have c : ∀ A : w427199 n ℤ, v083616 ℚ_[l] (((l : ℚ) ^ m)⁻¹ • v930430 ℚ A) = t⁻¹ • v930430 ℚ_[l] A := fun A => by
    rw [w315169, w743660, ht]; push_cast; rfl
  have mm : ((l : ℚ) ^ m)⁻¹ ∈ w447730 l := ⟨m, 1, by rw [mul_inv_cancel₀ q0, Int.cast_one]⟩
  have w037855 := congrArg (v083616 ℚ_[l]) (mul_eq_one_comm.1 w136914)
  rw [map_mul, c, c, map_one] at w037855
  have f1 := congrArg (v930430 ℚ_[l]) e1
  have f2 := congrArg (v930430 ℚ_[l]) e2
  rw [map_add, map_mul, w669053, y2] at f1
  rw [map_mul, y2] at f2
  push_cast at f1
  rw [← ht] at f1
  refine ⟨_, _, w136914, (w231743.int E).smul mm, (w231743.int S).smul mm, ?_, ?_⟩
  · have : g' * (t⁻¹ • v930430 ℚ_[l] E) = v930430 ℚ_[l] P + (t • g') * (Y * v930430 ℚ_[l] P + v930430 ℚ_[l] P') := by
      rw [f1]
      simp only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, i, one_mul,
        inv_mul_cancel₀ t0, one_smul, add_assoc]
    rw [c, this]
    exact (norm_add_le_max _ _).trans (max_le (nz _) ((w110838 h2.le _).trans ((norm_add_le_max _ _).trans
      (max_le ((w110838 w223984 _).trans (nz _)) (nz _)))))
  · have : (t⁻¹ • v930430 ℚ_[l] S) * g = v930430 ℚ_[l] R + -(v930430 ℚ_[l] S * Y) := by
      have w207706 := congrArg (fun A => (t⁻¹ • v930430 ℚ_[l] S) * (t⁻¹ • A)) f2
      simp only [← smul_mul_assoc t⁻¹ (v930430 ℚ_[l] E), ← mul_assoc, w037855, one_mul] at w207706
      rw [← w207706]
      simp only [mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, one_mul, inv_mul_cancel₀ t0,
        mul_inv_cancel₀ t0, one_smul, add_neg_cancel_right]
    rw [c, this]
    exact (norm_add_le_max _ _).trans (max_le (nz _) ((norm_neg _).trans_le ((w110838 (nz _) _).trans w223984)))

def w167885 (n : ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
  ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), w654877 c ((w163463 P.1)ᵀ * Q * w163463 P.1) χ

theorem v040221 (mk : w167885 n) {Q : w427199 n ℤ} (hQ : (v930430 ℝ Q).PosDef) : ∃ C : ℝ, ∀ g g' : w427199 n ℚ_[l], g' * g = 1 →
    gᵀ * v930430 ℚ_[l] Q * g = v930430 ℚ_[l] Q → ∃ e e', w196953 g g' e e' ∧ ∀ i j, |(e i j : ℝ)| ≤ C ∧ |(e' i j : ℝ)| ≤ C := by
  obtain ⟨c, hc, H⟩ := mk
  obtain ⟨c₀, h0, H0⟩ := w810138.w994896.w982392 hQ
  have d0 : Q.det ≠ 0 := fun z => hQ.det_pos.ne' (by rw [← RingHom.map_det, z, map_zero])
  have w934057 : ∀ (K : Type) [Field K], v930430 K Q * v930430 K Q.adjugate = (Q.det : K) • 1 := fun K _ => by
    rw [← map_mul, mul_adjugate, w669053, map_one]
  refine ⟨|(Q.det : ℝ)| / (c * c * c₀) + (∑ j, |v930430 ℝ Q j j|) / (c * c) + 1, fun g g' i q => ?_⟩
  obtain ⟨e, e', F, χ, w⟩ : ∃ e e', w196953 g g' e e' ∧ ∃ χ, w654877 c ((v083616 ℝ e)ᵀ * v930430 ℝ Q * v083616 ℝ e) χ := by
    obtain ⟨e, e', F⟩ := w502884 i
    have w136914 : v083616 ℝ e' * v083616 ℝ e = 1 := by rw [← map_mul, mul_eq_one_comm.1 F.inv, map_one]
    obtain ⟨P, χ, w⟩ := H ((v083616 ℝ e)ᵀ * v930430 ℝ Q * v083616 ℝ e) (by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.conjTranspose_mul_mul_same (B := v083616 ℝ e)
        fun x y h => by simpa only [mulVec_mulVec, w136914, one_mulVec] using congrArg (v083616 ℝ e' *ᵥ ·) h)
    refine ⟨e * v930430 ℚ P.1, v930430 ℚ P⁻¹.1 * e', ⟨?_, F.s.mul (w231743.int _), (w231743.int _).mul F.s', ?_, ?_⟩, χ, ?_⟩
    · rw [mul_assoc, ← mul_assoc (v930430 ℚ P.1), ← map_mul, P.mul_inv, map_one, one_mul, F.inv]
    · rw [map_mul, ← mul_assoc, w743660]; exact (w962180 (nz _) _).trans F.b
    · rw [map_mul, mul_assoc, w743660]; exact (w110838 (nz _) _).trans F.b'
    · rw [map_mul, w743660, transpose_mul]
      simp only [mul_assoc] at w ⊢
      exact w
  refine ⟨e, e', F, fun a b => ?_⟩
  have i' := mul_eq_one_comm.1 i
  have w136914 : ∀ (K : Type) [Field K] [CharZero K], v083616 K e * v083616 K e' = 1 := fun K _ _ => by rw [← map_mul, F.inv, map_one]
  have w552813 : ∀ (K : Type) [Field K] (u u' : w427199 n K), u * u' = 1 →
      uᵀ * v930430 K Q * u * (u' * v930430 K Q.adjugate * u'ᵀ) = (Q.det : K) • 1 := fun K _ u u' z => by
    rw [mul_assoc, mul_assoc u', ← mul_assoc u, z, one_mul, mul_assoc, ← mul_assoc (v930430 K Q), w934057, smul_mul_assoc, one_mul,
      mul_smul_comm, ← transpose_mul, mul_eq_one_comm.1 z, transpose_one]
  have u1 : (v083616 ℚ_[l] e)ᵀ * v930430 ℚ_[l] Q * v083616 ℚ_[l] e = (g' * v083616 ℚ_[l] e)ᵀ * v930430 ℚ_[l] Q * (g' * v083616 ℚ_[l] e) := by
    conv_rhs => rw [← q]
    rw [← mul_assoc (g' * _)ᵀ, ← mul_assoc (g' * _)ᵀ, ← transpose_mul, ← mul_assoc g, i', one_mul, mul_assoc _ g, ← mul_assoc g,
      i', one_mul]
  have w780697 : v083616 ℚ_[l] e' * v930430 ℚ_[l] Q.adjugate * (v083616 ℚ_[l] e')ᵀ =
      (v083616 ℚ_[l] e' * g) * v930430 ℚ_[l] Q.adjugate * (v083616 ℚ_[l] e' * g)ᵀ := by
    have w617143 := w552813 _ _ _ (w136914 ℚ_[l])
    have w020316 := w552813 _ (g' * v083616 ℚ_[l] e) (v083616 ℚ_[l] e' * g) (by rw [mul_assoc, ← mul_assoc (v083616 _ e), w136914, one_mul, i])
    rw [← u1, ← w617143] at w020316
    have w209388 := congrArg (((Q.det : ℚ_[l]))⁻¹ • ·) w617143
    simp only [← mul_smul_comm, inv_smul_smul₀ (show (Q.det : ℚ_[l]) ≠ 0 from Int.cast_ne_zero.2 d0)] at w209388
    exact ((IsUnit.of_mul_eq_one _ w209388).mul_left_cancel w020316).symm
  have B := w375114 hc w (Int.cast_ne_zero.2 d0) (w552813 ℝ _ _ (w136914 ℝ))
    (by simpa only [map_mul, w680019, w743660] using v207317 ((F.s.v159054.mul (B := v930430 ℚ Q) (w231743.int Q)).mul F.s) (by
      rw [map_mul, map_mul, w680019, w743660, u1]; exact w777762.2 (((w777762.1 F.b).v159054.mul (w777762.1 (nz Q))).mul (w777762.1 F.b))))
    (by simpa only [map_mul, w680019, w743660] using v207317 ((F.s'.mul (B := v930430 ℚ Q.adjugate) (w231743.int _)).mul F.s'.v159054) (by
      rw [map_mul, map_mul, w680019, w743660, w780697]; exact w777762.2 (((w777762.1 F.b').mul (w777762.1 (nz _))).mul (w777762.1 F.b').v159054)))
  have dg : ∀ (u G : w427199 n ℝ) j, ((fun i => u i j) ⬝ᵥ G *ᵥ fun i => u i j) = (uᵀ * G * u) j j := fun u G j => by
    rw [mul_assoc]; rfl
  have sq : ∀ x : ℝ, |x| ≤ x ^ 2 + 1 := fun x => by rw [← sq_abs]; nlinarith [sq_nonneg (|x| - 1), abs_nonneg x]
  have p1 : 0 ≤ |(Q.det : ℝ)| / (c * c * c₀) := by positivity
  have p2 : 0 ≤ (∑ j, |v930430 ℝ Q j j|) / (c * c) := by positivity
  constructor
  · have v1 := H0 fun i => v083616 ℝ e i b
    rw [dg] at v1
    have v2 : c₀ * (e a b : ℝ) ^ 2 ≤ c₀ * ∑ i, v083616 ℝ e i b ^ 2 := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => v083616 ℝ e i b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) h0.le
    have v3 : (e a b : ℝ) ^ 2 ≤ |(Q.det : ℝ)| / (c * c * c₀) := by
      rw [le_div_iff₀ (by positivity)]
      have := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (v2.trans v1) hc.le) hc.le).trans (B b).2
      exact le_of_eq_of_le (by ring) this
    linarith [sq (e a b)]
  · have v1 := w.2.2.2 fun i => v083616 ℝ e' i b
    rw [dg, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, w136914, transpose_one, mul_one, one_mul] at v1
    have v2 : c * (e' a b : ℝ) ^ 2 ≤ ∑ i, χ i * v083616 ℝ e' i b ^ 2 := (mul_le_mul_of_nonneg_right (B a).1 (sq_nonneg _)).trans
      (Finset.single_le_sum (f := fun i => χ i * v083616 ℝ e' i b ^ 2) (fun i _ => mul_nonneg (w.2.1 i).le (sq_nonneg _))
        (Finset.mem_univ a))
    have v3 : (e' a b : ℝ) ^ 2 ≤ (∑ j, |v930430 ℝ Q j j|) / (c * c) := by
      rw [le_div_iff₀ (by positivity)]
      have := (((mul_le_mul_of_nonneg_left v2 hc.le).trans v1).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun j => |v930430 ℝ Q j j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b))
      exact le_of_eq_of_le (by ring) this
    linarith [sq (e' a b)]

theorem v537254 (mk : w167885 n) {Q : w427199 n ℤ} (hQ : (v930430 ℝ Q).PosDef) (T : w295602 n ℤ) {s s' : w427199 n ℚ_[l]} (i : s' * s = 1) (a : w954675 L s)
    (t : (s *ᵥ fun i => (T i : ℚ_[l])) = fun i => (T i : ℚ_[l])) (q : sᵀ * v930430 ℚ_[l] Q * s = v930430 ℚ_[l] Q) {ε : ℝ} (h : 0 < ε) :
    ∃ (τ τ' : w427199 n ℚ) (k j : ℕ) (w : w427199 n ℚ_[l]), 0 < j ∧ τ * τ' = 1 ∧ w231743 (w447730 l) τ ∧ w231743 (w447730 l) τ' ∧ w954675 L τ ∧
      ((τ *ᵥ fun i => (T i : ℚ)) = fun i => (T i : ℚ)) ∧ ‖w - 1‖ < ε ∧ w = s' ^ (k + j) * v083616 ℚ_[l] τ * s ^ k := by
  obtain ⟨C, H⟩ := v040221 (l := l) mk hQ
  have w919495 : ∀ k : ℕ, s' ^ k * s ^ k = 1 := fun k => pow_mul_pow_eq_one k i
  choose e e' F b using fun k : ℕ => H _ _ (w919495 k) (inv_pow' q k)
  obtain ⟨X, -, φ, w097175, tt⟩ := (isCompact_closedBall (0 : w427199 n ℚ_[l]) 1).tendsto_subseq
    (x := fun k : ℕ => s' ^ k * v083616 ℚ_[l] (e k)) fun k => mem_closedBall_zero_iff.2 (F k).b
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 tt.cauchySeq ε h
  choose B hB using w808579 (L := L) (T := T) (S := w053045) (e := of fun i j k => e k i j) (e' := of fun i j k => e' k i j)
    (fun i j => ⟨C, fun k => (b k i j).1⟩) fun i j => ⟨C, fun k => (b k i j).2⟩
  have mem : ∀ k p, w996675 L T (e k) (e' k) p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉ := fun k p => by
    obtain ⟨z, hz⟩ := w573527 (w808579 (L := L) (T := T) (F k).s (F k).s' p) (by
      have m := w808579 (L := L) (T := T) (w777762.1 (F k).b) (w777762.1 (F k).b') p
      rw [← w498550 (w011938 a k) (w919495 k) (w786718 t k), ← mul_assoc, mul_assoc _ (s ^ k), mul_eq_one_comm.1 (w919495 k), one_mul,
        mul_one, ← w182145] at m
      exact m)
    have v := hB p k
    rw [show w996675 L T (of fun i j k => e k i j) (of fun i j k => e' k i j) p k = w996675 L T (e k) (e' k) p from
      w182145 (Pi.evalRingHom (fun _ : ℕ => ℚ) k) p, hz, Rat.cast_intCast] at v
    refine ⟨z, abs_le.1 ?_, hz.symm⟩
    exact_mod_cast v.trans (Int.le_ceil _)
  obtain ⟨x, y, lt, eq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => w996675 L T (e (φ (N + k))) (e' (φ (N + k))))
    (t := {f | ∀ p, f p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉}) (fun k => mem _)
    (Set.Finite.pi' fun p => (Set.finite_Icc _ _).image _)
  have d := hN (N + y) le_self_add (N + x) le_self_add
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (w097175 (Nat.add_lt_add_left lt N))
  simp only [Function.comp, dist_eq_norm] at d
  generalize φ (N + x) = k at hj eq d
  generalize φ (N + y) = k' at hj eq d
  obtain ⟨a1, a2⟩ := w603211 (F k).inv (F k').inv eq
  refine ⟨e k' * e' k, e k * e' k', k, j + 1, _, j.succ_pos, ?_, (F k').s.mul (F k).s', (F k).s.mul (F k').s', a1, a2, ?_, rfl⟩
  · rw [mul_assoc, ← mul_assoc (e' k), mul_eq_one_comm.1 (F k).inv, one_mul, (F k').inv]
  · refine lt_of_eq_of_lt ?_ ((w962180 (F k).b' _).trans_lt d)
    rw [sub_mul, mul_assoc (s' ^ k), ← mul_assoc (v083616 _ (e k)), ← map_mul, (F k).inv, map_one, one_mul, w919495, ← add_assoc, ← hj,
      map_mul]
    simp only [mul_assoc]

end w581521.E.w590302

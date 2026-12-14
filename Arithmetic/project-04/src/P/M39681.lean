module
public import P.M98314

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

private def w225883 {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ) : M :=
  (List.ofFn fun i : Fin n => f (n - 1 - i)).prod

private lemma w853464 {M : Type*} [Monoid M] (f : ℕ → M) : w225883 f 0 = 1 := by
  simp [w225883]

private lemma w138575 {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ) :
    w225883 f (n + 1) = f n * w225883 f n := by
  unfold w225883
  rw [List.ofFn_succ, List.prod_cons]
  refine congrArg₂ (· * ·) (by simp) (congrArg List.prod (congrArg _ (funext fun i => congrArg f ?_)))
  simp only [Fin.val_succ]
  omega

private lemma w263704 (T : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) :
    w225883 T (i + 1) = w225883 (fun j => T (j + 1)) i * T 0 := by
  induction i with
  | zero => simp [w138575, w853464]
  | succ i ih => rw [w138575, ih, w138575, Matrix.mul_assoc]

private lemma w390389 (m : ℕ) (T Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (k : ℕ → ZMod p) (hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = k i • (Y (i + 1) * T i)) :
    ∀ i, i < m → ∃ K : ZMod p, K • (Y i * w225883 T i) = w225883 (fun j => T (j + 1)) i * Y 0 := by
  intro i
  induction i with
  | zero => intro _; exact ⟨1, by simp [w853464]⟩
  | succ i ih =>
    intro hi
    obtain ⟨K, hK⟩ := ih (by omega)
    refine ⟨K * k i, ?_⟩
    rw [w138575 (fun j => T (j + 1)), Matrix.mul_assoc, ← hK, Matrix.mul_smul,
      ← Matrix.mul_assoc, hrel i hi, w138575, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

private lemma w127891 (m : ℕ) (T Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (k : ℕ → ZMod p) (hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = k i • (Y (i + 1) * T i)) :
    ∀ i, i ≤ m → ∃ c : ZMod p, c • w225883 Y i = w225883 T i * ((T 0).adjugate * Y 0) ^ i := by
  intro i
  induction i with
  | zero => intro _; exact ⟨1, by simp [w853464]⟩
  | succ i ih =>
    intro hi
    obtain ⟨c, hc⟩ := ih (by omega)
    obtain ⟨K, hK⟩ := w390389 m T Y k hrel i (by omega)
    refine ⟨(T 0).det * K * c, ?_⟩
    have w404670 : T 0 * ((T 0).adjugate * Y 0) = (T 0).det • Y 0 := by
      rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
    calc ((T 0).det * K * c) • w225883 Y (i + 1)
        = (T 0).det • (K • (Y i * w225883 T i)) * ((T 0).adjugate * Y 0) ^ i := by
          rw [w138575, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, ← hc, Matrix.mul_smul,
            smul_smul, smul_smul]
      _ = w225883 T (i + 1) * ((T 0).adjugate * Y 0) ^ (i + 1) := by
          rw [hK, w263704, pow_succ', Matrix.mul_assoc (w225883 _ i) (T 0),
            ← Matrix.mul_assoc (T 0), w404670]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

private lemma w279054 {X Z : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p}
    (hX : X.det ≠ 0) (h : X * Z = s • 1) : Z * X = s • 1 := by
  have hu : IsUnit X.det := isUnit_iff_ne_zero.mpr hX
  have w512847 : Z = X⁻¹ * (s • 1) := by rw [← h, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  rw [w512847, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hu]

private lemma w018445 {X : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p}
    (hX : X.det ≠ 0) (h : X = s • 1) : s ≠ 0 := by
  rintro rfl
  simp [h] at hX

private lemma w365450 {X Z : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p} (N : ℕ)
    (w660390 : X.det ≠ 0) (hXZ : X * Z = s • 1) (hc : Commute X Z) (hX : w503992 (X ^ N)) :
    w503992 (Z ^ N) := by
  obtain ⟨b, hb⟩ := hX
  have w055743 : b ≠ 0 := w018445 (by rw [Matrix.det_pow]; exact pow_ne_zero _ w660390) hb
  have w728137 : b • Z ^ N = s ^ N • 1 :=
    calc b • Z ^ N = X ^ N * Z ^ N := by rw [hb, Matrix.smul_mul, Matrix.one_mul]
      _ = (X * Z) ^ N := (hc.mul_pow N).symm
      _ = s ^ N • 1 := by rw [hXZ, smul_pow, one_pow]
  exact ⟨b⁻¹ * s ^ N, by rw [← smul_smul, ← w728137, smul_smul, inv_mul_cancel₀ w055743, one_smul]⟩

private lemma w673127 (T : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p)) (hT : ∀ i, (T i).det ≠ 0)
    (n : ℕ) : (w225883 T n).det ≠ 0 := by
  induction n with
  | zero => simp [w853464]
  | succ n ih => rw [w138575, Matrix.det_mul]; exact mul_ne_zero (hT n) ih

theorem w234998 (m : ℕ) (T Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (k : ℕ → ZMod p) (hT : ∀ i, (T i).det ≠ 0) (hY : ∀ i, (Y i).det ≠ 0)
    (hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = k i • (Y (i + 1) * T i))
    (w728137 : w503992 (List.ofFn fun i : Fin m => Y (m - 1 - i)).prod)
    (hP : w503992 ((List.ofFn fun i : Fin m => T (m - 1 - i)).prod ^ 6)) :
    w503992 (((Y 0).adjugate * T 0) ^ (6 * m)) := by
  change w503992 (w225883 Y m) at w728137
  change w503992 (w225883 T m ^ 6) at hP
  set B := (T 0).adjugate * Y 0 with w332491
  obtain ⟨a, ha⟩ := w728137
  obtain ⟨c, hc⟩ := w127891 m T Y k hrel m le_rfl
  have w982678 : w225883 T m * B ^ m = (c * a) • 1 := by rw [← hc, ha, smul_smul]
  have w513159 := w673127 T hT m
  have w536209 : w503992 ((B ^ m) ^ 6) :=
    w365450 6 w513159 w982678
      (w982678.trans (w279054 w513159 w982678).symm) hP
  have w259668 : B.det ≠ 0 := by
    rw [w332491, Matrix.det_mul, Matrix.det_adjugate]
    exact mul_ne_zero (pow_ne_zero _ (hT 0)) (hY 0)
  have hBC : B * ((Y 0).adjugate * T 0) = ((Y 0).det * (T 0).det) • 1 := by
    rw [w332491, Matrix.mul_assoc, ← Matrix.mul_assoc (Y 0), Matrix.mul_adjugate, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.adjugate_mul, smul_smul]
  exact w365450 (6 * m) w259668 hBC
    (hBC.trans (w279054 w259668 hBC).symm) (by rw [pow_mul']; exact w536209)

end w387988.v622112

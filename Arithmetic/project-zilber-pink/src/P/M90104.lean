module
public import P.M24916
public import P.M49581
public import Mathlib.NumberTheory.NumberField.House

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField
namespace w883580.Field
open w357961 w904492 w982506

variable {O : Type} [CommRing O] {k : ℕ}

def w793363 (w858857 : Fin k → Matrix (Fin 2) (Fin 2) O) (R : Fin k → ℕ) (e : ℕ) : Matrix (w775258 R) (Fin e) O :=
  fun i j => (trunc O (2 * R i.1) e * w741098 (w858857 i.1).adjugate e) i.2 j

theorem w867212 {A : Type} [CommRing A] {q e n : ℕ} (N : Matrix (Fin e) (Fin n) A) (a : Fin q)
    (j : Fin n) : (trunc A q e * N) a j = if h : (a : ℕ) < e then N ⟨a, h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a, h⟩]
    · simp [trunc]
    · intro b _ hb
      have hab : (a : ℕ) ≠ b := fun hab => hb (Fin.ext hab.symm)
      simp [trunc, hab]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hab : (a : ℕ) ≠ b := fun hab => h (hab ▸ b.2)
    simp [trunc, hab]

theorem w601329 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (q e : ℕ) :
    (trunc A q e).map φ = trunc B q e := by
  ext a j
  simp only [Matrix.map_apply, trunc]
  split_ifs <;> simp

theorem w518691 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {q e n : ℕ}
    (N : Matrix (Fin e) (Fin n) A) (a : Fin q) (j : Fin n) :
    φ ((trunc A q e * N) a j) = (trunc B q e * N.map φ) a j := by
  rw [← w601329 φ, ← Matrix.map_mul]
  rfl

theorem w732248 {p : ℂ[X]} {B H : ℝ} {a b : ℂ} (hp : ∀ n, ‖p.coeff n‖ ≤ B) (ha : ‖a‖ ≤ H)
    (hb : ‖b‖ ≤ H) (n : ℕ) : ‖(p * (C a * X + C b)).coeff n‖ ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hp 0)
  have hH : 0 ≤ H := (norm_nonneg _).trans ha
  have hm : ∀ m (c : ℂ), ‖c‖ ≤ H → ‖p.coeff m * c‖ ≤ B * H := fun m c hc => by
    rw [norm_mul]
    exact mul_le_mul (hp m) hc (norm_nonneg _) hB
  have e1 : p * (C a * X + C b) = p * C a * X + p * C b := by ring
  rw [e1, coeff_add, coeff_mul_C]
  rcases n with _ | n
  · rw [coeff_mul_X_zero, zero_add]
    nlinarith [hm 0 b hb]
  · rw [coeff_mul_X, coeff_mul_C]
    calc ‖p.coeff n * a + p.coeff (n + 1) * b‖ ≤ ‖p.coeff n * a‖ + ‖p.coeff (n + 1) * b‖ := norm_add_le _ _
      _ ≤ B * H + B * H := add_le_add (hm n a ha) (hm (n + 1) b hb)
      _ = B * (2 * H) := by ring

theorem w089719 {p : ℂ[X]} {B H : ℝ} {a b : ℂ} (hp : ∀ n, ‖p.coeff n‖ ≤ B) (ha : ‖a‖ ≤ H)
    (hb : ‖b‖ ≤ H) (n m : ℕ) : ‖(p * (C a * X + C b) ^ n).coeff m‖ ≤ B * (2 * H) ^ n := by
  induction n generalizing m with
  | zero => simpa using hp m
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, pow_succ, ← mul_assoc]
    exact w732248 ih ha hb m

theorem w685667 {g : Matrix (Fin 2) (Fin 2) ℂ} {H : ℝ} (hg : ∀ i j, ‖g i j‖ ≤ H) (e : ℕ)
    (i j : Fin e) : ‖w741098 g e i j‖ ≤ (2 * H) ^ (e - 1) := by
  have h1 : ∀ n, ‖(1 : ℂ[X]).coeff n‖ ≤ 1 := by
    intro n
    rw [coeff_one]
    split_ifs <;> simp
  have h := w089719 (w089719 h1 (hg 0 0) (hg 0 1) j)
    (hg 1 0) (hg 1 1) (e - 1 - j) i
  have hj : (j : ℕ) + (e - 1 - j) = e - 1 := by
    have := j.2
    omega
  rw [one_mul, one_mul, ← pow_add, hj] at h
  exact h

theorem w361987 {K : Type} [Field K] (φ : O →+* K) (w858857 : Fin k → Matrix (Fin 2) (Fin 2) O)
    (one : ∀ v, (w858857 v).det = 1) (R : Fin k → ℕ) (e : ℕ) :
    (w793363 w858857 R e).map φ = Matrix.of fun i j => w194193 ((w858857 i.1).map φ) (2 * R i.1) e i.2 j := by
  ext i j
  have hK : ((w858857 i.1).map φ).det = 1 := by
    rw [show ((w858857 i.1).map φ).det = φ (w858857 i.1).det from (φ.map_det _).symm, one, map_one]
  have hadj : (w858857 i.1).adjugate.map φ = ((w858857 i.1).map φ).adjugate := φ.map_adjugate _
  have hinv : w741098 ((w858857 i.1).map φ).adjugate e = (w741098 ((w858857 i.1).map φ) e)⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [← w582074, Matrix.mul_adjugate, hK, one_smul, w593872]
  simp only [Matrix.map_apply, Matrix.of_apply, w793363, w194193]
  rw [w518691, w902598, hadj, hinv]

theorem w797651 {K : Type} [Field K] {M : w322504.{0} K} (φ : O →+* K) (D : v999155 M k)
    (w858857 : Fin k → Matrix (Fin 2) (Fin 2) O) (hg : ∀ v, D.g v = (w858857 v).map φ) (one : ∀ v, (w858857 v).det = 1)
    (e : ℕ) : D.w915440 e = (lam D.z D.R).v663963 ((w793363 w858857 D.R e).map φ) := by
  have w908846 : (w793363 w858857 D.R e).map φ = Matrix.of fun i j => w194193 (D.g i.1) (2 * D.R i.1) e i.2 j := by
    rw [w361987 φ w858857 one]
    ext i j
    simp only [Matrix.of_apply, hg]
  rw [w908846, D.w086221]
  simp only [w022620, lam, w264436, w322504.v693648, v747052.Sub.v915491]
  rw [iInf_sigma]
  refine iInf_congr fun v => iInf_congr fun j => ?_
  refine (v747052.Sub.v915491 _ _ _).trans ((congrArg (fun t => v747052.Sub.v663963 t _) ?_).trans
    (v747052.Sub.v915491 _ _ _).symm)
  refine Matrix.ext fun x c => ?_
  erw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Fintype.sum_eq_single j (fun b hb => by simp [hb]),
    Fintype.sum_eq_single (⟨v, j⟩ : w775258 D.R) (fun b hb => by simp [hb])]
  simp

theorem w388850 (σ : O →+* ℂ) (w858857 : Fin k → Matrix (Fin 2) (Fin 2) O) {H : ℝ}
    (hg : ∀ v i j, ‖σ (w858857 v i j)‖ ≤ H) (R : Fin k → ℕ) (e : ℕ) (i : w775258 R) (j : Fin e) :
    ‖σ (w793363 w858857 R e i j)‖ ≤ (2 * H) ^ (e - 1) := by
  have hH : 0 ≤ H := (norm_nonneg _).trans (hg i.1 0 0)
  simp only [w793363]
  rw [w518691, w902598, w867212]
  split_ifs with hi
  · refine w685667 (fun a b => ?_) e _ j
    rw [Matrix.map_apply, Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simp [hg]
  · rw [norm_zero]
    exact pow_nonneg (by linarith) _

theorem w706600 {L : Type} [Field L] [NumberField L] (w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) {H : ℝ}
    (hg : ∀ v i j, NumberField.house ((w858857 v i j : 𝓞 L) : L) ≤ H) (R : Fin k → ℕ) (e : ℕ) (i : w775258 R)
    (j : Fin e) : NumberField.house ((w793363 w858857 R e i j : 𝓞 L) : L) ≤ (2 * H) ^ (e - 1) := by
  rw [NumberField.house, NumberField.canonicalEmbedding.norm_le_iff]
  intro τ
  exact w388850 (τ.comp (algebraMap (𝓞 L) L)) w858857
    (fun v a b => (NumberField.norm_embedding_le_house _ τ).trans (hg v a b)) R e i j

end w883580.Field

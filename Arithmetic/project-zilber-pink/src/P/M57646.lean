module

public import P.M07097
public import P.M90956
public import P.M38654

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961
namespace w339620
open w904492 v747052.Sub

section Ring
variable {A : Type} [CommRing A] {g : Matrix (Fin 2) (Fin 2) A} {e : ℕ}

private theorem w051992 (a b : A) (n k : ℕ) :
    b ^ (n - k) ∣ ((C a * X + C b) ^ n).coeff k := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp
  | succ n ih =>
    rw [pow_succ, mul_add, ← mul_assoc, coeff_add, coeff_mul_C]
    rcases k with _ | k
    · simpa [pow_succ] using mul_dvd_mul (ih 0) (dvd_refl b)
    · rw [coeff_mul_X, coeff_mul_C]
      refine dvd_add (by simpa using (ih k).mul_right a) ?_
      refine (pow_dvd_pow b (by omega : n + 1 - (k + 1) ≤ n - (k + 1) + 1)).trans ?_
      rw [pow_succ]
      exact mul_dvd_mul (ih (k + 1)) dvd_rfl

theorem w918014 (i j : Fin e) : g 0 1 ^ ((j : ℕ) - i) ∣ w741098 g e i j := by
  unfold w741098 w881701
  rw [coeff_mul]
  refine Finset.dvd_sum fun x hx => Dvd.dvd.mul_right ?_ _
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  exact (pow_dvd_pow _ (by omega)).trans (w051992 _ _ _ _)

theorem w710200 (h : g 0 1 = 0) {i j : Fin e} (hij : i < j) : w741098 g e i j = 0 := by
  have hdvd := w918014 (g := g) i j
  rwa [h, zero_pow (Nat.sub_ne_zero_of_lt hij), zero_dvd_iff] at hdvd

theorem w073339 (a c : A) (j i : Fin e) :
    w741098 !![1, a; 0, c] e j i = a ^ ((i : ℕ) - j) * (i : ℕ).choose j * c ^ (e - 1 - i) := by
  simp only [w741098, w881701]
  simp
  rw [← C_pow, coeff_mul_C, coeff_X_add_C_pow]

def v393700 (a c : A) (q e : ℕ) : Matrix (Fin q) (Fin e) A := trunc A q e * w741098 !![1, a; 0, c] e

private theorem w511652 {q : ℕ} (h : q ≤ e) : trunc A q e = w996693 A (Fin.castLE h) := by
  ext j i
  simp only [trunc, w996693, Fin.ext_iff, Fin.val_castLE, eq_comm]

theorem w128348 {q : ℕ} (h : q ≤ e) {ι : Type} (t : Matrix (Fin e) ι A) (j : Fin q) (i : ι) :
    (trunc A q e * t) j i = t (j.castLE h) i := by
  simp [w511652 h, Matrix.mul_apply, w996693]

theorem v923797 {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    v393700 a c q e j i = a ^ (i.1 - j.1) * i.1.choose j * c ^ (e - 1 - i) := by
  rw [v393700, w128348 h, w073339]
  rfl

theorem w815202 {q : ℕ} (h : q ≤ e) (a c : ℕ) :
    w837720 ℚ (v393700 (a : ℤ) c q e) = v393700 (a : ℚ) c q e := by
  ext j i
  simp [w837720, v923797 h]

theorem w154964 {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    (g 0 0 * a + g 0 1 * c) ^ (i.1 - j.1) ∣ (v393700 a c q e * w741098 g e) j i := by
  have hg : (g * !![1, a; 0, c]) 0 1 = g 0 0 * a + g 0 1 * c := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [v393700, Matrix.mul_assoc, ← w582074, w128348 h, ← hg]
  exact w918014 (j.castLE h) i

end Ring

variable {K : Type} [Field K] {M : w322504.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w866007 {t : Matrix κ ι K} {U : ι → M.Sub Unit} {V : κ → M.Sub Unit}
    (h : ∀ k i, t k i ≠ 0 → U i ≤ V k) : (w264436 U).map t ≤ w264436 V := by
  rintro _ ⟨x, hx, rfl⟩
  refine (w380618 V _).2 fun k => ?_
  simp only [w830422]
  rw [← Finset.sum_fn]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hki : t k i = 0
  · simp only [hki, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ (t k i) (h k i hki ((w380618 U x).1 hx i))

def v010477 (z : M.F) (R e : ℕ) : M.Sub (Fin e) := w264436 fun j : Fin e => z.step (R - j)
def v272779 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R e : ℕ) : M.Sub (Fin e) :=
  (v010477 z R e).map (w741098 g e)

variable {g g' γ : Matrix (Fin 2) (Fin 2) K} {z : M.F} {R e : ℕ}

theorem w797830 : v272779 1 z R e = v010477 z R e := by
  simp [v272779, w593872]

theorem w996897 (hg : g.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    v272779 g' z R e ≤ v272779 g z R e := by
  have hτ : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-(g.det)⁻¹) * h
  unfold v272779
  rw [← Matrix.nonsing_inv_mul_cancel_right g g' (isUnit_iff_ne_zero.2 hg), w582074,
    ← v747052.Sub.v708928]
  exact v747052.Sub.v146988 _ (w866007 fun _ _ hki => z.anti (sub_le_sub_left (Nat.cast_le.2
    (not_lt.1 fun hlt => hki (w710200 hτ hlt))) _))

theorem w484669 (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    v272779 g' z R e = v272779 g z R e :=
  le_antisymm (w996897 hg h) (w996897 hg' (by linear_combination -h))

theorem w719583 (hγ : γ.det ≠ 0) : (v272779 (g * γ) z R e).v663963 (w741098 γ e) = v272779 g z R e := by
  have hu : IsUnit (w741098 γ e).det := isUnit_iff_ne_zero.2 (w879700 hγ e)
  unfold v272779
  rw [w582074, ← v747052.Sub.v708928,
    v747052.Sub.w922803 (Matrix.mul_nonsing_inv _ hu) (Matrix.nonsing_inv_mul _ hu),
    v747052.Sub.v915491, Matrix.nonsing_inv_mul _ hu, v747052.Sub.w814341]

theorem w107687 (hz : w327685 z R) (he : 2 * R ≤ e) :
    v010477 z R e = (w022620 z R).v663963 (trunc K (2 * R) e) := by
  ext x
  rw [w511652 he, v747052.Sub.w336600, w022620, w380618, v010477, w380618]
  refine ⟨fun hx i => by simpa using hx (i.castLE he), fun hx j => ?_⟩
  by_cases hj : (j : ℕ) < 2 * R
  · simpa using hx ⟨j, hj⟩
  · have hle : (2 * R : ℝ) ≤ (j : ℕ) := by exact_mod_cast not_lt.1 hj
    have htop : z.step (R - j) = ⊤ :=
      top_unique (hz.2.1.symm.le.trans (z.anti (by linarith)))
    rw [htop]
    trivial

theorem w278522 {a c : K} (hc : c ≠ 0) (hg : g.det ≠ 0) (h : g 0 = ![c, -a])
    (hz : w327685 z R) (he : 2 * R ≤ e) :
    v272779 g z R e = (w022620 z R).v663963 (v393700 a c (2 * R) e) := by
  have hγ : (!![1, a; 0, c] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; simpa using hc
  have h0 : (g * !![1, a; 0, c]) 0 1 = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, h, mul_comm]
  have w557112 : (g * !![1, a; 0, c]).det ≠ 0 := by simpa [Matrix.det_mul] using mul_ne_zero hg hγ
  rw [v393700, ← w719583 (g := g) hγ, w484669 (g := 1) (by simp) w557112 (by rw [h0]; simp),
    w797830, w107687 hz he, v747052.Sub.v915491]

variable {k : ℕ} {D D' : v999155 M k}

theorem w344192 (D : v999155 M k) (e : ℕ) : D.w915440 e = ⨅ v, v272779 (D.g v) (D.z v) (D.R v) e := rfl

theorem w971134 (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) (e : ℕ) :
    D'.w915440 e = D.w915440 e := by
  rw [w344192, w344192, hz, hR]
  exact iInf_congr fun v => w484669 (D.det v) (D'.det v)
    (by simp [hg v, mul_comm])

theorem w132574 (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R)
    {p : K × K} (hp : D.w932892 p) : D'.w932892 p ∧ D'.v892529 p = D.v892529 p := by
  have hoff : D'.w932892 p :=
    ⟨hp.1, fun v => by simpa only [v999155.v957874, congrFun (hg v) 0, congrFun (hg v) 1] using hp.2 v⟩
  have hidx : D'.v498322 = D.v498322 := funext fun a => by simp only [v999155.v498322, v999155.w492462, hR]
  refine ⟨hoff, w560912.ext (funext fun a => ?_)⟩
  rw [D'.w542641 hoff, D.w542641 hp, hidx, w971134 hg hz hR]

theorem w132795 (D : v999155 M (k + 1)) (D₀ : v999155 M k) (hg : ∀ v, D₀.g v 0 = D.g v.castSucc 0)
    (hz : ∀ v, D₀.z v = D.z v.castSucc) (hR : ∀ v, D₀.R v = D.R v.castSucc) (e : ℕ) :
    D.w915440 e = D₀.w915440 e ⊓ v272779 (D.g (Fin.last k)) (D.z (Fin.last k)) (D.R (Fin.last k)) e := by
  have h₀ : ∀ v, v272779 (D₀.g v) (D₀.z v) (D₀.R v) e =
      v272779 (D.g v.castSucc) (D.z v.castSucc) (D.R v.castSucc) e := fun v => by
    rw [hz, hR]
    exact w484669 (D.det _) (D₀.det v) (by simp [hg v, mul_comm])
  rw [w344192, w344192]
  simp only [h₀]
  refine le_antisymm (le_inf (le_iInf fun v => iInf_le _ _) (iInf_le _ _)) (le_iInf fun v => ?_)
  induction v using Fin.lastCases
  exacts [inf_le_right, inf_le_left.trans (iInf_le _ _)]

theorem w304395 (D : v999155 M k) (he : 2 * D.w492462 ≤ e) :
    w322504.w553964 (D.w915440 e) = (e - 2 * D.w492462) * M.v296260 + ∑ v, ((D.z v).v463997 + D.R v * M.v296260) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [D.w872725 d]
  push_cast
  ring

theorem w240672 (hz : w327685 z R) : w322504.w553964 (w022620 z R) = z.v463997 + R * M.v296260 := by
  rw [hz.w499633, w022620, w918782, Finset.sum_range]

end w339620
end w357961

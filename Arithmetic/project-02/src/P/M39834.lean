import P.M53953
import P.M13607
import P.M83234
import P.M52924
import P.M04997

noncomputable section

namespace w439130.v917244.w831621

open w351061 Matrix w439130.V w439130.V.w618655 w439130.V.w564828 w439130.V.w214750 w439130.v262029.w374723
open Fintype (card)

variable {G : ℕ → ℕ} {X : w289150} (A : w571033 X)

theorem w947882 (w571516 : v074912.w353828 G) (hD : v074912.v687292 G) {g : ℕ} (hy : AlgebraicIndependent ℚ X.y)
    (hms : X.m + X.s ≤ g) (r : Fin (X.m + X.s)) {x : X.K} (hx : w854558 (g + 2) X.y x) :
    w854558 (G (G (g + 2))) X.y (A.w107538 r x / x) := by
  let E := w374404.w289150.w328027 X hy
  have hcard : card (Fin X.m ⊕ Fin X.s) ≤ g + 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have w887369 : E.w889322 (g + 2) fun i => A.w107538 r (E.y i) := by
    refine ⟨hcard, hcard, fun (i : Fin X.m ⊕ Fin X.s) => ?_⟩
    change w854558 (g + 2) X.y (A.w107538 r (X.y i))
    rw [w499509]
    split_ifs
    · exact w374404.w968506 (v879065.w194035.w354289 X.y) (by omega)
    · exact v074912.w199437.w568469 X.y (by omega)
  have hd : w854558 (G (g + 2)) X.y (A.w107538 r x) := hD E (g + 2) (A.w107538 r) x w887369 hx
  have hi : w854558 (G (g + 2)) X.y x⁻¹ := (w571516 E (g + 2) x x hx hx).2.2.2.1
  rw [div_eq_mul_inv]
  exact (w571516 E (G (g + 2)) _ _ hd hi).2.1

theorem w696858 (hG : w767388 G) (w571516 : v074912.w353828 G) (hD : v074912.v687292 G) (hR : v074912.v801307 G) {g : ℕ}
    (hy : AlgebraicIndependent ℚ X.y) (hms : X.m + X.s ≤ g) {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : ι → Fin (X.m + X.s)) (u : ι → X.K) (hι : card ι ≤ g) (hu : ∀ i, w854558 (g + 2) X.y (u i)) :
    w854558 (G (G (G (g + 2)))) X.y (w693344 (fun a => A.w107538 (σ a)) u) := by
  let E := w374404.w289150.w328027 X hy
  unfold w693344
  refine (hR E (G (G (g + 2))) ι).2 _ ?_ fun a i => w947882 A w571516 hD hy hms (σ a) (hu i)
  exact hι.trans ((by omega : g ≤ g + 2).trans (hG.w016201 2 (g + 2)))

theorem w841050 (hG : w767388 G) {g w544947 n s : ℕ} (hn : n ≤ g) (hs : s ≤ g) (hmn : w544947 ≤ g) :
    G (G (G (g + 2))) + w544947 + n ^ s * n ≤ G^[6] g := by
  have h1 : G^[3] (g + 2) ≤ G^[3] (G g) := hG.w324033 le_rfl (hG.w188650 g)
  have w860464 : G (G (G (g + 2))) ≤ G^[4] g := h1
  have h2 : w544947 ≤ G^[4] g := hmn.trans (hG.w016201 4 g)
  have h3 : n ^ s * n ≤ G^[4] g := by
    have e1 : n ^ s * n = n ^ (s + 1) := (pow_succ n s).symm
    have e2 : n ^ (s + 1) ≤ (g + 2) ^ (s + 1) := Nat.pow_le_pow_left (by omega) _
    have w694113 : (g + 2) ^ (s + 1) ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have w033666 : G^[1] g ≤ G^[4] g := hG.w324033 (by norm_num) le_rfl
    have w574061 : (g + 2) ^ (g + 2) ≤ G^[1] g := hG.2 g
    rw [e1]
    exact e2.trans (w694113.trans (w574061.trans w033666))
  exact hG.v707039 (hG.up (hG.v707039 w860464 h2) le_rfl) (hG.up h3 (by norm_num))

theorem w131251 (M N g : ℕ) (P J σ : ℝ) (hM : 1 ≤ M) (hP : 0 < P) (hPJ : P ≤ J)
    (hσ : σ ≤ M * (N * (1 + g * (J / P)))) (hQ : ((g : ℝ) + 1) * (M + M * N * (g + 1)) ≤ P) :
    (M : ℝ) * Real.exp σ ≤ Real.exp (J / (g + 1)) := by
  have hr : 1 ≤ J / P := (one_le_div hP).2 hPJ
  have w646646 : (0 : ℝ) < M := by exact_mod_cast hM
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hg : (0 : ℝ) < g + 1 := by positivity
  rw [← Real.exp_log w646646, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hMN : (0 : ℝ) ≤ M * N := mul_nonneg w646646.le w595136
  have e1 : (M : ℝ) * N * 1 ≤ M * N * (J / P) := mul_le_mul_of_nonneg_left hr hMN
  have e2 : (M : ℝ) * 1 ≤ M * (J / P) := mul_le_mul_of_nonneg_left hr w646646.le
  have w694113 : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos w646646
  have w033666 : (M : ℝ) + M * N * (g + 1) ≤ P / (g + 1) := by
    rw [le_div_iff₀ hg]
    linarith
  have w574061 : Real.log M + σ ≤ (M + M * N * (g + 1)) * (J / P) := by
    have : σ ≤ M * N + M * N * g * (J / P) := by linarith
    nlinarith
  calc Real.log M + σ ≤ (M + M * N * (g + 1)) * (J / P) := w574061
    _ ≤ P / (g + 1) * (J / P) := mul_le_mul_of_nonneg_right w033666 (by positivity)
    _ = J / (g + 1) := by rw [div_mul_div_comm, mul_comm P J, mul_div_mul_right _ _ hP.ne']

end w439130.v917244.w831621

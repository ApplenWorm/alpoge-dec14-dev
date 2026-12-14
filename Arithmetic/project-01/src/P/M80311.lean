import P.M47487

noncomputable section

open Complex
open Matrix hiding vec
open scoped ComplexOrder

namespace w675311.w776185
namespace w172155
section ring
variable {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ} {T x y z : R}

def w747341 (M : w427199 n) (x y : Fin n → R) : R := ∑ j, ∑ k, M j k • (x j * y k)

theorem w315630 (x y : Fin n → R) : w747341 1 x y = ∑ j, x j * y j := by simp [w747341, one_apply]

theorem w516461 (M : w427199 n) (x y : Fin n → R) : w747341 M x y = ∑ j, x j * ∑ k, M j k • y k := by
  simp only [w747341, Finset.mul_sum, mul_smul_comm]

theorem w674696 (M : w427199 n) (x y : Fin n → R) : w747341 M x y = ∑ k, (∑ j, M j k • x j) * y k := by
  rw [w747341, Finset.sum_comm]
  simp only [Finset.sum_mul, smul_mul_assoc]

theorem w392675 (P Q : w427199 n) (y : Fin n → R) (j : Fin n) : ∑ k, P j k • ∑ m, Q k m • y m = ∑ m, (P * Q) j m • y m := by
  simp only [Finset.smul_sum, smul_smul, mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem w731930 (P M Q : w427199 n) (x y : Fin n → R) :
    w747341 M (fun j => ∑ l, P j l • x l) (fun k => ∑ m, Q k m • y m) = w747341 (Pᵀ * M * Q) x y := by
  rw [w516461]
  simp only [w392675]
  refine ((w674696 Pᵀ x fun j => ∑ m, (M * Q) j m • y m).symm.trans (w516461 _ _ _)).trans ?_
  simp only [w392675, w516461, Matrix.mul_assoc]

theorem wt {x y : Fin n → R} {c d : ℂ} (h : ∀ j, w654877 T (x j) c) (h' : ∀ j, w654877 T (y j) d) (M : w427199 n) (s : ℂ) :
    w654877 T (s • w747341 M x y) (c + d) := by
  have k : ∀ j k, T * (x j * y k) - x j * y k * T = (c + d) • (x j * y k) := fun j k => by
    rw [add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← h j, ← h' k]
    noncomm_ring
  rw [w654877, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm (c + d)]
  simp only [w747341, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib, ← smul_sub, k]
  simp only [Finset.smul_sum, smul_comm (c + d)]

omit [Algebra ℂ R] in
theorem v888293 (h : x * z + z * x = 0) (h' : y * z + z * y = 0) : Commute (x * y) z := by
  show x * y * z = z * (x * y)
  rw [mul_assoc, eq_neg_of_add_eq_zero_left h', mul_neg, ← mul_assoc, eq_neg_of_add_eq_zero_left h, neg_mul, neg_neg, mul_assoc]

theorem v207062 {x : Fin n → R} {c : Fin n → ℂ} (h : ∀ j, x j * z + z * x j = c j • 1) (d : Fin n → ℂ) :
    (∑ j, d j • x j) * z + z * ∑ j, d j • x j = (∑ j, d j * c j) • 1 := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc, ← Finset.sum_add_distrib, ← smul_add, h, smul_smul, Finset.sum_smul]

theorem w274215 {x : Fin n → R} (h : ∀ j, x j * z + z * x j = 0) (d : Fin n → ℂ) : (∑ j, d j • x j) * z + z * ∑ j, d j • x j = 0 := by
  simpa using v207062 (c := 0) (fun j => (h j).trans (zero_smul _ _).symm) d

theorem v473848 {a b a' b' : Fin n → R} (w141433 : ∀ j k, a j * a' k + a' k * a j = (1 : w427199 n) j k • 1) (w128421 : ∀ j k, b j * b' k + b' k * b j = (1 : w427199 n) j k • 1)
    (w085426 : ∀ j k, b' k * a j + a j * b' k = 0) (w925231 : ∀ j k, b j * a' k + a' k * b j = 0) {g g' : w427199 n} (h : g * g' = 1) :
    w747341 g a b * w747341 g' b' a' - w747341 g' b' a' * w747341 g a b = ∑ j, (a j * a' j + b j * b' j - 1) := by
  have e : ∑ j, (∑ k, g' k j • b' k) * ∑ k, g j k • b k = ∑ j, b' j * b j := by
    have := w731930 g'ᵀ 1 g b' b
    rwa [transpose_transpose, Matrix.mul_one, mul_eq_one_comm.1 h, w315630, w315630] at this
  have k : ∀ j l, (∑ k, g j k • b k) * (∑ k, g' k l • b' k) + (∑ k, g' k l • b' k) * ∑ k, g j k • b k = (1 : w427199 n) j l • 1 := fun j l => by
    rw [← h, mul_apply]
    refine v207062 (fun k => (add_comm _ _).trans ((v207062 (fun m => (add_comm _ _).trans (w128421 k m)) _).trans ?_)) _
    simp [one_apply]
  have w456038 := fun j l => w274215 (w085426 j) fun k => g' k l
  have w475049 := fun j l => w274215 (fun k => w925231 k l) (g j)
  rw [w516461, w674696]
  generalize hβ : (fun j => ∑ k, g j k • b k) = β at k
  generalize hβ' : (fun j => ∑ k, g' k j • b' k) = β' at k
  simp only [congrFun hβ, congrFun hβ'] at e k w456038 w475049 ⊢
  have t : ∀ j l, a j * β j * (β' l * a' l) - β' l * a' l * (a j * β j) = (1 : w427199 n) j l • (a j * a' l - β' l * β j) := fun j l => by
    calc _ = a j * (β j * β' l + β' l * β j) * a' l - β' l * (a j * a' l + a' l * a j) * β j
        - (β' l * a j + a j * β' l) * (β j * a' l) + β' l * a j * (β j * a' l + a' l * β j) := by noncomm_ring
      _ = _ := by simp only [k, w141433, w456038, w475049, mul_smul_comm, smul_mul_assoc, mul_one, zero_mul, mul_zero, sub_zero, add_zero, smul_sub]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun l j => β' l * a' l * (a j * β j))]
  simp only [← Finset.sum_sub_distrib, t, one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_sub_distrib, e, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := w128421 j j
  rw [one_apply_eq, one_smul] at this
  rw [← this]
  abel

theorem v509967 {a b : Fin n → R} (w141433 : ∀ j k, a j * a k + a k * a j = 0) (w128421 : ∀ j k, b j * b k + b k * b j = 0)
    (w085426 : ∀ j k, a j * b k + b k * a j = 0) (M : w427199 n) : IsNilpotent (w747341 M a b) := by
  have w032096 : ∀ j k l, Commute (a j * b k) (a l) := fun j k l => v888293 (w141433 j l) ((add_comm _ _).trans (w085426 l k))
  rw [w747341, ← Fintype.sum_prod_type']
  refine Commute.isNilpotent_sum (fun p _ => IsNilpotent.smul ⟨2, ?_⟩ _) fun p q _ _ =>
    (((w032096 _ _ _).mul_right (v888293 (w085426 _ _) (w128421 _ _))).smul_left _).smul_right _
  have : b p.2 * b p.2 = 0 := by
    rw [← one_smul ℂ (b p.2 * b p.2), ← add_halves (1 : ℂ), add_smul, ← smul_add, w128421, smul_zero]
  rw [sq, ← mul_assoc, (w032096 _ _ _).eq, mul_assoc, mul_assoc, this, mul_zero, mul_zero]

theorem v284890 (sl : w805717) {L Λ L' Λ' h P P' : R} (s : w880977 L Λ h) (s' : w880977 L' Λ' h) (p : P * P' = 1) (p' : P' * P = 1)
    (hL : P * L = L' * P) (hh : P * h = h * P) : P * Λ = Λ' * P := by
  have i : ∀ {X Y : R}, P * X = Y * P → P' * Y = X * P' := fun {X Y} e => by
    rw [← mul_one (P' * Y), ← p, mul_assoc, ← mul_assoc Y, ← e, ← mul_assoc, ← mul_assoc, p', one_mul]
  have c : ∀ {X Y : R}, P * X = Y * P → Y * (P * Λ * P') - P * Λ * P' * Y = P * (X * Λ - Λ * X) * P' := fun {X Y} e => by
    rw [← mul_assoc, ← mul_assoc, ← e, mul_assoc (P * Λ), i e]
    noncomm_ring
  have := sl R L' Λ' h (P * Λ * P' - Λ') 1 s' (sub_eq_zero.1 (by
    rw [mul_sub, sub_mul, sub_sub_sub_comm, c hL, s.w921594, s'.w921594, hh, mul_assoc, p, mul_one, sub_self])) (by
    rw [w654877, mul_sub, sub_mul, sub_sub_sub_comm, c hh, s.hΛ, s'.hΛ, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    norm_num)
  rw [← sub_eq_zero.1 this, mul_assoc (P * Λ), p', mul_one]
end ring

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : w451715 n V)

theorem w342685 {x y : Fin n → V →L[ℂ] V} (h : ∀ j, G.w138923 (x j) (y j)) {M : w427199 n} (hM : M.IsHermitian) {s : ℂ} (hs : starRingEnd ℂ s = -s) :
    G.w138923 (s • w747341 M x y) (-(s • w747341 M x y)) := fun u v => by
  have h' : ∀ j u v, G.q (y j u) v = G.q u (x j v) := fun j u v => by rw [← G.w219955 v, ← h j, G.w219955]
  have m : ∀ j k, starRingEnd ℂ (M j k) = M k j := fun j k => hM.apply k j
  simp only [w747341, _root_.neg_apply, _root_.smul_apply, _root_.sum_apply, mul_apply_eq_comp,
    map_neg, map_sum, ContinuousLinearMap.map_smulₛₗ, RingHom.id_apply, h _ _ v, h', hs, m, neg_smul]
  rw [Finset.sum_comm]

theorem v303878 (c c' d d' : ℂ) (w w' x x' : E n) : (c • (G.i w + d • G.i x)) * (c' • (G.i w' + d' • G.i x')) +
    (c' • (G.i w' + d' • G.i x')) * (c • (G.i w + d • G.i x)) = 0 := by
  have : _ = (c * c') • (G.i w * G.i w' + G.i w' * G.i w + d' • (G.i w * G.i x' + G.i x' * G.i w) + d • (G.i x * G.i w' + G.i w' * G.i x) +
    (d * d') • (G.i x * G.i x' + G.i x' * G.i x)) := rfl
  conv_lhs at this => simp only [G.ii, smul_zero, add_zero]
  rw [this]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  module

theorem v010201 (g : w427199 n) : G.L g = I • w747341 g G.a G.b := rfl
theorem w768235 (g : w427199 n) : G.Λ g = -I • w747341 g⁻¹ G.b' G.a' := by rw [w451715.Λ, w747341, Finset.sum_comm]
theorem w986238 (j : Fin n) : G.a' j = (1 / 2 : ℂ) • (G.i (Pi.single j 1) + -I • G.i (I • Pi.single j 1)) := by
  rw [neg_smul, ← sub_eq_add_neg, w451715.a', w451715.w136914]
theorem w779527 (j : Fin n) : G.b' j = (1 / 2 : ℂ) • (G.i (Pi.single j 1) + I • G.i (I • Pi.single j 1)) := rfl
theorem w141433 (j k : Fin n) : G.a' j * G.a' k + G.a' k * G.a' j = 0 := by rw [w986238, w986238, v303878]
theorem w925231 (j k : Fin n) : G.b' j * G.a' k + G.a' k * G.b' j = 0 := by rw [w986238, w779527, v303878]
theorem w128421 (j k : Fin n) : G.b' j * G.b' k + G.b' k * G.b' j = 0 := by rw [w779527, w779527, v303878]
theorem w085426 (j k : Fin n) : G.a j * G.b k + G.b k * G.a j = 0 := G.w221971 _ _

theorem v407508 (M : w427199 n) {x y : Fin n → V →L[ℂ] V} (h : ∀ j k, x j * y k + y k * x j = 0) {u : V} (h' : ∀ j, x j u = 0) : w747341 M x y u = 0 := by
  simp [w747341, fun j k => eq_neg_of_add_eq_zero_left (h j k), h']

theorem w295519 {A : E n →L[ℝ] E n} (l : ∀ w, A w = v511422 A *ᵥ w) (g : w427199 n) : G.Γ A * G.L g = G.L (pull A g) * G.Γ A := by
  have f1 : ∀ j, w833574 j ∘L A = ∑ l, v511422 A j l • w833574 l := fun j => ContinuousLinearMap.ext fun w => by simp [w833574, l w, mulVec, dotProduct]
  have f2 : ∀ j, w391106 (w833574 j) ∘L A = ∑ l, (v511422 A).map (starRingEnd ℂ) j l • w391106 (w833574 l) := fun j => ContinuousLinearMap.ext fun w => by
    simp [w833574, w391106, l w, mulVec, dotProduct]
  have e1 : ∀ j, G.Γ A * G.a j = (∑ l, v511422 A j l • G.a l) * G.Γ A := fun j => by simp only [w451715.a, G.w076431, f1, map_sum, map_smul]
  have e2 : ∀ j, G.Γ A * G.b j = (∑ l, (v511422 A).map (starRingEnd ℂ) j l • G.b l) * G.Γ A := fun j => by simp only [w451715.b, G.w076431, f2, map_sum, map_smul]
  rw [v010201, v010201, pull, ← w731930, mul_smul_comm, smul_mul_assoc, w747341, w747341, Finset.mul_sum, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, e1, mul_assoc, e2, mul_assoc]

variable [FiniteDimensional ℂ V] (w107538 : w451153)
include w107538

theorem w133764 (j k : Fin n) : G.a j * G.a' k + G.a' k * G.a j = (1 : w427199 n) j k • 1 ∧ G.b j * G.b' k + G.b' k * G.b j = (1 : w427199 n) j k • 1 ∧
    G.a j * G.b' k + G.b' k * G.a j = 0 ∧ G.b j * G.a' k + G.a' k * G.b j = 0 := by
  have d := (w107538 n V G).1
  rw [w451715.a, w451715.b, w451715.a', w451715.b', (d _ _).1, (d _ _).1, (d _ _).2.1, (d _ _).2.1]
  rcases eq_or_ne j k with rfl | e
  · simp [w833574, w391106]
    norm_num
  · simp [w833574, w391106, e]

theorem w053118 {g : w427199 n} (hg : g.PosDef) : w880977 (G.L g) (G.Λ g) G.h := by
  have w080424 := (w107538 n V G).2.2.2.2.2.2.1
  have w247127 := wt (fun j => (w080424 j).2.2.2.2.1) (fun j => (w080424 j).2.2.2.2.2.1) g I
  have w187560 := wt (fun j => (w080424 j).2.2.2.2.2.2.2) (fun j => (w080424 j).2.2.2.2.2.2.1) g⁻¹ (-I)
  rw [one_add_one_eq_two] at w247127
  rw [← neg_add, one_add_one_eq_two] at w187560
  rw [v010201, w768235]
  refine ⟨?_, w247127, w187560, (v509967 (w128421 G) (w141433 G) (w925231 G) _).smul _⟩
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (-I), mul_neg, I_mul_I, neg_neg, one_smul, one_smul, w451715.h]
  exact v473848 (fun j k => (w133764 G w107538 j k).1) (fun j k => (w133764 G w107538 j k).2.1) (fun j k => (add_comm _ _).trans (w133764 G w107538 j k).2.2.1)
    (fun j k => (w133764 G w107538 j k).2.2.2) (mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 hg.isUnit))

end w172155

open w172155 in
theorem w900129 : w580170 → w805717 → w175199 → w306521 → w451153 → w544336 := by
  intro w224134 sl lin w868153 w107538 n V _ _ _ G g hg
  obtain ⟨d1, -, -, w485701, w225860, w117276, w080424, -, dt, -, d0, -⟩ := w107538 n V G
  have w247127 := wt (fun j => (w080424 j).1) (fun j => (w080424 j).2.1) g I
  have w187560 := wt (fun j => (w080424 j).2.2.2.1) (fun j => (w080424 j).2.2.1) g⁻¹ (-I)
  rw [w654877, add_neg_cancel, zero_smul, sub_eq_zero] at w247127 w187560
  rw [← v010201] at w247127
  rw [← w768235] at w187560
  refine ⟨w053118 G w107538 hg, w247127, w187560, fun ξ => ?_, ?_, ?_, ?_, fun A hA a0 => ?_⟩
  · rw [w451715.L]
    refine Commute.smul_left (Commute.sum_left _ _ _ fun j _ => Commute.sum_left _ _ _ fun k _ => Commute.smul_left ?_ _) _
    exact v888293 (G.w221971 (w833574 j) ξ) (G.w221971 (w391106 (w833574 k)) ξ)
  · rw [v010201]
    exact w342685 G (fun j => G.w745872 (w833574 j)) hg.isHermitian conj_I
  · rw [w768235]
    refine w342685 G (fun j u v => ?_) hg.isHermitian.inv (by rw [map_neg, conj_I])
    rw [← G.w219955 v, w451715.b', ← (d1 0 _).2.2.1 v u, G.w219955, w451715.a']
  · rw [w451715.T, v010201, w768235]
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, v407508 g (w085426 G) fun j => (d0 j).1, v407508 g⁻¹ (w925231 G) fun j => (d0 j).2, dt,
      smul_zero, sub_zero, add_zero]
  obtain ⟨-, w079641, -, -, -, w568345⟩ := (lin n).1 A hA
  obtain ⟨g1, g2, -⟩ := w868153 n V G
  have pd := (w568345 g).2.2.2 hg a0
  have hL := w295519 G w079641 g
  obtain ⟨B, w747348, w583709⟩ : ∃ B : E n →L[ℝ] E n, B ∘L A = .id ℝ _ ∧ A ∘L B = .id ℝ _ :=
    ⟨_, (A.toContinuousLinearEquivOfDetNeZero a0).coe_symm_comp_coe, (A.toContinuousLinearEquivOfDetNeZero a0).coe_comp_coe_symm⟩
  have hΛ : G.Γ A * G.Λ g = G.Λ (pull A g) * G.Γ A := by
    refine v284890 sl (w053118 G w107538 hg) (w053118 G w107538 pd) (P' := G.Γ B) (by rw [← g2, w747348, g1]) (by rw [← g2, w583709, g1]) hL ?_
    rw [w117276, mul_sub, sub_mul, (w485701 A (.id ℝ _) (.id ℝ _) (by simp)).1, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  refine ⟨pd, (w568345 g).2.2.1, hL, hΛ, ((w224134 _ n (G.T g)).1 (G.T (pull A g)) (G.Γ A) ?_).2.symm⟩
  rw [w451715.T, w451715.T, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hL, hΛ, w225860, mul_smul_comm, smul_mul_assoc,
    (w485701 A (w473444 n) (w473444 n) (ContinuousLinearMap.ext fun y => (hA y).symm)).1]

end w675311.w776185

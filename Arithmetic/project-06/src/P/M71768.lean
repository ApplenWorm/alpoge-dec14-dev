module
public import P.M55904
public import P.M58737
public import P.M71809
public import P.M75039
public import P.M88250
public import P.M52387

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section Classes

variable {p : ℕ} [Fact p.Prime] {w090870 w320258 : ℕ → ℝ} {q : ℚ}

private lemma w292450 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : w499150 ψ i (-X) ↔ w499150 ψ i X := by
  have w557112 : (-X).det = X.det := by simp [Matrix.det_neg]
  have w286148 : w624301 (-X) ψ = -w624301 X ψ := by simp [w624301, Matrix.trace_neg]
  have w706694 : (∃ k : ZMod p, -X = k • ψ) ↔ ∃ k : ZMod p, X = k • ψ := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [_root_.neg_smul, ← hk, neg_neg]⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [_root_.neg_smul, hk]⟩
  simp only [w499150, w557112, w286148, neg_eq_zero, ne_eq, w706694]

open Classical in
private lemma w514343 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w753086 ψ i (m, X) = if w816173 i = m ∧ w499150 ψ i X then 1 else 0 := by
  simp [w753086, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq, ite_and]

open Classical in
private lemma w983337 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w641840 q ψ (m, X) = (if 0 = m ∧ X.det = 0 ∧ w624301 X ψ = 0 then 1 else 0) +
      (if 0 = m ∧ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = X then q else 0) := by
  simp [w641840, Finsupp.single_apply, Prod.mk.injEq, ite_and]

open Classical in
private lemma w849204 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : w641840 q ψ (m, -X) = w641840 q ψ (m, X) := by
  have hd : (-X).det = X.det := by simp [Matrix.det_neg]
  have hq : w624301 (-X) ψ = 0 ↔ w624301 X ψ = 0 := by simp [w624301, Matrix.trace_neg]
  rw [w983337, w983337, hd]
  simp only [hq, zero_eq_neg, @eq_comm _ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) X]

private lemma w577561 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : w753086 ψ i (m, -X) = w753086 ψ i (m, X) := by
  classical
  simp only [w514343, w292450]

theorem w502299
    (hL : w286646) (hW : w341627) (hE : w032589) (hG : w673922)
    (hS : w786731) (w513829 : w207341) (hR : w964972) (w725057 : w871048) (hO : w828645)
    (hT : w839573) {t : ZMod p} (hp : 37 ≤ p) (ht : t ≠ 0)
    (hw : w707149 (w383697 t) w090870 w320258) (h1 : w090870 0 = 1) (hq : w320258 0 = q)
    (w322930 : ∀ n : ℕ, 0 < n → exp (-2 * π * n / √p) / 1000 ≤ w090870 n ∧ w090870 n ≤ 39 * exp (-(n : ℝ) / √p))
    (w188908 : ∀ n : ℕ, 0 < n →
      exp (-2 * π * n / (p * √p)) / 1000 ≤ w320258 n ∧ w320258 n ≤ 39 * exp (-(n : ℝ) / (p * √p))) :
    ∃ N₀ m₀ c F, w778826 t N₀ m₀ c F ∧ w157785 w090870 w320258 t N₀ m₀ c := by
  have hpos : ∀ i, 0 < w606159 w090870 w320258 i := fun i => by
    have h2 : 0 < w090870 (w816173 i) := lt_of_lt_of_le (by positivity) (w322930 _ (Nat.succ_pos _)).1
    have h3 : 0 < w320258 (w816173 i) := lt_of_lt_of_le (by positivity) (w188908 _ (Nat.succ_pos _)).1
    unfold w606159
    split_ifs <;> first | omega | linarith
  obtain ⟨a, ha0, ha⟩ := w725955
  have : FiniteDimensional ℚ (w613433 p) :=
    w568799 hW hE hG hS w513829 w725057 ha ha0
  have hp2 : p ≠ 2 := by omega
  have hsum := w244361 hp2
    (fun lam w605702 => w694834 hL hW hE hG hS w513829 hR w725057 hO hp ha ha0 lam w605702) ht hw h1 hq
  obtain ⟨m₀, hm₀, hk, w', hw', hrel⟩ := hT (w613433 p)
    (Submodule.Quotient.mk (w641840 q (w383697 t)))
    (fun i => Submodule.Quotient.mk (w753086 (w383697 t) i)) (w606159 w090870 w320258)
    hpos hsum (3 * p ^ 2) 3 (by norm_num)
  obtain ⟨M₀, w140021⟩ := hk
  have hM : p ^ 2 ≤ M₀ := by
    generalize p ^ 2 = x at hm₀ ⊢
    omega
  have hw'' : ∀ i < 3 * M₀, 9999 / 10000 * w606159 w090870 w320258 i ≤ (w' i : ℝ) ∧
      (w' i : ℝ) ≤ 10001 / 10000 * w606159 w090870 w320258 i := fun i hi => hw' i (by omega)
  have hmem : w730290 q (w383697 t) (3 * M₀) w' ∈ w431246 p ⊔ w367238 p := by
    rw [← Submodule.Quotient.mk_eq_zero, ← w140021, ← hrel, w730290, Submodule.Quotient.mk_add]
    congr 1
    exact (map_sum (w431246 p ⊔ w367238 p).mkQ _ _).trans (by simp)
  have heven : ∀ m X, w730290 q (w383697 t) (3 * M₀) w' (m, -X) = w730290 q (w383697 t) (3 * M₀) w' (m, X) := by
    intro m X
    classical
    simp only [w730290, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      w577561, w849204]
  have w963259 : ∀ m X, w730290 q (w383697 t) (3 * M₀) w' (m, X) ≠ 0 → (m : ZMod p) = X.det := by
    intro m X w713276
    by_contra hc
    apply w713276
    classical
    simp only [w730290, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      w514343, w983337]
    have hz : ∀ i, ¬(w816173 i = m ∧ w499150 (w383697 t) i X) := by
      rintro i ⟨rfl, h, -⟩
      exact hc h.symm
    have h1 : ¬(0 = m ∧ X.det = 0 ∧ w624301 X (w383697 t) = 0) := by
      rintro ⟨rfl, h, -⟩
      exact hc (by simp [h])
    have h2 : ¬(0 = m ∧ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = X) := by
      rintro ⟨rfl, rfl⟩
      exact hc (by simp)
    simp only [hz, h1, h2, ↓reduceIte, smul_zero, Finset.sum_const_zero, add_zero]
  obtain ⟨F, hF, hP⟩ := w635276 hL heven w963259 hmem
  obtain ⟨N₀, c, F', h⟩ := w795115 ht hp hM hw'' w322930 w188908 hF hP
  exact ⟨N₀, M₀, c, F', h⟩

end Classes

theorem w528969 {b : ℝ} (hb : 0 ≤ b) (n : ℕ) : exp (-2 * π * n / b) / 1000 ≤ exp (-2 * π * n / b) ∧
    exp (-2 * π * n / b) ≤ 39 * exp (-(n : ℝ) / b) := by
  have h : exp (-2 * π * n / b) ≤ exp (-(n : ℝ) / b) := exp_le_exp.2
    (div_le_div_of_nonneg_right (by nlinarith [pi_gt_three, n.cast_nonneg (α := ℝ)]) hb)
  exact ⟨by linarith [exp_pos (-2 * π * n / b)], by linarith [exp_pos (-(n : ℝ) / b)]⟩

theorem w317647 (hL : w286646) (hW : w341627) (hE : w032589) (hG : w673922)
    (hS : w786731) (w513829 : w207341) (hR : w964972) (w725057 : w871048) (hO : w828645)
    (hT : w839573) : w914032 := fun p _ t hp ht => by
  obtain ⟨N₀, m₀, c, F, h, -⟩ := w502299 (q := 1)
    (w090870 := fun n => exp (-2 * π * n / √p)) (w320258 := fun n => exp (-2 * π * n / (p * √p)))
    hL hW hE hG hS w513829 hR w725057 hO hT hp ht
    (fun _ _ hG => (hG.w040184 hL (w320343 t)).2) (by simp) (by simp)
    (fun n _ => w528969 (by positivity) n) (fun n _ => w528969 (by positivity) n)
  exact ⟨N₀, m₀, c, F, h⟩

end w387988

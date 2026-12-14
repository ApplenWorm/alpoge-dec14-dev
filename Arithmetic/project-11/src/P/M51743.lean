import Mathlib
import P.M20366

noncomputable section

namespace w403962

open Polynomial

variable {R : Type} [CommRing R]

def w290033 (A T : ℕ) (u : R[X][X]) : Prop := u.natDegree ≤ A ∧ ∀ i, (u.coeff i).natDegree ≤ T

def w484003 (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : ℕ × ℕ :=
  ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)

def w460232 (e : ℕ × ℕ) : R[X][X] := monomial e.1 (monomial e.2 1)

def w112503 (P : R[X][X]) (e : ℕ × ℕ) : R := (P.coeff e.1).coeff e.2

theorem w296055 (P Q : R[X][X]) (e : ℕ × ℕ) :
    w112503 (P + Q) e = w112503 P e + w112503 Q e := by
  simp [w112503]

theorem w471993 (P : R[X][X]) (e : ℕ × ℕ) : w112503 (-P) e = -w112503 P e := by
  simp [w112503]

theorem w750618 (e : ℕ × ℕ) : w112503 (0 : R[X][X]) e = 0 := by
  simp [w112503]

theorem w393078 {ι : Type} (s : Finset ι) (f : ι → R[X][X]) (e : ℕ × ℕ) :
    w112503 (∑ i ∈ s, f i) e = ∑ i ∈ s, w112503 (f i) e := by
  simp [w112503]

theorem w372019 (c : R) (P : R[X][X]) (e : ℕ × ℕ) :
    w112503 (C (C c) * P) e = c * w112503 P e := by
  simp [w112503, coeff_C_mul]

theorem w313185 (e f : ℕ × ℕ) :
    w112503 (w460232 e : R[X][X]) f = if e = f then 1 else 0 := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨f₁, f₂⟩ := f
  by_cases h₁ : e₁ = f₁ <;> by_cases h₂ : e₂ = f₂ <;>
    simp [w112503, w460232, coeff_monomial, h₁, h₂]

theorem w688847 {K : Type} [CommRing K] (φ : R →+* K) (P : R[X][X]) (e : ℕ × ℕ) :
    w112503 (P.map (mapRingHom φ)) e = φ (w112503 P e) := by
  simp [w112503, coeff_map]

theorem w359069 {K : Type} [CommRing K] (φ : R →+* K) (e : ℕ × ℕ) :
    (w460232 e : R[X][X]).map (mapRingHom φ) = w460232 e := by
  simp [w460232]

theorem w411820 (A T : ℕ) : Function.Injective (w484003 A T) := by
  intro k l h
  apply finProdFinEquiv.symm.injective
  simp only [w484003, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

theorem w572210 {A T : ℕ} (k : Fin ((A + 1) * (T + 1))) :
    (w484003 A T k).1 ≤ A ∧ (w484003 A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).1.2,
    Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).2.2⟩

theorem w097381 {A T : ℕ} {e : ℕ × ℕ} (h1 : e.1 ≤ A) (h2 : e.2 ≤ T) :
    ∃ k, w484003 A T k = e :=
  ⟨finProdFinEquiv (⟨e.1, Nat.lt_succ_of_le h1⟩, ⟨e.2, Nat.lt_succ_of_le h2⟩),
    by simp [w484003]⟩

def w620882 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : R[X][X] :=
  ∑ k, C (C (v k)) * w460232 (w484003 A T k)

theorem w322652 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (e : ℕ × ℕ) :
    w112503 (w620882 A T v) e = ∑ k, if w484003 A T k = e then v k else 0 := by
  simp only [w620882, w393078, w372019, w313185, mul_ite, mul_one,
    mul_zero]

theorem w658715 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R)
    (k : Fin ((A + 1) * (T + 1))) :
    w112503 (w620882 A T v) (w484003 A T k) = v k := by
  rw [w322652, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [(w411820 A T).ne hl]
  · simp

theorem w762744 {A T : ℕ} (v : Fin ((A + 1) * (T + 1)) → R) {e : ℕ × ℕ}
    (h : ¬ (e.1 ≤ A ∧ e.2 ≤ T)) : w112503 (w620882 A T v) e = 0 := by
  rw [w322652]
  refine Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun hk => absurd ?_ h
  exact hk ▸ w572210 k

theorem w506989 {A T : ℕ} {P : R[X][X]} :
    w290033 A T P ↔ ∀ e : ℕ × ℕ, w112503 P e ≠ 0 → e.1 ≤ A ∧ e.2 ≤ T := by
  constructor
  · rintro ⟨h₁, h₂⟩ e he
    refine ⟨not_lt.mp fun h => he ?_, not_lt.mp fun h => he ?_⟩
    · simp [w112503, coeff_eq_zero_of_natDegree_lt (h₁.trans_lt h)]
    · exact coeff_eq_zero_of_natDegree_lt ((h₂ e.1).trans_lt h)
  · intro h
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_,
      fun i => natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_⟩
    · ext j
      by_contra hc
      exact (h (i, j) hc).1.not_gt hi
    · by_contra hc
      exact (h (i, j) hc).2.not_gt hj

theorem w919554 (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) :
    w290033 A T (w620882 A T v) :=
  w506989.mpr fun _ he => by_contra fun h => he (w762744 v h)

theorem w067020 {A T : ℕ} {P : R[X][X]} (hP : w290033 A T P) :
    w620882 A T (fun k => w112503 P (w484003 A T k)) = P := by
  ext i j
  change w112503 _ (i, j) = w112503 P (i, j)
  by_cases h : i ≤ A ∧ j ≤ T
  · obtain ⟨k, hk⟩ := w097381 (e := (i, j)) h.1 h.2
    rw [← hk, w658715]
  · rw [w762744 _ h]
    by_contra hc
    exact h (w506989.mp hP (i, j) (Ne.symm hc))

theorem w482883 {A T : ℕ} {P : R[X][X]} (hP : w290033 A T P)
    (h : ∀ k, w112503 P (w484003 A T k) = 0) : P = 0 := by
  rw [← w067020 hP]
  simp [h, w620882]

theorem w457151 {A T : ℕ} : w290033 A T (0 : R[X][X]) :=
  ⟨by simp, fun _ => by simp⟩

theorem w968655 (e : ℕ × ℕ) : w290033 e.1 e.2 (w460232 e : R[X][X]) := by
  refine w506989.mpr fun f hf => ?_
  rw [w313185] at hf
  split_ifs at hf with h
  · exact h ▸ ⟨le_rfl, le_rfl⟩
  · exact absurd rfl hf

theorem w290033.mono {A T A' T' : ℕ} {u : R[X][X]} (h : w290033 A T u) (hA : A ≤ A')
    (hT : T ≤ T') : w290033 A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

theorem w290033.v338785 {A T : ℕ} {P : R[X][X]} (c : R) (hP : w290033 A T P) :
    w290033 A T (C (C c) * P) :=
  w506989.mpr fun e he =>
    w506989.mp hP e (right_ne_zero_of_mul (by rwa [w372019] at he))

theorem w290033.v367928 {A T : ℕ} {u : R[X][X]} (h : w290033 A T u) :
    w290033 A T (Polynomial.derivative u) := by
  refine ⟨(natDegree_derivative_le u).trans ((Nat.sub_le _ _).trans h.1), fun i => ?_⟩
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← C_add]
  exact (natDegree_mul_C_le _ _).trans (h.2 _)

theorem w290033.w059040 {A T : ℕ} {u : R[X][X]} (h : w290033 A T u) :
    w290033 A T (w059040 u) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun i => ?_⟩
  · rw [w290188, coeff_eq_zero_of_natDegree_lt (h.1.trans_lt hj), derivative_zero]
  · rw [w290188]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h.2 i))

theorem w290033.add {A T : ℕ} {u v : R[X][X]} (hu : w290033 A T u) (w573381 : w290033 A T v) :
    w290033 A T (u + v) := by
  refine ⟨natDegree_add_le_of_degree_le hu.1 w573381.1, fun i => ?_⟩
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hu.2 i) (w573381.2 i)

theorem w290033.v480196 {A T : ℕ} {u : R[X][X]} (hu : w290033 A T u) : w290033 A T (-u) :=
  ⟨(natDegree_neg u).trans_le hu.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hu.2 i⟩

theorem w290033.v121055 {A T : ℕ} {u v : R[X][X]} (hu : w290033 A T u) (w573381 : w290033 A T v) :
    w290033 A T (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add w573381.v480196

theorem w290033.mul {A T A₂ T₂ : ℕ} {u v : R[X][X]} (hu : w290033 A T u)
    (w573381 : w290033 A₂ T₂ v) : w290033 (A + A₂) (T + T₂) (u * v) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hu.1 w573381.1), fun i => ?_⟩
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    natDegree_mul_le.trans (add_le_add (hu.2 _) (w573381.2 _))

def w778485 (A T A' T' : ℕ) (u w : R[X][X]) :
    Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R :=
  Fin.addCases (motive := fun _ => R) (fun k => w112503 u (w484003 A T k))
    (fun k => w112503 w (w484003 A' T' k))

def w282235 (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    R[X][X] :=
  w620882 A T fun k => v (Fin.castAdd _ k)

def w471329 (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    R[X][X] :=
  w620882 A' T' fun k => v (Fin.natAdd _ k)

section
variable {A T A' T' : ℕ}

theorem w700963 {u : R[X][X]} (w : R[X][X]) (hu : w290033 A T u) :
    w282235 A T A' T' (w778485 A T A' T' u w) = u := by
  simpa only [w282235, w778485, Fin.addCases_left] using w067020 hu

theorem w110817 (u : R[X][X]) {w : R[X][X]} (hw : w290033 A' T' w) :
    w471329 A T A' T' (w778485 A T A' T' u w) = w := by
  simpa only [w471329, w778485, Fin.addCases_right] using w067020 hw

theorem w407035 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    w778485 A T A' T' (w282235 A T A' T' v) (w471329 A T A' T' v) = v := by
  funext c
  refine Fin.addCases (fun k => ?_) (fun k => ?_) c <;>
    simp [w778485, w282235, w471329, w658715]

theorem w265368 (c : R) (u w : R[X][X]) :
    c • w778485 A T A' T' u w = w778485 A T A' T' (C (C c) * u) (C (C c) * w) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [w778485, w372019]

theorem w201267 : w778485 A T A' T' (0 : R[X][X]) 0 = 0 := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [w778485, w750618]

theorem w368142 {u w u' w' : R[X][X]} (hu : w290033 A T u) (hw : w290033 A' T' w)
    (hu' : w290033 A T u') (hw' : w290033 A' T' w')
    (h : w778485 A T A' T' u w = w778485 A T A' T' u' w') : u = u' ∧ w = w' :=
  ⟨by rw [← w700963 w hu, h, w700963 w' hu'],
    by rw [← w110817 u hw, h, w110817 u' hw']⟩

theorem w328940 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    w290033 A T (w282235 A T A' T' v) :=
  w919554 _ _ _

theorem w919928 (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    w290033 A' T' (w471329 A T A' T' v) :=
  w919554 _ _ _

end

end w403962

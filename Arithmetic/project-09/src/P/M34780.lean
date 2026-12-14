module
public import P.M01690
public import P.M90144

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w295993
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

def w195560 (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

def v761929 (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, 1; 0, 1]]

theorem w749310 (A : Type) [CommRing A] (v : Fin 3) : w195560 A v * v761929 A v = 1 := by
  fin_cases v
  · simp [w195560, v761929]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [w195560, v761929]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [w195560, v761929]

theorem w163416 {S : Type} [CommRing S] [Algebra K S] (v : Fin 3) (a b : WittVector p S) :
    w548559.v089970 (w195560 (WittVector p K) v) ![a, b] = ![![a, b, a - b] v, ![b, a, b] v] := by
  funext i
  fin_cases v <;> fin_cases i <;>
    simp [w195560, w548559.v089970, Matrix.mulVec, dotProduct, Matrix.one_apply, sub_eq_add_neg]

theorem w710588 {S : Type} [CommRing S] [Algebra K S] (φ : v129527 K (w158898 3 (m + 1)) →+* S) (v : Fin 3) (e : ℕ) :
    w300491.map φ (w296434 p K m v e) = w548559.v089970 (w195560 (WittVector p K) v)
      ![w300491.map φ (w317477 p _ K) 1 ^ e * w300491.map φ (w317477 p _ K) 2, w300491.map φ (w317477 p _ K) 0] := by
  rw [w163416]
  funext i
  fin_cases v <;> fin_cases i <;> simp [w296434, sig, w300491.map]

variable (K m) in
def v709014 : v129527 K (w158898 3 (m + 1)) →ₐ[K] (v129527 K (w158898 3 (m + 1)))[X] :=
  aeval fun v => if v = v514491 m then Polynomial.X else Polynomial.C (X v)

theorem w575107 (Q : v129527 K (w158898 3 (m + 1))) : (v709014 K m Q).eval (X (v514491 m)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [v709014]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, v709014, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]

theorem w830528 {Q : v129527 K (w158898 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ v709014 K m Q)
    {a : v174850 (w158898 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (v514491 m) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (v514491 m) ^ M * R.eval (X (v514491 m)) := by
    rw [← w575107 Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (v514491 m) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle

variable (K m) in
abbrev w478944 : Type := FractionRing (v129527 K (w158898 3 (m + 1)))

variable (K m) in
def w338200 : v129527 K (w158898 3 (m + 1)) →ₐ[K] (w478944 K m)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (v129527 K (w158898 3 (m + 1))) (w478944 K m))).comp (v709014 K m)

theorem w405403 (Q : v129527 K (w158898 3 (m + 1))) : w338200 K m Q = (v709014 K m Q).map (algebraMap _ (w478944 K m)) := rfl

theorem w178593 {Q : v129527 K (w158898 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ w338200 K m Q)
    {a : v174850 (w158898 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (v514491 m) := by
  refine w830528 ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (w478944 K m)) (IsFractionRing.injective _ _) (Polynomial.monic_X_pow M),
    Polynomial.map_pow, Polynomial.map_X]
  exact h

theorem w349697 {S : Type} [CommRing S] (φ : v129527 K (w158898 3 (m + 1)) →+* S) (l : Fin 3) :
    (w300491.map φ (w317477 p (w158898 3 (m + 1)) K) l).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  rw [w300491.map, WittVector.map_coeff, w317477, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]

theorem w048987 : w338200 K m (X (v514491 m)) = Polynomial.X := by
  rw [w405403, v709014, aeval_X, ite_eq_left rfl, Polynomial.map_X]

theorem w495383 {v : v973332 (w158898 3 (m + 1))} (w573381 : v ≠ v514491 m) : (w338200 K m (X v)).eval 0 ≠ 0 := by
  rw [w405403, v709014, aeval_X, ite_eq_right w573381, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)

theorem w053200 [CharP K p] [Infinite K] {μ₁ μ₂ T : ℕ} {Q : v129527 K (w158898 2 (m + 1))}
    (hP : w548559.v052606 (w195560 (WittVector p K)) m μ₁ μ₂ T (rename (fun v : v973332 (w158898 2 (m + 1)) => v.1) Q))
    (v : Fin 3) {e : ℕ} (he : ¬ p ∣ e) (I : v174850 (w158898 2 (m + 1))) {a : v174850 (w158898 3 (m + 1))}
    (ha : a ∈ (ev K _ (w296434 p K m v e) (D p K I Q)).support) :
    μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I ≤ a (v514491 m) := by
  have : Infinite (w478944 K m) := Infinite.of_injective _ (algebraMap K (w478944 K m)).injective
  refine w178593 ?_ ha
  have w713276 : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : v973332 (w158898 3 (m + 1))) ≠ v514491 m :=
    fun l hl h => hl (congrArg (fun w : v973332 (w158898 3 (m + 1)) => w.1.1) h)
  rw [w968919, w710588]
  refine w410239 hP v (w749310 _ v) he ?_ ?_ ?_ I
  · rw [w349697]; exact w048987
  · rw [w349697]; exact w495383 (w713276 2 (by decide))
  · rw [w349697]; exact w495383 (w713276 0 (by decide))

theorem w846341 {d : ℕ} (I : v174850 (w158898 d (m + 1))) : v957260 p 1 I = (wt p I : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [v957260, wt, w269440, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow, pow_succ]
  field_simp

theorem w821036 {d : ℕ} (i : Fin d) (a : v174850 (w158898 d (m + 1))) :
    v957260 p (w502878 {i}) a =
      (Finsupp.weight (w548559.w587820 p i) (a.mapDomain fun v : v973332 (w158898 d (m + 1)) => v.1) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [v957260, w269440, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v.1.1 = i
  · simp only [w502878, w548559.w587820, h, Finset.mem_singleton, ite_true, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, pow_succ]
    field_simp
  · simp [w502878, w548559.w587820, h]

end w357961.w560388.w846893.w295993

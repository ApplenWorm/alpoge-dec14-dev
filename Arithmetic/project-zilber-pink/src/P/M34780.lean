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
  fin_cases v <;> simp [w195560, v761929, Matrix.mul_fin_two, Matrix.one_fin_two]

theorem w163416 {S : Type} [CommRing S] [Algebra K S] (v : Fin 3) (a b : WittVector p S) :
    w548559.v089970 (w195560 (WittVector p K) v) ![a, b] = ![![a, b, a - b] v, ![b, a, b] v] := by
  funext i
  fin_cases v <;> fin_cases i <;>
    simp [w548559.v089970, w548559.w220534, w195560, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

theorem w710588 {S : Type} [CommRing S] [Algebra K S] (φ : v129527 K (w158898 3 (m + 1)) →+* S) (v : Fin 3)
    (e : ℕ) :
    w300491.map φ (w296434 p K m v e) = w548559.v089970 (w195560 (WittVector p K) v)
      ![w300491.map φ (w317477 p _ K) 1 ^ e * w300491.map φ (w317477 p _ K) 2, w300491.map φ (w317477 p _ K) 0] := by
  rw [w163416]
  funext i
  fin_cases v <;> fin_cases i <;> simp [w296434, sig, w300491.map]

variable (K m) in
def v709014 : v129527 K (w158898 3 (m + 1)) →ₐ[K] (v129527 K (w158898 3 (m + 1)))[X] :=
  aeval fun v => if v = v514491 m then Polynomial.X else Polynomial.C (X v)

theorem w575107 (Q : v129527 K (w158898 3 (m + 1))) : (v709014 K m Q).eval (X (v514491 m)) = Q := by
  have h : ((Polynomial.aeval (X (v514491 m))).restrictScalars K).comp (v709014 K m) = AlgHom.id K _ := by
    ext v
    by_cases w573381 : v = v514491 m <;> simp [v709014, w573381]
  simpa [Polynomial.coe_aeval_eq_eval] using DFunLike.congr_fun h Q

theorem w830528 {Q : v129527 K (w158898 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ v709014 K m Q)
    {a : v174850 (w158898 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (v514491 m) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = monomial (Finsupp.single (v514491 m) M) 1 * R.eval (X (v514491 m)) := by
    rw [← X_pow_eq_monomial, ← w575107 Q, hR]; simp
  rw [mem_support_iff, hQ, coeff_monomial_mul'] at ha
  split_ifs at ha with hle
  · simpa using Finsupp.le_def.1 hle (v514491 m)
  · exact absurd rfl ha

variable (K m) in
abbrev w478944 : Type := FractionRing (v129527 K (w158898 3 (m + 1)))

variable (K m) in
def w338200 : v129527 K (w158898 3 (m + 1)) →ₐ[K] (w478944 K m)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (v129527 K (w158898 3 (m + 1))) (w478944 K m))).comp (v709014 K m)

theorem w405403 (Q : v129527 K (w158898 3 (m + 1))) :
    w338200 K m Q = (v709014 K m Q).map (algebraMap _ (w478944 K m)) := rfl

theorem w178593 {Q : v129527 K (w158898 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ w338200 K m Q)
    {a : v174850 (w158898 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (v514491 m) := by
  refine w830528 ?_ ha
  rw [Polynomial.X_pow_dvd_iff] at h ⊢
  intro d hd
  have hd' := h d hd
  rw [w405403, Polynomial.coeff_map] at hd'
  exact IsFractionRing.injective _ (w478944 K m) (by rw [hd', map_zero])

theorem w349697 {S : Type} [CommRing S] (φ : v129527 K (w158898 3 (m + 1)) →+* S) (l : Fin 3) :
    (w300491.map φ (w317477 p (w158898 3 (m + 1)) K) l).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  simp [w300491.map, w317477]

theorem w048987 : w338200 K m (X (v514491 m)) = Polynomial.X := by
  simp [w405403, v709014]

theorem w495383 {v : v973332 (w158898 3 (m + 1))} (w573381 : v ≠ v514491 m) : (w338200 K m (X v)).eval 0 ≠ 0 := by
  simpa [w405403, v709014, w573381] using
    (map_ne_zero_iff _ (IsFractionRing.injective (O K (w158898 3 (m + 1))) (w478944 K m))).2 (X_ne_zero v)

theorem w053200 [CharP K p] [Infinite K] {μ₁ μ₂ T : ℕ} {Q : v129527 K (w158898 2 (m + 1))}
    (hP : w548559.v052606 (w195560 (WittVector p K)) m μ₁ μ₂ T
      (rename (fun v : v973332 (w158898 2 (m + 1)) => v.1) Q))
    (v : Fin 3) {e : ℕ} (he : ¬ p ∣ e) (I : v174850 (w158898 2 (m + 1))) {a : v174850 (w158898 3 (m + 1))}
    (ha : a ∈ (ev K _ (w296434 p K m v e) (D p K I Q)).support) :
    μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I ≤ a (v514491 m) := by
  haveI : Infinite (w478944 K m) := Infinite.of_injective _ (algebraMap K (w478944 K m)).injective
  obtain ⟨φ, hφ⟩ : ∃ φ : v129527 K (w158898 3 (m + 1)) →+* (w478944 K m)[X], φ = w338200 K m := ⟨_, rfl⟩
  have w713276 : ∀ l : Fin 3, l ≠ 1 → ((w300491.map φ (w317477 p _ K) l).coeff 0).eval 0 ≠ 0 := by
    intro l hl
    rw [w349697, hφ]
    exact w495383 fun h => hl (congrArg (fun w : v973332 (w158898 3 (m + 1)) => w.1.1) h)
  have hd := w410239 (k := w478944 K m) (u := w300491.map φ (w317477 p _ K) 1) (u' := w300491.map φ (w317477 p _ K) 2)
    (l := w300491.map φ (w317477 p _ K) 0) hP v (w749310 _ v) he
    (by rw [w349697, hφ]; exact w048987) (w713276 2 (by decide)) (w713276 0 (by decide)) I
  rw [← w710588 φ v e, hφ, ← w968919] at hd
  exact w178593 hd ha

theorem w846341 {d : ℕ} (I : v174850 (w158898 d (m + 1))) : v957260 p 1 I = (wt p I : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [v957260, wt, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [w269440, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, w158898, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

theorem w821036 {d : ℕ} (i : Fin d) (a : v174850 (w158898 d (m + 1))) :
    v957260 p (w502878 {i}) a =
      (Finsupp.weight (w548559.w587820 p i) (a.mapDomain fun v : v973332 (w158898 d (m + 1)) => v.1) : ℝ) /
        (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [v957260, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (f := fun v : v973332 (w158898 d (m + 1)) => v.1)
      fun _ _ h => Subtype.ext h, Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [w502878, w548559.w587820, w269440, Finset.mem_singleton, smul_eq_mul, nsmul_eq_mul, w158898]
  split_ifs <;> push_cast <;> field_simp <;> ring

end w357961.w560388.w846893.w295993

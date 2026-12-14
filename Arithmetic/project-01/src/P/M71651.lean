import P.M44092
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace w901613.w692049
open MvPolynomial E291425
open w901613.L (v050344 v601406 v957874 w455305 w460606)
section
variable (κ : Type) [Field κ]
def w364396 : Prop := ∀ N (f : E291425.v838904 κ N) (p : w704041 κ N), Prime p → ∃ q, Prime q ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a
def w193504 : Prop := (∀ A B : w704041 κ 1, (∀ y, eval y A = 0 → eval y B = 0 → y = 0) → IsRelPrime A B) ∧
  ∀ n : Fin 3 → κ, n ≠ 0 → Prime (v957874 n) ∧ ∀ A : w704041 κ 2, (eval 0 A = 0 → ∃ y, y ≠ 0 ∧ eval y (v957874 n) = 0 ∧ eval y A = 0) ∧
    ∀ p s, n = crossProduct p s → (∀ a b : κ, eval (a • p + b • s) A = 0) → v957874 n ∣ A
def w355539 : Prop := ∀ (A B D u : w704041 κ 2) (n : ℕ), w042895 A → w042895 B → w042895 D → 0 < A.totalDegree → 0 < B.totalDegree →
  0 < D.totalDegree → w460606 A B D → D ^ n * u ∈ Ideal.span {A, B} → u ∈ Ideal.span {A, B}
def w812281 : Prop := w193504 κ → w355539 κ
def w412175 : Prop := ∀ N (f : E291425.v838904 κ N), 2 ≤ f.d → (∀ q, Prime q → v050344 f q → q ^ (f.d - 1) ∣ f.v511422) ∧
  (∀ q l n, v050344 (f.pow l) q → v050344 (f.pow (l * n)) q) ∧
  ∀ s : Finset (w704041 κ N), (∀ q ∈ s, v601406 f q) → (∀ q ∈ s, ∀ q' ∈ s, Associated q q' → q = q') → ∑ q ∈ s, q.totalDegree ≤ N + 1
def w277860 : Prop := w364396 κ → w412175 κ
def w316072 : Prop := ∀ q : w704041 κ 2, Prime q → q.IsHomogeneous 3 → ∃ v w n : Fin 3 → κ, v ≠ 0 ∧ n ≠ 0 ∧ v957874 n ∣ w455305 v q ∧
  w460606 (v957874 n) (w455305 w q) q
def w170719 : Prop := w193504 κ → w316072 κ
def w472383 : Prop := ∀ (f : E291425.v838904 κ 2) (q : w704041 κ 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 3 → ¬ v050344 f q
def w839182 : Prop := w364396 κ → w193504 κ → w355539 κ → w412175 κ → w316072 κ → w472383 κ
end
variable {κ : Type} [Field κ] [IsAlgClosed κ] [CharZero κ]

theorem w199255 {R S : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S] (φ : R →+* S)
    (hinj : Function.Injective φ) (hint : φ.IsIntegral) (p : S) (hp : Prime p) :
    ∃ q : R, Prime q ∧ ∀ a, p ∣ φ a ↔ q ∣ a := by
  let _ := φ.toAlgebra
  have : Algebra.IsIntegral R S := ⟨fun x => hint x⟩
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 hinj
  have hP : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  set P : Ideal S := Ideal.span {p} with w799076
  set Q : Ideal R := P.under R with w880091
  have hQ : Q.IsPrime := Ideal.IsPrime.under R P
  have w759951 : Q ≠ ⊥ := Ideal.under_ne_bot_of_integral_mem hp.ne_zero
    (Ideal.mem_span_singleton_self p) (Algebra.IsIntegral.isIntegral p)
  obtain ⟨q, w071167, hq⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hQ w759951
  have hQ' : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  have : P.LiesOver Q := ⟨rfl⟩
  have hle : Ideal.span {q} ≤ Q := (Ideal.span_singleton_le_iff_mem _).2 w071167
  obtain ⟨P', w503590, hP', w953168⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := Ideal.span {q}) P hle
  have w748143 : Ideal.span {q} = P'.under R := w953168.over
  have w753224 : P' ≠ ⊥ := by
    intro h
    have hmem : q ∈ P'.under R := w748143 ▸ Ideal.mem_span_singleton_self q
    rw [h] at hmem
    have : algebraMap R S q = 0 := by simpa [Ideal.mem_comap] using hmem
    exact hq.ne_zero (hinj (by simpa [RingHom.algebraMap_toAlgebra] using this))
  obtain ⟨r, w909174, hr⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hP' w753224
  have hpr : p ∣ r := Ideal.mem_span_singleton.1 (w503590 w909174)
  obtain ⟨c, hc⟩ := hp.irreducible.dvd_symm hr.irreducible hpr
  have w453995 : p ∈ P' := by rw [hc]; exact P'.mul_mem_right c w909174
  have w788995 : P' = P := le_antisymm w503590 ((Ideal.span_singleton_le_iff_mem _).2 w453995)
  have w931161 : Q = Ideal.span {q} := by rw [w748143, w788995]
  refine ⟨q, hq, fun a => ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton, ← w931161]
  show φ a ∈ P ↔ a ∈ P.comap (algebraMap R S)
  rfl

theorem w073250 : w364396 κ := by
  intro N f p hp
  exact w199255 f.pull.toRingHom f.w338841 f.w979025 p hp
theorem w158003 {N : ℕ} (I : Ideal (w704041 κ N)) (q : w704041 κ N)
    (h : ∀ y, (∀ p ∈ I, eval y p = 0) → eval y q = 0) : q ∈ I.radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := κ)]
  intro y hy
  simp only [mem_zeroLocus_iff, coe_aeval_eq_eval] at hy
  simpa [coe_aeval_eq_eval] using h y hy

theorem w566233 (A B : w704041 κ 1) (h : ∀ y, eval y A = 0 → eval y B = 0 → y = 0) :
    IsRelPrime A B := by
  have hx : ∀ i : Fin 2, ∃ m : ℕ, (X i : w704041 κ 1) ^ m ∈ Ideal.span {A, B} := by
    intro i
    refine w158003 (Ideal.span {A, B}) (X i) (fun y hy => ?_)
    have h0 := h y (hy A (Ideal.subset_span (by simp))) (hy B (Ideal.subset_span (by simp)))
    simp [h0]
  obtain ⟨m0, h0⟩ := hx 0
  obtain ⟨m1, h1⟩ := hx 1
  have hr : IsRelPrime ((X 0 : w704041 κ 1) ^ m0) ((X 1 : w704041 κ 1) ^ m1) := by
    apply IsRelPrime.pow
    rw [(X_prime (i := (0 : Fin 2)) (R := κ)).irreducible.isRelPrime_iff_not_dvd]
    rintro ⟨c, hc⟩
    have := congrArg (eval ![0, 1]) hc
    simp at this
  intro d hA hB
  have hd : ∀ x ∈ Ideal.span {A, B}, d ∣ x := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hx
    exact dvd_add (dvd_mul_of_dvd_right hA a) (dvd_mul_of_dvd_right hB b)
  exact hr (hd _ h0) (hd _ h1)

theorem w128133 (B : w704041 κ 1) (h0 : eval 0 B = 0) : ∃ z, z ≠ 0 ∧ eval z B = 0 := by
  by_contra w713276
  have hr := w566233 B B (fun y hy _ => by
    by_contra hy0
    exact w713276 ⟨y, hy0, hy⟩)
  have hu : IsUnit B := hr dvd_rfl dvd_rfl
  have := hu.map (eval (0 : Fin 2 → κ))
  rw [h0] at this
  exact not_isUnit_zero this

theorem w478062 {N : ℕ} (n : Fin (N + 1) → κ) (hn : n ≠ 0) : Prime (v957874 n) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  set r : w704041 κ N := ∑ i, C (if i = j then 0 else n i) * X i with hr
  have hl : v957874 n = C (n j) * X j + r := by
    have : ∀ i, C (n i) * X i - C (if i = j then 0 else n i) * X i =
        if i = j then C (n j) * (X j : w704041 κ N) else 0 := by
      intro i; split_ifs with h <;> simp [h]
    rw [← sub_eq_iff_eq_add]
    simp only [v957874, r, ← Finset.sum_sub_distrib, this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let ψ : w704041 κ N →ₐ[κ] w704041 κ N := aeval (fun i => if i = j then C (n j) * X j + r else X i)
  let φ : w704041 κ N →ₐ[κ] w704041 κ N := aeval (fun i => if i = j then C (n j)⁻¹ * (X j - r) else X i)
  have w183767 : ψ r = r := by
    simp only [ψ, r, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h <;> simp [h]
  have w290478 : φ r = r := by
    simp only [φ, r, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h <;> simp [h]
  have hinv : C (n j)⁻¹ * C (n j) = (1 : w704041 κ N) := by rw [← C_mul, inv_mul_cancel₀ hj, C_1]
  have h1 : ψ.comp φ = AlgHom.id κ (w704041 κ N) := by
    apply algHom_ext; intro i
    by_cases h : i = j
    · subst h
      have e1 : φ (X i) = C (n i)⁻¹ * (X i - r) := by simp [φ]
      have e2 : ψ (X i) = C (n i) * X i + r := by simp [ψ]
      rw [AlgHom.comp_apply, e1, map_mul, map_sub, e2, w183767, AlgHom.id_apply]
      have : ψ (C (n i)⁻¹) = C (n i)⁻¹ := by simp [ψ]
      rw [this, add_sub_cancel_right, ← mul_assoc, hinv, one_mul]
    · simp [φ, ψ, h]
  have h2 : φ.comp ψ = AlgHom.id κ (w704041 κ N) := by
    apply algHom_ext; intro i
    by_cases h : i = j
    · subst h
      have e1 : φ (X i) = C (n i)⁻¹ * (X i - r) := by simp [φ]
      have e2 : ψ (X i) = C (n i) * X i + r := by simp [ψ]
      rw [AlgHom.comp_apply, e2, map_add, map_mul, e1, w290478, AlgHom.id_apply]
      have : φ (C (n i)) = C (n i) := by simp [φ]
      rw [this, ← mul_assoc, mul_comm (C (n i)) (C (n i)⁻¹), hinv, one_mul, sub_add_cancel]
    · simp [φ, ψ, h]
  let e : w704041 κ N ≃ₐ[κ] w704041 κ N := AlgEquiv.ofAlgHom ψ φ h1 h2
  have he : e (X j) = v957874 n := by
    rw [hl]; simp [e, ψ]
  rw [← he]
  exact (MulEquiv.prime_iff (e : w704041 κ N ≃* w704041 κ N)).mpr X_prime

theorem v532100 : w193504 κ := by
  refine ⟨w566233, fun n hn => ⟨w478062 n hn, fun A => ⟨?_, ?_⟩⟩⟩
  · intro w671926
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    let x0 : w704041 κ 1 := C (n j)⁻¹ * -(∑ t : Fin 2, C (n (j.succAbove t)) * X t)
    let g : Fin 3 → w704041 κ 1 := Fin.insertNth j x0 (fun t => X t)
    have hb : ∀ z, eval z (bind₁ g A) = eval (fun i => eval z (g i)) A := fun z => by
      simpa [coe_aeval_eq_eval] using aeval_bind₁ z g A
    have hg : ∀ z : Fin 2 → κ, (fun i => eval z (g i)) = Fin.insertNth j (eval z x0) z := by
      intro z; funext i
      refine Fin.succAboveCases j ?_ ?_ i <;> simp [g]
    have hl : ∀ z, eval (Fin.insertNth j (eval z x0) z) (v957874 n) = 0 := by
      intro z
      simp only [v957874, map_sum, map_mul, eval_C, eval_X]
      rw [Fin.sum_univ_succAbove _ j]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, x0, map_mul, map_neg,
        map_sum, eval_C, eval_X]
      rw [← mul_assoc, mul_inv_cancel₀ hj, one_mul, neg_add_cancel]
    have w059461 : eval (0 : Fin 2 → κ) x0 = 0 := by simp [x0]
    obtain ⟨z, hz, w670538⟩ := w128133 (bind₁ g A) (by
      rw [hb, hg, w059461]
      have : Fin.insertNth (α := fun _ => κ) j 0 0 = 0 := by
        funext i; refine Fin.succAboveCases j ?_ ?_ i <;> simp
      rw [this, w671926])
    refine ⟨Fin.insertNth j (eval z x0) z, ?_, hl z, ?_⟩
    · intro h; apply hz; funext t
      have := congrFun h (j.succAbove t)
      simpa using this
    · rw [← hg, ← hb, w670538]
  · intro p s hn' hA
    subst hn'
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    have hprime := w478062 _ hn
    have hI : (Ideal.span {v957874 (crossProduct p s)}).IsPrime :=
      (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
    have hmem : A ∈ (Ideal.span {v957874 (crossProduct p s)}).radical := by
      refine w158003 _ A (fun y hy => ?_)
      have hy0 : eval y (v957874 (crossProduct p s)) = 0 := hy _ (Ideal.subset_span rfl)
      simp [v957874, Fin.sum_univ_succ, cross_apply] at hy0
      have hc : ∀ i, (crossProduct p s) j * y i =
          (crossProduct y s) j * p i + (crossProduct p y) j * s i := by
        intro i
        simp only [cross_apply]
        fin_cases i <;> fin_cases j <;> simp <;>
          first | linear_combination hy0 | linear_combination -hy0 | ring
      have key : y = ((crossProduct p s j)⁻¹ * (crossProduct y s) j) • p +
          ((crossProduct p s j)⁻¹ * (crossProduct p y) j) • s := by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_assoc, mul_assoc, ← mul_add, ← hc i, ← mul_assoc, inv_mul_cancel₀ hj, one_mul]
      rw [key]
      exact hA _ _
    rw [hI.radical] at hmem
    exact Ideal.mem_span_singleton.mp hmem
theorem w783837 (A B D : w704041 κ 2) (h : w460606 A B D) (p : w704041 κ 2) (hp : eval 0 p = 0) :
    ∃ m, p ^ m ∈ Ideal.span {A, B, D} := by
  have : p ∈ (Ideal.span {A, B, D}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := κ)]
    rw [mem_vanishingIdeal_iff]
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    have hA := hx A (Ideal.subset_span (by simp))
    have hB := hx B (Ideal.subset_span (by simp))
    have hD := hx D (Ideal.subset_span (by simp))
    have e : ∀ q : w704041 κ 2, aeval x q = eval x q := fun q => rfl
    rw [e] at hA hB hD ⊢
    rw [h x hA hB hD, hp]
  exact this

theorem w398572 {σ : Type} (A : MvPolynomial σ κ) (hA : w042895 A) (h : 0 < A.totalDegree) :
    eval 0 A = 0 := by
  rw [eval_zero, constantCoeff_eq]
  exact hA.2.coeff_eq_zero (d := 0) (by simp; omega)

theorem w704177 (A B D : w704041 κ 2) (hA : A.IsHomogeneous A.totalDegree) (hB : B.IsHomogeneous B.totalDegree)
    (hD : D.IsHomogeneous D.totalDegree) (ha : 0 < A.totalDegree) (hb : 0 < B.totalDegree)
    (hd : 0 < D.totalDegree) (h : w460606 A B D) :
    {y : Fin 3 → κ | eval y A = 0 ∧ eval y B = 0 ∧ eval y D = 1}.Finite := by
  let f : E291425.v838904 κ 2 :=
    { F := ![A ^ (B.totalDegree * D.totalDegree), B ^ (A.totalDegree * D.totalDegree),
        D ^ (A.totalDegree * B.totalDegree)]
      d := A.totalDegree * B.totalDegree * D.totalDegree
      d_pos := by positivity
      hom := by
        intro i
        fin_cases i
        · show (A ^ (B.totalDegree * D.totalDegree)).IsHomogeneous _
          rw [show A.totalDegree * B.totalDegree * D.totalDegree =
            A.totalDegree * (B.totalDegree * D.totalDegree) by ring]
          exact hA.pow _
        · show (B ^ (A.totalDegree * D.totalDegree)).IsHomogeneous _
          rw [show A.totalDegree * B.totalDegree * D.totalDegree =
            B.totalDegree * (A.totalDegree * D.totalDegree) by ring]
          exact hB.pow _
        · show (D ^ (A.totalDegree * B.totalDegree)).IsHomogeneous _
          rw [show A.totalDegree * B.totalDegree * D.totalDegree =
            D.totalDegree * (A.totalDegree * B.totalDegree) by ring]
          exact hD.pow _
      w721993 := by
        intro y hy
        have h0 := hy 0
        have h1 := hy 1
        have h2 := hy 2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, map_pow,
          Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
        exact h y (pow_eq_zero_iff (by positivity) |>.1 h0) (pow_eq_zero_iff (by positivity) |>.1 h1)
          (pow_eq_zero_iff (by positivity) |>.1 h2) }
  have key : ∀ i : Fin 3, ∃ q : Polynomial κ, q ≠ 0 ∧
      ∀ y ∈ {y : Fin 3 → κ | eval y A = 0 ∧ eval y B = 0 ∧ eval y D = 1}, q.IsRoot (y i) := by
    intro i
    obtain ⟨p, w527694, hp⟩ := f.w979025 (X i)
    refine ⟨p.map (eval ![0, 0, 1]), (w527694.map _).ne_zero, ?_⟩
    intro y hy
    have hc : (eval y).comp f.pull.toRingHom = eval ![0, 0, 1] := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [E291425.v838904.pull]
      · intro j
        fin_cases j <;>
          simp [E291425.v838904.pull, f, hy.1, hy.2.1, hy.2.2, zero_pow (Nat.mul_pos hb hd).ne',
            zero_pow (Nat.mul_pos ha hd).ne']
    have := congrArg (eval y) hp
    rw [Polynomial.hom_eval₂, map_zero, hc] at this
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    simpa using this
  choose q w190203 hq using key
  refine (Set.Finite.pi' (t := fun i => {z | (q i).IsRoot z})
    fun i => Polynomial.finite_setOfPred_isRoot (w190203 i)).subset ?_
  intro y hy i
  exact hq i y hy


theorem w322747 (c0 c1 : κ) (q : w704041 κ 1) :
    bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → w704041 κ 1) (bind₁ (![X 0, X 1] : Fin 2 → w704041 κ 2) q) = q := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → w704041 κ 1) ((![X 0, X 1] : Fin 2 → w704041 κ 2) i))
      = X := by
    funext i
    fin_cases i <;> simp
  rw [e, bind₁_X_left]
  rfl

theorem w445163 (c0 c1 : κ) (x : w704041 κ 2) :
    X 2 + C c0 * X 0 + C c1 * X 1 ∣ x - bind₁ (![X 0, X 1] : Fin 2 → w704041 κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → w704041 κ 1) x) := by
  induction x using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, show p + q - (_ + _) = (p - bind₁ (![X 0, X 1] : Fin 2 → w704041 κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → w704041 κ 1) p)) + (q - bind₁ (![X 0, X 1] : Fin 2 → w704041 κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → w704041 κ 1) q)) by ring]
    exact dvd_add hp hq
  | mul_X p n hp =>
    have hn : X 2 + C c0 * X 0 + C c1 * X 1 ∣ X n - bind₁ (![X 0, X 1] : Fin 2 → w704041 κ 2)
        (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → w704041 κ 1) (X n)) := by
      fin_cases n
      · simp
      · simp
      · simp only [bind₁_X_right]
        refine ⟨1, ?_⟩
        simp
        ring
    rw [map_mul, map_mul]
    rw [show p * X n - _ * _ = (p - bind₁ (![X 0, X 1] : Fin 2 → w704041 κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → w704041 κ 1) p)) * X n + bind₁ (![X 0, X 1] : Fin 2 → w704041 κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → w704041 κ 1) p) * (X n - bind₁ (![X 0, X 1] : Fin 2 → w704041 κ 2)
        (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → w704041 κ 1) (X n))) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hn _)

theorem w488698 (c0 c1 : κ) (A : w704041 κ 2) (y : Fin 2 → κ) :
    eval y (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → w704041 κ 1) A) =
      eval ![y 0, y 1, -(c0 * y 0 + c1 * y 1)] A := by
  have h1 : ∀ q : w704041 κ 1, eval y q = aeval y q := fun q => rfl
  have h2 : ∀ q : w704041 κ 2, eval ![y 0, y 1, -(c0 * y 0 + c1 * y 1)] q = aeval ![y 0, y 1, -(c0 * y 0 + c1 * y 1)] q :=
    fun q => rfl
  rw [h1, h2, aeval_bind₁]
  congr 2
  funext i
  fin_cases i <;> simp

theorem w302652 (hL : w193504 κ) (A B : w704041 κ 2) (c0 c1 : κ) (hB0 : eval 0 B = 0)
    (h : ∀ y : Fin 3 → κ, eval y A = 0 → eval y B = 0 → y 2 + c0 * y 0 + c1 * y 1 = 0 → y = 0) (u : w704041 κ 2)
    (hu : (X 2 + C c0 * X 0 + C c1 * X 1) * u ∈ Ideal.span {A, B}) : u ∈ Ideal.span {A, B} := by
  have w114966 := w322747 c0 c1
  have hcong := w445163 c0 c1
  have w734985 := w488698 c0 c1
  have w598732 : bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → w704041 κ 1) (X 2 + C c0 * X 0 + C c1 * X 1) = 0 := by
    simp
  have w308160 : (X 2 + C c0 * X 0 + C c1 * X 1 : w704041 κ 2) ≠ 0 := by
    intro h0
    have := congrArg (eval ![0, 0, 1]) h0
    simp at this
  generalize hρ : (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → w704041 κ 1)) = ρ at w114966 hcong w734985 w598732
  generalize hσ : (bind₁ (![X 0, X 1] : Fin 2 → w704041 κ 2)) = σ at w114966 hcong
  generalize hl : (X 2 + C c0 * X 0 + C c1 * X 1 : w704041 κ 2) = l at hcong w598732 w308160 hu
  have w441061 : ∀ x, ρ x = 0 → l ∣ x := fun x hx => by
    have := hcong x
    rwa [hx, map_zero, sub_zero] at this
  have hcop : IsRelPrime (ρ A) (ρ B) := by
    apply hL.1
    intro y hyA w310462
    rw [w734985] at hyA w310462
    have := h _ hyA w310462 (by simp)
    funext i
    fin_cases i
    · simpa using congrFun this 0
    · simpa using congrFun this 1
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.1 hu
  have e1 : ρ α * ρ A + ρ β * ρ B = 0 := by
    have := congrArg ρ hαβ
    rw [map_add, map_mul, map_mul, map_mul, w598732, zero_mul] at this
    exact this
  have hdvd : ρ A ∣ ρ β * ρ B := ⟨-ρ α, by linear_combination e1⟩
  obtain ⟨γ', hγ'⟩ := hcop.dvd_of_dvd_mul_right hdvd
  have hβ : ρ (β - σ γ' * A) = 0 := by
    rw [map_sub, map_mul, w114966, hγ']
    ring
  obtain ⟨w704652, w195375⟩ := w441061 _ hβ
  have hα : ρ (α + σ γ' * B) = 0 := by
    have h3 : ρ (α + σ γ' * B) * ρ A = 0 := by
      have e2 : (α + σ γ' * B) * A = l * u - l * w704652 * B := by linear_combination hαβ - B * w195375
      rw [← map_mul, e2, map_sub, map_mul, map_mul, map_mul, w598732]
      ring
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h4
    · exfalso
      rw [h4, isRelPrime_zero_left] at hcop
      have h5 := (hcop.map (eval (0 : Fin 2 → κ))).ne_zero
      apply h5
      rw [w734985]
      convert hB0 using 3
      funext i
      fin_cases i <;> simp
  obtain ⟨w317976, hα1⟩ := w441061 _ hα
  have w694113 : l * u = l * (w317976 * A + w704652 * B) := by
    linear_combination (-1 : w704041 κ 2) * hαβ + A * hα1 + B * w195375
  rw [mul_left_cancel₀ w308160 w694113]
  exact Ideal.mem_span_pair.2 ⟨w317976, w704652, rfl⟩

theorem w080706 (S : Set (Fin 3 → κ)) (hS : S.Finite) (h0 : (0 : Fin 3 → κ) ∉ S) :
    ∃ c0 c1 : κ, ∀ y ∈ S, y 2 + c0 * y 0 + c1 * y 1 ≠ 0 := by
  have hfin : (⋃ y ∈ S, {t : κ | (Polynomial.C (y 0) * Polynomial.X ^ 2 + Polynomial.C (y 1) * Polynomial.X +
      Polynomial.C (y 2)).IsRoot t}).Finite := by
    refine hS.biUnion fun y hy => Polynomial.finite_setOfPred_isRoot ?_
    intro hp
    have e0 := congrArg (fun p => Polynomial.coeff p 0) hp
    have e1 := congrArg (fun p => Polynomial.coeff p 1) hp
    have e2 := congrArg (fun p => Polynomial.coeff p 2) hp
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] at e0 e1 e2
    have hy0 : y = 0 := by
      funext i
      fin_cases i
      · simpa using e2
      · simpa using e1
      · simpa using e0
    exact h0 (hy0 ▸ hy)
  obtain ⟨t, ht⟩ := hfin.exists_notMem
  refine ⟨t ^ 2, t, fun y hy hz => ht ?_⟩
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨y, hy, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  linear_combination hz

theorem w872036 : w812281 κ := by
  unfold w812281 w355539
  intro hL A B D u n hA hB hD w057948 w259668 w296089 hN hu
  have core : ∀ v : w704041 κ 2, D * v ∈ Ideal.span {A, B} → v ∈ Ideal.span {A, B} := by
    intro v w573381
    have hS := w704177 A B D hA.2 hB.2 hD.2 w057948 w259668 w296089 hN
    obtain ⟨c0, c1, hc⟩ := w080706 _ hS (by
      intro h0
      rw [Set.mem_ofPred_eq, w398572 D hD w296089] at h0
      exact zero_ne_one h0.2.2)
    have hV : ∀ y : Fin 3 → κ, eval y A = 0 → eval y B = 0 → y 2 + c0 * y 0 + c1 * y 1 = 0 → y = 0 := by
      intro y hyA w310462 w352298
      by_contra hy0
      have w215061 : eval y D ≠ 0 := fun h' => hy0 (hN y hyA w310462 h')
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (eval y D)⁻¹ w296089
      apply hc (z • y)
      · refine ⟨?_, ?_, ?_⟩
        · rw [show eval (z • y) A = aeval (z • y) A from rfl, w982572 hA.2 z y,
            show aeval y A = eval y A from rfl, hyA, mul_zero]
        · rw [show eval (z • y) B = aeval (z • y) B from rfl, w982572 hB.2 z y,
            show aeval y B = eval y B from rfl, w310462, mul_zero]
        · rw [show eval (z • y) D = aeval (z • y) D from rfl, w982572 hD.2 z y,
            show aeval y D = eval y D from rfl, hz, inv_mul_cancel₀ w215061]
      · simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination z * w352298
    obtain ⟨m, hm⟩ := w783837 A B D hN (X 2 + C c0 * X 0 + C c1 * X 1) (by simp)
    have hlm : (X 2 + C c0 * X 0 + C c1 * X 1) ^ m * v ∈ Ideal.span {A, B} := by
      obtain ⟨a, w, hw, hwe⟩ := Ideal.mem_span_insert.1 hm
      obtain ⟨b, c, hbc⟩ := Ideal.mem_span_pair.1 hw
      rw [hwe, ← hbc]
      have e : (a * A + (b * B + c * D)) * v = (a * v) * A + (b * v) * B + c * (D * v) := by ring
      rw [e]
      refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) (Ideal.mul_mem_left _ _ w573381)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    have iter : ∀ k (w : w704041 κ 2), (X 2 + C c0 * X 0 + C c1 * X 1) ^ k * w ∈ Ideal.span {A, B} →
        w ∈ Ideal.span {A, B} := by
      intro k
      induction k with
      | zero => intro w hw; simpa using hw
      | succ k ih =>
        intro w hw
        apply w302652 hL A B c0 c1 (w398572 B hB w259668) hV
        apply ih
        rw [← mul_assoc, ← pow_succ]
        exact hw
    exact iter m v hlm
  induction n generalizing u with
  | zero => simpa using hu
  | succ n ih => exact core u (ih (D * u) (by rw [← mul_assoc, ← pow_succ]; exact hu))
theorem w572520 (hcop : w364396 κ) {N : ℕ} (g : E291425.v838904 κ N) (q : w704041 κ N) (hq : Prime q) (h : v050344 g q) :
    q ^ (g.d - 1) ∣ g.v511422 := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨q', hq', w402867⟩ := hcop N g q hq
  have hd := g.d_pos
  have h1 : q ∣ g.pull q := by
    rw [hc]
    exact Dvd.dvd.mul_left (dvd_pow_self q (by omega)) _
  have h2 : q' ∣ q := (w402867 q).1 h1
  obtain ⟨i0, w802658⟩ := w006135 hq' hq.squarefree h2
  have h3 : ¬ q ∣ g.pull (pderiv i0 q) := fun h' => w802658 ((w402867 _).1 h')
  set J : Matrix (Fin (N + 1)) (Fin (N + 1)) (w704041 κ N) := Matrix.of fun i j => pderiv j (g.F i) with w513829
  set w : Fin (N + 1) → w704041 κ N := fun i => g.pull (pderiv i q) with hw
  clear_value J w
  have h4 : ∀ j, (Matrix.vecMul w J) j = q ^ (g.d - 1) * (C c * ((g.d : w704041 κ N) * pderiv j q)) := by
    intro j
    have h5 := g.w035606 q j
    rw [hc, Derivation.leibniz, Derivation.leibniz_pow, pderiv_C, smul_zero, add_zero] at h5
    simp only [Matrix.vecMul, dotProduct, w513829, hw, Matrix.of_apply]
    rw [← h5, nsmul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have w911673 : J.det • w = Matrix.vecMul (Matrix.vecMul w J) J.adjugate := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  have h7 : q ^ (g.d - 1) ∣ J.det * w i0 := by
    have w376869 := congrFun w911673 i0
    rw [Pi.smul_apply, smul_eq_mul] at w376869
    have w004267 : (Matrix.vecMul (Matrix.vecMul w J) J.adjugate) i0 =
        ∑ j, (Matrix.vecMul w J) j * J.adjugate j i0 := rfl
    rw [w376869, w004267]
    simp only [h4]
    exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_right (dvd_mul_right _ _) _
  rw [hw, w513829] at h7
  exact hq.pow_dvd_of_dvd_mul_right _ h3 h7

theorem w838316 {N : ℕ} (f : E291425.v838904 κ N) (q : w704041 κ N) (l n : ℕ) (h : v050344 (f.pow l) q) :
    v050344 (f.pow (l * n)) q := by
  induction n with
  | zero => exact ⟨1, by rw [Nat.mul_zero, v838904.w205282, v838904.w302535, _root_.pow_zero, _root_.pow_one, C_1, one_mul]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := h
    obtain ⟨c', hc'⟩ := ih
    refine ⟨c * c' ^ (f.pow l).d, ?_⟩
    have hC : (f.pow (l * n)).pull (C c) = C c := bind₁_C_right _ _
    rw [Nat.mul_succ, v838904.v655958, v838904.w603443, hc, map_mul, map_pow, hc', v838904.w238339, hC,
      mul_pow, ← pow_mul, map_mul, C_pow]
    ring

theorem w966382 : w277860 κ := by
  intro hcop N f hd
  refine ⟨fun q hq h => w572520 hcop f q hq h, fun q l n h => w838316 f q l n h,
    fun s hs hs' => ?_⟩
  classical
  let lq : w704041 κ N → ℕ := fun q => if h : ∃ l, 0 < l ∧ v050344 (f.pow l) q then Classical.choose h else 1
  have hlq : ∀ q ∈ s, 0 < lq q ∧ v050344 (f.pow (lq q)) q := fun q hq => by
    have h := (hs q hq).2.2
    simp only [lq, h, ↓reduceDIte]
    exact Classical.choose_spec h
  have hfix : ∀ q ∈ s, v050344 (f.pow (∏ q ∈ s, lq q)) q := fun q hq => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem lq hq
    rw [hm]
    exact w838316 f q _ m (hlq q hq).2
  have w262360 : 0 < ∏ q ∈ s, lq q := Finset.prod_pos fun q hq => (hlq q hq).1
  generalize ∏ q ∈ s, lq q = L at hfix w262360
  have hgd : 2 ≤ (f.pow L).d := by
    rw [v838904.w302535]
    exact hd.trans (Nat.le_self_pow (by omega) _)
  generalize f.pow L = g at hfix hgd
  have hdvd : ∏ q ∈ s, q ^ (g.d - 1) ∣ g.v511422 := by
    refine Finset.prod_dvd_of_isRelPrime (fun q hq q' hq' w713276 => ?_)
      fun q hq => w572520 hcop g q (hs q hq).1 (hfix q hq)
    have hr : IsRelPrime q q' := (hs q hq).1.irreducible.isRelPrime_iff_not_dvd.2 fun w672845 =>
      w713276 (hs' q hq q' hq' (((hs q hq).1.dvd_prime_iff_associated (hs q' hq').1).1 w672845))
    exact hr.pow
  have w365541 : ∀ q ∈ s, (q ^ (g.d - 1)).IsHomogeneous ((g.d - 1) * q.totalDegree) := fun q hq =>
    mul_comm (q.totalDegree) (g.d - 1) ▸ (hs q hq).2.1.2.pow (g.d - 1)
  have w164328 := IsHomogeneous.prod s (fun q => q ^ (g.d - 1)) (fun q => (g.d - 1) * q.totalDegree) w365541
  have w713276 : ∏ q ∈ s, q ^ (g.d - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun q hq => pow_ne_zero _ (hs q hq).1.ne_zero
  have h1 := w164328.totalDegree w713276
  have h2 := totalDegree_le_of_dvd_of_isDomain hdvd g.w258796
  have h3 := g.w854214.totalDegree g.w258796
  rw [h1, h3, ← Finset.mul_sum] at h2
  rw [mul_comm (N + 1) (g.d - 1)] at h2
  exact Nat.le_of_mul_le_mul_left h2 (show 0 < g.d - 1 by omega)
noncomputable def w103645 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) : κ :=
  t 0 0 0 * (a 0 * b 0 * c 0) + t 1 1 1 * (a 1 * b 1 * c 1) + t 2 2 2 * (a 2 * b 2 * c 2)
  + t 0 0 1 * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0)
  + t 0 0 2 * (a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0)
  + t 0 1 1 * (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0)
  + t 0 2 2 * (a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0)
  + t 1 1 2 * (a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1)
  + t 1 2 2 * (a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1)
  + t 0 1 2 * (a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0
      + a 2 * b 0 * c 1 + a 2 * b 1 * c 0)

theorem w064831 (i j : Fin 3) (p : w704041 κ 2) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add]
    rw [hp]
    simp only [Pi.single_apply]
    split_ifs <;> simp <;> ring

theorem w121260 (φ : w704041 κ 2) (n : ℕ) (h : φ.IsHomogeneous n) (y : Fin 3 → κ) :
    ∑ i : Fin 3, y i * eval y (pderiv i φ) = n * eval y φ := by
  have := congrArg (eval y) h.sum_X_mul_pderiv
  simpa [map_sum, nsmul_eq_mul] using this

theorem w235925 (φ : w704041 κ 2) (h : φ.IsHomogeneous 0) (y : Fin 3 → κ) :
    eval y φ = eval 0 φ := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  rw [h]; simp

theorem w032272 (q : w704041 κ 2) (hq : q.IsHomogeneous 3) :
    ∃ t : Fin 3 → Fin 3 → Fin 3 → κ, (∀ y, eval y q = w103645 t y y y / 6) ∧
      ∀ v y, eval y (w455305 v q) = w103645 t y y v / 2 := by
  set t : Fin 3 → Fin 3 → Fin 3 → κ := fun i j k => eval 0 (pderiv k (pderiv j (pderiv i q))) with ht
  have w391383 : ∀ i j k, t i j k = t j i k := by
    intro i j k; simp only [ht, w064831 i j q]
  have w751768 : ∀ i j k, t i j k = t i k j := by
    intro i j k; simp only [ht, w064831 j k (pderiv i q)]
  have h2 : ∀ i, (pderiv i q).IsHomogeneous 2 := fun i => hq.pderiv
  have h1 : ∀ i j, (pderiv j (pderiv i q)).IsHomogeneous 1 := fun i j => (h2 i).pderiv
  have h0 : ∀ i j k, (pderiv k (pderiv j (pderiv i q))).IsHomogeneous 0 := fun i j k => (h1 i j).pderiv
  have g1 : ∀ (i j : Fin 3) (y : Fin 3 → κ), eval y (pderiv j (pderiv i q)) = ∑ k : Fin 3, y k * t i j k := by
    intro i j y
    have := w121260 _ 1 (h1 i j) y
    simp only [Nat.cast_one, one_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [w235925 _ (h0 i j k) y]
  have g2 : ∀ (i : Fin 3) (y : Fin 3 → κ), eval y (pderiv i q) = (∑ j : Fin 3, y j * ∑ k : Fin 3, y k * t i j k) / 2 := by
    intro i y
    have := w121260 _ 2 (h2 i) y
    simp only [g1] at this
    rw [this]; push_cast; ring
  have w731638 : ∀ (y : Fin 3 → κ), eval y q = (∑ i : Fin 3, y i * ((∑ j : Fin 3, y j * ∑ k : Fin 3, y k * t i j k) / 2)) / 3 := by
    intro y
    have := w121260 _ 3 hq y
    simp only [g2] at this
    rw [this]; push_cast; ring
  have w296102 : t 0 1 0 = t 0 0 1 := (w751768 0 1 0)
  have w761443 : t 0 2 0 = t 0 0 2 := (w751768 0 2 0)
  have w674828 : t 0 2 1 = t 0 1 2 := (w751768 0 2 1)
  have w058858 : t 1 0 0 = t 0 0 1 := ((w391383 1 0 0).trans (w751768 0 1 0))
  have w193296 : t 1 0 1 = t 0 1 1 := (w391383 1 0 1)
  have w218993 : t 1 0 2 = t 0 1 2 := (w391383 1 0 2)
  have w260827 : t 1 1 0 = t 0 1 1 := ((w751768 1 1 0).trans (w391383 1 0 1))
  have w754874 : t 1 2 0 = t 0 1 2 := ((w751768 1 2 0).trans (w391383 1 0 2))
  have w718332 : t 1 2 1 = t 1 1 2 := (w751768 1 2 1)
  have w895369 : t 2 0 0 = t 0 0 2 := ((w391383 2 0 0).trans (w751768 0 2 0))
  have w914171 : t 2 0 1 = t 0 1 2 := ((w391383 2 0 1).trans (w751768 0 2 1))
  have w769584 : t 2 0 2 = t 0 2 2 := (w391383 2 0 2)
  have w019053 : t 2 1 0 = t 0 1 2 := (((w391383 2 1 0).trans (w751768 1 2 0)).trans (w391383 1 0 2))
  have w944123 : t 2 1 1 = t 1 1 2 := ((w391383 2 1 1).trans (w751768 1 2 1))
  have w886744 : t 2 1 2 = t 1 2 2 := (w391383 2 1 2)
  have w074720 : t 2 2 0 = t 0 2 2 := ((w751768 2 2 0).trans (w391383 2 0 2))
  have w002554 : t 2 2 1 = t 1 2 2 := ((w751768 2 2 1).trans (w391383 2 1 2))
  refine ⟨t, fun y => ?_, fun v y => ?_⟩
  · rw [w731638]
    simp only [Fin.sum_univ_three, w296102, w761443, w674828, w058858, w193296, w218993, w260827, w754874, w718332, w895369, w914171, w769584, w019053, w944123, w886744, w074720, w002554]
    unfold w103645; ring
  · have : eval y (w455305 v q) = ∑ i : Fin 3, v i * eval y (pderiv i q) := by
      simp [w455305, map_sum]
    rw [this]
    simp only [g2, Fin.sum_univ_three, w296102, w761443, w674828, w058858, w193296, w218993, w260827, w754874, w718332, w895369, w914171, w769584, w019053, w944123, w886744, w074720, w002554]
    unfold w103645; ring

theorem w793986 (n S R yi w465623 bi : κ) (h : n ≠ 0) (e : yi * n = S * w465623 + R * bi) :
    yi = S / n * w465623 + R / n * bi := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
  exact e

theorem w330144 (a b y : Fin 3 → κ) (hab : crossProduct a b ≠ 0)
    (hy : crossProduct a b ⬝ᵥ y = 0) : ∃ s r : κ, y = s • a + r • b := by
  rw [cross_apply] at hab hy
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hy
  have w713276 : a 1 * b 2 - a 2 * b 1 ≠ 0 ∨ a 2 * b 0 - a 0 * b 2 ≠ 0 ∨ a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hab
    ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2]
  rcases w713276 with h | h | h
  · have h0 := w793986 (a 1 * b 2 - a 2 * b 1) (y 1 * b 2 - y 2 * b 1) (a 1 * y 2 - a 2 * y 1) (y 0) (a 0) (b 0) h
      (by linear_combination hy)
    have h1 := w793986 (a 1 * b 2 - a 2 * b 1) (y 1 * b 2 - y 2 * b 1) (a 1 * y 2 - a 2 * y 1) (y 1) (a 1) (b 1) h
      (by ring)
    have h2 := w793986 (a 1 * b 2 - a 2 * b 1) (y 1 * b 2 - y 2 * b 1) (a 1 * y 2 - a 2 * y 1) (y 2) (a 2) (b 2) h
      (by ring)
    refine ⟨(y 1 * b 2 - y 2 * b 1) / (a 1 * b 2 - a 2 * b 1), (a 1 * y 2 - a 2 * y 1) / (a 1 * b 2 - a 2 * b 1), ?_⟩
    ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      first | exact h0 | exact h1 | exact h2
  · have h0 := w793986 (a 2 * b 0 - a 0 * b 2) (y 2 * b 0 - y 0 * b 2) (a 2 * y 0 - a 0 * y 2) (y 0) (a 0) (b 0) h
      (by ring)
    have h1 := w793986 (a 2 * b 0 - a 0 * b 2) (y 2 * b 0 - y 0 * b 2) (a 2 * y 0 - a 0 * y 2) (y 1) (a 1) (b 1) h
      (by linear_combination hy)
    have h2 := w793986 (a 2 * b 0 - a 0 * b 2) (y 2 * b 0 - y 0 * b 2) (a 2 * y 0 - a 0 * y 2) (y 2) (a 2) (b 2) h
      (by ring)
    refine ⟨(y 2 * b 0 - y 0 * b 2) / (a 2 * b 0 - a 0 * b 2), (a 2 * y 0 - a 0 * y 2) / (a 2 * b 0 - a 0 * b 2), ?_⟩
    ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      first | exact h0 | exact h1 | exact h2
  · have h0 := w793986 (a 0 * b 1 - a 1 * b 0) (y 0 * b 1 - y 1 * b 0) (a 0 * y 1 - a 1 * y 0) (y 0) (a 0) (b 0) h
      (by ring)
    have h1 := w793986 (a 0 * b 1 - a 1 * b 0) (y 0 * b 1 - y 1 * b 0) (a 0 * y 1 - a 1 * y 0) (y 1) (a 1) (b 1) h
      (by ring)
    have h2 := w793986 (a 0 * b 1 - a 1 * b 0) (y 0 * b 1 - y 1 * b 0) (a 0 * y 1 - a 1 * y 0) (y 2) (a 2) (b 2) h
      (by linear_combination hy)
    refine ⟨(y 0 * b 1 - y 1 * b 0) / (a 0 * b 1 - a 1 * b 0), (a 0 * y 1 - a 1 * y 0) / (a 0 * b 1 - a 1 * b 0), ?_⟩
    ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      first | exact h0 | exact h1 | exact h2

theorem w485675 (t : Fin 3 → Fin 3 → Fin 3 → κ) (c : κ) (y z : Fin 3 → κ) :
    w103645 t (c • y) (c • y) z = c ^ 2 * w103645 t y y z := by
  unfold w103645; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem w909700 (t : Fin 3 → Fin 3 → Fin 3 → κ) (c : κ) (y z : Fin 3 → κ) :
    w103645 t y y (c • z) = c * w103645 t y y z := by
  unfold w103645; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem w785438 (t : Fin 3 → Fin 3 → Fin 3 → κ) (y u : Fin 3 → κ) :
    w103645 t y y u = u 0 * w103645 t y y ![1, 0, 0] + u 1 * w103645 t y y ![0, 1, 0]
      + u 2 * w103645 t y y ![0, 0, 1] := by
  simp [w103645]; ring

theorem w010468 (t : Fin 3 → Fin 3 → Fin 3 → κ) (y : Fin 3 → κ) (x : κ) :
    w103645 t y y ![1, x, x ^ 2] = w103645 t y y ![1, 0, 0] + w103645 t y y ![0, 1, 0] * x
      + w103645 t y y ![0, 0, 1] * x ^ 2 := by
  simp [w103645]; ring

theorem w200397 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) (s r : κ) :
    w103645 t (s • a + r • b) (s • a + r • b) (s • a + r • b) =
      s ^ 3 * w103645 t a a a + s ^ 2 * r * (3 * w103645 t a a b)
        + s * r ^ 2 * (3 * w103645 t a b b) + r ^ 3 * w103645 t b b b := by
  unfold w103645; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

noncomputable def w178389 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) :
    Polynomial κ :=
  Polynomial.C (w103645 t a a a) * Polynomial.X ^ 3
    + Polynomial.C (3 * w103645 t a a b) * Polynomial.X ^ 2
    + Polynomial.C (3 * w103645 t a b b) * Polynomial.X + Polynomial.C (w103645 t b b b)

noncomputable def w330008 (t : Fin 3 → Fin 3 → Fin 3 → κ) (y : Fin 3 → κ) :
    Polynomial κ :=
  Polynomial.C (w103645 t y y ![1, 0, 0]) + Polynomial.C (w103645 t y y ![0, 1, 0]) * Polynomial.X
    + Polynomial.C (w103645 t y y ![0, 0, 1]) * Polynomial.X ^ 2

theorem w415488 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) (x : κ) :
    Polynomial.eval x (w178389 t a b) =
      w103645 t (x • a + (1 : κ) • b) (x • a + (1 : κ) • b) (x • a + (1 : κ) • b) := by
  rw [w200397]
  simp only [w178389, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  ring

theorem w495954 (t : Fin 3 → Fin 3 → Fin 3 → κ) (y : Fin 3 → κ) (x : κ) :
    Polynomial.eval x (w330008 t y) = w103645 t y y ![1, x, x ^ 2] := by
  rw [w010468]
  simp only [w330008, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]

theorem w681919 (t : Fin 3 → Fin 3 → Fin 3 → κ) (y u : Fin 3 → κ)
    (hu : w103645 t y y u ≠ 0) : w330008 t y ≠ 0 := by
  intro h0
  apply hu
  have e0 := w495954 t y 0
  have e1 := w495954 t y 1
  have e2 := w495954 t y (-1)
  rw [h0, Polynomial.eval_zero, w010468] at e0 e1 e2
  rw [w785438]
  have w918091 : w103645 t y y ![1, 0, 0] = 0 := by linear_combination -e0
  have w860464 : w103645 t y y ![0, 1, 0] = 0 := by linear_combination (-1/2 : κ) * e1 + (1/2 : κ) * e2
  have h2' : w103645 t y y ![0, 0, 1] = 0 := by
    linear_combination (-1/2 : κ) * e1 + (-1/2 : κ) * e2 + e0
  rw [w918091, w860464, h2']; ring

theorem w359125 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) (hab : crossProduct a b ≠ 0)
    (w618899 : ∃ s r : κ, w103645 t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0)
    (w387345 : ∀ s r : κ, s • a + r • b ≠ 0 →
      w103645 t (s • a + r • b) (s • a + r • b) (s • a + r • b) = 0 →
      ∃ u, w103645 t (s • a + r • b) (s • a + r • b) u ≠ 0) :
    ∃ w : Fin 3 → κ, ∀ s r : κ,
      w103645 t (s • a + r • b) (s • a + r • b) (s • a + r • b) = 0 →
      w103645 t (s • a + r • b) (s • a + r • b) w = 0 → s • a + r • b = 0 := by
  classical
  have hf : w178389 t a b ≠ 0 := by
    intro h0
    obtain ⟨s, r, hsr⟩ := w618899
    apply hsr
    have e0 := w415488 t a b 0
    have e1 := w415488 t a b 1
    have e2 := w415488 t a b (-1)
    have w694113 := w415488 t a b 2
    rw [h0, Polynomial.eval_zero, w200397] at e0 e1 e2 w694113
    have hc0 : w103645 t b b b = 0 := by linear_combination -e0
    have w009678 : 3 * w103645 t a a b = 0 := by
      linear_combination (-1/2 : κ) * e1 + (-1/2 : κ) * e2 + e0
    have hc3 : w103645 t a a a = 0 := by
      linear_combination (-1/6 : κ) * w694113 + (1/2 : κ) * e1 + (1/6 : κ) * e2 + (-1/2 : κ) * e0
    have hc1 : 3 * w103645 t a b b = 0 := by
      linear_combination (-1/2 : κ) * e1 + (1/2 : κ) * e2 - hc3
    rw [w200397]
    linear_combination s ^ 3 * hc3 + s ^ 2 * r * w009678 + s * r ^ 2 * hc1 + r ^ 3 * hc0
  let w223984 : Fin 3 → κ := (1 : κ) • a + (0 : κ) • b
  let S : Finset κ := ((w178389 t a b).roots.toFinset.biUnion
      fun σ => (w330008 t (σ • a + (1 : κ) • b)).roots.toFinset) ∪
    (w330008 t w223984).roots.toFinset
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset S
  refine ⟨![1, x, x ^ 2], ?_⟩
  intro s r hF hT
  by_contra hy
  by_cases hr : r = 0
  · subst hr
    have hy1 : s • a + (0 : κ) • b = s • w223984 := by ext i; simp [w223984]
    rw [hy1] at hF hT hy
    have hs : s ≠ 0 := by rintro rfl; exact hy (zero_smul _ _)
    have w356285 : w223984 ≠ 0 := by rintro h; exact hy (by rw [h, smul_zero])
    rw [w485675, w909700] at hF
    rw [w485675] at hT
    have w203289 : w103645 t w223984 w223984 w223984 = 0 := by
      rcases mul_eq_zero.1 hF with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hs
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hs
        · exact h'
    have w857782 : w103645 t w223984 w223984 ![1, x, x ^ 2] = 0 := by
      rcases mul_eq_zero.1 hT with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hs
      · exact h
    obtain ⟨u, hu⟩ := w387345 1 0 w356285 w203289
    have hg := w681919 t w223984 u hu
    apply hx
    refine Finset.mem_union_right _ ?_
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot, w495954]
    exact w857782
  · set σ := s / r
    have hy2 : s • a + r • b = r • (σ • a + (1 : κ) • b) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, σ]; field_simp
    rw [hy2] at hF hT hy
    have w519434 : σ • a + (1 : κ) • b ≠ 0 := by rintro h; exact hy (by rw [h, smul_zero])
    rw [w485675, w909700] at hF
    rw [w485675] at hT
    have w203289 : w103645 t (σ • a + (1 : κ) • b) (σ • a + (1 : κ) • b) (σ • a + (1 : κ) • b) = 0 := by
      rcases mul_eq_zero.1 hF with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hr
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hr
        · exact h'
    have w857782 : w103645 t (σ • a + (1 : κ) • b) (σ • a + (1 : κ) • b) ![1, x, x ^ 2] = 0 := by
      rcases mul_eq_zero.1 hT with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hr
      · exact h
    obtain ⟨u, hu⟩ := w387345 σ 1 w519434 w203289
    have hg := w681919 t _ u hu
    apply hx
    refine Finset.mem_union_left _ ?_
    rw [Finset.mem_biUnion]
    refine ⟨σ, ?_, ?_⟩
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot, w415488]
      exact w203289
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot, w495954]
      exact w857782

noncomputable def w711712 (R : Type) [CommRing R] (t : Fin 3 → Fin 3 → Fin 3 → R)
    (a b c : Fin 3 → R) : R :=
  t 0 0 0 * (a 0 * b 0 * c 0) + t 1 1 1 * (a 1 * b 1 * c 1) + t 2 2 2 * (a 2 * b 2 * c 2)
  + t 0 0 1 * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0)
  + t 0 0 2 * (a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0)
  + t 0 1 1 * (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0)
  + t 0 2 2 * (a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0)
  + t 1 1 2 * (a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1)
  + t 1 2 2 * (a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1)
  + t 0 1 2 * (a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0
      + a 2 * b 0 * c 1 + a 2 * b 1 * c 0)

theorem w059124 (R S : Type) [CommRing R] [CommRing S] (f : R →+* S)
    (t : Fin 3 → Fin 3 → Fin 3 → R) (a b c : Fin 3 → R) :
    f (w711712 R t a b c) = w711712 S (fun i j k => f (t i j k))
      (fun i => f (a i)) (fun i => f (b i)) (fun i => f (c i)) := by
  unfold w711712
  simp only [map_add, map_mul]

theorem w439891 (t : Fin 3 → Fin 3 → Fin 3 → κ) (v x y : Fin 3 → κ) :
    ∑ j, w103645 t (fun i => if i = j then 1 else 0) x y * v j = w103645 t v x y := by
  simp only [w103645, Fin.sum_univ_three]
  simp
  ring

noncomputable def w103291 (t : Fin 3 → Fin 3 → Fin 3 → κ) (b : Fin 3 → κ) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) κ) :=
  Matrix.of ![fun j => w711712 _ (fun i k l => C (t i k l))
      (fun i => if i = j then 1 else 0) (fun i => X i) (fun i => X i),
    fun j => w711712 _ (fun i k l => C (t i k l))
      (fun i => if i = j then 1 else 0) (fun i => X i) (fun i => C (b i)),
    fun j => w711712 _ (fun i k l => C (t i k l))
      (fun i => if i = j then 1 else 0) (fun i => C (b i)) (fun i => C (b i))]

theorem w540806 (t : Fin 3 → Fin 3 → Fin 3 → κ) (b a : Fin 3 → κ) :
    (eval a).mapMatrix (w103291 t b) = Matrix.of ![
      fun j => w103645 t (fun i => if i = j then 1 else 0) a a,
      fun j => w103645 t (fun i => if i = j then 1 else 0) a b,
      fun j => w103645 t (fun i => if i = j then 1 else 0) b b] := by
  ext r j
  fin_cases r <;>
  · simp only [w103291, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      w059124, eval_C, eval_X, apply_ite, map_one, map_zero, Fin.reduceFinMk,
      Matrix.cons_val, Fin.isValue]
    rfl

theorem w319147 (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hz : ∀ A : w704041 κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0) :
    ∃ v a b : Fin 3 → κ, v ≠ 0 ∧ crossProduct a b ≠ 0 ∧
      ∀ s r : κ, w103645 t v (s • a + r • b) (s • a + r • b) = 0 := by
  let b : Fin 3 → κ := fun i => if i = 0 then 1 else 0
  have w055743 : b ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [b] at this
  have h0 : eval 0 (w103291 t b).det = 0 := by
    rw [RingHom.map_det, w540806]
    apply Matrix.det_eq_zero_of_row_eq_zero 0
    intro j
    simp [w103645]
  obtain ⟨a, ha0, hna, hA⟩ := hz _ h0 b w055743
  rw [RingHom.map_det, w540806] at hA
  obtain ⟨v, w961853, w573381⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hA
  have h1 : w103645 t v a a = 0 := by
    have := congrFun w573381 0
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero, Pi.zero_apply] at this
    rwa [w439891] at this
  have h2 : w103645 t v a b = 0 := by
    have := congrFun w573381 1
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.zero_apply] at this
    rwa [w439891] at this
  have h3 : w103645 t v b b = 0 := by
    have := congrFun w573381 2
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val, Pi.zero_apply] at this
    rwa [w439891] at this
  have w008899 : a 0 = 0 := by
    simpa [b, dotProduct, Fin.sum_univ_three] using hna
  refine ⟨v, a, b, w961853, ?_, ?_⟩
  · intro h
    apply ha0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    simp [cross_apply, b] at e1 e2
    funext i
    fin_cases i
    · simpa using w008899
    · simpa using e2
    · simpa using e1
  · intro s r
    unfold w103645 at h1 h2 h3 ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination s ^ 2 * h1 + 2 * s * r * h2 + r ^ 2 * h3

theorem w942662 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) :
    w103645 t a b c = w103645 t b a c := by
  unfold w103645; ring

theorem w019200 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) :
    w103645 t a b c = w103645 t a c b := by
  unfold w103645; ring

theorem w353916 (t : Fin 3 → Fin 3 → Fin 3 → κ) (x y : Fin 3 → κ) (s r : κ) :
    w103645 t (s • x + r • y) (s • x + r • y) (s • x + r • y) =
      s ^ 3 * w103645 t x x x + 3 * s ^ 2 * r * w103645 t x x y
        + 3 * s * r ^ 2 * w103645 t y y x + r ^ 3 * w103645 t y y y := by
  unfold w103645; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem w876619 (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (w618899 : ∀ a b : Fin 3 → κ, crossProduct a b ≠ 0 →
      ∃ s r : κ, w103645 t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0)
    (p y : Fin 3 → κ) (hp : ∀ u, w103645 t p p u = 0) (hy : ∀ u, w103645 t y y u = 0) :
    crossProduct y p = 0 := by
  by_contra h
  obtain ⟨s, r, w713276⟩ := w618899 y p h
  apply w713276
  rw [w353916, hy, hy, hp, hp]
  ring

noncomputable def w779017 (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (a b c : Fin 3 → MvPolynomial (Fin 3) κ) : MvPolynomial (Fin 3) κ :=
  C (t 0 0 0) * (a 0 * b 0 * c 0) + C (t 1 1 1) * (a 1 * b 1 * c 1) + C (t 2 2 2) * (a 2 * b 2 * c 2)
  + C (t 0 0 1) * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0)
  + C (t 0 0 2) * (a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0)
  + C (t 0 1 1) * (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0)
  + C (t 0 2 2) * (a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0)
  + C (t 1 1 2) * (a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1)
  + C (t 1 2 2) * (a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1)
  + C (t 0 1 2) * (a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0
      + a 2 * b 0 * c 1 + a 2 * b 1 * c 0)

theorem w441415 (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (a b c : Fin 3 → MvPolynomial (Fin 3) κ) (y : Fin 3 → κ) :
    eval y (w779017 t a b c) =
      w103645 t (fun i => eval y (a i)) (fun i => eval y (b i)) (fun i => eval y (c i)) := by
  unfold w779017 w103645
  simp only [map_add, map_mul, eval_C]

theorem w865605 (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hz : ∀ A : w704041 κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0)
    (c : Fin 3 → κ) (n : Fin 3 → κ) (hn : n ≠ 0) (w069397 : Bool) :
    ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧
      (if w069397 then w103645 t y y y else w103645 t c y y) = 0 := by
  have hA := hz (w779017 t (if w069397 then (fun i => X i) else (fun i => C (c i)))
    (fun i => X i) (fun i => X i)) ?_ n hn
  · obtain ⟨y, hy0, hny, hy⟩ := hA
    refine ⟨y, hy0, hny, ?_⟩
    rw [w441415] at hy
    cases w069397 <;> simpa using hy
  · rw [w441415]
    unfold w103645
    cases w069397 <;> simp

noncomputable def w208098 (e1 e2 p x : Fin 3 → κ) : Fin 3 → κ :=
  x 0 • e1 + x 1 • e2 + x 2 • p

theorem w747025 (t : Fin 3 → Fin 3 → Fin 3 → κ) (e1 e2 p x y z : Fin 3 → κ) :
    w103645 t (w208098 e1 e2 p x) (w208098 e1 e2 p y)
      (w208098 e1 e2 p z) =
    w103645 (fun i j k => w103645 t (![e1, e2, p] i) (![e1, e2, p] j) (![e1, e2, p] k)) x y z := by
  unfold w103645 w208098
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem w729785 (e1 e2 p x y : Fin 3 → κ) (s r : κ) :
    w208098 e1 e2 p (s • x + r • y) =
      s • w208098 e1 e2 p x + r • w208098 e1 e2 p y := by
  unfold w208098
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem w445013 (e1 e2 p : Fin 3 → κ) (hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0)
    (y : Fin 3 → κ) : ∃ x, y = w208098 e1 e2 p x := by
  refine ⟨![y ⬝ᵥ crossProduct e2 p / (crossProduct e1 e2 ⬝ᵥ p),
    y ⬝ᵥ crossProduct p e1 / (crossProduct e1 e2 ⬝ᵥ p),
    y ⬝ᵥ crossProduct e1 e2 / (crossProduct e1 e2 ⬝ᵥ p)], ?_⟩
  have key : ∀ i, (y ⬝ᵥ crossProduct e2 p) * e1 i + (y ⬝ᵥ crossProduct p e1) * e2 i
      + (y ⬝ᵥ crossProduct e1 e2) * p i = y i * (crossProduct e1 e2 ⬝ᵥ p) := by
    intro i; fin_cases i <;>
    · simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue]
      ring
  unfold w208098
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hk := key i
  generalize crossProduct e1 e2 ⬝ᵥ p = D at hD hk ⊢
  field_simp
  first
  | linear_combination hk
  | linear_combination (-2) * hk
  | linear_combination 2 * hk
  | linear_combination (-1) * hk

theorem w355556 (e1 e2 p x : Fin 3 → κ) (hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0)
    (hx : w208098 e1 e2 p x = 0) : x = 0 := by
  have h0 : w208098 e1 e2 p x ⬝ᵥ crossProduct e2 p = x 0 * (crossProduct e1 e2 ⬝ᵥ p) := by
    unfold w208098; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have h1 : w208098 e1 e2 p x ⬝ᵥ crossProduct p e1 = x 1 * (crossProduct e1 e2 ⬝ᵥ p) := by
    unfold w208098; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have h2 : w208098 e1 e2 p x ⬝ᵥ crossProduct e1 e2 = x 2 * (crossProduct e1 e2 ⬝ᵥ p) := by
    unfold w208098; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  rw [hx, zero_dotProduct] at h0 h1 h2
  ext i; fin_cases i
  · exact (mul_eq_zero.mp h0.symm).resolve_right hD
  · exact (mul_eq_zero.mp h1.symm).resolve_right hD
  · exact (mul_eq_zero.mp h2.symm).resolve_right hD

theorem w652945 (e1 e2 p x y : Fin 3 → κ) (hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0)
    (h : crossProduct (w208098 e1 e2 p x) (w208098 e1 e2 p y) = 0) :
    crossProduct x y = 0 := by
  have key : ∀ w : Fin 3 → κ, crossProduct (w208098 e1 e2 p x)
      (w208098 e1 e2 p y) ⬝ᵥ w208098 e1 e2 p w =
      (crossProduct x y ⬝ᵥ w) * (crossProduct e1 e2 ⬝ᵥ p) := by
    intro w
    unfold w208098; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  rw [h] at key
  have w475049 : ∀ w : Fin 3 → κ, crossProduct x y ⬝ᵥ w = 0 := fun w =>
    (mul_eq_zero.mp (by rw [← key w, zero_dotProduct])).resolve_right hD
  ext i
  have := w475049 (Pi.single i 1)
  simpa [dotProduct_single] using this

theorem w920317 (t : Fin 3 → Fin 3 → Fin 3 → κ) (w196514 : t 0 0 2 = 0) (w504559 : t 0 2 2 = 0)
    (w191841 : t 1 2 2 = 0) (w866190 : t 2 2 2 = 0) (α β γ lam mu : κ)
    (w926895 : α * t 0 0 0 + β * t 0 0 1 + 2 * lam * β * t 0 1 2 = 0)
    (E2 : α * t 0 0 1 + β * t 0 1 1 + γ * t 0 1 2 + mu * β * t 0 1 2 + lam * (α * t 0 1 2 + β * t 1 1 2) = 0)
    (w209888 : α * t 0 1 1 + β * t 1 1 1 + γ * t 1 1 2 + 2 * mu * (α * t 0 1 2 + β * t 1 1 2) = 0)
    (s r : κ) :
    w103645 t ![α, β, γ] (s • ![1, 0, lam] + r • ![0, 1, mu]) (s • ![1, 0, lam] + r • ![0, 1, mu]) = 0 := by
  unfold w103645
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, w196514, w504559, w191841, w866190]
  linear_combination s ^ 2 * w926895 + 2 * s * r * E2 + r ^ 2 * w209888

theorem w128096 (t : Fin 3 → Fin 3 → Fin 3 → κ) (hd : t 0 0 0 ≠ 0)
    (hBC : t 0 1 2 ≠ 0 ∨ t 1 1 2 ≠ 0) :
    ∃ α β γ lam mu : κ, (α ≠ 0 ∨ β ≠ 0) ∧
      α * t 0 0 0 + β * t 0 0 1 + 2 * lam * β * t 0 1 2 = 0 ∧
      α * t 0 0 1 + β * t 0 1 1 + γ * t 0 1 2 + mu * β * t 0 1 2 + lam * (α * t 0 1 2 + β * t 1 1 2) = 0 ∧
      α * t 0 1 1 + β * t 1 1 1 + γ * t 1 1 2 + 2 * mu * (α * t 0 1 2 + β * t 1 1 2) = 0 := by
  by_cases hB : t 0 1 2 = 0
  · have hC : t 1 1 2 ≠ 0 := hBC.resolve_left (fun h => h hB)
    refine ⟨-t 0 0 1, t 0 0 0, -((-t 0 0 1) * t 0 1 1 + t 0 0 0 * t 1 1 1) / t 1 1 2,
      -((-t 0 0 1) * t 0 0 1 + t 0 0 0 * t 0 1 1) / (t 0 0 0 * t 1 1 2), 0, Or.inr hd, ?_, ?_, ?_⟩
    · rw [hB]; ring
    · rw [hB]; field_simp; ring
    · rw [hB]; field_simp; ring
  · set B := t 0 1 2 with w332491
    set C := t 1 1 2 with w517777
    set α : κ := (1 - C) / (2 * B) with hα
    have w962674 : 2 * α * B + C = 1 := by rw [hα]; field_simp; ring
    set lam : κ := -(α * t 0 0 0 + t 0 0 1) / (2 * B) with w605702
    set r2 : κ := -(α * t 0 0 1 + t 0 1 1 + lam * (α * B + C)) with w367731
    set w080042 : κ := -(α * t 0 1 1 + t 1 1 1) with w347094
    set mu : κ := w080042 - C * r2 / B with w952903
    refine ⟨α, 1, r2 / B - mu, lam, mu, Or.inr one_ne_zero, ?_, ?_, ?_⟩
    · rw [w605702]; field_simp; ring
    · have : (r2 / B - mu) * B + mu * B = r2 := by field_simp; ring
      linear_combination this + w367731
    · have : (r2 / B - mu) * C + mu * (2 * α * B + 2 * C) = w080042 := by
        rw [show 2 * α * B + 2 * C = 1 + C by linear_combination w962674, w952903]; field_simp; ring
      linear_combination this + w347094

theorem w486581 (t : Fin 3 → Fin 3 → Fin 3 → κ) (w196514 : t 0 0 2 = 0) (w504559 : t 0 2 2 = 0)
    (w191841 : t 1 2 2 = 0) (w866190 : t 2 2 2 = 0) (hB : t 0 1 2 = 0) (hC : t 1 1 2 = 0)
    (x : Fin 3 → κ) (s r : κ) :
    w103645 t (s • ![x 0, x 1, 0] + r • ![0, 0, 1]) (s • ![x 0, x 1, 0] + r • ![0, 0, 1])
      (s • ![x 0, x 1, 0] + r • ![0, 0, 1]) = s ^ 3 * w103645 t x x x := by
  unfold w103645
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, w196514, w504559, w191841, w866190, hB, hC]
  ring
theorem w628746 (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hz : ∀ A : w704041 κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0)
    (w618899 : ∀ a b : Fin 3 → κ, crossProduct a b ≠ 0 →
      ∃ s r : κ, w103645 t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0)
    (p : Fin 3 → κ) (hp0 : p ≠ 0) (hp : ∀ u, w103645 t p p u = 0) :
    ∃ v a b : Fin 3 → κ, v ≠ 0 ∧ crossProduct a b ≠ 0 ∧
      (∀ s r : κ, w103645 t v (s • a + r • b) (s • a + r • b) = 0) ∧
      ∀ s r : κ, s • a + r • b ≠ 0 → crossProduct (s • a + r • b) p ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
    by_contra h
    push Not at h
    exact hp0 (funext h)
  have w143865 : (Pi.single j 1 : Fin 3 → κ) ≠ 0 := by
    intro h; have := congrFun h j; simp at this
  have hnp : (Pi.single j 1 : Fin 3 → κ) ⬝ᵥ p ≠ 0 := by
    rw [single_dotProduct]; simpa using hj
  obtain ⟨e1, w500233, hne1, hQ⟩ := w865605 t hz p (Pi.single j 1) w143865 false
  simp only [Bool.false_eq_true, ite_false] at hQ
  have w168253 : crossProduct e1 p ≠ 0 := by
    intro h
    have key : ((Pi.single j 1 : Fin 3 → κ) ⬝ᵥ p) • e1 = ((Pi.single j 1 : Fin 3 → κ) ⬝ᵥ e1) • p
        + crossProduct (Pi.single j 1) (crossProduct e1 p) := by
      ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
    rw [h, hne1, zero_smul, zero_add, map_zero] at key
    exact w500233 ((smul_eq_zero.mp key).resolve_left hnp)
  obtain ⟨k, hk⟩ : ∃ k, crossProduct e1 p k ≠ 0 := by
    by_contra h
    push Not at h
    exact w168253 (funext h)
  set e2 : Fin 3 → κ := Pi.single k 1 with w441559
  have hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0 := by
    have w504903 : ∀ u, crossProduct e1 u ⬝ᵥ p = -(crossProduct e1 p ⬝ᵥ u) := by
      intro u; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
    rw [w504903, w441559, dotProduct_single, mul_one, neg_ne_zero]
    exact hk
  set t' : Fin 3 → Fin 3 → Fin 3 → κ :=
    fun i j k => w103645 t (![e1, e2, p] i) (![e1, e2, p] j) (![e1, e2, p] k) with ht'
  have w879032 : ∀ x y z, w103645 t (w208098 e1 e2 p x) (w208098 e1 e2 p y)
      (w208098 e1 e2 p z) = w103645 t' x y z :=
    fun x y z => w747025 t e1 e2 p x y z
  have w196514 : t' 0 0 2 = 0 := by
    simp only [ht', Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [w019200, w942662, w019200]; exact hQ
  have w504559 : t' 0 2 2 = 0 := by
    simp only [ht', Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [w942662, w019200]; exact hp e1
  have w191841 : t' 1 2 2 = 0 := by
    simp only [ht', Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [w942662, w019200]; exact hp e2
  have w866190 : t' 2 2 2 = 0 := by
    simp only [ht', Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact hp p
  clear_value t'
  have w294678 : ∀ x y : Fin 3 → κ, crossProduct x y ≠ 0 →
      ∃ s r : κ, w103645 t' (s • x + r • y) (s • x + r • y) (s • x + r • y) ≠ 0 := by
    intro x y hxy
    obtain ⟨s, r, hsr⟩ := w618899 (w208098 e1 e2 p x) (w208098 e1 e2 p y)
      (fun h => hxy (w652945 e1 e2 p x y hD h))
    refine ⟨s, r, ?_⟩
    rw [← w879032, w729785]
    exact hsr
  have hd : t' 0 0 0 ≠ 0 := by
    intro h0
    have hc : crossProduct (![1, 0, 0] : Fin 3 → κ) ![0, 0, 1] ≠ 0 := by
      intro h; have := congrFun h 1; simp [cross_apply] at this
    obtain ⟨s, r, hsr⟩ := w294678 _ _ hc
    apply hsr
    unfold w103645
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, w196514, w504559, w191841, w866190, h0]
    ring
  have hBC : t' 0 1 2 ≠ 0 ∨ t' 1 1 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hB, hC⟩ := hcon
    obtain ⟨u, hu0, w247376, w594631⟩ := w865605 t hz p (Pi.single j 1) w143865 true
    simp only [ite_true] at w594631
    obtain ⟨x, rfl⟩ := w445013 e1 e2 p hD u
    rw [w879032] at w594631
    have w721737 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hx
      push Not at hx
      apply hu0
      have hu : w208098 e1 e2 p x = x 2 • p := by
        unfold w208098; rw [hx.1, hx.2]; simp
      rw [hu] at w247376 ⊢
      rw [dotProduct_smul, smul_eq_mul] at w247376
      rw [(mul_eq_zero.mp w247376).resolve_right hnp, zero_smul]
    have hc : crossProduct (![x 0, x 1, 0] : Fin 3 → κ) ![0, 0, 1] ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [cross_apply] at h0 h1
      rcases w721737 with h' | h'
      · exact h' h1
      · exact h' h0
    obtain ⟨s, r, hsr⟩ := w294678 _ _ hc
    apply hsr
    rw [w486581 t' w196514 w504559 w191841 w866190 hB hC x s r, w594631, mul_zero]
  obtain ⟨α, β, γ, lam, mu, hαβ, w926895, E2, w209888⟩ := w128096 t' hd hBC
  have hp3 : p = w208098 e1 e2 p ![0, 0, 1] := by
    unfold w208098; simp
  refine ⟨w208098 e1 e2 p ![α, β, γ], w208098 e1 e2 p ![1, 0, lam],
    w208098 e1 e2 p ![0, 1, mu], ?_, ?_, ?_, ?_⟩
  · intro h
    have := w355556 e1 e2 p _ hD h
    rcases hαβ with h' | h'
    · exact h' (by simpa using congrFun this 0)
    · exact h' (by simpa using congrFun this 1)
  · intro h
    have := congrFun (w652945 e1 e2 p _ _ hD h) 2
    simp [cross_apply] at this
  · intro s r
    rw [← w729785, w879032]
    exact w920317 t' w196514 w504559 w191841 w866190 α β γ lam mu w926895 E2 w209888 s r
  · intro s r w713276 h
    apply w713276
    rw [← w729785] at h ⊢
    have h' : crossProduct (w208098 e1 e2 p (s • ![1, 0, lam] + r • ![0, 1, mu]))
        (w208098 e1 e2 p ![0, 0, 1]) = 0 := by rw [← hp3]; exact h
    have hc := w652945 e1 e2 p _ _ hD h'
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [cross_apply] at h0 h1
    simp [h0, h1, w208098]

theorem w678688 (n y : Fin 3 → κ) : eval y (v957874 n) = n ⬝ᵥ y := by
  simp [v957874, dotProduct, map_sum]

theorem w509862 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) :
    w103645 t a b c = w103645 t c a b := by
  unfold w103645; ring

theorem w010069 (n : Fin 3 → κ) : (v957874 n).IsHomogeneous 1 := by
  unfold v957874
  apply IsHomogeneous.sum
  intro i _
  simpa using (isHomogeneous_X κ i).C_mul (n i)

theorem w035663 (hL : w193504 κ) (q : w704041 κ 2) (hq : Prime q) (hh : q.IsHomogeneous 3)
    (a b : Fin 3 → κ) (hab : crossProduct a b ≠ 0) : ∃ s r : κ, eval (s • a + r • b) q ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have w157548 : v957874 (crossProduct a b) ∣ q := ((hL.2 _ hab).2 q).2 a b rfl hcon
  have w159769 : Prime (v957874 (crossProduct a b)) := (hL.2 _ hab).1
  have w979145 := w159769.associated_of_dvd hq w157548
  obtain ⟨r, hr⟩ := w979145.symm.dvd
  have w308160 : v957874 (crossProduct a b) ≠ 0 := w159769.ne_zero
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
    exact w308160 hr
  have h1 : (v957874 (crossProduct a b)).totalDegree = 1 := (w010069 _).totalDegree w308160
  have h3 : q.totalDegree = 3 := hh.totalDegree hq.ne_zero
  have := congrArg MvPolynomial.totalDegree hr
  rw [totalDegree_mul_of_isDomain hq.ne_zero hr0, h1, h3] at this
  omega

theorem w827828 : w170719 κ := by
  intro hL q hq hhom
  obtain ⟨t, hF, hP⟩ := w032272 q hhom
  have hz : ∀ A : w704041 κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0 := by
    intro A hA n hn
    obtain ⟨y, hy0, hy1, hy2⟩ := ((hL.2 n hn).2 A).1 hA
    exact ⟨y, hy0, by rwa [w678688] at hy1, hy2⟩
  have w618899 : ∀ a b : Fin 3 → κ, crossProduct a b ≠ 0 →
      ∃ s r : κ, w103645 t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0 := by
    intro a b hab
    obtain ⟨s, r, h⟩ := w035663 hL q hq hhom a b hab
    refine ⟨s, r, fun h0 => h ?_⟩
    rw [hF, h0, zero_div]
  have key : ∃ v a b : Fin 3 → κ, v ≠ 0 ∧ crossProduct a b ≠ 0 ∧
      (∀ s r : κ, w103645 t v (s • a + r • b) (s • a + r • b) = 0) ∧
      ∀ s r : κ, s • a + r • b ≠ 0 →
        w103645 t (s • a + r • b) (s • a + r • b) (s • a + r • b) = 0 →
        ∃ u, w103645 t (s • a + r • b) (s • a + r • b) u ≠ 0 := by
    by_cases hs : ∃ p : Fin 3 → κ, p ≠ 0 ∧ ∀ u, w103645 t p p u = 0
    · obtain ⟨p, hp0, hp⟩ := hs
      obtain ⟨v, a, b, w573381, hab, hva, w779270⟩ := w628746 t hz w618899 p hp0 hp
      refine ⟨v, a, b, w573381, hab, hva, fun s r w713276 _ => ?_⟩
      by_contra h
      push Not at h
      exact w779270 s r w713276 (w876619 t w618899 p _ hp h)
    · push Not at hs
      obtain ⟨v, a, b, w573381, hab, hva⟩ := w319147 t hz
      exact ⟨v, a, b, w573381, hab, hva, fun s r w713276 _ => hs _ w713276⟩
  obtain ⟨v, a, b, w573381, hab, hva, w387345⟩ := key
  obtain ⟨w, hw⟩ := w359125 t a b hab (w618899 a b hab) w387345
  refine ⟨v, w, crossProduct a b, w573381, hab, ?_, ?_⟩
  · refine ((hL.2 _ hab).2 (w455305 v q)).2 a b rfl (fun α β => ?_)
    rw [hP, w509862, hva, zero_div]
  · intro y hy1 hy2 w722886
    rw [w678688] at hy1
    obtain ⟨s, r, rfl⟩ := w330144 a b y hab hy1
    apply hw s r
    · rw [hF] at w722886
      linear_combination 6 * w722886
    · rw [hP] at hy2
      linear_combination 2 * hy2
open Matrix in
theorem w779345 {R : Type} [CommRing R] (J : Matrix (Fin 3) (Fin 3) R) (x y : Fin 3 → R) :
    J *ᵥ (crossProduct (x ᵥ* J) (y ᵥ* J)) = J.det • crossProduct x y := by
  ext i
  fin_cases i <;>
    simp [cross_apply, Matrix.det_fin_three, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring

theorem w399752 {x y : Fin 3 → w704041 κ 2} {e e' : ℕ} (hx : ∀ i, (x i).IsHomogeneous e)
    (hy : ∀ i, (y i).IsHomogeneous e') (i : Fin 3) : (crossProduct x y i).IsHomogeneous (e + e') := by
  fin_cases i <;> simp [cross_apply] <;> exact ((hx _).mul (hy _)).sub ((hx _).mul (hy _))

theorem w225387 {A B u : w704041 κ 2} {e : ℕ} (hA : w042895 A) (hB : w042895 B) (hu : u.IsHomogeneous e)
    (he : e < B.totalDegree) (h : u ∈ Ideal.span {A, B}) : A ∣ u := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h
  have h1 : homogeneousComponent e u = u := by
    rw [homogeneousComponent_of_mem (m := e) hu]
    simp
  rw [← h1, ← hab, map_add]
  refine dvd_add (hA.w940742 (dvd_mul_left _ _) e) ?_
  have h2 : homogeneousComponent e (b * B) = 0 := by
    by_contra h0
    obtain ⟨t, ht⟩ := hB.w940742 (dvd_mul_left B b) e
    have w846707 : t ≠ 0 := by
      rintro rfl
      rw [mul_zero] at ht
      exact h0 ht
    have h3 := totalDegree_mul_of_isDomain hB.1 w846707
    rw [← ht, (homogeneousComponent_isHomogeneous e _).totalDegree h0] at h3
    omega
  rw [h2]
  exact dvd_zero _

theorem w782328 (f : E291425.v838904 κ 2) (q : w704041 κ 2) (hq : q.IsHomogeneous 3) (w190203 : q ≠ 0)
    (h : q ^ (f.d - 1) ∣ f.v511422) : ∃ c : κ, c ≠ 0 ∧ f.v511422 = C c * q ^ (f.d - 1) := by
  obtain ⟨g, hg⟩ := h
  have hj := f.w258796
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hj hg
  have h1 := totalDegree_mul_of_isDomain (pow_ne_zero (f.d - 1) w190203) hg0
  rw [← hg, f.w854214.totalDegree hj, (hq.pow (f.d - 1)).totalDegree (pow_ne_zero _ w190203)] at h1
  have h2 : g.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h2
  refine ⟨g.coeff 0, fun h0 => hg0 (by rw [h2, h0, C_0]), by rw [hg, mul_comm, ← h2]⟩


theorem w872379 : w839182 κ := by
  intro w146558 w025972 w796733 w918012 w035304 f q hd hq hq3 hfix
  obtain ⟨v, w, n, w573381, hn, w157548, w174565⟩ := w035304 q hq hq3
  obtain ⟨hl, w452441⟩ := w025972.2 n hn
  have w190203 : q ≠ 0 := hq.ne_zero
  have hE : ¬ v957874 n ∣ w455305 w q := by
    intro h
    have h0 : eval 0 q = 0 := by
      rw [eval_zero, constantCoeff_eq]
      exact hq3.coeff_eq_zero (by simp)
    obtain ⟨y, hy0, hy1, hy2⟩ := (w452441 q).1 h0
    obtain ⟨r, hr⟩ := h
    exact hy0 (w174565 y hy1 (by rw [hr, eval_mul, hy1, zero_mul]) hy2)
  obtain ⟨c, hc⟩ := hfix
  obtain ⟨c', w911698, hc'⟩ := w782328 f q hq3 w190203 ((w918012 2 f hd).1 q hq ⟨c, hc⟩)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [C_0, zero_mul] at hc
    exact w190203 (f.w338841 (by rw [hc, map_zero]))
  have w745081 : ∀ m : Fin 3 → κ, (v957874 m : w704041 κ 2).IsHomogeneous 1 := fun m =>
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have w920755 : ∀ u : Fin 3 → κ, (w455305 u q).IsHomogeneous 2 := fun u =>
    IsHomogeneous.sum _ _ _ fun i _ => (hq3.pderiv (i := i)).C_mul _
  have hw0 : w455305 w q ≠ 0 := fun h => hE (h ▸ dvd_zero _)
  have w357838 : ∀ x : κ, f.pull (C x) = C x := fun x => (f.pull).commutes x
  have w000881 : ∀ (y : Fin 3 → κ) (A : w704041 κ 2), eval y (f.pull A) = eval (f.v987712 y) A := fun y A => by
    simpa using f.w506261 y A
  obtain ⟨J, w513829⟩ : ∃ J : Matrix (Fin 3) (Fin 3) (w704041 κ 2), J = Matrix.of fun i j => pderiv j (f.F i) := ⟨_, rfl⟩
  have w083319 : f.v511422 = J.det := by rw [w513829]; rfl
  have w025493 : ∀ i j, J i j = pderiv j (f.F i) := fun i j => by rw [w513829]; rfl
  obtain ⟨G, hG⟩ : ∃ G : Fin 3 → w704041 κ 2, G = fun i => f.pull (pderiv i q) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin 3 → w704041 κ 2, Q = fun i => pderiv i q := ⟨_, rfl⟩
  obtain ⟨w922812, w618577⟩ : ∃ w922812 : Fin 3 → w704041 κ 2, w922812 = fun i => C (crossProduct v w i) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → w704041 κ 2, a = crossProduct (Matrix.vecMul w922812 J) Q := ⟨_, rfl⟩
  have w852667 : Matrix.vecMul G J = (C (c * f.d) * q ^ (f.d - 1)) • Q := by
    ext j
    have h1 := f.w434092 q j
    rw [hc] at h1
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, hG, hQ, w025493]
    rw [← h1, pderiv_C_mul, Derivation.leibniz_pow, map_mul, map_natCast, nsmul_eq_mul, smul_eq_mul]
    ring_nf
  have w036682 : (C (c * f.d) * q ^ (f.d - 1)) • Matrix.mulVec J a = J.det • crossProduct w922812 G := by
    have h1 := w779345 J w922812 G
    rw [w852667, map_smul, Matrix.mulVec_smul] at h1
    rw [ha]
    exact h1
  have hpp : ∀ u : Fin 3 → κ, f.pull (w455305 u q) = ∑ i, C (u i) * G i := fun u => by
    simp [w455305, map_sum, map_mul, w357838, hG]
  have hcomp : ∀ k, crossProduct w922812 G k = C (w k) * f.pull (w455305 v q) - C (v k) * f.pull (w455305 w q) := by
    intro k
    rw [hpp, hpp]
    fin_cases k <;> simp [cross_apply, w618577, Fin.sum_univ_three] <;> ring
  have w671926 : f.pull (v957874 n) ≠ 0 := (map_ne_zero_iff _ f.w338841).2 hl.ne_zero
  have hA := w042895.w647353 (f.w295335 (w745081 n)) w671926
  have hB := w042895.w647353 (f.w295335 (w920755 w)) ((map_ne_zero_iff _ f.w338841).2 hw0)
  have hQf := w042895.w647353 hq3 w190203
  have w301459 : w460606 (f.pull (v957874 n)) (f.pull (w455305 w q)) q := by
    intro y h1 h2 h3
    apply f.w721993 y
    have h4 : f.v987712 y = 0 := w174565 _ (by rw [← w000881]; exact h1) (by rw [← w000881]; exact h2)
      (by rw [← w000881, hc, eval_mul, eval_pow, h3, zero_pow (by have := f.d_pos; omega), mul_zero])
    intro i
    have h5 := congrFun h4 i
    simpa [v838904.v987712] using h5
  have w887655 : ∀ X, f.pull (v957874 n) ∣ X → X ∈ Ideal.span {f.pull (v957874 n), f.pull (w455305 w q)} :=
    fun X ⟨r, hr⟩ => Ideal.mem_span_pair.2 ⟨r, 0, by rw [hr]; ring⟩
  have w403388 : f.pull (v957874 n) ∣ f.pull (w455305 v q) := map_dvd f.pull w157548
  have hXI : ∀ k, crossProduct w922812 G k ∈ Ideal.span {f.pull (v957874 n), f.pull (w455305 w q)} := fun k => by
    rw [hcomp k]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (w887655 _ w403388))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have w557112 : J.det ≠ 0 := w083319 ▸ f.w258796
  have hsa : ∀ i, (C (c * f.d) * q ^ (f.d - 1)) * a i ∈ Ideal.span {f.pull (v957874 n), f.pull (w455305 w q)} := by
    intro i
    have h1 := congrArg (fun x => Matrix.mulVec (Matrix.adjugate J) x) w036682
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h1
    have h2 := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    have h3 : (C (c * f.d) * q ^ (f.d - 1)) * a i = Matrix.mulVec (Matrix.adjugate J) (crossProduct w922812 G) i :=
      mul_left_cancel₀ w557112 (by rw [← h2]; ring)
    rw [h3]
    simp only [Matrix.mulVec, dotProduct]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hXI k)
  have w430291 : ∀ j, (Matrix.vecMul w922812 J j).IsHomogeneous (f.d - 1) := fun j => by
    simp only [Matrix.vecMul, dotProduct, w618577, w025493]
    exact IsHomogeneous.sum _ _ _ fun i _ => ((f.hom i).pderiv).C_mul _
  have w261472 : ∀ j, (Q j).IsHomogeneous 2 := fun j => by
    rw [hQ]
    exact hq3.pderiv
  have w659569 : ∀ i, (C (c * f.d) * a i).IsHomogeneous ((f.d - 1) + 2) := fun i => by
    rw [ha]
    exact (w399752 w430291 w261472 i).C_mul _
  have hAa : ∀ i, f.pull (v957874 n) ∣ C (c * f.d) * a i := fun i =>
    w225387 hA.1 hB.1 (w659569 i) (by rw [hB.2]; omega)
      (w796733 _ _ q _ (f.d - 1) hA.1 hB.1 hQf.1 (by rw [hA.2]; have := f.d_pos; omega)
        (by rw [hB.2]; have := f.d_pos; omega) (by rw [hQf.2]; omega) w301459
        (by rw [show q ^ (f.d - 1) * (C (c * f.d) * a i) = (C (c * f.d) * q ^ (f.d - 1)) * a i by ring]
            exact hsa i))
  have w020695 : ¬ IsUnit (f.pull (v957874 n)) := fun hu => by
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    have h := hA.2
    rw [hr, totalDegree_C] at h
    omega
  obtain ⟨p, hpi, w840784⟩ := WfDvdMonoid.exists_irreducible_factor w020695 w671926
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.1 hpi
  have w112085 : ∀ k, C (c * f.d) * Matrix.mulVec J a k = C c' * crossProduct w922812 G k := by
    intro k
    have h1 := congrFun w036682 k
    simp only [Pi.smul_apply, smul_eq_mul, ← w083319, hc'] at h1
    apply mul_left_cancel₀ (pow_ne_zero (f.d - 1) w190203)
    linear_combination h1
  have w693899 : ∀ k, p ∣ C (c * f.d) * Matrix.mulVec J a k := fun k => by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.dvd_sum fun i _ => by
      rw [mul_left_comm]
      exact dvd_mul_of_dvd_right (w840784.trans (hAa i)) _
  obtain ⟨k, hk⟩ := Function.ne_iff.1 w573381
  have w386718 : p ∣ f.pull (w455305 w q) := by
    have h1 := w693899 k
    rw [w112085 k, hcomp k] at h1
    have h2 := (IsUnit.dvd_mul_left ((isUnit_iff_ne_zero.2 w911698).map C)).1 h1
    have h3 : p ∣ C (v k) * f.pull (w455305 w q) := by
      have h4 := dvd_sub (dvd_mul_of_dvd_right (w840784.trans w403388) (C (w k))) h2
      rwa [sub_sub_cancel] at h4
    exact (IsUnit.dvd_mul_left ((isUnit_iff_ne_zero.2 hk).map C)).1 h3
  obtain ⟨q', hq', hiff⟩ := w146558 2 f p hp
  have h1 : q' ∣ v957874 n := (hiff _).1 w840784
  have h2 : q' ∣ w455305 w q := (hiff _).1 w386718
  exact hE ((hq'.associated_of_dvd hl h1).symm.dvd.trans h2)
theorem w686491 : w472383 κ := w872379 w073250 v532100 (w872036 v532100) (w966382 w073250) (w827828 v532100)

end w901613.w692049

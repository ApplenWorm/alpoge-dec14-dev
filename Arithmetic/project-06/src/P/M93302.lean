import P.M36312

noncomputable section
namespace w439130.w906888
open MvPolynomial

variable {R : Type} [CommRing R] {r : ℕ}

private def v692533 (R : Type) [CommRing R] (r k : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {p | ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0}
  add_mem' := by
    intro p q hp hq μ hμ
    simp [hp μ hμ, hq μ hμ]
  zero_mem' := by intro μ _; simp
  smul_mem' := by
    intro c p hp μ hμ
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
    rw [hp x.2 (by omega), mul_zero]

private lemma w993842 {k : ℕ} {p : MvPolynomial (Fin r) R} :
    p ∈ v692533 R r k ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0 := Iff.rfl

private lemma w919380 {m : ℕ} {p q : MvPolynomial (Fin r) R} :
    w923389 m p q ↔ p - q ∈ v692533 R r m := by
  simp only [w923389, w993842, coeff_sub, sub_eq_zero]

private lemma w711748 {k l : ℕ} (w794563 : k ≤ l) : v692533 R r l ≤ v692533 R r k :=
  fun _ hp μ hμ => hp μ (lt_of_lt_of_le hμ w794563)

private lemma w123968 (p : MvPolynomial (Fin r) R) : p ∈ v692533 R r 0 :=
  fun _ hμ => absurd hμ (Nat.not_lt_zero _)

private lemma w383110 {k l : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : p ∈ v692533 R r k) (hq : q ∈ v692533 R r l) : p * q ∈ v692533 R r (k + l) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  rcases lt_or_ge x.1.degree k with h | h
  · rw [hp _ h, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma w573342 (i : Fin r) : (X i : MvPolynomial (Fin r) R) ∈ v692533 R r 1 := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  exact coeff_zero_X i

private lemma w831110 {p : MvPolynomial (Fin r) R} (hp : p ∈ v692533 R r 1) :
    constantCoeff p = 0 :=
  hp 0 (by simp)

private lemma w904401 {k : ℕ} {p : MvPolynomial (Fin r) R} (hp : p ∈ v692533 R r k)
    (n : ℕ) : p ^ n ∈ v692533 R r (n * k) := by
  induction n with
  | zero => simpa using w123968 (1 : MvPolynomial (Fin r) R)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact w383110 ih hp

private lemma w893097 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ v692533 R r 1) (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j ∈ v692533 R r (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w123968 (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have h := w904401 (hA j) (d j)
    rw [mul_one] at h
    exact w383110 h ih

private lemma w626409 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ v692533 R r 1) {k : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p ∈ v692533 R r k) : bind₁ A p ∈ v692533 R r k := by
  rw [as_sum p, map_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial]
  refine Ideal.mul_mem_left _ _ (w711748 ?_ (w893097 hA μ.support μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma w663754 {a x : MvPolynomial (Fin r) R}
    (ha : a ∈ v692533 R r 1) (hx : x ∈ v692533 R r 1) (hax : a - x ∈ v692533 R r 2)
    (n : ℕ) : a ^ n - x ^ n ∈ v692533 R r (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - x ^ (n + 1) = (a - x) * a ^ n + x * (a ^ n - x ^ n) := by ring
    rw [e]
    refine Ideal.add_mem _ (w711748 ?_ (w383110 hax (w904401 ha n)))
      (w711748 ?_ (w383110 hx ih)) <;> omega

private lemma w635320 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ v692533 R r 1) (w611673 : ∀ j, A j - X j ∈ v692533 R r 2)
    (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j - ∏ j ∈ s, X j ^ d j ∈ v692533 R r (∑ j ∈ s, d j + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e : A j ^ d j * ∏ i ∈ s, A i ^ d i - X j ^ d j * ∏ i ∈ s, X i ^ d i =
        (A j ^ d j - X j ^ d j) * ∏ i ∈ s, A i ^ d i +
          X j ^ d j * (∏ i ∈ s, A i ^ d i - ∏ i ∈ s, X i ^ d i) := by ring
    rw [e]
    have h1 := w663754 (hA j) (w573342 j) (w611673 j) (d j)
    have h2 := w904401 (w573342 (R := R) j) (d j)
    rw [mul_one] at h2
    refine Ideal.add_mem _ (w711748 ?_ (w383110 h1 (w893097 hA s d)))
      (w711748 ?_ (w383110 h2 ih)) <;> omega

private lemma w894260 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ v692533 R r 1) (w611673 : ∀ j, A j - X j ∈ v692533 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ v692533 R r k) :
    bind₁ A p - p ∈ v692533 R r (k + 1) := by
  rw [as_sum p, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial, monomial_eq, Finsupp.prod, ← mul_sub]
  refine Ideal.mul_mem_left _ _ (w711748 ?_ (w635320 hA w611673 _ μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma w280561 {I : Ideal (MvPolynomial (Fin r) R)}
    {A B : Fin r → MvPolynomial (Fin r) R} (hAB : ∀ i, A i - B i ∈ I)
    (p : MvPolynomial (Fin r) R) : bind₁ A p - bind₁ B p ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact I.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, bind₁_X_right, bind₁_X_right,
      show bind₁ A p * A i - bind₁ B p * B i =
        (bind₁ A p - bind₁ B p) * A i + bind₁ B p * (A i - B i) by ring]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hAB i))

private def w316019 (A : Fin r → MvPolynomial (Fin r) R) : Module.End R (MvPolynomial (Fin r) R) :=
  1 - (bind₁ A).toLinearMap

private lemma w312100 (A : Fin r → MvPolynomial (Fin r) R) (p : MvPolynomial (Fin r) R) :
    w316019 A p = p - bind₁ A p := rfl

private lemma w375077 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ v692533 R r 1) (w611673 : ∀ j, A j - X j ∈ v692533 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ v692533 R r k) (n : ℕ) :
    (w316019 A ^ n) p ∈ v692533 R r (k + n) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, w312100, ← neg_sub, ← add_assoc]
    exact neg_mem (w894260 hA w611673 ih)

private def w860325 (A : Fin r → MvPolynomial (Fin r) R) (m : ℕ) (i : Fin r) :
    MvPolynomial (Fin r) R :=
  (∑ n ∈ Finset.range m, w316019 A ^ n) (X i)

private lemma w102364 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ v692533 R r 1) (w611673 : ∀ j, A j - X j ∈ v692533 R r 2) (m : ℕ)
    (i : Fin r) : w860325 A m i ∈ v692533 R r 1 := by
  rw [w860325, LinearMap.sum_apply]
  exact Ideal.sum_mem _ fun n _ =>
    w711748 (by omega) (w375077 hA w611673 (w573342 i) n)

private lemma w181615 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ v692533 R r 1) (w611673 : ∀ j, A j - X j ∈ v692533 R r 2) (m : ℕ)
    (i : Fin r) : bind₁ A (w860325 A m i) - X i ∈ v692533 R r m := by
  have key := mul_neg_geom_sum (w316019 A) m
  rw [show (1 : Module.End R (MvPolynomial (Fin r) R)) - w316019 A = (bind₁ A).toLinearMap from
    sub_sub_cancel _ _] at key
  have h := LinearMap.congr_fun key (X i)
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply, LinearMap.sub_apply,
    Module.End.one_apply] at h
  rw [w860325, h, sub_sub_cancel_left]
  simpa using neg_mem (w375077 hA w611673 (w123968 (X i)) m)

private lemma w559958 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ v692533 R r 1) (w611673 : ∀ j, A j - X j ∈ v692533 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ A (bind₁ (w860325 A m) y) - y ∈ v692533 R r m := by
  have h := w280561 (A := fun i => bind₁ A (w860325 A m i)) (B := X)
    (w181615 hA w611673 m) y
  rwa [bind₁_X_left, AlgHom.id_apply, ← bind₁_bind₁] at h

private lemma w284514 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ v692533 R r 1) (w611673 : ∀ j, A j - X j ∈ v692533 R r 2) {m : ℕ}
    {x : MvPolynomial (Fin r) R} (hx : bind₁ A x ∈ v692533 R r m) : x ∈ v692533 R r m := by
  suffices ∀ k ≤ m, x ∈ v692533 R r k from this m le_rfl
  intro k
  induction k with
  | zero => exact fun _ => w123968 x
  | succ k ih =>
    intro hk
    have e : x = bind₁ A x - (bind₁ A x - x) := by ring
    rw [e]
    exact Ideal.sub_mem _ (w711748 hk hx)
      (w894260 hA w611673 (ih (by omega)))

private lemma w801574 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ v692533 R r 1) (w611673 : ∀ j, A j - X j ∈ v692533 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ (w860325 A m) (bind₁ A y) - y ∈ v692533 R r m := by
  refine w284514 hA w611673 ?_
  rw [map_sub]
  exact w559958 hA w611673 m (bind₁ A y)

private def w381272 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) : MvPolynomial (Fin r) R :=
  X j - C (a j) * X i₁

private lemma w327487 {i₁ : Fin r} {a : Fin r → R} (ha : a i₁ = 0)
    (η : MvPolynomial (Fin r) R) : bind₁ (w381272 i₁ a) (bind₁ (w381272 i₁ (-a)) η) = η := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (w381272 i₁ a) (w381272 i₁ (-a) i)) = X := by
    funext i
    simp only [w381272, map_sub, map_mul, bind₁_X_right, bind₁_C_right, Pi.neg_apply, ha,
      map_zero, zero_mul, sub_zero, map_neg]
    ring
  rw [e, bind₁_X_left, AlgHom.id_apply]

private lemma w793788 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    w381272 i₁ a j ∈ v692533 R r 1 :=
  Ideal.sub_mem _ (w573342 j) (Ideal.mul_mem_left _ _ (w573342 i₁))

private lemma w856520 (i₁ : Fin r) (a : Fin r → R) (h : Fin r → MvPolynomial (Fin r) R)
    (η : MvPolynomial (Fin r) R) :
    aeval (w423388 i₁ a h) η = bind₁ (w381272 i₁ a) (bind₁ (fun i => X i + h i) η) := by
  rw [aeval_eq_bind₁, bind₁_bind₁]
  rfl

theorem w176430 : w762422 := by
  intro R _ r m i₁ a h ha hh
  set F : Fin r → MvPolynomial (Fin r) R := fun i => X i + h i with hF
  have h2 : ∀ i, h i ∈ v692533 R r 2 := fun i => by simpa using w919380.1 (hh i)
  have w783819 : ∀ i, F i - X i ∈ v692533 R r 2 := fun i => by simpa [hF] using h2 i
  have w203289 : ∀ i, F i ∈ v692533 R r 1 := fun i =>
    Ideal.add_mem _ (w573342 i) (w711748 (by omega) (h2 i))
  have hΨ := w102364 w203289 w783819 m
  refine ⟨fun i => bind₁ (w860325 F m) (w381272 i₁ (-a) i), ⟨fun i => ⟨?_, ?_⟩, fun η => ⟨?_, ?_⟩⟩⟩
  · exact w831110 (w626409 hΨ (w793788 i₁ (-a) i))
  · exact w831110 (w626409 (w793788 i₁ a) (w203289 i))
  · have e := w327487 (i₁ := i₁) (a := -a) (by simp [ha]) (bind₁ F η)
    rw [neg_neg] at e
    rw [w919380, w856520, aeval_eq_bind₁, ← bind₁_bind₁, ← hF, e]
    exact w801574 w203289 w783819 m η
  · have key := w626409 (w793788 i₁ a)
      (w559958 w203289 w783819 m (bind₁ (w381272 i₁ (-a)) η))
    rw [map_sub, w327487 ha] at key
    rw [w919380, w856520, aeval_eq_bind₁, ← bind₁_bind₁, ← hF]
    exact key

end w439130.w906888

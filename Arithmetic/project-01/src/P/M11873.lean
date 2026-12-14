import Mathlib
set_option autoImplicit false

namespace w740347.v035323
open MvPolynomial
noncomputable section
variable {k ι τ : Type} [Field k] {δ : ℕ}

def v644959 (F : τ → MvPolynomial ι k) (x : ι → k) : τ → k := fun j => eval x (F j)
theorem w615984 {A : MvPolynomial ι k} {m : ℕ} (h : A.IsHomogeneous m) (c : k) (v : ι → k) : eval (c • v) A = c ^ m * eval v A := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ i ∈ d.support, d i = m := by simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring
theorem w084188 {F : τ → MvPolynomial ι k} (h : ∀ j, (F j).IsHomogeneous δ) (c : k) (v : ι → k) : v644959 F (c • v) = c ^ δ • v644959 F v :=
  funext fun j => w615984 (h j) c v
theorem w279976 (F : τ → MvPolynomial ι k) (x : ι → k) (P : MvPolynomial τ k) : eval x (bind₁ F P) = eval (v644959 F x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, bind₁_X_right, eval_X, v644959]

def w684590 (S : Set (ι → k)) : Ideal (MvPolynomial ι k) := ⨅ x ∈ S, ⨅ c : k, RingHom.ker (eval (c • x))
theorem w069638 {S : Set (ι → k)} {P : MvPolynomial ι k} : P ∈ w684590 S ↔ ∀ x ∈ S, ∀ c : k, eval (c • x) P = 0 := by
  simp only [w684590, Submodule.mem_iInf, RingHom.mem_ker]
theorem w051174 {S : Set (ι → k)} {P : MvPolynomial ι k} {e : ℕ} (h : P.IsHomogeneous e) (h' : ∀ x ∈ S, eval x P = 0) : P ∈ w684590 S :=
  w069638.2 fun x hx c => by rw [w615984 h, h' x hx, mul_zero]
theorem w924401 {S : Set (ι → k)} {P : MvPolynomial ι k} (h : P ∈ w684590 S) {x : ι → k} (hx : x ∈ S) : eval x P = 0 := by
  simpa using w069638.1 h x hx 1
theorem w454684 {S T : Set (ι → k)} (h : S ⊆ T) : w684590 T ≤ w684590 S := fun _ a => w069638.2 fun x hx => w069638.1 a x (h hx)
theorem w930179 {F : τ → MvPolynomial ι k} (h : ∀ j, (F j).IsHomogeneous δ) {S : Set (ι → k)} {T : Set (τ → k)}
    (st : ∀ x ∈ S, v644959 F x ∈ T) : ∀ P ∈ w684590 T, bind₁ F P ∈ w684590 S := fun P a => w069638.2 fun x hx c => by
  rw [w279976, w084188 h, w069638.1 a _ (st x hx)]
theorem w061940 [Infinite k] (S : Set (ι → k)) : ∀ P ∈ w684590 S, ∀ m, homogeneousComponent m P ∈ w684590 S := fun P a m =>
  w051174 (homogeneousComponent_isHomogeneous m P) fun x hx => by
    have z : ∑ n ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial n (eval x (homogeneousComponent n P)) = 0 :=
      Polynomial.funext fun c => by
        have := w069638.1 a x hx c
        rw [← sum_homogeneousComponent P, map_sum] at this
        rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← this]
        exact Finset.sum_congr rfl fun n _ => by
          rw [Polynomial.eval_monomial, w615984 (homogeneousComponent_isHomogeneous n P), mul_comm]
    by_cases h : P.totalDegree < m
    · rw [homogeneousComponent_eq_zero _ _ h, map_zero]
    · have := congrArg (Polynomial.coeff · m) z
      simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Nat.lt_succ_iff, not_lt.1 h] using this
theorem w757496 [Infinite k] (x : ι → k) : (w684590 {x}).IsPrime := by
  have e : ∀ (c : k) (P : MvPolynomial ι k), (aeval (fun i => Polynomial.C (x i) * Polynomial.X) P : Polynomial k).eval c = eval (c • x) P :=
    fun c P => by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, Polynomial.eval_mul, hp, aeval_X, eval_X, Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul, mul_comm c]
  have : w684590 {x} = RingHom.ker (aeval (fun i => Polynomial.C (x i) * Polynomial.X) : MvPolynomial ι k →ₐ[k] Polynomial k) := by
    ext P
    rw [w069638, RingHom.mem_ker]
    refine ⟨fun h => Polynomial.funext fun c => by rw [e, h x rfl, Polynomial.eval_zero], ?_⟩
    rintro h _ rfl c
    rw [← e, h, Polynomial.eval_zero]
  rw [this]
  exact RingHom.ker_isPrime _

theorem w378918 {F : MvPolynomial ι k} (h : F.IsHomogeneous δ) (n : ℕ) (G : MvPolynomial ι k) :
    homogeneousComponent (n + δ) (G * F) = homogeneousComponent n G * F := by
  induction G using MvPolynomial.induction_on' with
  | monomial α a =>
    have m : (monomial α a).IsHomogeneous α.degree := isHomogeneous_monomial a rfl
    rw [homogeneousComponent_of_mem (m.mul h), homogeneousComponent_of_mem m]
    simp
  | add p q hp hq => simp only [add_mul, map_add, hp, hq]
theorem v707840 [IsAlgClosed k] [Fintype ι] [Fintype τ] {I : Ideal (MvPolynomial ι k)} (hom : ∀ P ∈ I, ∀ m, homogeneousComponent m P ∈ I)
    {F : τ → MvPolynomial ι k} (hF : ∀ j, (F j).IsHomogeneous δ) (nd : ∀ x, (∀ P ∈ I, eval x P = 0) → v644959 F x = 0 → x = 0) :
    ∃ (t : ℕ) (G : ι → τ → MvPolynomial ι k), ∀ i, X i ^ (t + δ) - ∑ j, G i j * F j ∈ I ∧ ∀ j, (G i j).IsHomogeneous t := by
  have a : ∀ i, ∃ t, X i ^ t ∈ I ⊔ Ideal.span (Set.range F) := fun i => by
    show X i ∈ (I ⊔ Ideal.span (Set.range F)).radical
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k), mem_vanishingIdeal_iff]
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    rw [nd x (fun P h => hx P (Ideal.mem_sup_left h)) (funext fun j => hx _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)))]
    simp
  choose t ht using a
  refine ⟨Finset.univ.sup t, (Classical.skolem (p := fun i (G : τ → MvPolynomial ι k) =>
    X i ^ (Finset.univ.sup t + δ) - ∑ j, G j * F j ∈ I ∧ ∀ j, (G j).IsHomogeneous (Finset.univ.sup t))).1 fun i => ?_⟩
  obtain ⟨P, hP, Q, hQ, e⟩ := Submodule.mem_sup.1 (Ideal.pow_mem_of_pow_mem _ (ht i)
    ((Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_add_right (Finset.univ.sup t) δ)))
  obtain ⟨G, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hQ
  refine ⟨fun j => homogeneousComponent _ (G j), ?_, fun j => homogeneousComponent_isHomogeneous _ _⟩
  have := hom P hP (Finset.univ.sup t + δ)
  rw [eq_sub_of_add_eq e, map_sub, map_sum, homogeneousComponent_of_mem (isHomogeneous_X_pow i _), ite_eq_left rfl] at this
  simpa only [w378918 (hF _)] using this
theorem w534615 [Fintype ι] (T : Set (ι → k)) (t : ℕ) (H : ι → MvPolynomial ι k) (d : ∀ i, (H i).totalDegree < t)
    (h : ∀ x ∈ T, ∀ i, x i ^ t = eval x (H i)) : T.Finite := by
  classical
  let φ : MvPolynomial ι k →ₐ[k] (T → k) := aeval fun i x => x.1 i
  have ev : ∀ P x, φ P x = eval x.1 P := fun P x => by
    induction P using MvPolynomial.induction_on with
    | C c => simp [φ]
    | add p q hp hq => simp only [map_add, Pi.add_apply, hp, hq]
    | mul_X p j hp => simp only [map_mul, Pi.mul_apply, hp]; simp [φ]
  let W := (restrictDegree ι k t).map φ.toLinearMap
  have w : ∀ (n : ℕ) (P : MvPolynomial ι k), P.totalDegree < n → φ P ∈ W := fun n => by
    induction n with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro P hP
      rw [P.as_sum, map_sum]
      refine W.sum_mem fun α hα => ?_
      by_cases c : ∀ i, α i ≤ t
      · exact ⟨_, (mem_restrictDegree _ _ _).2 fun s hs i => Finset.mem_singleton.1 (support_monomial_subset hs) ▸ c i, rfl⟩
      · obtain ⟨i, hi⟩ := not_forall.1 c
        obtain ⟨β, rfl⟩ : ∃ β, α = β + Finsupp.single i t :=
          ⟨α - Finsupp.single i t, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (not_le.1 hi).le)).symm⟩
        have l := le_totalDegree hα
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at l
        rw [monomial_add_single, map_mul, show φ (X i ^ t) = φ (H i) from funext fun x => by rw [ev, ev, ← h x.1 x.2 i]; simp, ← map_mul]
        refine ih _ ((totalDegree_mul _ _).trans_lt ?_)
        have a := totalDegree_monomial_le β (P.coeff (β + Finsupp.single i t))
        have b := d i
        change _ ≤ β.sum fun _ e => e at a
        omega
  have fg : (Subalgebra.toSubmodule φ.range).FG := by
    have : Subalgebra.toSubmodule φ.range = W := le_antisymm (by rintro _ ⟨P, rfl⟩; exact w _ P (Nat.lt_succ_self _))
      (by rintro _ ⟨P, -, rfl⟩; exact ⟨P, rfl⟩)
    rw [this]
    exact (Module.Finite.iff_fg.1 inferInstance).map _
  choose p hp hp' using fun i => IsIntegral.of_mem_of_fg _ fg _ ⟨X i, rfl⟩
  refine (Set.Finite.pi' fun i => (p i).rootSet_finite k).subset fun x hx i => ((hp i).mem_rootSet).2 ?_
  have := congrArg (Pi.evalAlgHom k (fun _ : T => k) ⟨x, hx⟩) (hp' i)
  rw [← Polynomial.aeval_def, ← Polynomial.aeval_algHom_apply, map_zero] at this
  simpa [φ] using this
theorem w208114 [IsAlgClosed k] [Fintype ι] [Fintype τ] {I : Ideal (MvPolynomial ι k)} (hom : ∀ P ∈ I, ∀ m, homogeneousComponent m P ∈ I)
    {F : τ → MvPolynomial ι k} (hF : ∀ j, (F j).IsHomogeneous δ) (d0 : 0 < δ) (nd : ∀ x, (∀ P ∈ I, eval x P = 0) → v644959 F x = 0 → x = 0)
    (y : τ → k) : {x | (∀ P ∈ I, eval x P = 0) ∧ v644959 F x = y}.Finite := by
  obtain ⟨t, G, h⟩ := v707840 hom hF nd
  refine w534615 _ (t + δ) (fun i => ∑ j, G i j * C (y j)) (fun i => ?_) ?_
  · exact (IsHomogeneous.sum _ _ t fun j _ => ((h i).2 j).mul (isHomogeneous_C _ _)).totalDegree_le.trans_lt (by omega)
  · rintro x ⟨a, rfl⟩ i
    simpa [sub_eq_zero, v644959] using a _ (h i).1

def w420065 (S : Set (ι → k)) : Prop := ∃ T : Set (ι → k), T.Finite ∧ ∀ x ∈ S, ∃ y ∈ T, ∃ c : k, x = c • y
theorem w281695 [IsAlgClosed k] [Fintype ι] {F : ι → MvPolynomial ι k} (hF : ∀ j, (F j).IsHomogeneous δ) (d0 : 0 < δ) {S : Set (ι → k)}
    (st : ∀ x ∈ S, v644959 F x ∈ S) (s0 : ∀ x ∈ S, x ≠ 0) (nd : ∀ x, (∀ P ∈ w684590 S, eval x P = 0) → v644959 F x = 0 → x = 0) (inf : ¬ w420065 S) :
    ∃ n, 0 < n ∧ ∃ S' ⊆ S, (w684590 S').IsPrime ∧ (∀ x ∈ S', (v644959 F)^[n] x ∈ S') ∧ ¬ w420065 S' := by
  classical
  let Z : Ideal (MvPolynomial ι k) → Set (ι → k) := fun p => {x ∈ S | p ≤ w684590 {x}}
  have fin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (w684590 S)
  have w511153 : ∀ x ∈ S, ∃ p ∈ (w684590 S).minimalPrimes, x ∈ Z p := fun x hx => by
    have := w757496 x
    obtain ⟨p, a, b⟩ := Ideal.exists_minimalPrimes_le (w454684 (Set.singleton_subset_iff.2 hx))
    exact ⟨p, a, hx, b⟩
  have le : ∀ p, p ≤ w684590 (Z p) := fun p P a => w069638.2 fun x hx => w069638.1 (hx.2 a) x rfl
  let B := {p // p ∈ (w684590 S).minimalPrimes ∧ ¬ w420065 (Z p)}
  have : Finite B := (fin.subset fun p h => h.1 : {p | p ∈ (w684590 S).minimalPrimes ∧ ¬ w420065 (Z p)}.Finite)
  obtain ⟨p₀⟩ : Nonempty B := by
    by_contra h
    choose! T hT using fun p (hp : p ∈ (w684590 S).minimalPrimes) => (by_contra fun a => h ⟨⟨p, hp, a⟩⟩ : w420065 (Z p))
    refine inf ⟨_, fin.biUnion fun p hp => (hT p hp).1, fun x hx => ?_⟩
    obtain ⟨p, hp, a⟩ := w511153 x hx
    obtain ⟨y, b, c⟩ := (hT p hp).2 x a
    exact ⟨y, Set.mem_biUnion hp b, c⟩
  have w733626 : ∀ p : B, ∃ q : B, ∀ x ∈ Z p.1, v644959 F x ∈ Z q.1 := fun p => by
    have := p.2.1.1.1
    obtain ⟨q, a, b⟩ := Ideal.exists_minimalPrimes_le (I := w684590 S) (J := p.1.comap (bind₁ F)) fun P h => p.2.1.1.2 (w930179 hF st P h)
    have m : ∀ x ∈ Z p.1, v644959 F x ∈ Z q := fun x hx => ⟨st x hx.1, fun P h => w069638.2 (by
      rintro _ rfl c
      obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c d0
      rw [← w084188 hF, ← w279976]
      exact w069638.1 (hx.2 (b h)) x rfl c)⟩
    refine ⟨⟨q, a, fun ⟨T, t, hT⟩ => p.2.2 ⟨_, t.biUnion fun y _ => w208114 (w061940 S) hF d0 nd y, fun x hx => ?_⟩⟩, m⟩
    obtain ⟨y, hy, c, e⟩ := hT _ (m x hx)
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c d0
    have c0 : c ≠ 0 := by
      rintro rfl
      exact s0 _ (st x hx.1) (by rw [e, zero_pow d0.ne', zero_smul])
    refine ⟨c⁻¹ • x, Set.mem_biUnion hy ⟨fun P h => w069638.1 h x hx.1 _, ?_⟩, c, by rw [smul_inv_smul₀ c0]⟩
    rw [w084188 hF, e, inv_pow, inv_smul_smul₀ (pow_ne_zero _ c0)]
  choose s hs using w733626
  have it : ∀ n (p : B), ∀ x ∈ Z p.1, (v644959 F)^[n] x ∈ Z (s^[n] p).1 := fun n => by
    induction n with
    | zero => exact fun _ _ h => h
    | succ n ih => exact fun p x h => ih _ _ (hs p x h)
  obtain ⟨a, b, l, e⟩ : ∃ a b : ℕ, a < b ∧ s^[a] p₀ = s^[b] p₀ := by
    obtain ⟨a, b, l, e⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => s^[n] p₀
    rcases l.lt_or_gt with l | l
    exacts [⟨a, b, l, e⟩, ⟨b, a, l, e.symm⟩]
  obtain ⟨n, rfl⟩ : ∃ n, b = n + a := ⟨b - a, by omega⟩
  rw [Function.iterate_add_apply] at e
  generalize s^[a] p₀ = p at e
  refine ⟨n, by omega, Z p.1, fun x h => h.1, ?_, fun x h => by have := it n p x h; rwa [← e] at this, p.2.2⟩
  obtain ⟨q, hq, h⟩ := (p.2.1.1.1.inf_le' (s := fin.toFinset) (f := fun q => w684590 (Z q))).1 (le_trans (fun P h => w069638.2 fun x hx => by
    obtain ⟨q, hq, a⟩ := w511153 x hx
    exact w069638.1 (Finset.inf_le (f := fun q => w684590 (Z q)) (fin.mem_toFinset.2 hq) h) x a) p.2.1.1.2)
  have : q = p.1 := le_antisymm ((le q).trans h) (p.2.1.2 (fin.mem_toFinset.1 hq).1 ((le q).trans h))
  subst this
  rw [le_antisymm h (le _)]
  exact p.2.1.1.1
theorem dim [Infinite k] [Fintype ι] {S : Set (ι → k)} (s0 : ∀ x ∈ S, x ≠ 0) (inf : ¬ w420065 S) :
    ∃ κ : ℕ, 0 < κ ∧ Algebra.trdeg k (MvPolynomial ι k ⧸ w684590 S) = (κ + 1 : ℕ) := by
  obtain ⟨i, j, h⟩ : ∃ i j, {a | ∃ x ∈ S, x i ≠ 0 ∧ a = x j / x i}.Infinite := by
    by_contra! h
    refine inf ⟨_, Set.finite_iUnion fun i => Set.Finite.pi' fun j => h i j, fun x hx => ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (s0 x hx)
    exact ⟨fun j => x j / x i, Set.mem_iUnion.2 ⟨i, fun j => ⟨x, hx, hi, rfl⟩⟩, x i, funext fun j => (mul_div_cancel₀ _ hi).symm⟩
  have ind : AlgebraicIndependent k fun a : Fin 2 => Ideal.Quotient.mkₐ k (w684590 S) (![X i, X j] a) := by
    refine algebraicIndependent_iff.2 fun Q hQ => ?_
    have m : bind₁ ![X i, X j] Q ∈ w684590 S := Ideal.Quotient.eq_zero_iff_mem.1 (by
      rw [← comp_aeval_apply] at hQ; exact hQ)
    have z : bind₁ ![X 0, X 0 * X 1] Q = (0 : MvPolynomial (Fin 2) k) := by
      refine funext_set ![Set.univ, _] (Fin.forall_fin_two.2 ⟨Set.infinite_univ, h⟩) fun v w573381 => ?_
      obtain ⟨x, hx, x0, e⟩ := w573381 1 trivial
      rw [map_zero, ← w069638.1 m x hx (v 0 / x i), w279976, w279976]
      congr 2
      refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp [v644959, e] <;> field_simp
    refine funext_set (fun _ => {0}ᶜ) (fun _ => (Set.finite_singleton 0).infinite_compl) fun v w573381 => ?_
    have v0 : v 0 ≠ 0 := w573381 0 trivial
    rw [map_zero, ← map_zero (eval ![v 0, v 1 / v 0]), ← z, w279976]
    congr 2
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp [v644959]
    field_simp
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (show Algebra.trdeg k (MvPolynomial ι k ⧸ w684590 S) < _ from trdeg_lt_aleph0_of_finiteType)
  have l := ind.cardinalMk_le_trdeg
  rw [hn, Cardinal.mk_fin, Nat.cast_le] at l
  exact ⟨n - 1, by omega, by rw [hn, Nat.sub_add_cancel (by omega)]⟩

def w682678 (g : (ι → k) → ι → k) (x : ι → k) : Prop := ∃ (m n : ℕ) (c : k), m < n ∧ g^[n] x = c • g^[m] x
theorem w340133 {F : ι → MvPolynomial ι k} (hF : ∀ j, (F j).IsHomogeneous δ) (n : ℕ) :
    ∃ G : ι → MvPolynomial ι k, (∀ j, (G j).IsHomogeneous (δ ^ n)) ∧ v644959 G = (v644959 F)^[n] := by
  induction n with
  | zero => exact ⟨X, fun j => by simpa using isHomogeneous_X k j, funext fun x => funext fun j => eval_X j⟩
  | succ n ih =>
    obtain ⟨G, a, b⟩ := ih
    refine ⟨fun j => bind₁ G (F j), fun j => (hF j).aeval G a, funext fun x => funext fun j => ?_⟩
    rw [Function.iterate_succ_apply', ← b]
    exact w279976 _ _ _
theorem w682678.next {F : ι → MvPolynomial ι k} (hF : ∀ j, (F j).IsHomogeneous δ) {x : ι → k} : w682678 (v644959 F) x → w682678 (v644959 F) (v644959 F x) :=
  fun ⟨m, n, c, l, e⟩ => ⟨m, n, c ^ δ, l, by
    rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply', Function.iterate_succ_apply', e, w084188 hF]⟩
theorem w682678.v480059 {F : ι → MvPolynomial ι k} (hF : ∀ j, (F j).IsHomogeneous δ) {x : ι → k} {n : ℕ} (n0 : 0 < n) :
    w682678 (v644959 F) x → w682678 (v644959 F)^[n] x := fun ⟨a, b, c, l, e⟩ => by
  have s : ∀ n (c : k) v, (v644959 F)^[n] (c • v) = c ^ δ ^ n • (v644959 F)^[n] v := fun n c v => by
    obtain ⟨G, a, b⟩ := w340133 hF n
    rw [← b, w084188 a]
  obtain ⟨r, rfl⟩ : ∃ r, b = r + a := ⟨b - a, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have t : ∀ j, ∃ c : k, (v644959 F)^[j * r + a] x = c • (v644959 F)^[a] x := fun j => by
    induction j with
    | zero => exact ⟨1, by simp⟩
    | succ j ih =>
      obtain ⟨c', ih⟩ := ih
      exact ⟨_, by rw [add_one_mul, add_assoc, Function.iterate_add_apply, e, s, ← Function.iterate_add_apply, ih, smul_smul]⟩
  obtain ⟨c', h⟩ := t (n + 1)
  exact ⟨a, r + a, _, l, by rw [← Function.iterate_mul, ← Function.iterate_mul, show (n + 1) * (r + a) = n * a + ((n + 1) * r + a) by ring,
    Function.iterate_add_apply, h, s, ← Function.iterate_add_apply, add_one_mul]⟩
theorem w425222 [Algebra ℚ k] {p : MvPolynomial ι k} (h : p.IsHomogeneous δ) : ∃ p' : MvPolynomial ι k, p'.IsHomogeneous δ ∧
    ∀ x : ι → k, (∀ j, ∃ q : ℚ, x j = q) → (∃ q : ℚ, eval x p' = q) ∧ ((∃ q : ℚ, eval x p = q) → eval x p = eval x p') := by
  obtain ⟨π, hπ⟩ := (Algebra.linearMap ℚ k).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ k).injective)
  refine ⟨∑ α ∈ p.support, monomial α (algebraMap ℚ k (π (p.coeff α))), IsHomogeneous.sum _ _ _ fun α a => isHomogeneous_monomial _ (by
    rw [Finsupp.degree_eq_weight_one]; exact h (mem_support_iff.1 a)), fun x hx => ?_⟩
  choose q hq using hx
  have : eval x (∑ α ∈ p.support, monomial α (algebraMap ℚ k (π (p.coeff α)))) = algebraMap ℚ k (π (eval x p)) := by
    rw [eval_eq x p, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have : ∏ i ∈ α.support, x i ^ α i = algebraMap ℚ k (∏ i ∈ α.support, q i ^ α i) := by simp only [map_prod, map_pow, eq_ratCast, hq]
    rw [eval_monomial, Finsupp.prod, this, mul_comm (p.coeff α), ← Algebra.smul_def _ (p.coeff α), map_smul, smul_eq_mul, map_mul, mul_comm]
  rw [this]
  refine ⟨⟨_, eq_ratCast _ _⟩, fun ⟨a, e⟩ => ?_⟩
  rw [e, ← eq_ratCast (algebraMap ℚ k)]
  exact congrArg _ (LinearMap.congr_fun hπ a).symm

theorem w162014 [Finite ι] (p : τ → MvPolynomial ι k) (h : ∀ i, (p i).IsHomogeneous δ) :
    ∃ Q : MvPolynomial ι (τ → k), Q.IsHomogeneous δ ∧ ∀ i, map (Pi.evalRingHom (fun _ => k) i) Q = p i := by
  classical
  obtain ⟨Q, e⟩ : ∃ Q : MvPolynomial ι (τ → k), ∀ α, Q.coeff α = fun i => (p i).coeff α :=
    ⟨∑ α ∈ (Finsupp.finite_of_degree_le δ).toFinset, monomial α fun i => (p i).coeff α, fun α => by
      simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      split_ifs with c
      exacts [rfl, funext fun i => ((h i).coeff_eq_zero fun a => c a.le).symm]⟩
  refine ⟨Q, fun α a => ?_, fun i => MvPolynomial.ext _ _ fun α => by rw [coeff_map, e]; rfl⟩
  rw [e] at a
  obtain ⟨i, a⟩ := Function.ne_iff.1 a
  exact h i a

def v514832 (e : ℕ) (φ : (ι → k) → k) : Prop := ∃ P : MvPolynomial ι k, P.IsHomogeneous e ∧ ∀ y, eval y P = φ y
section
variable {a b : ℕ} {φ ψ : (ι → k) → k}
theorem v514832.co (i : ι) : v514832 1 fun y : ι → k => y i := ⟨X i, isHomogeneous_X _ _, fun _ => eval_X _⟩
theorem v514832.mul : v514832 a φ → v514832 b ψ → v514832 (a + b) fun y => φ y * ψ y :=
  fun ⟨P, h, e⟩ ⟨Q, h', e'⟩ => ⟨P * Q, h.mul h', fun y => by rw [map_mul, e, e']⟩
theorem v514832.v121055 : v514832 a φ → v514832 a ψ → v514832 a fun y => φ y - ψ y :=
  fun ⟨P, h, e⟩ ⟨Q, h', e'⟩ => ⟨P - Q, h.sub h', fun y => by rw [map_sub, e, e']⟩
theorem v514832.v078602 (s : Finset τ) (c : τ → k) {φ : τ → (ι → k) → k} (h : ∀ t, v514832 a (φ t)) : v514832 a fun y => ∑ t ∈ s, c t * φ t y := by
  choose P h e using h
  exact ⟨∑ t ∈ s, C (c t) * P t, IsHomogeneous.sum _ _ _ fun t _ => (h t).C_mul _, fun y => by simp only [map_sum, map_mul, eval_C, e]⟩
theorem v514832.v227210 (u : Fin a → ι) : v514832 a fun y : ι → k => ∏ s, y (u s) := ⟨∏ s, X (u s), by
  simpa using IsHomogeneous.prod Finset.univ (fun s => (X (u s) : MvPolynomial ι k)) (fun _ => 1) fun s _ => isHomogeneous_X _ _,
  fun y => by simp only [map_prod, eval_X]⟩
theorem v514832.comp {Φ : (τ → k) → ι → k} : v514832 a φ → (∀ i, v514832 b (Φ · i)) → v514832 (b * a) fun y => φ (Φ y) := fun ⟨P, h, e⟩ h' => by
  choose Q h' e' using h'
  exact ⟨bind₁ Q P, h.aeval Q h', fun y => by rw [w279976, e]; exact congrArg φ (funext fun i => e' i y)⟩
theorem v514832.smul : v514832 a φ → ∀ (c : k) y, φ (c • y) = c ^ a * φ y := fun ⟨_, h, e⟩ c y => by rw [← e, ← e, w615984 h]
end
variable {d : ℕ}
def w401430 (v : Fin d → ι → k) (J : Fin d → ι) : k := ∏ s, v s (J s)
theorem w391474 {v : Fin d → ι → k} (h : ∀ s, v s ≠ 0) : w401430 v ≠ 0 := by
  choose J w513829 using fun s => Function.ne_iff.1 (h s)
  exact Function.ne_iff.2 ⟨J, Finset.prod_ne_zero_iff.2 fun s _ => w513829 s⟩
theorem w322833 (v : Fin d → ι → k) (J : Fin d → ι) (s : Fin d) (j : ι) : w401430 v (Function.update J s j) * v s (J s) = w401430 v J * v s j := by
  rw [w401430, w401430, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s), ← Finset.mul_prod_erase _ _ (Finset.mem_univ s), Function.update_self,
    Finset.prod_congr rfl fun t ht => congrArg (v t) (Function.update_of_ne (Finset.ne_of_mem_erase ht) j J)]
  ring
theorem w624790 {z : (Fin d → ι) → k} (h : z ≠ 0) : (∃ (c : k) (v : Fin d → ι → k), c ≠ 0 ∧ (∀ s, v s ≠ 0) ∧ z = c • w401430 v) ∨
    ∃ φ : ((Fin d → ι) → k) → k, v514832 (d + 1) φ ∧ (∀ v, φ (w401430 v) = 0) ∧ φ z ≠ 0 := by
  obtain ⟨A, hA⟩ := Function.ne_iff.1 h
  replace hA : z A ≠ 0 := hA
  refine or_iff_not_imp_right.2 fun n => ⟨z A / z A ^ d, fun s j => z (Function.update A s j), div_ne_zero hA (pow_ne_zero _ hA),
    fun s => Function.ne_iff.2 ⟨A s, by simpa using hA⟩, funext fun J => ?_⟩
  have := not_not.1 fun a => n ⟨_, ((v514832.v227210 fun _ => A).mul (v514832.co J)).v121055
    ((v514832.v227210 fun s => Function.update A s (J s)).mul (v514832.co A)), fun v => by
      have := Finset.prod_congr rfl fun s (_ : s ∈ Finset.univ) => w322833 v A s (J s)
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at this
      exact sub_eq_zero.2 this.symm, a⟩
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sub_eq_zero] at this
  rw [Pi.smul_apply, smul_eq_mul, w401430, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hA), mul_comm, this, mul_comm]
theorem w228768 [Fintype ι] [Nonempty ι] (p : Fin d → MvPolynomial ι k) (h : ∀ s, (p s).IsHomogeneous δ) :
    ∃ φ : ((Fin d → ι) → k) → k, v514832 δ φ ∧ ∀ v, φ (w401430 v) = ∏ s, eval (v s) (p s) := by
  classical
  have w : ∀ α : ι →₀ ℕ, ∑ i, α i = δ → ∃ a : Fin δ → ι, ∀ v : ι → k, ∏ i, v i ^ α i = ∏ r, v (a r) := fun α h =>
    have e : (Σ i, Fin (α i)) ≃ Fin δ := Fintype.equivFinOfCardEq (by simp [h])
    ⟨fun r => (e.symm r).1, fun v => by rw [← e.prod_comp]; simp [Fintype.prod_sigma]⟩
  choose! a ha using w
  refine ⟨_, v514832.v078602 (Fintype.piFinset fun s => (p s).support) (fun A => ∏ s, (p s).coeff (A s))
    fun A => v514832.v227210 fun r s => a (A s) r, fun v => ?_⟩
  simp only [eval_eq', Finset.prod_univ_sum, Finset.prod_mul_distrib, w401430]
  refine Finset.sum_congr rfl fun A hA => congrArg _ (Finset.prod_comm.trans (Finset.prod_congr rfl fun s _ => (ha _ ?_ _).symm))
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h s (mem_support_iff.1 (Fintype.mem_piFinset.1 hA s))

variable [Algebra ℚ k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
theorem v812463 (K : Type) [Field K] [NumberField K] (hd : Module.finrank ℚ K = d) (ε : (Fin d → ι × Fin d) ≃ τ) :
    ∃ (e : Fin d → K →ₐ[ℚ] k) (L : ((Fin d → ι) → k) → τ → k) (R : (τ → k) → (Fin d → ι) → k), (∀ t, v514832 1 (L · t)) ∧
      (∀ J, v514832 1 (R · J)) ∧ (∀ z, R (L z) = z) ∧ ∀ (x : ι → K) t, ∃ q : ℚ, L (w401430 fun s j => e s (x j)) t = q := by
  classical
  let b := Module.finBasisOfFinrankEq ℚ K hd
  have e : Fin d ≃ (K →ₐ[ℚ] k) := (Fintype.equivFinOfCardEq (by rw [AlgHom.card, hd])).symm
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin d) (Fin d) k, ∀ s t, ∑ a, U s a * e t (b a) = if s = t then 1 else 0 := by
    have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ k b e
    have h0 : (Algebra.embeddingsMatrixReindex ℚ k b e).det ≠ 0 := fun z => Algebra.discr_not_zero_of_basis ℚ b
      ((map_eq_zero (algebraMap ℚ k)).1 (by rw [h, z, zero_pow two_ne_zero]))
    refine ⟨(Algebra.embeddingsMatrixReindex ℚ k b e)⁻¹, fun s t => ?_⟩
    have := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h0)) s) t
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  refine ⟨e, fun z t => ∑ π : Equiv.Perm (Fin d), (∏ s, e (π s) (b (ε.symm t s).2)) * z fun s => (ε.symm t (π.symm s)).1,
    fun y J => ∑ a : Fin d → Fin d, (∏ s, U s (a s)) * y (ε fun s => (J s, a s)), fun t => v514832.v078602 _ _ fun _ => v514832.co _,
    fun J => v514832.v078602 _ _ fun _ => v514832.co _, fun z => funext fun J => ?_, fun x t => ?_⟩
  · simp only [Equiv.symm_apply_apply, Finset.mul_sum, ← mul_assoc, ← Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    have f : ∀ π : Equiv.Perm (Fin d), ∑ a : Fin d → Fin d, ∏ s, U s (a s) * e (π s) (b (a s)) = ∏ s, if s = π s then (1 : k) else 0 :=
      fun π => (Fintype.prod_sum fun s a => U s a * e (π s) (b a)).symm.trans (Finset.prod_congr rfl fun s _ => hU _ _)
    simp only [← Finset.sum_mul, f]
    rw [Finset.sum_eq_single 1 (fun π _ h => ?_) (by simp)]
    · simp [Equiv.Perm.one_def]
    · obtain ⟨s, hs⟩ := not_forall.1 fun a => h (Equiv.ext a)
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right fun a => hs a.symm), zero_mul]
  · have : IsAlgClosure ℚ k := ⟨inferInstance, inferInstance⟩
    obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ)
      (∑ π : Equiv.Perm (Fin d), ∏ s, e (π s) (b (ε.symm t s).2 * x (ε.symm t s).1))).2 fun γ => by
      let ρ : Equiv.Perm (Fin d) := e.trans ((AlgEquiv.arrowCongr .refl γ).trans e.symm)
      rw [map_sum, ← Equiv.sum_comp (Equiv.mulLeft ρ) fun π : Equiv.Perm (Fin d) => ∏ s, e (π s) (b (ε.symm t s).2 * x (ε.symm t s).1)]
      refine Finset.sum_congr rfl fun π _ => (map_prod _ _ _).trans (Finset.prod_congr rfl fun s _ => ?_)
      simp [ρ]
    refine ⟨q, Eq.trans (Finset.sum_congr rfl fun π _ => ?_) (hq.symm.trans (eq_ratCast _ _))⟩
    rw [w401430, ← Equiv.prod_comp π fun s => e s (x (ε.symm t (π.symm s)).1)]
    simp only [map_mul, Finset.prod_mul_distrib, Equiv.symm_apply_apply]

structure w114112 (k : Type) [Field k] (M δ e n : ℕ) where
  g : Fin (M + 1) → MvPolynomial (Fin (M + 1)) k
  hom : ∀ j, (g j).IsHomogeneous δ
  S : Set (Fin (M + 1) → k)
  mem : ∀ x ∈ S, x ≠ 0 ∧ (∀ j, ∃ q : ℚ, x j = q) ∧ v644959 g x ∈ S ∧ w682678 (v644959 g) x
  nd : ∀ y, y ≠ 0 → v644959 g y = 0 → ∃ P : MvPolynomial (Fin (M + 1)) k, P.IsHomogeneous e ∧ (∀ x ∈ S, eval x P = 0) ∧ eval y P ≠ 0
  u : Fin (n + 1) → S
  inj : ∀ a b (c : k), (u a).1 = c • (u b).1 → a = b
theorem w562050 (N d : ℕ) : ∃ M, ∀ (δ n : ℕ) (K : Type) [Field K] [NumberField K] (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
    (∀ j, (F j).IsHomogeneous δ) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) → Module.finrank ℚ K = d →
    (n : ℕ∞) < {x : Projectivization K (Fin (N + 1) → K) | w682678 (v644959 F) x.rep}.encard → Nonempty (w114112 k M δ (d + 1) n) := by
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card (Fin d → Fin (N + 1) × Fin d) = M + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨fun s => (0, s)⟩).ne'
  refine ⟨M, fun δ n K _ _ F hF nd hd hn => ?_⟩
  obtain ⟨e, L, R, hL, hR, w909851, w022064⟩ := v812463 (k := k) K hd (Fintype.equivFinOfCardEq hM)
  have s₀ : Fin d := ⟨0, hd ▸ Module.finrank_pos⟩
  let p : Fin d → Fin (N + 1) → MvPolynomial (Fin (N + 1)) k := fun s j => map (e s : K →+* k) (F j)
  have w153357 : ∀ s v, v644959 (p s) v = 0 → v = 0 := fun s v h => by
    let := (e s : K →+* k).toAlgebra
    have : IsScalarTower ℚ K k := .of_algebraMap_eq fun a => ((e s).commutes a).symm
    have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := k) K
    let j : k →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
    refine funext fun i => (map_eq_zero j).1 (congrFun (nd (fun i => j (v i)) fun i => ?_) i)
    rw [← comp_aeval_apply, map_eq_zero, aeval_def, ← eval_map]
    exact congrFun h i
  have w855738 : ∀ s x j, eval (fun j => e s (x j)) (p s j) = e s (v644959 F x j) := fun s x j =>
    (map_eval (e s : K →+* k) x (F j)).symm
  have e0 : ∀ s (x : Fin (N + 1) → K), x ≠ 0 → (fun j => e s (x j)) ≠ 0 := fun s x h a => h (funext fun j => (map_eq_zero (e s)).1 (congrFun a j))
  choose G hG hG' using fun J : Fin d → Fin (N + 1) => w228768 (fun s => p s (J s)) fun s => (hF _).map _
  choose g hg hg' using fun t => ((hL t).comp (Φ := fun z J => G J z) hG).comp hR
  let T : (Fin (N + 1) → K) → (Fin d → Fin (N + 1)) → k := fun x => w401430 fun s j => e s (x j)
  have act : ∀ x, v644959 g (L (T x)) = L (T (v644959 F x)) := fun x => funext fun t => (hg' t _).trans (by
    simp only [w909851, T, hG', w855738]; rfl)
  have w046264 : ∀ (c : k) z, L (c • z) = c • L z := fun c z => funext fun t => ((hL t).smul c z).trans (by rw [pow_one]; rfl)
  have w670450 : Function.Injective L := Function.LeftInverse.injective w909851
  have w763331 : L 0 = 0 := by simpa using w046264 0 0
  have sc : Function.Semiconj (fun x => L (T x)) (v644959 F) (v644959 g) := fun x => (act x).symm
  obtain ⟨t, ht, w482155⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hn)
  have w589363 : t.Finite := Set.finite_of_encard_eq_coe (k := n + 1) w482155
  have := w589363.to_subtype
  have u : t ≃ Fin (n + 1) := Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, Set.ncard_def, w482155]; rfl)
  refine ⟨⟨g, fun j => by simpa using hg j, (fun x => L (T x)) '' {x | x ≠ 0 ∧ w682678 (v644959 F) x}, ?_, fun y w253539 h => ?_,
    fun a => ⟨_, _, ⟨(u.symm a).1.rep_nonzero, ht (u.symm a).2⟩, rfl⟩, fun a b c h => ?_⟩⟩
  · rintro _ ⟨x, ⟨x0, pr⟩, rfl⟩
    refine ⟨fun a => w391474 (e0 · x x0) (w670450 (a.trans w763331.symm)), w022064 x, ⟨_, ⟨fun a => e0 s₀ x x0 (w153357 s₀ _ (funext fun j => ?_)), pr.next hF⟩, sc x⟩, ?_⟩
    · exact (w855738 _ _ _).trans (by rw [a]; exact map_zero _)
    · obtain ⟨m, n, c, l, h⟩ := pr
      refine ⟨m, n, ∏ s, e s c, l, ?_⟩
      rw [← (sc.iterate_right n).eq, ← (sc.iterate_right m).eq, h, ← w046264]
      exact congrArg L (funext fun J => by simp [T, w401430, Finset.prod_mul_distrib])
  · by_cases c : y = L (R y)
    · rcases w624790 (z := R y) fun a => w253539 (by rw [c, a, w763331]) with ⟨c, v, c0, v0, a⟩ | ⟨φ, a, b, c⟩
      · refine absurd (funext fun J => ?_) (w391474 (v := fun s => v644959 (p s) (v s)) fun s a => v0 s (w153357 _ _ a))
        have : G J (R y) = 0 := congrFun (w670450 (((funext fun t => (hg' t y).symm).trans h).trans w763331.symm)) J
        rw [a, (hG J).smul, hG'] at this
        exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ c0)
      · obtain ⟨P, a, a'⟩ := a.comp hR
        refine ⟨P, by simpa using a, ?_, by rwa [a']⟩
        rintro _ ⟨x, -, rfl⟩
        simp only [a', w909851, T, b]
    · obtain ⟨t, c⟩ := Function.ne_iff.1 c
      obtain ⟨j, hj⟩ := Function.ne_iff.1 w253539
      obtain ⟨P, a, a'⟩ := (v514832.v227210 fun _ : Fin d => j).mul ((v514832.co t).v121055 ((hL t).comp hR))
      refine ⟨P, a, ?_, by rw [a']; exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => hj) (sub_ne_zero.2 c)⟩
      rintro _ ⟨x, -, rfl⟩
      simp only [a', w909851, sub_self, mul_zero]
  · refine u.symm.injective (Subtype.ext ?_)
    replace h : T (u.symm a).1.rep = c • T (u.symm b).1.rep := w670450 (h.trans (w046264 _ _).symm)
    generalize (u.symm a).1 = x, (u.symm b).1 = y at h
    have c0 : c ≠ 0 := by
      rintro rfl
      exact w391474 (e0 · _ x.rep_nonzero) (h.trans (zero_smul _ _))
    obtain ⟨i, hi⟩ := Function.ne_iff.1 y.rep_nonzero
    replace hi : y.rep i ≠ 0 := hi
    rw [← x.mk_rep, ← y.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨x.rep i / y.rep i, funext fun j => ?_⟩
    have a1 : T x.rep _ * _ = T x.rep _ * _ := w322833 (fun s j => e s (x.rep j)) (fun _ => i) s₀ j
    have a2 : T y.rep _ * _ = T y.rep _ * _ := w322833 (fun s j => e s (y.rep j)) (fun _ => i) s₀ j
    have a3 : T y.rep (fun _ => i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => (map_ne_zero (e s)).2 hi
    rw [h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at a1
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hi]
    refine (e s₀).injective (mul_left_cancel₀ (mul_ne_zero c0 a3) ?_)
    simp only [map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    linear_combination e s₀ (y.rep i) * a1 - c * e s₀ (x.rep i) * a2
end

open Filter
structure v792976 (k Q I : Type) [Field k] [Field Q] where
  U : Ultrafilter I
  π : (I → k) →+* Q
  rep : Q → I → k
  sec : ∀ a, π (rep a) = a
  eq : ∀ f g, π f = π g ↔ ∀ᶠ i in U, f i = g i
namespace v792976
variable {k Q I ι : Type} [Field k] [Field Q] [Fintype ι] (σ : v792976 k Q I)
theorem w041691 {a : Q} {f : I → k} (h : a = σ.π f) : ∀ᶠ i in σ.U, σ.rep a i = f i := (σ.eq _ _).1 ((σ.sec a).trans h)
theorem w803784 {a b : Q} : a = b ↔ ∀ᶠ i in σ.U, σ.rep a i = σ.rep b i := by rw [← σ.eq, σ.sec, σ.sec]
theorem w647756 : ∀ᶠ i in σ.U, σ.rep 0 i = 0 := σ.w041691 (f := 0) (map_zero _).symm
theorem w554532 (a b : Q) : ∀ᶠ i in σ.U, σ.rep (a * b) i = σ.rep a i * σ.rep b i :=
  σ.w041691 (f := σ.rep a * σ.rep b) (by rw [map_mul, σ.sec, σ.sec])
theorem w075572 (a : Q) : ∀ᶠ i in σ.U, σ.rep a i = 0 ↔ a = 0 := by
  rcases eq_or_ne a 0 with rfl | h
  · exact σ.w647756.mono fun i h => by simp [h]
  · exact (Ultrafilter.eventually_not.2 fun e => h ((σ.sec a).symm.trans (((σ.eq _ 0).2 e).trans (map_zero _)))).mono fun i e =>
      iff_of_false e h
omit [Fintype ι] in
theorem w940078 {a : ι → Q} (h : a ≠ 0) : ∀ᶠ i in σ.U, (fun j => σ.rep (a j) i) ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact (σ.w075572 (a j)).mono fun i h e => hj (h.1 (congrFun e j))
theorem w901553 (p : I → MvPolynomial ι k) {e : ℕ} (h : ∀ i, (p i).IsHomogeneous e) : ∃ P : MvPolynomial ι Q, P.IsHomogeneous e ∧
    (∀ α, ∀ᶠ i in σ.U, σ.rep (P.coeff α) i = (p i).coeff α) ∧
    ∀ x : ι → Q, ∀ᶠ i in σ.U, σ.rep (eval x P) i = eval (fun j => σ.rep (x j) i) (p i) := by
  obtain ⟨P, hP, e⟩ := w162014 p h
  refine ⟨MvPolynomial.map σ.π P, hP.map _, fun α => ?_, fun x => ?_⟩
  · exact (σ.w041691 (f := P.coeff α) (coeff_map _ _ _)).mono fun i h => h.trans (by rw [← e i, coeff_map]; rfl)
  · refine (σ.w041691 (f := eval (fun j => σ.rep (x j)) P) ?_).mono fun i h => h.trans ?_
    · refine Eq.trans ?_ (map_eval σ.π _ P).symm
      exact congrArg (fun y => eval y _) (funext fun j => (σ.sec (x j)).symm)
    · rw [← e i]
      exact map_eval (Pi.evalRingHom (fun _ => k) i) _ P
def w300491 (f : I → ι → MvPolynomial ι k) (J : Ideal (MvPolynomial ι Q)) (x : ι → Q) : Prop := x ≠ 0 ∧ (∀ P ∈ J, eval x P = 0) ∧
  (∀ j, ∀ᶠ i in σ.U, ∃ q : ℚ, σ.rep (x j) i = q) ∧ ∀ᶠ i in σ.U, w682678 (v644959 (f i)) fun j => σ.rep (x j) i
theorem w996675 [IsAlgClosed Q] [Algebra ℚ k] {M δ e : ℕ} (two : 2 ≤ δ) (n : I → ℕ) (hn : Tendsto n σ.U atTop) (A : ∀ i, w114112 k M δ e (n i)) :
    ∃ (δ κ : ℕ) (f : I → Fin (M + 1) → MvPolynomial (Fin (M + 1)) k) (F : Fin (M + 1) → MvPolynomial (Fin (M + 1)) Q)
      (J : Ideal (MvPolynomial (Fin (M + 1)) Q)), 2 ≤ δ ∧ (∀ i j, (f i j).IsHomogeneous δ) ∧
      (∀ j α, ∀ᶠ i in σ.U, σ.rep ((F j).coeff α) i = (f i j).coeff α) ∧ J.IsPrime ∧ (∀ P ∈ J, ∀ m, homogeneousComponent m P ∈ J) ∧
      (∀ P ∈ J, bind₁ F P ∈ J) ∧ (∀ x, (∀ P ∈ J, eval x P = 0) → v644959 F x = 0 → x = 0) ∧ 0 < κ ∧
      Algebra.trdeg Q (MvPolynomial (Fin (M + 1)) Q ⧸ J) = (κ + 1 : ℕ) ∧ (∀ x, σ.w300491 f J x → σ.w300491 f J (v644959 F x)) ∧
      ∀ (G : MvPolynomial (Fin (M + 1)) Q) e, G.IsHomogeneous e → G ∉ J → ∃ x, σ.w300491 f J x ∧ eval x G ≠ 0 := by
  let r : (Fin (M + 1) → Q) → I → Fin (M + 1) → k := fun x i j => σ.rep (x j) i
  have lm : ∀ {e : ℕ} (f : I → Fin (M + 1) → MvPolynomial (Fin (M + 1)) k), (∀ i j, (f i j).IsHomogeneous e) → ∃ F : Fin (M + 1) → MvPolynomial (Fin (M + 1)) Q,
      (∀ j, (F j).IsHomogeneous e) ∧ (∀ j α, ∀ᶠ i in σ.U, σ.rep ((F j).coeff α) i = (f i j).coeff α) ∧
      ∀ x, ∀ᶠ i in σ.U, r (v644959 F x) i = v644959 (f i) (r x i) := fun f hf => by
    choose F a b c using fun j => σ.w901553 (fun i => f i j) fun i => hf i j
    exact ⟨F, a, b, fun x => (eventually_all.2 fun j => c j x).mono fun i h => funext h⟩
  obtain ⟨F, hF, -, ev⟩ := lm (fun i => (A i).g) fun i => (A i).hom
  let S : Set (Fin (M + 1) → Q) := {x | ∀ᶠ i in σ.U, r x i ∈ (A i).S}
  have st : ∀ x ∈ S, v644959 F x ∈ S := fun x hx => (Eventually.and hx (ev x)).mono fun i a => a.2 ▸ ((A i).mem _ a.1).2.2.1
  have s0 : ∀ x ∈ S, x ≠ 0 := by
    rintro x hx rfl
    obtain ⟨i, a, b⟩ := (Eventually.and hx σ.w647756).exists
    exact ((A i).mem _ a).1 (funext fun _ => b)
  have nd : ∀ x, (∀ P ∈ w684590 S, eval x P = 0) → v644959 F x = 0 → x = 0 := fun x hx h => by_contra fun x0 => by
    have : ∀ i, ∃ P : MvPolynomial (Fin (M + 1)) k, P.IsHomogeneous e ∧ (∀ y ∈ (A i).S, eval y P = 0) ∧
        (r x i ≠ 0 ∧ v644959 (A i).g (r x i) = 0 → eval (r x i) P ≠ 0) := fun i => by
      by_cases c : r x i ≠ 0 ∧ v644959 (A i).g (r x i) = 0
      · exact ((A i).nd _ c.1 c.2).imp fun P h => ⟨h.1, h.2.1, fun _ => h.2.2⟩
      · exact ⟨0, isHomogeneous_zero _ _ _, fun _ _ => map_zero _, fun a => absurd a c⟩
    choose p p1 p2 w042049 using this
    obtain ⟨P, hP, -, w188036⟩ := σ.w901553 p p1
    have z := hx P (w051174 hP fun y hy => by
      obtain ⟨i, a, b, c⟩ := (Eventually.and hy ((w188036 y).and (σ.w075572 (eval y P)))).exists
      exact c.1 (b.trans (p2 i _ a)))
    obtain ⟨i, a, b, c, d⟩ := ((σ.w940078 x0).and ((ev x).and ((w188036 x).and σ.w647756))).exists
    rw [h] at b
    rw [z] at c
    exact w042049 i ⟨a, b.symm.trans (funext fun _ => d)⟩ (c.symm.trans d)
  have inf : ¬ w420065 S := by
    rintro ⟨T, t, hT⟩
    let v : ℕ → ∀ i, Fin (n i + 1) := fun a i => ⟨min a (n i), by omega⟩
    obtain ⟨ξ, hξ⟩ : ∃ ξ : ℕ → Fin (M + 1) → Q, ∀ a, ∀ᶠ i in σ.U, r (ξ a) i = ((A i).u (v a i)).1 :=
      ⟨fun a j => σ.π fun i => ((A i).u (v a i)).1 j, fun a =>
        (eventually_all.2 fun j => σ.w041691 (f := fun i => ((A i).u (v a i)).1 j) rfl).mono fun i h => funext h⟩
    have mem : ∀ a, ξ a ∈ S := fun a => (hξ a).mono fun i h => h ▸ ((A i).u (v a i)).2
    choose y hy c hc using fun a => hT _ (mem a)
    obtain ⟨a, b, l, q⟩ := t.exists_lt_map_eq_of_forall_mem hy
    have c0 : c b ≠ 0 := fun z => s0 _ (mem b) (by rw [hc b, z, zero_smul])
    have w : ∀ j, ξ a j = c a / c b * ξ b j := fun j => by
      rw [hc a, hc b, q, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ c0]
    obtain ⟨i, h1, h2, h3, h4⟩ := ((hξ a).and ((hξ b).and ((eventually_all.2 fun j => σ.w554532 (c a / c b) (ξ b j)).and
      (hn.eventually_ge_atTop b)))).exists
    have : min a (n i) = min b (n i) := congrArg Fin.val ((A i).inj (v a i) (v b i) (σ.rep (c a / c b) i) (by
      rw [← h1, ← h2]
      exact funext fun j => (congrArg (σ.rep · i) (w j)).trans (h3 j)))
    omega
  obtain ⟨m, m0, S', sub, pr, st', inf'⟩ := w281695 hF (by omega) st s0 nd inf
  obtain ⟨κ, w269957, w293545⟩ := dim (fun x h => s0 x (sub h)) inf'
  choose f hf w160708 using fun i => w340133 (A i).hom m
  obtain ⟨F', hF', co, w521630⟩ := lm f hf
  have it : ∀ m x, ∀ᶠ i in σ.U, r ((v644959 F)^[m] x) i = (v644959 (A i).g)^[m] (r x i) := fun m => by
    induction m with
    | zero => exact fun x => .of_forall fun _ => rfl
    | succ m ih => exact fun x => ((ih (v644959 F x)).and (ev x)).mono fun i a => by rw [Function.iterate_succ_apply, Function.iterate_succ_apply, a.1, a.2]
  have w344810 : ∀ x y, (∀ᶠ i in σ.U, r x i = r y i) → x = y := fun x y h => funext fun j => σ.w803784.2 (h.mono fun i a => congrFun a j)
  have w772004 : v644959 F' = (v644959 F)^[m] := by
    refine funext fun x => w344810 _ _ ?_
    filter_upwards [w521630 x, it m x] with i a b
    rw [w160708 i] at a
    exact a.trans b.symm
  have w258507 : ∀ m x, (∀ P ∈ w684590 S, eval x P = 0) → (v644959 F)^[m] x = 0 → x = 0 := fun m => by
    induction m with
    | zero => exact fun _ _ h => h
    | succ m ih => exact fun x a h => nd x a (ih _ (fun P b => (w279976 F x P).symm.trans (a _ (w930179 hF st P b))) h)
  rw [← w772004] at st'
  have mp := w930179 hF' st'
  have w408112 : ∀ x, (∀ P ∈ w684590 S', eval x P = 0) → v644959 F' x = 0 → x = 0 := fun x a h =>
    w258507 m x (fun P b => a P (w454684 sub b)) (w772004 ▸ h)
  refine ⟨δ ^ m, κ, f, F', w684590 S', two.trans (Nat.le_self_pow m0.ne' δ), hf, co, pr, w061940 S', mp, w408112, w269957, w293545, ?_, ?_⟩
  · rintro x ⟨x0, on, w022064, pre⟩
    refine ⟨fun a => x0 (w408112 x on a), fun P b => (w279976 F' x P).symm.trans (on _ (mp P b)), fun j => ?_,
      (Eventually.and pre (w521630 x)).mono fun i a => ?_⟩
    · choose p p1 p2 using fun i => w425222 (hf i j)
      obtain ⟨P, hP, -, w188036⟩ := σ.w901553 p p1
      have z := on _ (w051174 ((hF' j).sub hP) fun y hy => by
        rw [map_sub, sub_eq_zero]
        refine σ.w803784.2 ((Eventually.and (sub hy) (Eventually.and (sub (st' y hy)) ((w521630 y).and (w188036 y)))).mono fun i ⟨a, b, c, d⟩ => ?_)
        rw [c] at b
        exact (congrFun c j).trans (((p2 i _ ((A i).mem _ a).2.1).2 (((A i).mem _ b).2.1 j)).trans d.symm))
      rw [map_sub, sub_eq_zero] at z
      show ∀ᶠ i in σ.U, ∃ q : ℚ, σ.rep (eval x (F' j)) i = q
      rw [z]
      exact ((eventually_all.2 w022064).and (w188036 x)).mono fun i a => a.2 ▸ (p2 i _ a.1).1
    · show w682678 (v644959 (f i)) (r (v644959 F' x) i)
      rw [a.2]
      exact w682678.next (hf i) a.1
  · refine fun G e h g => by_contra fun c => g (w051174 h fun x hx => by_contra fun a => c ⟨x, ⟨s0 x (sub hx), fun P b => w924401 b hx,
      fun j => Eventually.mono (sub hx) fun i a => ((A i).mem _ a).2.1 j, Eventually.mono (sub hx) fun i a => ?_⟩, a⟩)
    show w682678 (v644959 (f i)) (r x i)
    rw [w160708 i]
    exact w682678.v480059 (A i).hom m0 ((A i).mem _ a).2.2.2

end v792976
end w740347.v035323

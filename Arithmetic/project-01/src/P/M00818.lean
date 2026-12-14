import P.M38759
set_option autoImplicit false

namespace w858682.w944558
open MvPolynomial IntermediateField Submodule w740347.w196953.J
noncomputable section
variable (k : Type) {L τ κ : Type} [Field k] [Field L] [Algebra k L] (y : τ → L) {N N' g : ℕ} {a b : L}
section
variable {k} {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : MvPolynomial τ k → Γ)
def w418446 (π : MvPolynomial τ k) : Prop := (∀ a, v a ≤ 1) ∧ v π < 1 ∧ ∀ a, ¬π ∣ a → v a = 1
def w842519 : Prop := ∀ P Q, Q ≠ 0 → (v P ≤ v Q ↔ P.totalDegree ≤ Q.totalDegree)
end
def w779882 (N : ℕ) (a : L) : Prop := ∀ (O : ValuationSubring L) γ, (∀ c, O.valuation (algebraMap k L c) ≤ 1) → 1 ≤ γ →
  (∀ i, O.valuation (y i) ≤ γ) → O.valuation a ≤ γ ^ N
def w161820 (N : ℕ) (a : L) : Prop := ∀ O : ValuationSubring L, (∀ π : MvPolynomial τ k, Prime π → w418446 (O.valuation ∘ aeval y) π →
  O.valuation (a * aeval y π) < 1) ∧ (w842519 (k := k) (O.valuation ∘ aeval y) → ∀ W : MvPolynomial τ k, W ≠ 0 → (τ → 1 ≤ W.totalDegree) →
    O.valuation a ≤ O.valuation (aeval y (W ^ N)))
variable {k y}
theorem w779882.mul (h : w779882 k y N a) (h' : w779882 k y N' b) : w779882 k y (N + N') (a * b) := fun O γ o p q => by
  rw [map_mul, pow_add]; exact mul_le_mul' (h O γ o p q) (h' O γ o p q)
theorem w779882.up (h : w779882 k y N a) (l : N ≤ N') : w779882 k y N' a := fun O γ o p q => (h O γ o p q).trans (pow_le_pow_right' p l)
theorem w779882.v227210 {ι : Type} {s : Finset ι} {f : ι → L} (h : ∀ i, w779882 k y N (f i)) : w779882 k y (N * s.card) (∏ i ∈ s, f i) := fun O γ o p q => by
  rw [map_prod, pow_mul]; exact Finset.prod_le_pow_card _ _ _ fun i _ => h i O γ o p q
theorem w779882.pow (h : w779882 k y N a) (n : ℕ) : w779882 k y (N * n) (a ^ n) := by simpa using w779882.v227210 (s := .range n) fun _ => h
theorem w779882.w455305 {P : MvPolynomial τ k} (h : P.totalDegree ≤ N) : w779882 k y N (aeval y P) := fun O γ o p q =>
  w788416 (o := o) (j := AlgHom.id k L) (span_le.2 (by rintro _ (rfl | ⟨i, rfl⟩); exacts [O.valuation.map_one.trans_le p, q i])) N (pp.2 ⟨P, h, rfl⟩)
theorem w418446.v858917 {O : ValuationSubring L} {π : MvPolynomial τ k} (t : w418446 (O.valuation ∘ aeval y) π) (h : w779882 k y N a) : O.valuation a ≤ 1 :=
  (h O 1 (fun c => by simpa using t.1 (C c)) le_rfl fun i => by simpa using t.1 (X i)).trans_eq (_root_.one_pow _)
theorem w842519.v858917 {O : ValuationSubring L} (t : @w842519 k _ _ _ _ (O.valuation ∘ aeval y)) (h : w779882 k y N a) {W : MvPolynomial τ k} (z : W ≠ 0)
    (l : τ → 1 ≤ W.totalDegree) : O.valuation a ≤ O.valuation (aeval y W) ^ N :=
  h O _ (fun c => by simpa using (t (C c) 1 one_ne_zero).2 (by simp)) (by simpa using (t 1 W z).2 (by simp))
    fun i => by simpa using (t (X i) W z).2 (by simpa using l i)
theorem w161820.mul (h : w161820 k y N a) (h' : w779882 k y N' b) : w161820 k y (N + N') (a * b) := fun O => ⟨fun π p t => by
  rw [mul_right_comm, map_mul]
  exact (mul_le_of_le_one_right' (t.v858917 h')).trans_lt ((h O).1 π p t), fun t W z l => by
  rw [pow_add, map_mul, map_mul, map_mul, map_pow _ _ N', map_pow _ _ N']
  exact mul_le_mul' ((h O).2 t W z l) (t.v858917 h' z l)⟩
theorem w779882.w113447 (h : w779882 k y N a) : w161820 k y N a := by
  simpa using w161820.mul (N := 0) (a := 1) (fun O => ⟨fun π _ t => by simpa using t.2.1, fun _ _ _ _ => by simp⟩) h
theorem lead {P : MvPolynomial (Option τ) k} (z : P ≠ 0) (d : P.totalDegree ≤ g) (e : aeval (fun o : Option τ => o.elim a y) P = 0) :
    ∃ Q : Polynomial (MvPolynomial τ k), Q ≠ 0 ∧ Q.natDegree ≤ g ∧ Q.eval₂ (aeval y).toRingHom a = 0 ∧ Q.leadingCoeff.totalDegree ≤ g ∧
      w779882 k y g (aeval y Q.leadingCoeff * a) := by
  have c := fun i => (totalDegree_coeff_optionEquivLeft_le k τ P i).trans d
  have r : (optionEquivLeft k τ P).eval₂ (aeval y).toRingHom a = 0 := Eq.trans (RingHom.congr_fun (show (Polynomial.eval₂RingHom _ a).comp
    (optionEquivLeft k τ).toRingHom = (aeval _).toRingHom from ringHom_ext (by simp) fun o => by cases o <;> simp) P) e
  refine ⟨_, (map_ne_zero_iff _ (optionEquivLeft k τ).injective).2 z, (natDegree_optionEquivLeft ..).trans_le
    ((degreeOf_le_totalDegree _ _).trans d), r, c _, fun O γ o p q => ?_⟩
  generalize optionEquivLeft k τ P = Q at c r
  replace c := fun i => w779882.w455305 (c i) O γ o p q
  rcases le_total (O.valuation a) 1 with l | l
  · exact (map_mul _ _ _).trans_le ((mul_le_of_le_one_right' l).trans (c _))
  refine le_of_mul_le_mul_right ?_ (pow_pos (zero_lt_one.trans_le l) Q.natDegree)
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at r
  rw [← map_pow, ← map_mul, mul_right_comm, show aeval y Q.leadingCoeff * _ = _ from eq_neg_of_add_eq_zero_right r, neg_mul,
    Valuation.map_neg, Finset.sum_mul]
  refine O.valuation.map_sum_le fun i m => ?_
  rw [mul_assoc, ← _root_.pow_succ, map_mul, map_pow, map_pow]
  exact mul_le_mul' (c i) (pow_le_pow_right' l (Finset.mem_range.1 m))
theorem w033404 {K : Type} [Field K] [CharZero K] [Algebra (MvPolynomial τ k) K] [IsFractionRing (MvPolynomial τ k) K] [Algebra K L]
    (e : ∀ P : MvPolynomial τ k, algebraMap K L (algebraMap _ K P) = aeval y P) {R : IntermediateField K L} {a : R} (h : w161820 k y N (a : L)) :
    ∃ Q : MvPolynomial τ k, Q.totalDegree ≤ N ∧ algebraMap _ K Q = Algebra.trace K R a := by
  let Ω := AlgebraicClosure K
  have inj := FaithfulSMul.algebraMap_injective (MvPolynomial τ k) K
  have key : ∀ (O : ValuationSubring Ω) (p : Ω → Prop), p 0 → (∀ s t, p s → p t → p (s + t)) → (∀ (σ : R →ₐ[K] Ω) (O' : ValuationSubring L),
      (O'.valuation.comap R.val.toRingHom).IsEquiv (O.valuation.comap σ.toRingHom) → p (σ a)) → p (algebraMap K Ω (Algebra.trace K R a)) :=
    fun O p p0 p1 p2 => by
      by_cases f : Module.Finite K R
      · rw [trace_eq_sum_embeddings Ω]
        exact Finset.sum_induction _ p p1 p0 fun σ _ => (w451013 _ _).elim (p2 σ)
      · rwa [Algebra.trace_eq_zero_of_not_exists_basis K fun ⟨_, ⟨b⟩⟩ => f (.of_basis b), LinearMap.zero_apply, map_zero]
  have e1 : ∀ P, aeval y P = R.val.toRingHom (algebraMap K R (algebraMap (MvPolynomial τ k) K P)) := fun P => (e P).symm
  generalize Algebra.trace K R a = f at key
  obtain ⟨Q, rfl⟩ : ∃ Q : MvPolynomial τ k, algebraMap _ K Q = f := by
    obtain ⟨P, Q, q, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial τ k) f
    obtain ⟨Q, P, c, r, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors Q (nonZeroDivisors.ne_zero q) P
    have q0 := mul_ne_zero_iff.1 (nonZeroDivisors.ne_zero q)
    rw [map_mul, map_mul, mul_div_mul_left _ _ ((map_ne_zero_iff _ inj).2 q0.1)] at key ⊢
    by_cases u : IsUnit Q
    · obtain ⟨c, rfl⟩ := u.dvd (a := P)
      exact ⟨c, by rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero_iff _ inj).2 q0.2)]⟩
    obtain ⟨π, i, Q, rfl⟩ := WfDvdMonoid.exists_irreducible_factor u q0.2
    obtain ⟨O, p1, p2, w042049⟩ := w609828 (f := (algebraMap K Ω).comp (algebraMap (MvPolynomial τ k) K)) ((algebraMap K Ω).injective.comp inj) i.prime
    simp only [RingHom.comp_apply] at p1 p2 w042049
    have := key O (fun s => O.valuation (s * algebraMap K Ω (algebraMap _ K π)) < 1) (by simp)
      (fun s t p q => by rw [add_mul]; exact O.valuation.map_add_lt p q) fun σ O' w => by
        simp only [← σ.commutes] at p1 p2 w042049 ⊢
        rw [← map_mul]
        refine w.lt_one_iff_lt_one.1 (((congrArg _ (congrArg (_ * ·) (e1 π))).ge).trans_lt ((h O').1 π i.prime ?_))
        simp only [w418446, Function.comp, e1]
        exact ⟨fun a => w.le_one_iff_le_one.2 (p1 a), w.lt_one_iff_lt_one.2 p2, fun a d => w.eq_one_iff_eq_one.2 (w042049 a d)⟩
    refine (this.not_ge (Eq.trans_le ?_ (mul_le_of_le_one_right' (p1 Q)))).elim
    rw [← map_mul, ← map_mul, ← map_mul, mul_assoc, ← map_mul, div_mul_cancel₀ _ ((map_ne_zero_iff _ inj).2 q0.2),
      w042049 _ fun d => i.not_isUnit (r (dvd_mul_right _ _) d)]
  obtain ⟨O, t⟩ := w518627 (τ := τ) (Ω := k) (algebraMap K Ω)
  obtain ⟨W, w579066, w247127, w187560⟩ : ∃ W : MvPolynomial τ k, W ≠ 0 ∧ W.totalDegree ≤ 1 ∧ ∀ _ : τ, 1 ≤ W.totalDegree := by
    rcases isEmpty_or_nonempty τ with _ | ⟨⟨i⟩⟩
    exacts [⟨1, one_ne_zero, by simp, isEmptyElim⟩, ⟨X i, X_ne_zero i, by simp, by simp⟩]
  refine ⟨Q, (((t Q _ (pow_ne_zero N w579066)).1 (key O (O.valuation · ≤ _) (by simp) (fun _ _ => O.valuation.map_add_le) fun σ O' w => ?_)).trans
    (totalDegree_pow _ _)).trans (mul_le_of_le_one_right' w247127), rfl⟩
  simp only [← σ.commutes] at t ⊢
  refine (w _ _).1 (((h O').2 (fun P Q q => ?_) W w579066 w187560).trans_eq (congrArg _ (e1 _)))
  simp only [Function.comp, e1]
  exact (w _ _).trans (t P Q q)
theorem pm {ι : Type} {s : Finset ι} {V : Submodule k L} {f : ι → L} (h : ∀ i, f i ∈ V ^ N) : ∏ i ∈ s, f i ∈ V ^ (N * s.card) := by
  classical
  rw [pow_mul, ← Finset.prod_const]
  induction s using Finset.induction with
  | empty => exact Submodule.one_le.1 le_rfl
  | insert i s n ih => rw [Finset.prod_insert n, Finset.prod_insert n]; exact mul_mem_mul (h _) ih
theorem w835024 {ι : Type} [Fintype ι] [DecidableEq ι] {V : Submodule k L} {A : Matrix ι ι L} (h : ∀ i j, A i j ∈ V ^ N) :
    A.det ∈ V ^ (N * Fintype.card ι) := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => zsmul_mem (pm fun _ => h _ _) _
theorem w395834 {K R : Type} [Field K] [Field R] [Algebra K R] [Fintype κ] {w : κ → R} (t : adjoin K (Set.range w) = ⊤)
    (h : ∀ l, ∃ Q : Polynomial K, Q ≠ 0 ∧ Q.natDegree ≤ g ∧ Q.aeval (w l) = 0) {c : K} (c0 : c ≠ 0) :
    ⊤ ≤ span K (Set.range fun e : κ → Fin (g + 1) => c • ∏ l, w l ^ (e l).1) := fun a _ => by
  obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval K w).le ((adjoin_toSubalgebra_of_isAlgebraic (by
    rintro _ ⟨l, rfl⟩; exact (h l).imp fun _ q => ⟨q.1, q.2.2⟩)).le (t.ge (mem_top (x := a))))
  have : ∀ l n, ∃ f : Fin (g + 1) → K, w l ^ n = ∑ i, f i • w l ^ i.1 := fun l n => by
    obtain ⟨Q, q0, w087246, w105579⟩ := h l
    refine ⟨fun i => (Polynomial.X ^ n % Q).coeff i, ?_⟩
    refine Eq.trans ?_ (Finset.sum_range fun i => ((Polynomial.X ^ n % Q : Polynomial K).coeff i : K) • w l ^ i)
    rw [← Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le
      ((Polynomial.natDegree_le_natDegree (Polynomial.degree_mod_lt _ q0).le).trans w087246)), EuclideanDomain.mod_eq_sub_mul_div]
    simp [w105579]
  choose f e using this
  classical
  rw [P.as_sum, map_sum]
  refine sum_mem fun m _ => ?_
  rw [show (aeval w).toRingHom _ = _ from aeval_monomial .., ← Algebra.smul_def, Finsupp.prod_fintype _ _ (by simp),
    Finset.prod_congr rfl fun l _ => e l _, Finset.prod_univ_sum]
  refine smul_mem _ _ (sum_mem fun p _ => ?_)
  rw [Finset.prod_smul, ← smul_mem_iff _ c0, smul_comm]
  exact smul_mem _ _ (subset_span ⟨p, rfl⟩)
def w236842 (g : ℕ) : ℕ := 3 * (g * g * (g + 1)) * ((g + 1) ^ g + 1)
theorem v537254 [CharZero k] [Fintype κ] {w : κ → L} (ind : AlgebraicIndependent k y) (c : Fintype.card κ ≤ g)
    (h : ∀ l, ∃ P : MvPolynomial (Option τ) k, P ≠ 0 ∧ P.totalDegree ≤ g ∧ aeval (fun o : Option τ => o.elim (w l) y) P = 0)
    (s : Set.range y ⊆ Set.range w) {Δ : MvPolynomial τ k} (d0 : Δ ≠ 0) (d : Δ.totalDegree ≤ g * g) : ∃ q : MvPolynomial κ k,
      q.totalDegree ≤ w236842 g ∧ aeval w q ≠ 0 ∧ ∀ a ∈ adjoin k (Set.range w), w161820 k y (g * g) (a * aeval y Δ) →
        ∃ p : MvPolynomial κ k, p.totalDegree ≤ w236842 g ∧ aeval w q * a = aeval w p := by
  classical
  obtain ⟨K, _, _, _, _, e⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra (MvPolynomial τ k) K) (_ : IsFractionRing (MvPolynomial τ k) K)
      (_ : Algebra K L), ∀ P : MvPolynomial τ k, algebraMap K L (algebraMap _ K P) = aeval y P :=
    have i : Function.Injective (aeval y : MvPolynomial τ k →ₐ[k] L).toRingHom := ind
    ⟨FractionRing (MvPolynomial τ k), _, _, inferInstance, (IsFractionRing.lift i).toAlgebra, IsFractionRing.lift_algebraMap i⟩
  have inj := FaithfulSMul.algebraMap_injective (MvPolynomial τ k) K
  have := charZero_of_injective_algebraMap inj
  choose Q q0 w087246 w105579 w358612 w862949 using fun l => (h l).elim fun _ p => lead p.1 p.2.1 p.2.2
  let R := adjoin K (Set.range w)
  let w' (l) : R := ⟨w l, subset_adjoin _ _ ⟨l, rfl⟩⟩
  obtain ⟨B, w747348, w583709, w462446⟩ := exists_linearIndependent K (Set.range fun e : κ → Fin (g + 1) =>
    algebraMap _ K (∏ l, (Q l).leadingCoeff ^ g) • ∏ l, w' l ^ (e l).1)
  have := ((Set.finite_range _).subset w747348).fintype
  have w810668 := w395834 (w := w') (g := g) (lift_injective R (by rw [lift_adjoin, lift_top, ← Set.range_comp]; rfl)) (fun l => ⟨(Q l).map
    (algebraMap _ K), (Polynomial.map_ne_zero_iff inj).2 (q0 l), Polynomial.natDegree_map_le.trans (w087246 l), (algebraMap R L).injective (by
      rw [← Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Polynomial.eval₂_map, map_zero,
        show (algebraMap K L).comp (algebraMap (MvPolynomial τ k) K) = (aeval y).toRingHom from RingHom.ext e]
      exact w105579 l)⟩) ((map_ne_zero_iff _ inj).2 (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) =>
        pow_ne_zero g (Polynomial.leadingCoeff_ne_zero.2 (q0 l))))
  obtain ⟨b, w623347⟩ : ∃ b : Module.Basis B K R, ∀ i, b i = i := ⟨.mk w462446 (by rwa [Subtype.range_coe, w583709]), Module.Basis.mk_apply _ _⟩
  have := Module.Finite.of_basis b
  have w246440 : Fintype.card B ≤ (g + 1) ^ g := ((Set.card_le_card w747348).trans (Fintype.card_range_le _)).trans (by
    simpa using Nat.pow_le_pow_right g.succ_pos c)
  let V := span k (insert 1 (Set.range w))
  have up : ∀ {i j}, i ≤ j → V ^ i ≤ V ^ j := pow_le_pow_right' (Submodule.one_le.2 (subset_span (.inl rfl)))
  have w165243 : ∀ {n} {P : MvPolynomial τ k}, P.totalDegree ≤ n → aeval y P ∈ V ^ n := fun h =>
    pow_le_pow_left' (span_mono (Set.insert_subset_insert s)) _ (pp.2 ⟨_, h, rfl⟩)
  have hb : ∀ i, w779882 k y (g * g * g) (b i : L) ∧ (b i : L) ∈ V ^ (g * g * (g + 1)) := fun i => by
    obtain ⟨x, hx⟩ := w747348 i.2
    rw [w623347, ← hx, show ((_ • _ : R) : L) = ∏ l, aeval y (Q l).leadingCoeff ^ g * w l ^ (x l).1 by
      simp [Algebra.smul_def, e, Finset.prod_mul_distrib, w']]
    refine ⟨(w779882.v227210 fun l => ?_).up (Nat.mul_le_mul_left _ c), up ((Nat.mul_le_mul_left _ c).trans_eq (by ring))
      (pm (N := g * g + g) fun l => ?_)⟩
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (x l).2)
      rw [show aeval y (Q l).leadingCoeff ^ g = _ ^ _ * _ ^ _ from (congrArg _ hj).trans (pow_add _ _ _), mul_right_comm, ← mul_pow]
      exact (((w862949 l).pow _).mul ((w779882.w455305 (w358612 l)).pow _)).up (by rw [← mul_add, ← hj])
    · rw [pow_add, pow_mul]
      exact mul_mem_mul (pow_mem_pow _ (w165243 (w358612 l)) _) (up (Nat.le_of_lt_succ (x l).2) (pow_mem_pow _ (subset_span (.inr ⟨l, rfl⟩)) _))
  have tr : ∀ (a : R) i, w161820 k y (g * g * (g + 1)) (a : L) → algebraMap K L (Algebra.trace K R (a * b i)) ∈ V ^ (3 * (g * g * (g + 1))) :=
    fun a i h => (w033404 e (a := a * b i) (h.mul (hb i).1)).elim fun P p => by
      rw [← p.2, e]; exact w165243 (p.1.trans (by nlinarith))
  have dt : ∀ A : Matrix B B K, (∀ i j, algebraMap K L (A i j) ∈ V ^ (3 * (g * g * (g + 1)))) → ∀ u ∈ V ^ (g * g * (g + 1)),
      algebraMap K L A.det * u ∈ V ^ w236842 g := fun A h u m => up (i := 3 * (g * g * (g + 1)) * Fintype.card B + _) (by
      rw [w236842]; nlinarith [Nat.mul_le_mul_left (3 * (g * g * (g + 1))) w246440])
        ((pow_add V _ _).ge (mul_mem_mul (RingHom.map_det (algebraMap K L) A ▸ w835024 (A := A.map _) h) m))
  have tb := fun i j => tr (b i) j ((hb i).1.up (by nlinarith)).w113447
  obtain ⟨q, r1, r2⟩ := pp.1 (dt (Algebra.traceMatrix K b) tb _ (w165243 (d.trans (Nat.le_mul_of_pos_right _ g.succ_pos))))
  refine ⟨q, r1, r2 ▸ mul_ne_zero ((map_ne_zero _).2 (Algebra.discr_not_zero_of_basis K b)) ((map_ne_zero_iff _ ind).2 d0), fun a m t => ?_⟩
  letI : Algebra k K := ((algebraMap (MvPolynomial τ k) K).comp C).toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq fun c => ((e (C c)).trans (aeval_C _ _)).symm
  let z : R := ⟨a * aeval y Δ, mul_mem ((adjoin_le_iff (T := R.restrictScalars k)).2 (subset_adjoin K _) m) (e Δ ▸ R.algebraMap_mem _)⟩
  have u := Matrix.cramer_eq_adjugate_mulVec (Algebra.traceMatrix K b) fun i => Algebra.trace K R (z * b i)
  conv_rhs at u => rw [← Algebra.traceMatrix_of_basis_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine (pp.1 ?_).imp fun _ p => ⟨p.1, p.2.symm⟩
  rw [r2, mul_assoc, mul_comm _ a, show a * _ = R.val z from rfl, ← b.sum_equivFun z, map_sum, Finset.mul_sum]
  refine sum_mem fun i _ => ?_
  rw [map_smul, Algebra.smul_def, ← mul_assoc, ← map_mul, ← show _ = _ * b.equivFun z i from congrFun u i, Matrix.cramer_apply]
  refine dt _ (fun j l => ?_) _ (hb i).2
  rw [Matrix.updateCol_apply]
  split_ifs
  exacts [tr z j (by simpa [mul_add, add_comm] using t.mul (w779882.w455305 (P := 1) (N := g * g * g) (by simp))), tb j l]
theorem hom {n : ℕ} {y : Fin (n + 1) → L} (z : y 0 ≠ 0) (P : MvPolynomial (Fin n) k) : ∃ (d : ℕ) (H : MvPolynomial (Fin (n + 1)) k),
    H.IsHomogeneous d ∧ bind₁ (Fin.cons 1 X) H = P ∧ aeval y H = y 0 ^ d * aeval (fun j : Fin n => y j.succ * (y 0)⁻¹) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, isHomogeneous_C _ a, by simp, by simp⟩
  | add a b p q =>
    obtain ⟨⟨d, H, p1, p2, w042049⟩, d', H', w087246, w105579, w358612⟩ := And.intro p q
    exact ⟨d + d', H * X 0 ^ d' + X 0 ^ d * H', (p1.mul (isHomogeneous_X_pow _ _)).add ((isHomogeneous_X_pow _ _).mul w087246),
      by simp [p2, w105579], by simp only [map_add, map_mul, map_pow, aeval_X, w042049, w358612]; ring⟩
  | mul_X a j p =>
    obtain ⟨d, H, p1, p2, w042049⟩ := p
    refine ⟨d + 1, H * X j.succ, p1.mul (isHomogeneous_X _ _), by simp [p2], ?_⟩
    simp only [map_mul, aeval_X, w042049]
    field_simp
    ring
theorem w777373 {n e l : ℕ} {y : Fin (n + 1) → L} (ind : AlgebraicIndependent k y) {D : Fin (n + 1) → Derivation k L L}
    (du : ∀ a b, D a (y b) = if a = b then 1 else 0) {s : Fin l → L} {c : L} (c0 : c ≠ 0) (h0 : w779882 k y N c) (h1 : ∀ i, w779882 k y N (c * s i))
    (e0 : 0 < e) (h : ∀ (O : ValuationSubring L) (u : Fin (n + 1) → L), (∀ c, algebraMap k L c ∈ O) ∧ u 0 ≠ 0 ∧ O.valuation (u 0) < 1 ∧
      (∀ P : MvPolynomial (Fin n) k, P ≠ 0 → O.valuation (aeval (fun i => u i.succ) P) = 1) → O.valuation a ^ e <
        O.valuation (Matrix.of fun a i => D a (u i) / u i).det ^ e * Finset.univ.sup fun i => O.valuation (s i)) : w161820 k y N (a * c) := fun O => by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero e0.ne'
  have sp : ∀ γ, O.valuation c ≤ γ → (∀ i, O.valuation (c * s i) ≤ γ) →
      O.valuation c ^ (e + 1) * (Finset.univ.sup fun i => O.valuation (s i)) ≤ γ ^ (e + 1) := fun γ p q => by
    rw [_root_.pow_succ, _root_.pow_succ, mul_assoc]
    exact mul_le_mul' (pow_le_pow_left' p e) (Finset.sup_induction (p := fun x => O.valuation c * x ≤ γ) ((mul_le_mul_right bot_le _).trans
      ((mul_zero _).trans_le zero_le'))
      (fun a p b q => by rcases max_choice a b with h | h <;> rwa [h]) fun i _ => map_mul O.valuation _ _ ▸ q i)
  have dt : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) L, (∀ i j, O.valuation (A i j) ≤ 1) → O.valuation A.det ≤ 1 := fun A h => by
    rw [O.valuation_le_one_iff, Matrix.det_apply']
    exact sum_mem fun σ _ => mul_mem (intCast_mem O _) (prod_mem fun i _ => (O.valuation_le_one_iff _).1 (h _ _))
  have ne : ∀ P : MvPolynomial _ k, P ≠ 0 → aeval y P ≠ 0 := fun P => (map_ne_zero_iff _ ind).2
  refine ⟨fun π p t => ?_, fun t W z w => ?_⟩
  · obtain ⟨i, m⟩ : π.vars.Nonempty := Finset.nonempty_iff_ne_empty.2 fun v => by
      rw [vars_eq_empty_iff_eq_C.1 v] at p
      exact p.not_unit ((Ne.isUnit (C_ne_zero.1 p.ne_zero)).map C)
    let U : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k := Fin.cons π fun j => X (i.succAbove j)
    have a1 : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → O.valuation (aeval (fun j => aeval y (U j.succ)) P) = 1 := fun P z => by
      have z' := (map_ne_zero_iff _ (rename_injective _ (Fin.succAbove_right_injective (p := i)))).2 z
      refine Eq.trans (by simp [U, aeval_rename, Function.comp_def]) (t.2.2 (rename i.succAbove P) fun ⟨Q, q⟩ => ?_)
      obtain ⟨j, -, r⟩ := mem_vars_rename i.succAbove P (j := i) (mem_vars_iff_degreeOf_ne_zero.2 (by
        rw [q, degreeOf_mul_eq p.ne_zero (right_ne_zero_of_mul (q ▸ z'))]
        exact fun r => mem_vars_iff_degreeOf_ne_zero.1 m (Nat.eq_zero_of_add_eq_zero_right r)))
      exact i.succAbove_ne j r
    have a2 : ∀ b (P : MvPolynomial _ k), O.valuation (D b (aeval y P)) ≤ 1 := fun b P => by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add a b s t => rw [map_add, map_add]; exact O.valuation.map_add_le s t
      | mul_X a j s =>
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        refine O.valuation.map_add_le ?_ ((map_mul _ _ _).trans_le (mul_le_one' (t.1 _) s))
        rw [aeval_X, du]
        split_ifs
        exacts [(mul_one (aeval y a)).symm ▸ t.1 a, by simp]
    have w647341 : ∀ j, U j ≠ 0 := Fin.cases p.ne_zero fun _ => X_ne_zero _
    have a3 := (congrArg O.valuation (Matrix.det_mul_row (fun j => aeval y (U j)) (.of fun a j => D a (aeval y (U j)) / aeval y (U j)))).ge.trans
      (dt _ fun a j => by rw [Matrix.of_apply, Matrix.of_apply, mul_div_cancel₀ _ (ne _ (w647341 j))]; exact a2 _ _)
    rw [map_mul, map_prod,
      Fin.prod_univ_succ, Finset.prod_eq_one fun j _ => by simpa using a1 (X j) (X_ne_zero j), mul_one] at a3
    have := mul_lt_mul_of_pos_right (h O (fun j => aeval y (U j)) ⟨fun c => (O.valuation_le_one_iff _).1 (by simpa using t.1 (C c)),
      ne _ p.ne_zero, t.2.1, a1⟩) (pow_pos (zero_lt_iff.2 (O.valuation.ne_zero_iff.2 (mul_ne_zero (ne _ p.ne_zero) c0))) (e + 1))
    rw [← mul_pow, ← map_mul, map_mul _ _ c, mul_pow, mul_mul_mul_comm, ← mul_pow, mul_comm _ c, ← mul_assoc] at this
    exact lt_of_pow_lt_pow_left' (e + 1) (this.trans_le ((mul_le_mul' (pow_le_one' ((mul_comm _ _).trans_le a3) _) ((mul_comm _ _).trans_le
      (sp 1 (t.v858917 h0) fun i => t.v858917 (h1 i)))).trans_eq (one_mul _)))
  have w253539 : ∀ j, y j ≠ 0 := fun j => by simpa using ne _ (X_ne_zero j)
  have w223984 : ∀ j, 1 < O.valuation (y j) := fun j => lt_of_not_ge fun h => absurd ((t (X j) 1 one_ne_zero).1 (by simpa using h)) (by simp)
  have y2 : ∀ b j, O.valuation (D b (y j)) ≤ O.valuation (y j) := fun b j => by rw [du]; split_ifs <;> simp [(w223984 j).le]
  have w501625 : ∀ b, O.valuation (D b (y 0)⁻¹) ≤ O.valuation (y 0)⁻¹ := fun b => w783424.1 (Eq.trans_le (by
    rw [← O.valuation.map_neg, Derivation.leibniz_inv, smul_eq_mul]
    congr 1
    field_simp) (w783424.2 (y2 b 0)))
  have := h O (Fin.cons (y 0)⁻¹ fun j => y j.succ * (y 0)⁻¹) ⟨fun c => (O.valuation_le_one_iff _).1 (by
    simpa using (t (C c) 1 one_ne_zero).2 (by simp)), inv_ne_zero (w253539 0), (map_inv₀ _ _).trans_lt (inv_lt_one_of_one_lt₀ (w223984 0)), fun P z => by
      obtain ⟨d, H, p, q, r⟩ := hom (w253539 0) P
      have z' : H ≠ 0 := fun e => z (by rw [← q, e, map_zero])
      have := ((t H (X 0 ^ d) (pow_ne_zero _ (X_ne_zero _))).2 (by simp [p.totalDegree z'])).antisymm
        ((t _ H z').2 (by simp [p.totalDegree z']))
      simp only [Function.comp, r, map_mul, map_pow, aeval_X] at this
      exact (mul_eq_left₀ (pow_ne_zero _ (zero_lt_one.trans (w223984 0)).ne')).1 this⟩
  rw [map_pow, map_pow]
  refine le_of_pow_le_pow_left₀ e.succ_ne_zero zero_le' (le_trans ?_ (sp _ (t.v858917 h0 z w) fun i => t.v858917 (h1 i) z w))
  rw [map_mul, mul_pow, mul_comm]
  exact mul_le_mul_right (this.le.trans (mul_le_of_le_one_left' (pow_le_one' (dt _ fun b j => w783424.2
    (Fin.cases (w501625 b) (fun j => w047662 (y2 b _) (w501625 b)) j)) _))) _
theorem den {l : ℕ} {s : Fin l → L} (w553964 : l ≤ g) (h : ∀ i, ∃ P : MvPolynomial (Option τ) k, P ≠ 0 ∧ P.totalDegree ≤ g ∧
    aeval (fun o : Option τ => o.elim (s i) y) P = 0) :
    ∃ Δ : MvPolynomial τ k, Δ ≠ 0 ∧ Δ.totalDegree ≤ g * g ∧ ∀ i, w779882 k y (g * g) (aeval y Δ * s i) := by
  choose Q q0 _ _ w358612 w862949 using fun l => (h l).elim fun _ p => lead p.1 p.2.1 p.2.2
  refine ⟨∏ i, (Q i).leadingCoeff, Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.leadingCoeff_ne_zero.2 (q0 i),
    (totalDegree_finset_prod _ _).trans ((Finset.sum_le_card_nsmul _ _ g fun i _ => w358612 i).trans (by
      simpa using Nat.mul_le_mul_right g w553964)), fun i => ?_⟩
  have := Finset.card_erase_add_one (Finset.mem_univ i)
  rw [Finset.card_fin] at this
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, mul_right_comm, map_prod]
  exact ((w862949 i).mul (w779882.v227210 fun j => w779882.w455305 (w358612 j))).up (by nlinarith)
end
end w858682.w944558

import P.M94713
set_option autoImplicit false

namespace w675311.w436107
open MvPolynomial
noncomputable section
variable {E R σ J : Type} [CommRing E] [CommRing R] [Algebra E R]
theorem v081207 {P : MvPolynomial σ E} {m : ℕ} (h : P.IsHomogeneous m) (c : R) (x : σ → R) : aeval (fun i => c * x i) P = c ^ m * aeval x P := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ a b => rw [map_add, map_add, a, b, mul_add]
  | monomial d r hr =>
    rw [aeval_monomial, aeval_monomial, ← hr]
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]
    ring
theorem v156560 (P : MvPolynomial σ E) (j : σ) : ∃ (m : ℕ) (Q : MvPolynomial σ E), Q.IsHomogeneous m ∧
    ∀ (F : Type) [CommRing F] [Algebra E F] (u : σ → F), u j = 1 → aeval u Q = aeval u P := by
  refine ⟨P.totalDegree, ∑ d ∈ Finset.range (P.totalDegree + 1), X j ^ (P.totalDegree - d) * homogeneousComponent d P, IsHomogeneous.sum _ _ _ fun d hd => ?_, fun F _ _ u h => ?_⟩
  · have := ((isHomogeneous_X E j).pow (P.totalDegree - d)).mul (homogeneousComponent_isHomogeneous d P)
    rwa [one_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd))] at this
  · conv_rhs => rw [← sum_homogeneousComponent P]
    simp only [map_sum, map_mul, map_pow, aeval_X, h, one_pow, one_mul]
structure w927134 (x : σ → R) (I : Ideal R) (D : MvPolynomial σ E → R) : Prop where
  add : ∀ f g, D (f + g) = D f + D g
  mul : ∀ f g, D (f * g) = aeval x f * D g + aeval x g * D f
  con : ∀ c, D (C c) = 0
  mem : ∀ f, D f ∈ I
variable {x : σ → R} {I : Ideal R} {D : MvPolynomial σ E → R}
theorem w927134.v393700 (h : w927134 x I D) (sq : ∀ a ∈ I, ∀ b ∈ I, a * b = 0) (f : MvPolynomial σ E) : aeval (fun i => x i + D (X i)) f = aeval x f + D f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [h.con, aeval_C, aeval_C, add_zero]
  | add p q a b => rw [map_add, map_add, h.add, a, b]; ring
  | mul_X p i a =>
    rw [map_mul, map_mul, h.mul, a, aeval_X, aeval_X]
    linear_combination sq _ (h.mem p) _ (h.mem (X i))
theorem lift {N c : ℕ} {G : J → v288669 N E} (w942729 : w802996 c G) {x : Fin N → R} (sq : ∀ a ∈ I, ∀ b ∈ I, a * b = 0) {b : Fin N} (w698452 : x b - 1 ∈ I) (w915862 : ∀ j, aeval x (G j) ∈ I) :
    ∃ y : Fin N → R, (∀ i, y i - x i ∈ I) ∧ ∀ j, aeval y (G j) = 0 := by
  let A : Ideal R :=
    { carrier := {a | ∃ D : v288669 N E → R, w927134 x I D ∧ ∀ j, a * aeval x (G j) + D (G j) = 0}
      zero_mem' := ⟨fun _ => 0, ⟨by simp, by simp, by simp, by simp⟩, by simp⟩
      add_mem' := fun ⟨D, h, q⟩ ⟨D', h', q'⟩ => ⟨fun f => D f + D' f, ⟨fun f g => by rw [h.add, h'.add]; ring, fun f g => by rw [h.mul, h'.mul]; ring,
        fun c => by rw [h.con, h'.con, add_zero], fun f => I.add_mem (h.mem f) (h'.mem f)⟩, fun j => by linear_combination q j + q' j⟩
      smul_mem' := fun r _ ⟨D, h, q⟩ => ⟨fun f => r * D f, ⟨fun f g => by rw [h.add]; ring, fun f g => by rw [h.mul]; ring,
        fun c => by rw [h.con, mul_zero], fun f => I.mul_mem_left r (h.mem f)⟩, fun j => by rw [smul_eq_mul]; linear_combination r * q j⟩ }
  have w008801 : ∀ f ∈ gen G, aeval x f ∈ I := fun f m => (Ideal.span_le (I := I.comap (aeval x : v288669 N E →ₐ[E] R))).2 (Set.forall_mem_range.2 w915862) m
  obtain ⟨D, h, q⟩ : (1 : R) ∈ A := (Ideal.eq_top_iff_one A).1 (by_contra fun n => by
    obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal A n
    let _i : Field (R ⧸ M) := Ideal.Quotient.field M
    have w794519 : ∀ a ∈ I, a ∈ M := fun a m => (hM.isPrime.mem_or_mem (sq a m a m ▸ M.zero_mem)).elim id id
    have ev : ∀ f : v288669 N E, eval₂ (algebraMap E (R ⧸ M)) (fun i => Ideal.Quotient.mk M (x i)) f = Ideal.Quotient.mk M (aeval x f) := fun f =>
      (comp_aeval_apply x (Ideal.Quotient.mkₐ E M) f).symm
    obtain ⟨ι, κ, u, hu, n0⟩ := w942729 (R ⧸ M) (algebraMap E _) (fun i => Ideal.Quotient.mk M (x i)) ⟨fun z => by
      have := Ideal.Quotient.eq.2 (w794519 _ w698452)
      rw [show Ideal.Quotient.mk M (x b) = 0 from congrFun z b, map_one] at this
      exact zero_ne_one this, fun f m => (ev f).trans (Ideal.Quotient.eq_zero_iff_mem.2 (w794519 _ (w008801 f m)))⟩
    refine n0 ((ev _).trans (Ideal.Quotient.eq_zero_iff_mem.2 (le ?_)))
    let T : Matrix (Fin c) (Fin c) R := Matrix.of fun i j => aeval x (pderiv (κ j) (G (ι i)))
    have w277076 : aeval x (v015178 G ι κ) = T.det := AlgHom.map_det _ _
    obtain ⟨w, w682809, hw⟩ : ∃ w : Fin c → R, (∀ j, w j ∈ I) ∧ ∀ i, T.det * aeval x (G (ι i)) + ∑ j, T i j * w j = 0 := by
      refine ⟨-T.adjugate.mulVec fun i => aeval x (G (ι i)), fun j => I.neg_mem (show ∑ i, T.adjugate j i * aeval x (G (ι i)) ∈ I from I.sum_mem fun i _ => I.mul_mem_left _ (w915862 _)), fun i => ?_⟩
      have := congrFun (Matrix.mulVec_neg (T.adjugate.mulVec fun i => aeval x (G (ι i))) T) i
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec] at this
      exact (congrArg _ this).trans (add_neg_cancel _)
    have h : w927134 x I fun f : v288669 N E => ∑ j, aeval x (pderiv (κ j) f) * w j :=
      ⟨fun f g => by simp only [map_add, add_mul, Finset.sum_add_distrib], fun f g => by
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc],
        fun c => by simp only [pderiv_C, map_zero, zero_mul, Finset.sum_const_zero], fun f => I.sum_mem fun j _ => I.mul_mem_left _ (w682809 j)⟩
    obtain ⟨D, h, hD⟩ : ∃ D : v288669 N E → R, w927134 x I D ∧ ∀ i, T.det * aeval x (G (ι i)) + D (G (ι i)) = 0 := ⟨_, h, hw⟩
    have k : ∀ f ∈ gen (G ∘ ι), aeval x f ∈ I ∧ T.det * aeval x f + D f = 0 := fun f m => by
      induction m using Submodule.span_induction with
      | mem f m => obtain ⟨i, rfl⟩ := m; exact ⟨w915862 _, hD i⟩
      | zero => exact ⟨by simp, by rw [map_zero, mul_zero, zero_add, ← C_0, h.con]⟩
      | add f g _ _ a b => rw [map_add, h.add]; exact ⟨I.add_mem a.1 b.1, by linear_combination a.2 + b.2⟩
      | smul r f _ a => rw [smul_eq_mul, map_mul, h.mul]; exact ⟨I.mul_mem_left _ a.1, by linear_combination aeval x r * a.2 + sq _ a.1 _ (h.mem r)⟩
    refine ⟨fun f => aeval x u * D f, ⟨fun f g => by rw [h.add]; ring, fun f g => by rw [h.mul]; ring,
        fun c => by rw [h.con, mul_zero], fun f => I.mul_mem_left _ (h.mem f)⟩, fun j => ?_⟩
    have := (k _ (hu j)).2
    rw [map_mul, h.mul, sq _ (w915862 j) _ (h.mem u)] at this
    rw [map_mul, w277076]
    linear_combination this)
  exact ⟨_, fun i => by rw [add_sub_cancel_left]; exact h.mem (X i), fun j => (h.v393700 sq _).trans (by rw [← q j, one_mul])⟩
theorem v275329 {E B : Type} [Field E] [CommRing B] [Algebra E B] {N c d : ℕ} {G : J → v288669 N E} (w942729 : w802996 c G) (hG : ∀ j, (G j).IsHomogeneous d) {v : Fin N → B}
    (sj : Function.Surjective (aeval v : v288669 N E →ₐ[E] B)) {b : Fin N} (vb : v b = 1) (g : ∀ (f : v288669 N E) (k : ℕ), f.IsHomogeneous k → (v795985 (gen G) f ↔ aeval v f = 0)) :
    Algebra.Smooth E B := by
  refine ⟨.of_comp_surjective fun R _ _ I hI f => ?_, Algebra.FinitePresentation.of_finiteType.1 (.of_surjective _ sj)⟩
  have sq : ∀ a ∈ I, ∀ b ∈ I, a * b = 0 := fun a p b q => Ideal.mem_bot.1 (hI ▸ pow_two I ▸ Ideal.mul_mem_mul p q)
  choose x hx using fun i => Ideal.Quotient.mk_surjective (f (v i))
  have ev : ∀ P : v288669 N E, Ideal.Quotient.mk I (aeval x P) = f (aeval v P) := fun P =>
    (comp_aeval_apply x (Ideal.Quotient.mkₐ E I) P).trans (by rw [comp_aeval_apply, ← _root_.funext hx]; rfl)
  have w698452 : x b - 1 ∈ I := Ideal.Quotient.eq.1 (by rw [hx, vb, map_one, map_one])
  obtain ⟨y, hy, w649716⟩ := lift w942729 sq w698452 fun j => Ideal.Quotient.eq_zero_iff_mem.1 (by
    rw [ev, (g _ d (hG j)).1 fun l => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩, map_zero])
  have yb : y b - 1 ∈ I := by have := I.add_mem (hy b) w698452; rwa [sub_add_sub_cancel] at this
  have u1 : (2 - y b) * y b = 1 := by linear_combination -sq _ yb _ yb
  have le : RingHom.ker (aeval v : v288669 N E →ₐ[E] B).toRingHom ≤ RingHom.ker (aeval (fun i => (2 - y b) * y i) : v288669 N E →ₐ[E] R).toRingHom := fun P m => by
    obtain ⟨k, Q, hQ, q⟩ := v156560 P b
    obtain ⟨e, he⟩ := (g Q k hQ).2 ((q B v vb).trans m) b
    have := (Ideal.span_le (I := RingHom.ker (aeval (fun i => (2 - y b) * y i) : v288669 N E →ₐ[E] R))).2
      (Set.forall_mem_range.2 fun j => show aeval _ (G j) = 0 by rw [v081207 (hG j), w649716, mul_zero]) he
    rw [RingHom.mem_ker, map_mul, map_pow, aeval_X, u1, one_pow, one_mul, q R _ u1] at this
    exact this
  refine ⟨AlgHom.liftOfSurjective _ sj _ le, AlgHom.ext fun a => ?_⟩
  obtain ⟨P, rfl⟩ := sj a
  rw [AlgHom.comp_apply, AlgHom.liftOfSurjective_apply, comp_aeval_apply, comp_aeval_apply]
  congr 2
  funext i
  rw [← hx]
  refine Ideal.Quotient.eq.2 ?_
  rw [show (2 - y b) * y i - x i = y i - x i - y i * (y b - 1) by ring]
  exact I.sub_mem (hy i) (I.mul_mem_left _ yb)
theorem w667821 {E L : Type} [Field E] [Field L] [Algebra E L] {N c d : ℕ} {G : J → v288669 N E} (w942729 : w802996 c G) (hG : ∀ j, (G j).IsHomogeneous d) {z : Fin N → L} {b : Fin N}
    (w965372 : z b ≠ 0) (g : ∀ (f : v288669 N E) (k : ℕ), f.IsHomogeneous k → (v795985 (gen G) f ↔ aeval z f = 0)) :
    Algebra.Smooth E (Algebra.adjoin E (Set.range fun i => z i / z b)) := by
  let B := Algebra.adjoin E (Set.range fun i => z i / z b)
  let v : Fin N → B := fun i => ⟨z i / z b, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have ev : ∀ P : v288669 N E, ((aeval v P : B) : L) = aeval (fun i => z i / z b) P := fun P => comp_aeval_apply v B.val P
  refine v275329 w942729 hG (v := v) (fun a => ?_) (b := b) (Subtype.ext (div_self w965372)) fun f k h => (g f k h).trans ?_
  · obtain ⟨P, hP⟩ := (Algebra.adjoin_range_eq_range_aeval E _).le a.2
    exact ⟨P, Subtype.ext ((ev P).trans hP)⟩
  · rw [Subtype.ext_iff, ev]
    simp only [div_eq_inv_mul, v081207 h]
    exact ⟨fun u => by rw [u, mul_zero]; rfl, fun u => (mul_eq_zero.1 u).resolve_left (pow_ne_zero k (inv_ne_zero w965372))⟩
end
end w675311.w436107

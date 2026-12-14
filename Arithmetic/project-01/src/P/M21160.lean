import P.M89560
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w091329
open MvPolynomial w955610 E291425 w901613.w546555
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
noncomputable section

theorem v068534 (S : Finset w687479) : ∃ T : Finset w047994, T.card ≤ S.card + 1 ∧
    ∀ a : w047994, (a.rep 0 ≠ 0 → a.rep 1 / a.rep 0 ∈ S) → a ∈ T := by
  classical
  refine ⟨insert (.mk w687479 ![0, 1] fun e => one_ne_zero (congrFun e 1))
    (S.image fun P => .mk w687479 ![1, P] fun e => one_ne_zero (congrFun e 0)),
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le), fun a h => Finset.mem_insert.2 ?_⟩
  by_cases z : a.rep 0 = 0
  · refine .inl (a.mk_rep.symm.trans ((Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨a.rep 1, ?_⟩))
    funext i
    fin_cases i <;> simp [z]
  · exact .inr (Finset.mem_image.2 ⟨_, h z, (a.mk_rep.symm.trans
      ((Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨a.rep 0, (w667821 z).symm⟩)).symm⟩)

theorem w963092 {p : Polynomial w687479} {P : w687479} (h : p.eval P = 0) (h' : p.derivative.eval P = 0) :
    (Polynomial.X - Polynomial.C P) ^ 2 ∣ p := by
  obtain ⟨r, rfl⟩ := Polynomial.dvd_iff_isRoot.2 h
  rw [sq]
  exact mul_dvd_mul_left _ (Polynomial.dvd_iff_isRoot.2 (by simpa using h'))

def v642264 {k : Type} [Field k] (i : Fin 2) (α : k) : w704041 k 2 := X i.succ - C α * X 0

theorem w989991 {k : Type} [Field k] (i j : Fin 2) (α : k) : pderiv j.succ (v642264 i α) = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [v642264, h, Pi.single_apply, (Fin.succ_ne_zero j).symm]

theorem w854463 {k : Type} [Field k] (i : Fin 2) (α : k) : w042895 (v642264 i α) :=
  (w042895.w647353 ((isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _)) fun e => one_ne_zero
    (((w989991 i i α).trans (if_pos rfl)).symm.trans ((congrArg (pderiv i.succ) e).trans (map_zero _)))).1

theorem w545799 {k : Type} [Field k] {A B : w704041 k 2} (hA : w042895 A) (hB : w042895 B) (h : IsRelPrime A B) (i : Fin 2) :
    ∃ R : Finset k, ∀ y : Fin 3 → k, y 0 ≠ 0 → eval y A = 0 → eval y B = 0 → ∃ α ∈ R, eval y (v642264 i α) = 0 := by
  classical
  obtain ⟨ρ, U, V, h0, e⟩ := elim hA hB h 0 i.succ (Fin.succ_ne_zero i).symm
  refine ⟨ρ.roots.toFinset, fun y w253539 a b => ⟨(y 0)⁻¹ * y i.succ, Multiset.mem_toFinset.2
    ((Polynomial.mem_roots h0).2 ?_), by simp [v642264, mul_right_comm _ _ (y 0), w253539]⟩⟩
  have := e k ((y 0)⁻¹ • y) (inv_mul_cancel₀ w253539)
  rw [w399216 hA.2, w399216 hB.2, show aeval y A = 0 from a, show aeval y B = 0 from b] at this
  simpa [Polynomial.coe_aeval_eq_eval] using this

theorem v094498 {A B : w704041 Q 2} (hA : w042895 A) (hB : w042895 B) (h : IsRelPrime A B) (i : Fin 2) : ∃ R : Finset Q,
    ∀ᶠ n in w769829, ∀ p : Fin 3 → w687479, p 0 ≠ 0 → eval p (v387518 n A) = 0 → eval p (v387518 n B) = 0 →
      ∃ α ∈ R, eval p (v387518 n (v642264 i α)) = 0 := by
  obtain ⟨R, hR⟩ := w545799 hA hB h i
  refine ⟨R, w601926 fun y => ?_⟩
  by_cases h0 : y 0 = 0
  · exact (w185373.1 h0).mono fun n e c => absurd e c
  by_cases h1 : eval y A = 0
  swap
  · exact (w709680 (mt w712243.2 h1)).mono fun n e _ c => absurd c e
  by_cases h2 : eval y B = 0
  swap
  · exact (w709680 (mt w712243.2 h2)).mono fun n e _ _ c => absurd c e
  obtain ⟨α, a, e⟩ := hR y h0 h1 h2
  exact (w712243.1 e).mono fun n e _ _ _ => ⟨α, a, e⟩

theorem v969489 {k : Type} [Field k] [CharZero k] {A : w704041 k 2} (h : Squarefree A) :
    ∃ l : k, IsRelPrime A (pderiv 0 A + (C l * pderiv 1 A + C (l ^ 2) * pderiv 2 A)) := by
  have fin : ∀ π ∈ {π | π ∈ UniqueFactorizationMonoid.factors A},
      {l : k | π ∣ pderiv 0 A + (C l * pderiv 1 A + C (l ^ 2) * pderiv 2 A)}.Finite := fun π hπ => by
    have p := UniqueFactorizationMonoid.prime_of_factor π hπ
    obtain ⟨c, hc⟩ := E291425.w006135 p h (UniqueFactorizationMonoid.dvd_of_mem_factors hπ)
    haveI := (Ideal.span_singleton_prime p.ne_zero).2 p
    have z : ∀ x, Ideal.Quotient.mk (Ideal.span {π}) x = 0 ↔ π ∣ x := fun x =>
      Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
    generalize Ideal.Quotient.mk (Ideal.span {π}) = ψ at z
    refine ((Polynomial.finite_setOf_isRoot (p := Polynomial.C (ψ (pderiv 0 A)) + (Polynomial.X *
      Polynomial.C (ψ (pderiv 1 A)) + Polynomial.X ^ 2 * Polynomial.C (ψ (pderiv 2 A)))) fun e => hc ((z _).1 ?_)).preimage
      (ψ.comp C).injective.injOn).subset fun l hl => ?_
    · have := congrArg (Polynomial.coeff · c) e
      fin_cases c <;> simpa [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] using this
    · have := (z _).2 hl
      simp only [map_add, map_mul, map_pow] at this
      simpa only [Set.mem_preimage, Set.mem_setOf_eq, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, RingHom.comp_apply] using this
  obtain ⟨l, hl⟩ := ((Multiset.finite_toSet _).biUnion fin).exists_notMem
  refine ⟨l, (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors h.ne_zero).2 fun d h1 h2 p => ?_⟩
  obtain ⟨π, a, b⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd h.ne_zero p.irreducible h1
  exact hl (Set.mem_biUnion a (b.symm.dvd.trans h2))

theorem w613539 {A : w704041 Q 2} (hA : w042895 A) (h : Squarefree A) : ∃ B, w042895 B ∧ IsRelPrime A B ∧ ∀ᶠ n in w769829,
    ∀ p : Fin 3 → w687479, eval p (v387518 n A) = 0 → (∀ i, eval p (pderiv i (v387518 n A)) = 0) → eval p (v387518 n B) = 0 := by
  by_cases u : IsUnit A
  · exact ⟨A, hA, u.isRelPrime_left, .of_forall fun _ _ e _ => e⟩
  obtain ⟨l, hl⟩ := v969489 h
  refine ⟨_, (w042895.w647353 (hA.2.pderiv.add ((hA.2.pderiv.C_mul _).add (hA.2.pderiv.C_mul _)))
    fun e => u (isRelPrime_zero_right.1 (e ▸ hl))).1, hl, ?_⟩
  filter_upwards [w364089 (pderiv 0 A) (C l * pderiv 1 A + C (l ^ 2) * pderiv 2 A),
    w364089 (C l * pderiv 1 A) (C (l ^ 2) * pderiv 2 A), w265935 (C l) (pderiv 1 A), w265935 (C (l ^ 2)) (pderiv 2 A),
    eventually_all.2 fun i => w235259 i A] with n h1 h2 h3 h4 h5 p _ e
  rw [h1, h2, h3, h4, h5, h5, h5, map_add, map_add, map_mul, map_mul, e, e, e, mul_zero, mul_zero, add_zero, add_zero]

theorem both {m : ℕ → ℕ} {ι : ℕ → Fin 3 → w704041 w687479 1} (co : Core m ι)
    (hm : Tendsto m w769829 atTop) {A B : w704041 Q 2} (hA : w042895 A) (hB : w042895 B)
    (h : IsRelPrime A B) : ∀ᶠ n in w769829, ∃ T : Finset w047994, T.card ≤ 8 * m n ∧ ∀ a : w047994, (∀ P p, a.rep 0 ≠ 0 →
      P = a.rep 1 / a.rep 0 → (p = fun i => (w117276 (ι n i)).eval P) → p 0 ≠ 0 →
        eval p (v387518 n A) = 0 ∧ eval p (v387518 n B) = 0 ∨ (∃ i : Fin 2, eval p (pderiv i.succ (v387518 n A)) ≠ 0) ∧
          (Polynomial.X - Polynomial.C P) ^ 2 ∣ aeval (fun i => w117276 (ι n i)) (v387518 n A)) → a ∈ T := by
  obtain ⟨R, hR⟩ := v094498 hA hB h 0
  obtain ⟨R', hR'⟩ := v094498 hA hB h 1
  let f : R × R' ⊕ Fin 2 → Fin 2 → w704041 Q 2 := Sum.elim (fun b => ![v642264 0 b.1, v642264 1 b.2]) ![![A, v642264 1 0], ![v642264 0 0, A]]
  have d := fun i j α => w989991 (k := Q) i j α
  have d0 : ∀ i α, pderiv 1 (v642264 i α) = _ := fun i α => d i 0 α
  have d1 : ∀ i α, pderiv 2 (v642264 i α) = _ := fun i α => d i 1 α
  have w630743 : ∀ b, w707046 (f (.inl b)) = C 1 := fun b => by simp [f, w707046, d0, d1]
  have w367541 : ∀ i : Fin 2, w707046 (f (.inr i)) = pderiv i.succ A := fun i => by fin_cases i <;> simp [f, w707046, d0, d1]
  filter_upwards [co _ f (by
      rintro (b | b) i
      · fin_cases i <;> exact w854463 _ _
      · fin_cases b <;> fin_cases i
        exacts [hA, w854463 _ _, w854463 _ _, hA]),
    hR, hR', eventually_all.2 fun b => w265935 (f b 0) (f b 1), eventually_all.2 fun i => w235259 i A,
    w656538 (τ := Fin 3) (1 : Q), w387222 (one_ne_zero : (1 : Q) ≠ 0), hm.eventually_ge_atTop 1]
    with n ⟨S, s1, s2⟩ r1 r2 c1 c2 w915672 w905775 m1
  obtain ⟨T, t1, t2⟩ := v068534 S
  refine ⟨T, by omega, fun a ha => t2 a fun a0 => s2 _ fun p0 => ?_⟩
  rcases ha _ _ a0 rfl rfl p0 with ⟨h1, h2⟩ | ⟨⟨i, h1⟩, h2⟩
  · obtain ⟨α, a1, a2⟩ := r1 _ p0 h1 h2
    obtain ⟨β, w747348, w583709⟩ := r2 _ p0 h1 h2
    refine ⟨.inl (⟨α, a1⟩, ⟨β, w747348⟩), by rw [w630743, w915672, eval_C]; exact w905775, ?_⟩
    rw [c1, map_mul, sq]
    exact mul_dvd_mul (Polynomial.dvd_iff_isRoot.2 ((w457270 _ _ _).trans a2))
      (Polynomial.dvd_iff_isRoot.2 ((w457270 _ _ _).trans w583709))
  · refine ⟨.inr i, by rw [w367541, c2]; exact h1, ?_⟩
    rw [c1, map_mul]
    fin_cases i
    exacts [h2.mul_right _, h2.mul_left _]

theorem w778328 (co : ∀ m ι (q : ℕ → w704041 w687479 2), (∀ n, w682678 (m n) (ι n) (q n)) → Tendsto m w769829 atTop → Core m ι) : w846011 := by
  refine fun _ => ⟨8, fun m ι q hp hm A hA _ => ⟨fun B hB _ h => (both (co m ι q hp hm) hm hA hB h).mono
    fun n ⟨T, t1, t2⟩ => ⟨T, t1, fun a h1 h2 => t2 a fun P p a0 e1 e2 _ => .inl ?_⟩, fun h => ?_⟩⟩
  · rw [show v749107 (ι n) a.rep = a.rep 0 ^ m n • p from _root_.funext fun i => by
      rw [e2, e1]; exact w455451 ((hp n).hom.1 i) a0] at h1 h2
    rw [v565175 (w985446 hA.2 n)] at h1
    rw [v565175 (w985446 hB.2 n)] at h2
    exact ⟨(mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (pow_ne_zero _ a0)),
      (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (pow_ne_zero _ a0))⟩
  obtain ⟨B, hB, c, e⟩ := w613539 hA h
  filter_upwards [both (co m ι q hp hm) hm hA hB c, e] with n ⟨T, t1, t2⟩ e
  refine ⟨T, t1, fun a ⟨h1, h2⟩ => t2 a fun P p a0 e1 e2 p0 => ?_⟩
  have hh := w985446 hA.2 n
  have hG : (bind₁ (ι n) (v387518 n A)).IsHomogeneous _ := hh.aeval _ (hp n).hom.1
  have w659517 : w117276 (bind₁ (ι n) (v387518 n A)) = aeval (fun i => w117276 (ι n i)) (v387518 n A) :=
    DFunLike.congr_fun (comp_aeval (ι n) w117276) _
  have w456038 := (mul_eq_zero.1 ((w455451 hG a0).symm.trans h1)).resolve_left (pow_ne_zero _ a0)
  have w475049 := (mul_eq_zero.1 ((w455451 hG.pderiv a0).symm.trans (h2 1))).resolve_left (pow_ne_zero _ a0)
  rw [← w043381] at w475049
  rw [w659517, ← e1] at w456038 w475049
  refine or_iff_not_imp_right.2 fun c => ?_
  have w303567 : ∀ i : Fin 2, eval p (pderiv i.succ (v387518 n A)) = 0 := fun i => by_contra fun h => c ⟨⟨i, h⟩, w963092 w456038 w475049⟩
  have w824431 : eval p (v387518 n A) = 0 := e2 ▸ (w457270 _ _ _).symm.trans w456038
  refine ⟨w824431, e p w824431 (Fin.cases ?_ w303567)⟩
  have := congrArg (eval p) hh.sum_X_mul_pderiv
  rw [map_nsmul, w824431, nsmul_zero, map_sum, Fin.sum_univ_succ] at this
  simp only [map_mul, eval_X, w303567, mul_zero, Finset.sum_const_zero, add_zero] at this
  exact (mul_eq_zero.1 this).resolve_left p0

end
end w901613.w091329

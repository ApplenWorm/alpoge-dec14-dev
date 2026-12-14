import Mathlib
set_option autoImplicit false

noncomputable section
namespace w258468.w819519.C
open Submodule Set Module
variable {k K M σ : Type} [Field k] [Field K] [Field M] [Algebra k K] [Algebra K M] [Algebra k M] [IsScalarTower k K M]
  {R : ℕ → Submodule k K} {y : M}

variable (R y) in
def w916319 (c : ℕ) : Submodule k M := span k {f | ∃ a ≤ c, ∃ g ∈ R a, f = algebraMap K M g * y ^ a}

theorem v159054 {z : σ → K} (h : IsTranscendenceBasis k z)
    (i : AlgebraicIndependent k fun o : Option σ => o.elim y (algebraMap K M ∘ z)) : Transcendental K y := fun a => by
  have := h.isAlgebraic
  have m : ∀ x : Algebra.adjoin k (range z), algebraMap _ M x ∈ Algebra.adjoin k (range (algebraMap K M ∘ z)) := fun x =>
    Algebra.adjoin_le (S := (Algebra.adjoin k (range (algebraMap K M ∘ z))).comap (IsScalarTower.toAlgHom k K M))
      (range_subset_iff.2 fun j => Algebra.subset_adjoin ⟨j, rfl⟩) x.2
  exact (AlgebraicIndependent.option_iff.1 i).2 ((a.restrictScalars (Algebra.adjoin k (range z))).ringHom_of_comp_eq
    ((algebraMap _ M).codRestrict _ m) (RingHom.id M)
      (fun x x' e => Subtype.ext ((algebraMap K M).injective (congrArg Subtype.val e))) rfl)

theorem v704198 (h : ∀ a, (R a).FG) (c : ℕ) : (w916319 R y c).FG :=
  (fg_iSup (fun a : Fin (c + 1) => (R a).map (LinearMap.mulRight k (y ^ a.1) ∘ₗ (IsScalarTower.toAlgHom k K M).toLinearMap))
    fun a => (h a).map _).of_le (span_le.2 fun _ ⟨a, l, g, m, e⟩ => mem_iSup_of_mem ⟨a, Nat.lt_succ_of_le l⟩ ⟨g, m, e.symm⟩)

omit [IsScalarTower k K M] in
theorem v509008 {a c : ℕ} (l : a ≤ c) {g : K} (m : g ∈ R a) : algebraMap K M g * y ^ a ∈ w916319 R y c := subset_span ⟨a, l, g, m, rfl⟩

theorem w857491 {A : Type} [CommRing A] [Algebra k A] {R : ℕ → Submodule k A} (one : 1 ∈ R 0) (mul : ∀ a b, R a * R b ≤ R (a + b))
    (a n : ℕ) : R a ^ n ≤ R (a * n) := by
  induction n with
  | zero => exact (pow_zero _).trans_le (one_le.2 one)
  | succ n ih => exact (pow_succ _ _).trans_le ((mul_le_mul' ih le_rfl).trans (mul _ _))

variable (mul : ∀ a b, R a * R b ≤ R (a + b))
include mul

omit [IsScalarTower k K M] in
theorem w204465 (c c' : ℕ) : w916319 R y c * w916319 R y c' ≤ w916319 R y (c + c') := by
  rw [w916319, w916319, span_mul_span, span_le]
  rintro _ ⟨_, ⟨a, l, g, m, rfl⟩, _, ⟨a', l', g', m', rfl⟩, rfl⟩
  exact mem_of_eq_of_mem (by rw [map_mul, pow_add, mul_mul_mul_comm]) (v509008 (add_le_add l l') (mul a a' (mul_mem_mul m m')))

theorem w907786 [Fintype σ] (one : 1 ∈ R 0) (f : ∀ a, (R a).FG) (ty : Transcendental K y) (top : IntermediateField.adjoin K {y} = ⊤)
    {l N L : ℕ} (w702372 : 0 < l) {z : σ → K} (w465623 : AlgebraicIndependent k z) {g c d : K} (w586492 : g ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0)
    (hg : ∀ a ∈ insert 1 (range z), g * a ∈ R l) (hc : c ∈ R (l * N + 1)) {S : Set K} (hS : IntermediateField.adjoin k S = ⊤)
    (hd : ∀ a ∈ insert 1 S, d * a ∈ R (l * L)) : ∃ J > 0, IntermediateField.adjoin k
      {a | ∃ g ∈ (w916319 R y (2 * l * J) : Set M), ∃ g' ∈ (w916319 R y (2 * l * J) : Set M), a = g / g'} = ⊤ ∧ ∀ i > 0,
        l * (i * J) ^ (Fintype.card σ + 1) ≤ (Fintype.card σ + 1).factorial * finrank k (w916319 R y (2 * l * J) ^ i :) := by
  classical
  obtain ⟨J, w630743, w367541⟩ : ∃ J, l * N + 1 ≤ J ∧ L ≤ J := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have w253539 : y ≠ 0 := fun e => ty (e ▸ isAlgebraic_zero)
  have g1 : g ∈ R l := mul_one g ▸ hg 1 (.inl rfl)
  refine ⟨J, by omega, ?_, fun i i0 => ?_⟩
  · generalize hF : IntermediateField.adjoin k (_ : Set M) = F
    have q : ∀ {a b : ℕ} {u v : K}, a ≤ l * J → b ≤ l * J → u ∈ R a → v ∈ R b →
        algebraMap K M u * y ^ a / (algebraMap K M v * y ^ b) ∈ F := fun p q r s =>
      hF ▸ IntermediateField.subset_adjoin _ _ ⟨_, v509008 (by linarith [Nat.zero_le (l * J)]) r, _,
        v509008 (by linarith [Nat.zero_le (l * J)]) s, rfl⟩
    have hK : ∀ a, algebraMap K M a ∈ F := fun a =>
      (hS.ge.trans (IntermediateField.adjoin_le_iff (T := F.comap (IsScalarTower.toAlgHom k K M)).2 fun a m => by
        have := q (Nat.mul_le_mul_left l w367541) (Nat.mul_le_mul_left l w367541) (hd a (.inr m)) (hd 1 (.inl rfl))
        rwa [mul_div_mul_right _ _ (pow_ne_zero _ w253539), ← map_div₀, mul_div_mul_left _ _ d0, div_one] at this)) trivial
    have w560522 := w630743.trans (Nat.le_mul_of_pos_left J w702372)
    have := F.mul_mem (hK (g ^ N / c)) (q w560522 (by omega) hc (w857491 one mul l N (pow_mem_pow _ g1 N)))
    rw [mul_div_mul_comm, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero _ w253539), ← mul_assoc, ← map_div₀, ← map_mul,
      div_mul_div_cancel₀ c0, div_self (pow_ne_zero _ w586492), map_one, one_mul] at this
    exact top_le_iff.1 fun x _ => (top.ge.trans (IntermediateField.adjoin_simple_le_iff
      (K := F.toSubfield.toIntermediateField hK).2 this) : _ ≤ _) trivial
  let T := (Finset.univ : Finset (Option (Option σ))).finsuppAntidiag (J * i)
  have w942729 : ∀ α : T, α.1 none + (α.1 (some none) + ∑ j, α.1 (some (some j))) = J * i := fun α => by
    rw [← (Finset.mem_finsuppAntidiag.1 α.2).1, Fintype.sum_option, Fintype.sum_option]
  have l1 : LinearIndependent k fun β : σ →₀ ℕ => MvPolynomial.aeval z (MvPolynomial.basisMonomials σ k β) :=
    (MvPolynomial.basisMonomials σ k).linearIndependent.map' (MvPolynomial.aeval z).toLinearMap (LinearMap.ker_eq_bot.2 w465623)
  have w079641 := (((Polynomial.basisMonomials K).linearIndependent.map' (Polynomial.aeval y).toLinearMap
    (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 ty))).comp (fun p : Fin l × ℕ => (l * N + 1) * p.1 + l * p.2)
      fun p p' e => by
        have e1 : p.1 = p'.1 := Fin.ext (by
          simpa [add_mul, mul_assoc, Nat.mod_eq_of_lt p.1.2, Nat.mod_eq_of_lt p'.1.2] using congrArg (· % l) e)
        simp only [e1, add_right_inj] at e
        exact Prod.ext e1 (Nat.eq_of_mul_eq_mul_left w702372 e)).units_smul
      fun p => Units.mk0 (c ^ p.1.1 * g ^ p.2) (mul_ne_zero (pow_ne_zero _ c0) (pow_ne_zero _ w586492))
  have w166225 := (linearIndependent_smul l1 w079641).comp (fun p : Fin l × T =>
    (p.2.1.some.some, p.1, p.2.1 (some none) + ∑ j, p.2.1 (some (some j)))) fun p p' e => by
      simp only [Prod.mk.injEq] at e
      have e1 : ∀ j, p.2.1 (some (some j)) = p'.2.1 (some (some j)) := DFunLike.congr_fun e.1
      have a := w942729 p.2
      have b := w942729 p'.2
      have d := e.2.2
      simp only [e1] at a d
      exact Prod.ext e.2.1 (Subtype.ext (Finsupp.ext (Option.forall.2 ⟨by omega, Option.forall.2 ⟨by omega, e1⟩⟩)))
  have := Module.Finite.iff_fg.2 ((v704198 (y := y) f (2 * l * J)).pow i)
  have u0 : ∀ c, 1 ∈ w916319 R y c := fun c => by simpa using v509008 (y := y) c.zero_le one
  let v : Option (Option σ) → M := fun o => o.elim 1 fun o => algebraMap K M (g * o.elim 1 z) * y ^ l
  let F : Fin l × T → M := fun p => algebraMap K M (c ^ p.1.1) * y ^ ((l * N + 1) * p.1) * ∏ o, v o ^ p.2.1 o
  have le := Submodule.finrank_mono (s := span k (range F)) (t := w916319 R y (2 * l * J) ^ i) (span_le.2 (range_subset_iff.2 fun p => by
    have w573381 : ∀ o, v o ∈ w916319 R y l := Option.forall.2 ⟨u0 l, Option.forall.2
      ⟨v509008 le_rfl (hg _ (.inl rfl)), fun j => v509008 le_rfl (hg _ (.inr ⟨j, rfl⟩))⟩⟩
    have pr : ∀ s : Finset (Option (Option σ)), ∏ o ∈ s, v o ^ p.2.1 o ∈ w916319 R y l ^ ∑ o ∈ s, p.2.1 o := fun s => by
      induction s using Finset.cons_induction with
      | empty => exact one_le.1 (pow_zero _).ge
      | cons a s n ih =>
        rw [Finset.prod_cons, Finset.sum_cons, pow_add]
        exact mul_mem_mul (pow_mem_pow _ (w573381 a) _) ih
    have m := Submodule.mul_mem_mul (v509008 (y := y) (c := l * J) (mul_comm l J ▸ Nat.mul_le_mul w630743 p.1.2.le)
      (w857491 one mul _ p.1 (pow_mem_pow _ hc _))) (pr Finset.univ)
    have w := w857491 (R := w916319 R y) (u0 0) (w204465 mul) l J
    have two : w916319 R y (l * J) * w916319 R y (l * J) ≤ w916319 R y (2 * l * J) := (w204465 mul _ _).trans_eq (congrArg _ (by ring))
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i0.ne'
    rw [(Finset.mem_finsuppAntidiag.1 p.2.2).1, pow_mul (w916319 R y l), pow_succ' (w916319 R y l ^ J), ← mul_assoc (w916319 R y (l * J))] at m
    rw [pow_succ']
    exact mul_le_mul' ((mul_le_mul' le_rfl w).trans two) (pow_le_pow_left' (w.trans fun x h =>
      one_mul x ▸ two (mul_mem_mul (u0 _) h)) i) m))
  rw [finrank_span_eq_card (by
    convert w166225 using 1
    funext p
    simp [F, v, Units.smul_def, Fintype.prod_option, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Algebra.smul_def, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add, pow_mul]
    ring), Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ,
    Fintype.card_option, Fintype.card_option, show Fintype.card σ + 1 + 1 + J * i - 1 = J * i + (Fintype.card σ + 1) by omega,
    Nat.choose_symm_add] at le
  refine le_trans ?_ (Nat.mul_le_mul_left _ le)
  rw [mul_left_comm, ← Nat.ascFactorial_eq_factorial_mul_choose, mul_comm i]
  exact Nat.mul_le_mul_left l ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_succ_le_ascFactorial _ _))

end w258468.w819519.C

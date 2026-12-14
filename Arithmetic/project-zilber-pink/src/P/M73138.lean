import P.M45729
import P.M67266
import P.M76406

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w399838.Z
open w581521 w581521.Z MvPolynomial Filter Topology
open w810138.F (w340002 w071643)
variable {a b j k R R' s : ℕ} {F : ℕ → ℕ} {κ : Type}
theorem w411932 (b : ℕ) : (b + 3) ^ (b + 3) ≤ A 1 b := (N.v791119 b).trans (N.w641148 b)
theorem w160126 (j R : ℕ) : A (j + 1) R = A 1 (A j R) := Function.iterate_succ_apply' _ _ _
theorem w541192 (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem w676590 (j : ℕ) : Monotone (A j) := (ack_mono_right 6).iterate j
theorem w599283 (h : j ≤ k) (R : ℕ) : A j R ≤ A k R := Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) h R
theorem w214441 (j R : ℕ) : R ≤ A j R := w599283 j.zero_le R
theorem w069397 (h : a ≤ (b + 3) ^ 3) : a ≤ A 1 b := h.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (w411932 b))
theorem w857491 (h : a ≤ b + 3) (h' : k ≤ b + 3) : a ^ k ≤ A 1 b :=
  (Nat.pow_le_pow_left h k).trans ((Nat.pow_le_pow_right (by omega) h').trans (w411932 b))
theorem w014652 (g : w265480 F) (h : j ≤ 9) (R : ℕ) : A j R ≤ F R := (w599283 h R).trans (g.le R)
theorem w429721 (g : w265480 F) (h : j ≤ k) (R : ℕ) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (w014652 g (Nat.zero_le 9)) h R
theorem w825178 (g : w265480 F) (h : a ≤ A 9 (F^[j] R)) : a ≤ F^[j + 1] R := h.trans ((g.le _).trans_eq (Function.iterate_succ_apply' _ _ _).symm)
theorem w367014 (h : w524132 R) (l : R ≤ R') : w524132 R' := le_trans h l
theorem w203318 {K : Type} [CommRing K] {z : K} (h : w123946 R z) (l : R ≤ R') : w123946 R' z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Nat.cast_le.2 l), h.2.2.2⟩
theorem w456392 {K : Type} [CommRing K] {P : MvPolynomial κ K} (h : v071449 R P) (l : R ≤ R') : v071449 R' P := ⟨h.1.trans l, fun m => w203318 (h.2 m) l⟩
theorem w474077 {K α : Type} [Field K] [v405338 K α] {T : w385834 K} {S : T.W → α → Prop} (h : w108942 T R S) (l : R ≤ R') : w108942 T R' S :=
  fun _ _ _ _ e => h _ _ _ _ fun P Q p q => e P Q (w456392 p l) (w456392 q l)
theorem w318323 {α β : Type} [v405338 ℂ α] [v405338 ℂ β] {x : α} {y : β} (h : w816339 ℂ R x y) (l : R ≤ R') : w816339 ℂ R' x y :=
  fun j => (h j).imp fun _ h => ⟨w456392 h.1 l, h.2⟩
theorem w560933 {f : MvPolynomial κ ℤ} (h : w810138.w250134.w418758 f R (2 ^ R)) (l : R ≤ R') : w810138.w250134.w418758 f R' (2 ^ R') := fun t ρ p q =>
  (h t ρ p q).trans (mul_le_mul (pow_le_pow_right₀ one_le_two l) (pow_le_pow_right₀ p l) (by positivity) (by positivity))
theorem w647678.mono {K : Type} [Field K] {w : Fin s → K} {z : K} (h : w647678 R w z) (l : R ≤ R') : w647678 R' w z :=
  h.imp fun _ h => ⟨w560933 h.1 l, h.2⟩
theorem w821296 {K : Type} [Field K] {x : κ → K} (h : w810138.w250134.Indep x R') (l : R ≤ R') : w810138.w250134.Indep x R := fun f p => h f (w560933 p l)
theorem w016176.mono {D : w063846} {C : D.v410370} {M : ℕ} {𝒜 : Fin (a + 1) → w427199 D.n ℚ} (h : w016176 C R M 𝒜) (l : R ≤ R') : w016176 C R' M 𝒜 :=
  ⟨h.lv, ⟨h.sz.1.trans l, w203318 h.sz.2.1 l, w203318 h.sz.2.2 l⟩, fun i => w474077 (h.w309973.1 i) l, fun γ g => w474077 (h.w309973.2 γ g) l⟩
variable {η y : κ → ℂ} {I : Fin s → κ}
theorem v930451.mono (h : v930451 R η I) (l : R ≤ R') : v930451 R' η I := ⟨h.1, fun j => (h.2 j).mono l⟩
theorem v557380 (h : y ∈ w249891 η) (h' : η ∈ w249891 y) : w071643 w340002 y = w071643 w340002 η := congrArg Ideal.span (Set.ext fun P =>
  and_congr_right fun c => ⟨fun e => h' P (Ideal.subset_span ⟨c, e⟩), fun e => h P (Ideal.subset_span ⟨c, e⟩)⟩)
theorem gen (b : w328365 η I) (h : y ∈ w249891 η) (i : AlgebraicIndependent ℚ (y ∘ I)) : η ∈ w249891 y ∧ w328365 y I := by
  refine ⟨w853200.2 fun P e => by_contra fun ne => ?_, i, fun j => by_contra fun t => ?_⟩
  · have al : IsAlgebraic (Algebra.adjoin ℚ (Set.range (η ∘ I))) (aeval η P) := by
      clear e ne
      induction P using MvPolynomial.induction_on with
      | C a => rw [aeval_C]; exact (mem_algebraicClosure_iff.1 a.2).extendScalars (algebraMap ℚ _).injective
      | add p q a b => rw [map_add]; exact a.add b
      | mul_X p j a => rw [map_mul, aeval_X]; exact a.mul (b.2 j)
    obtain ⟨t, m, r, w575353, u⟩ := al.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero ne)
    have l : ∀ r : Algebra.adjoin ℚ (Set.range (η ∘ I)), ∃ Q : MvPolynomial (Fin s) ℚ, aeval (η ∘ I) Q = r := fun r =>
      (Algebra.adjoin_range_eq_range_aeval ℚ _).le r.2
    have f : ∀ (x : κ → ℂ) (Q : MvPolynomial (Fin s) ℚ), aeval x (map (algebraMap ℚ w340002) (rename I Q)) = aeval (x ∘ I) Q := fun x Q => by
      rw [aeval_map_algebraMap, aeval_rename]
    obtain ⟨t', rfl⟩ : t ∈ (aeval η : MvPolynomial κ w340002 →ₐ[w340002] ℂ).range := by
      clear u
      induction m using Algebra.adjoin_induction with
      | mem x m => exact ⟨P, m.symm⟩
      | algebraMap r => exact (l r).elim fun Q q => ⟨_, (f η Q).trans q⟩
      | add _ _ _ _ a b => exact add_mem a b
      | mul _ _ _ _ a b => exact mul_mem a b
    obtain ⟨Q, q⟩ := l r
    have := w853200.1 h (P * t' - map (algebraMap ℚ w340002) (rename I Q)) (by rw [map_sub, map_mul, f, q]; exact sub_eq_zero.2 u)
    rw [map_sub, map_mul, e, zero_mul, zero_sub, neg_eq_zero, f] at this
    exact w575353 (Subtype.ext (q.symm.trans (by rw [algebraicIndependent_iff.1 i Q this, map_zero]; rfl)))
  · refine (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 fun Q e => ?_)).2 (b.2 j)
    refine algebraicIndependent_iff.1 (AlgebraicIndependent.option_iff.2 ⟨i, t⟩) Q ?_
    have f : ∀ x : κ → ℂ, aeval x (rename (fun o : Option (Fin s) => o.elim j I) Q) = aeval (fun o : Option _ => o.elim (x j) (x ∘ I)) Q :=
      fun x => (aeval_rename _ _ _).trans (congrArg (aeval · Q) (funext fun o => by cases o <;> rfl))
    exact (f y).symm.trans (w621369 h _ ((f η).trans e))
theorem den {w q : w779472 s} (i : AlgebraicIndependent ℚ w) {Φ : w779472 s → Prop} (h : ∀ᶠ v in 𝓝 q, Φ v) : ∃ v, Φ v ∧ AlgebraicIndependent ℚ v := by
  obtain ⟨ε, p, h⟩ := Metric.eventually_nhds_iff.1 h
  choose a ha using fun j => exists_rat_near (q j - w j).re (half_pos p)
  choose b hb using fun j => exists_rat_near (q j - w j).im (half_pos p)
  have I : IsAlgebraic ℚ Complex.I := .of_pow two_pos (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)
  refine ⟨_, h ((dist_pi_lt_iff p).2 fun j => ?_), (i.algebraicClosure.polynomial_aeval_of_transcendental
    (f := fun j => .X + .C ⟨a j + b j * Complex.I, mem_algebraicClosure_iff.2 ((isAlgebraic_rat ℚ _).add ((isAlgebraic_rat ℚ _).mul I))⟩)
    fun j => Polynomial.transcendental _ (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
      (by rw [Polynomial.leadingCoeff_X_add_C]; exact one_mem _)).restrictScalars (algebraMap ℚ _).injective⟩
  rw [dist_eq_norm', map_add, Polynomial.aeval_X, Polynomial.aeval_C, ← sub_sub]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ((add_lt_add ?_ ?_).trans_eq (add_halves ε))
  · simpa using ha j
  · simpa using hb j
end w399838.Z

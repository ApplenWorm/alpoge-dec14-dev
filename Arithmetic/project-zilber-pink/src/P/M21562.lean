import P.M82182
import P.M05304

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.LT.A.w534253
open MvPolynomial Metric Matrix w581521.W
theorem w501053 {c₀ : ℕ} (L : ∀ Z : ℕ, c₀ ≤ Z → w829584 Z) (n : ℕ) :
    ∃ c, c + (c₀ + 5) ≤ (c₀ + 5) * 120 ^ n ∧ w399838.w447439.w236842 (fun _ : True => tow L n) c := by
  induction n with
  | zero => exact ⟨0, by simp, fun p N B p0 _ _ _ => ⟨0, finZeroElim, fun x _ => ⟨0, 0, finZeroElim, Subsingleton.elim _ _, differentiableOn_const _,
      fun v _ e => p0 (MvPolynomial.funext fun y => (congrArg (eval · p) (Subsingleton.elim y _)).trans (e.trans (map_zero _).symm)), finZeroElim, fun _ _ =>
      ⟨_, w691069 _, by simpa using w647272 (Subtype.val : w861256 → ℂ) one_lt_two, finZeroElim⟩⟩⟩⟩
  | succ n ih =>
    obtain ⟨c, hc, ih⟩ := ih
    refine ⟨(2 * 7 * c + c₀ + 5) * 8, by rw [pow_succ]; linarith [Nat.zero_le c, Nat.zero_le c₀], fun p N B p0 w570428 b h => ?_⟩
    clear hc
    replace ih := fun p => ih p
    have w747348 : 1 ≤ B := le_trans (by exact_mod_cast one_le_two.trans w570428) b
    have w153357 : ∀ {i j}, i ≤ j → N ^ i ≤ N ^ j := Nat.pow_le_pow_right (by omega)
    have w085608 := mul_ne_zero (X_ne_zero 0) p0
    have hf : v017302 (X 0 * p) (B ^ 2) (N ^ 2) := ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X]; nlinarith [h.1]), fun μ => by
      rw [coeff_X_mul']; split_ifs; exacts [w249835.mono (h.2 _) (le_self_pow₀ w747348 two_ne_zero), w249835.v665726]⟩
    have z : ∀ y, eval (Fin.cons 0 y) (X 0 * p) = 0 := fun y => by simp
    obtain ⟨m, m1, I, w066881, w894543⟩ := v784864 ((map_ne_zero_iff _ (finSuccEquiv ℂ n).injective).2 w085608) fun y => (eval_eq_eval_mv_eval' _ _ _).symm.trans (z y)
    have w583709 : ∀ k, (N ^ k : ℕ) ≤ B ^ k := fun k => (Nat.cast_pow N k).trans_le (pow_le_pow_left₀ (Nat.cast_nonneg N) b k)
    have hd := hf.w231040 (by nlinarith) (w583709 2) (m1.trans ((w124582 _).trans hf.1)) I
    rw [← pow_mul, ← pow_mul] at hd
    obtain ⟨q, w087246, w105579⟩ := ih _ _ _ w066881 (w570428.trans (Nat.le_self_pow (by omega) N)) (w583709 _) hd
    simp only [← pow_mul] at w087246 w105579
    refine ⟨Fin.cons (X 0 * p) fun j => rename Fin.succ (q j), Fin.cases ⟨w085608, hf.mono (pow_le_pow_right₀ w747348 (by omega)) (w153357 (by omega)),
      fun i _ => Fin.zero_le i⟩ fun j => ⟨(map_ne_zero_iff _ (rename_injective _ (Fin.succ_injective n))).2 (w087246 j).1,
      ((w087246 j).2.1.w876644 (Fin.succ_injective n)).mono (pow_le_pow_right₀ w747348 (by omega)) (w153357 (by omega)), fun i k => (mem_vars_rename _ _ k).elim
      fun l g => g.2 ▸ Fin.succ_le_succ_iff.2 ((w087246 j).2.2 l g.1)⟩, fun x k => ?_⟩
    obtain ⟨t, x, rfl⟩ : ∃ t y, x = Fin.cons t y := ⟨_, _, (Fin.cons_self_tail x).symm⟩
    obtain ⟨ρ, ψ, r1, r2⟩ := w105579 x fun j => (eval_rename Fin.succ (Fin.cons t x) _).symm.trans_ne (k j.succ)
    obtain ⟨τ, φ, t1, t2⟩ := up (L (N ^ (2 * 7 * c + c₀ + 5)) ((Nat.lt_pow_self w570428).le.trans (w153357 (by omega)))) (le_trans (le_trans (by omega)
      (Nat.pow_le_pow_left w570428 5)) (w153357 (by omega))) (hf.1.trans_lt (Nat.pow_lt_pow_right w570428 (by omega))) w894543
      (v071449.mono (p' := 1) (by rwa [one_mul]) (w153357 (by omega))) (k 0) (z x)
    refine ⟨_, φ, Fin.cases (by rwa [Fin.update_cons_zero]) fun j => ?_, t2.mono (pow_mul _ _ _).ge⟩
    rw [← Fin.cons_update]; exact (eval_rename _ _ _).trans (r1 j)
theorem w236771 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {c₀ : ℝ} (l : w399838.w447439.w236842 (fun h : w119352 => h) c₀) (_ : ⌈c₀⌉₊ ≤ w608293) {e : ℕ} (_ : e ≤ w608293) :
    ∃ c ≤ w399838.A 4 w608293, w399838.w447439.w236842 (fun h : w845065 => h e) c := by
  replace l := fun g => l g
  obtain ⟨c, hc, h⟩ := w501053 (c₀ := ⌈c₀⌉₊) (fun Z a g r n b d z v => (l g r n b d z v).trans
    (mul_le_mul_of_nonneg_right (Nat.ceil_le.1 a) n.cast_nonneg)) e
  replace h := fun p => h p
  replace hc : c ≤ w399838.A 2 w608293 := (le_of_add_le_left hc).trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  refine ⟨c * e + c, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun p Q B p0 d b hz => ?_⟩
  have w344810 := Fin.rev_injective (n := e)
  have q0 : (0 : ℝ) ≤ Q := Q.cast_nonneg
  obtain ⟨q, w087246, w105579⟩ := h (rename Fin.rev p) (Q + 2) (Q + B + 2) ((map_ne_zero_iff _ (rename_injective _ w344810)).2 p0) le_add_self
    (by push_cast; linarith) ((v017302.w876644 ⟨d, hz⟩ w344810).mono (by linarith) le_self_add)
  refine ⟨1, fun j => rename Fin.rev (q j.rev), det_one, fun i j => le_trans ?_ (one_le_pow₀ (by omega)), fun j => ?_, fun x k => ?_⟩
  · rw [one_apply]; split_ifs <;> simp
  · have := ((w087246 j.rev).2.1.w876644 w344810).mono (pow_le_pow_right₀ (by linarith) (le_add_self (b := c * e)))
      (Nat.pow_le_pow_right (by omega) (le_add_self (b := c * e)))
    refine ⟨(map_ne_zero_iff _ (rename_injective _ w344810)).2 (w087246 _).1, this.1, fun i k => by_contra fun z => ?_, this.2⟩
    obtain ⟨i, t, rfl⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.2 z)
    exact k.not_ge (Fin.rev_le_iff.1 ((w087246 _).2.2 i t))
  obtain ⟨ρ, ψ, r1, r2⟩ := w105579 (x ∘ Fin.rev) fun j => by simpa [eval_rename] using k j.rev
  have mp : Set.MapsTo (fun v : Fin e → ℂ => v ∘ Fin.rev) (ball 0 1) (ball 0 1) := fun v a => mem_ball_zero_iff.2
    ((pi_norm_lt_iff one_pos).2 fun i => (norm_le_pi_norm v _).trans_lt (mem_ball_zero_iff.1 a))
  have w396367 : DifferentiableOn ℂ (fun v : Fin e → ℂ => ψ (v ∘ Fin.rev) ∘ Fin.rev) (ball 0 1) := differentiableOn_pi.2 fun i =>
    differentiableOn_pi.1 (r2.d.comp (differentiableOn_pi.2 fun i => differentiableOn_apply _ _) mp) i.rev
  refine ⟨ρ ∘ Fin.rev, _, fun j => ?_, funext fun i => (congrFun r2.z i.rev).trans (congrArg x i.rev_rev), w396367, fun v a => ?_, ?_⟩
  · have := r1 j.rev
    rwa [← Function.update_comp_eq_of_injective x w344810, Fin.rev_rev, ← eval_rename] at this
  · rw [Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec, ← eval_rename]; exact r2.ne _ (mp a)
  choose a a1 a2 using r2.tr
  have fd := (w396367.differentiableAt (ball_mem_nhds 0 one_pos)).hasFDerivAt
  generalize fderiv ℂ (fun v : Fin e → ℂ => ψ (v ∘ Fin.rev) ∘ Fin.rev) 0 = A at fd
  have en : ∀ (i j : Fin e) (s u : ℂ), (∀ t, ψ (Pi.single j.rev t) i.rev = s + t * u) → LinearMap.toMatrix' A.toLinearMap i j = u := fun i j s u g => by
    have := hasDerivAt_pi.1 (fd.comp_hasDerivAt_of_eq (0 : ℂ) (hasDerivAt_single j 0) (Pi.single_zero j).symm) i
    exact this.unique (((hasDerivAt_mul_const u).const_add s).congr_of_eventuallyEq (.of_forall fun t => (congrArg (ψ · i.rev)
      (show Pi.single j t ∘ Fin.rev = Pi.single j.rev t from funext fun l => by simp [Pi.single_apply, Fin.rev_eq_iff])).trans (g t)))
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', det_of_lowerTriangular _ fun i j t => en i j _ 0 fun s =>
    ((a2 _ s).2 _ (Fin.rev_lt_rev.2 t)).trans (by rw [mul_zero, add_zero]), norm_prod, pow_add, pow_mul]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => (congrArg (‖x · - ρ j.rev‖) j.rev_rev).ge.trans (a1 j.rev)).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_congr rfl fun j _ =>
    congrArg norm (en j j _ _ fun s => (a2 _ s).1)]
  push_cast
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))) (by positivity)
end w581521.LT.A.w534253

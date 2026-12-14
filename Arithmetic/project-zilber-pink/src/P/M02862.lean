import P.M24435
import P.M28427
import P.M79974

set_option autoImplicit false
noncomputable section
namespace w399838.K.w542467
open MvPolynomial Filter SignType

variable {R R' : ℕ} {ι κ : Type}
theorem w758391 {z : ℝ} (h : w123946 R z) (l : R ≤ R') : w123946 R' z :=
  h.imp fun _ k => ⟨k.1, k.2.1.trans l, fun i => (k.2.2.1 i).trans (Nat.cast_le.2 l), k.2.2.2⟩
theorem w721448 {z : ℝ} (h : w123946 R z) : w123946 R (-z) := let ⟨P, a, b, c, d⟩ := h
  ⟨P.scaleRoots (-1), Polynomial.scaleRoots_ne_zero a _, (P.natDegree_scaleRoots _).trans_le b, fun i => by
    simpa [abs_mul] using c i, by simpa using Polynomial.scaleRoots_aeval_eq_zero (r := -1) d⟩
theorem w327260 {K : Type} [CommRing K] {z : K} {a b : ℤ} (n : a ≠ 0) (p : |a| ≤ R) (q : |b| ≤ R) (e : a * z + b = 0) : w123946 R z := by
  have := Int.one_le_abs n
  have d := Polynomial.natDegree_linear (b := b) n
  refine ⟨Polynomial.C a * Polynomial.X + Polynomial.C b, fun t => ?_, by omega, fun i => ?_, ?_⟩
  · rw [t] at d; exact zero_ne_one d
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    split_ifs with u v
    exacts [by omega, by rwa [add_zero], by rwa [zero_add], R.cast_nonneg]
  · rwa [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, eq_intCast]
theorem o097893 (w085240 : w061500) {z : ℝ} (h : w123946 R z) : w219439 (R + 1) z := by
  obtain ⟨a, b, -⟩ := w085240 R z (h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1,
    (Polynomial.aeval_algHom_apply Complex.ofRealHom.toIntAlgHom z P).trans (by rw [k.2.2.2, map_zero])⟩)
  exact ⟨by simpa using a, fun n => by simpa using b (Complex.ofReal_ne_zero.2 n)⟩
theorem v171196 {a b c d : ℝ} (h : sign (a - b) = sign (c - d)) : a ≤ b ↔ c ≤ d := by
  rw [← sub_nonpos, ← sign_nonpos_iff, h, sign_nonpos_iff, sub_nonpos]
theorem w617739 (w085240 : w061500) : w568767 := fun R g => by
  have k : ∀ {ι : Type} {P Q : MvPolynomial ι ℝ}, v071449 R P → v071449 R Q → (P - Q).totalDegree ≤ R ∧
      ∀ m, w219439 ((w060607.w857491^[4] R : ℕ) + 1) ((P - Q).coeff m) := fun p q => ⟨(totalDegree_sub _ _).trans (max_le p.1 q.1), fun m => by
    rw [coeff_sub, sub_eq_add_neg]; exact o097893 w085240 (w060607.w467931 (p.2 m) (w721448 (q.2 m)) (le_trans (by norm_num) g))⟩
  have a0 : 2 * (w060607.w857491^[4] R + 1) ^ 2 + 1 ≤ A 1 R := (w415079 _).trans ((ack_mono_right 3 (w060607.w844177 (le_trans (by norm_num) g))).trans
    ((ack_succ_succ 3 R).ge.trans ((ack_succ_right_le_ack_succ_left 4 R).trans (ack_mono_left R (by norm_num : 5 ≤ 6)))))
  have n : 2 * R + 3 ≤ A 1 R := le_trans (by have := w060607.w180749 4 R; nlinarith) a0
  have a : 2 * (((w060607.w857491^[4] R : ℕ) : ℝ) + 1) ^ 2 + 1 ≤ A 1 R := by exact_mod_cast a0
  generalize w060607.w857491^[4] R = B at k a
  have b : 1 ≤ (B : ℝ) + 1 := le_add_of_nonneg_left B.cast_nonneg
  refine ⟨fun S d f u l => ?_, fun S d t c f u l => ?_⟩ <;> obtain ⟨v, s, m⟩ := (f.and_eventually (eventually_ge_atTop u)).exists <;>
    refine d () _ () _ (fun P Q p q => v171196 ?_) s
  · obtain ⟨_, e⟩ := v122109 b (k p q).1 (k p q).2
    exact (congrArg _ (map_sub _ P Q).symm).trans (((e v (a.trans (l.le.trans m))).trans (e u (a.trans l)).symm).trans (congrArg _ (map_sub _ P Q)))
  · obtain ⟨_, e⟩ := v224196 b (k p q).1 (k p q).2 (a.trans c)
    replace l := (pow_le_pow_right₀ (by nlinarith [one_le_pow₀ (n := 2) b]) n).trans l
    exact (congrArg _ (map_sub _ P Q).symm).trans (((e v (l.trans m)).trans (e u l).symm).trans (congrArg _ (map_sub _ P Q)))
theorem w807417 {f : ι → κ} (i : Function.Injective f) {P : MvPolynomial ι ℝ} (p : v071449 R P) (l : R ≤ R') (o : 1 ≤ R') : v071449 R' (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans (p.1.trans l), fun m => (eq_or_ne ((rename f P).coeff m) 0).elim
    (fun e => e ▸ w327260 (b := 0) one_ne_zero (by exact_mod_cast o) (by simp) (by simp)) fun n => by
      obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero f P m n
      rw [coeff_rename_mapDomain f i]; exact w758391 (p.2 u) l⟩
theorem w177536 {P : MvPolynomial ι ℝ} (t : 2 ≤ R) (d : P.totalDegree ≤ 1) (c : ∀ m, P.coeff m = 0 ∨ P.coeff m = 1 ∨ P.coeff m = 2) : v071449 R P :=
  ⟨by omega, fun m => by
    rcases c m with e | e | e <;> rw [e]
    exacts [w327260 (b := 0) one_ne_zero (by simp; omega) (by simp) (by simp), w327260 (b := -1) one_ne_zero (by simp; omega) (by simp; omega) (by simp),
      w327260 (b := -2) one_ne_zero (by simp; omega) (by simp; omega) (by simp)]⟩
theorem w913296 (t : 2 ≤ R) (a : ι) : v071449 R (X a : MvPolynomial ι ℝ) := by
  classical
  exact w177536 t (totalDegree_X a).le fun m => by rw [coeff_X']; split_ifs <;> simp
theorem w114723 (t : 2 ≤ R) (a b : ι) : v071449 R (X a + X b : MvPolynomial ι ℝ) := by
  classical
  exact w177536 t ((totalDegree_add _ _).trans (by simp)) fun m => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X', coeff_X']; split_ifs <;> norm_num
theorem snd {α β : Type} [v405338 ℝ α] [v405338 ℝ β] {a a' : α} {b b' : β} (h : Eqv w309952 R' () (a, b) () (a', b')) (l : R ≤ R') (o : 1 ≤ R') :
    Eqv w309952 R () b () b' := fun P Q p q => by
  have e : ∀ (a : α) (b : β) P, ev (K := ℝ) (a, b) (rename Sum.inr P) = ev b P := fun a b P => eval_rename _ _ P
  simpa only [e] using h _ _ (w807417 Sum.inr_injective p l o) (w807417 Sum.inr_injective q l o)
theorem v957874 {α : Type} [v405338 ℝ α] {a a' : α} (h : Eqv w309952 R () a () a') (t : 2 ≤ R) (i j k) :
    v405338.e (K := ℝ) a i ≤ v405338.e (K := ℝ) a j + v405338.e (K := ℝ) a k ↔ v405338.e (K := ℝ) a' i ≤ v405338.e (K := ℝ) a' j + v405338.e (K := ℝ) a' k := by
  simpa [ev, w309952] using h _ _ (w913296 t i) (w114723 t j k)
theorem w976354 {α : Type} [v405338 ℝ α] {a a' : α} (h : Eqv w309952 R () a () a') (t : 2 ≤ R) (i) :
    v405338.e (K := ℝ) a i ≤ 0 ↔ v405338.e (K := ℝ) a' i ≤ 0 := by
  simpa [ev, w309952] using h _ _ (w913296 t i) (w177536 t (by simp) (P := 0) (by simp))
theorem w214441 (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k R
theorem w955998 (w296653 : w388819) (w644784 : w536094) (w022064 : w210990) (w085240 : w061500) : w971083 := fun σ _ R S g c d ⟨x, m⟩ => by
  have g' : 65536 ≤ R := g
  let T : (σ → ℝ) × ℝ → Prop := fun p => ¬ p.2 ≤ 0 ∧ ∀ y, (∀ i, y i ≤ p.1 i + p.2 ∧ p.1 i ≤ y i + p.2) → S y
  have c1 : v811181 ℝ (σ → ℝ) ≤ R + 1 := show Fintype.card (σ × Unit) ≤ _ by simp; omega
  have c2 : v811181 ℝ ((σ → ℝ) × ℝ) ≤ R + 1 := show Fintype.card (σ × Unit ⊕ Unit) ≤ _ by simp; omega
  have l1 := w214441 1 (R + 1)
  have w079641 := w214441 2 (A 1 (R + 1))
  obtain ⟨r, w575353, r1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 m)
  obtain ⟨⟨x, r⟩, ⟨t1, t2⟩, w823203⟩ := (w644784 Unit ((σ → ℝ) × ℝ) (A 1 (R + 1)) (le_trans (by omega) l1) (Nat.zero_le _) (c2.trans l1)
    (fun _ p => T p.2) (fun _ p _ p' e t => by
      have e := snd (a := p.1) (a' := p'.1) e le_rfl (by omega)
      refine ⟨(w976354 e (by omega) (.inr ())).not.1 t.1, fun y' h => ?_⟩
      obtain ⟨y, k⟩ := w296653 _ (σ → ℝ) (R + 1) (le_trans g' R.le_succ) c2 c1 () p'.2 () p.2 (fun P Q p q => (e P Q p q).symm) y'
      exact d () y () y' (fun P Q p q => (snd k R.le_succ (by omega) P Q p q).symm) (t.2 y fun i =>
        ⟨(v957874 k (by omega) (.inr (i, ())) (.inl (.inl (i, ()))) (.inl (.inr ()))).1 (h i).1,
          (v957874 k (by omega) (.inl (.inl (i, ()))) (.inr (i, ())) (.inl (.inr ()))).1 (h i).2⟩))
    () () (x, r) ⟨w575353.not_ge, fun y h => r1 ((dist_pi_le_iff w575353.le).2 fun i => abs_sub_le_iff.2
      ⟨sub_le_iff_le_add'.2 (h i).1, sub_le_iff_le_add'.2 (h i).2⟩)⟩).1
  have s : w436018 ℝ (A 4 (R + 1)) (x, r) := w022064.2.1 Unit _ (A 2 (A 1 (R + 1))) (le_trans (by omega) w079641) (Nat.zero_le _)
    (c2.trans (l1.trans w079641)) () _ (fun j => j.elim) w823203
  have a : 2 * (A 4 (R + 1) + 1) ^ 2 + 1 ≤ A 5 R := w531508 R
  have w986635 : ∀ i, |x i| ≤ (A 4 (R + 1) + 1 : ℕ) := fun i => (o097893 w085240 (s (.inl (i, ())))).1.trans_eq (Nat.cast_succ _).symm
  have sr : 1 ≤ (A 4 (R + 1) + 1 : ℕ) * r := by
    have : 1 ≤ _ * |r| := (o097893 w085240 (s (.inr ()))).2 (not_le.1 t1).ne'
    rwa [← Nat.cast_succ, abs_of_pos (not_le.1 t1)] at this
  have b : 0 < A 4 (R + 1) + 1 := Nat.succ_pos _
  generalize A 4 (R + 1) + 1 = B, A 5 R = C at a w986635 sr b
  have b' : (1 : ℝ) ≤ B := by exact_mod_cast b
  have a' : 2 * (B : ℝ) ^ 2 + 1 ≤ C := by exact_mod_cast a
  refine ⟨fun i => round (B * x i) / B, fun i => w327260 (a := B) (b := -round (B * x i)) (by omega) (by rw [Nat.abs_cast]; nlinarith) ?_
    (by push_cast; rw [mul_div_cancel₀ _ (by positivity), add_neg_cancel]), fun y h => t2 y fun i => ?_⟩
  · have := abs_sub_abs_le_abs_sub (round (B * x i) : ℝ) (B * x i)
    rw [abs_sub_comm, abs_mul, Nat.abs_cast] at this
    rw [abs_neg, ← Int.cast_le (R := ℝ)]
    push_cast
    nlinarith [abs_sub_round (B * x i), w986635 i]
  · have h1 := abs_le.1 ((dist_le_pi_dist y _ i).trans h)
    have h2 := abs_le.1 (abs_sub_round (B * x i))
    have h3 : B * (1 / (C : ℝ)) ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ (by nlinarith)]; nlinarith
    have h4 : B * ((round (B * x i) / B : ℚ) : ℝ) = round (B * x i) := by push_cast; exact mul_div_cancel₀ _ (by positivity)
    exact ⟨le_of_mul_le_mul_left (by nlinarith) (one_pos.trans_le b'), le_of_mul_le_mul_left (by nlinarith) (one_pos.trans_le b')⟩

end w399838.K.w542467

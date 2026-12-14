import P.M62711
import P.M06363
set_option autoImplicit false

namespace w249175.P.w958293
open Matrix
variable {ι T G : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup G] {x : T → ι → Q} {L : w403676 ι}
theorem w144888 (c : v176951 x L) (φ : G →+ T) : v176951 (fun a => x (φ a)) L := ⟨fun _ => c.ne _, fun a b => by
  rw [map_add, map_sub]
  exact c.add _ _⟩
theorem v015092 (c : v176951 x L) (s : Q →+* Q) : v176951 (fun a => s ∘ x a) (L.map s) := ⟨fun a e => c.ne a (funext fun i => (map_eq_zero s).1 (congrFun e i)), fun a b => by
  obtain ⟨r, w575353, e⟩ := c.add a b
  refine ⟨s r, (map_ne_zero s).2 w575353, funext fun p => ?_⟩
  have u : w401430 (v454453 2 (s ∘ x a)) (v454453 2 (s ∘ x b)) = s ∘ w401430 (v454453 2 (x a)) (v454453 2 (x b)) := funext fun w => by simp only [w401430, v454453, Function.comp_apply, map_mul, map_prod]
  refine (congrArg (fun z => (L.map s *ᵥ z) p) u).trans ((RingHom.map_mulVec s L _ p).symm.trans ((congrArg s (congrFun e p)).trans ?_))
  simp only [w401430, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul]⟩
theorem w225675 {k : w036667} {z : ι → Q} (n : z ≠ 0) (h : w878349 k z) : ∃ y o, w231743 k y ∧ w478944 z y ∧ y o = 1 := by
  obtain ⟨y, i, c, c0, rfl⟩ := h
  obtain ⟨o, u⟩ := Function.ne_iff.1 (right_ne_zero_of_smul n)
  exact ⟨(y o)⁻¹ • y, o, fun l => mul_mem (inv_mem (i o)) (i l), ⟨c * y o, mul_ne_zero c0 u, by rw [smul_smul, mul_inv_cancel_right₀ u]⟩, inv_mul_cancel₀ u⟩
theorem hb (hk : w678707) {y : ι → Q} {o : ι} (e : y o = 1) (s : Q →+* Q) : ht (v122109 (w401430 y (s ∘ y))) ≤ 2 * ht y := by
  have e' : (s ∘ y) o = 1 := (congrArg s e).trans (map_one s)
  refine ((hk _ _ (w401430 y (s ∘ y)) _).2.2.2.2.2.1 fun j => .inr ?_).trans_eq ?_
  · cases j with
    | none => exact ⟨(o, o), 1, .one, ((one_mul _).trans ((congrArg₂ (· * ·) e e').trans (one_mul 1))).symm⟩
    | some j => exact ⟨j, 1, .one, (one_mul _).symm⟩
  · rw [(hk _ _ y (s ∘ y)).2.2.2.1 (Function.ne_iff.2 ⟨o, e.trans_ne one_ne_zero⟩) (Function.ne_iff.2 ⟨o, e'.trans_ne one_ne_zero⟩), (hk _ _ y y).2.2.1, two_mul]
theorem v115716 (w420966 : w573538) {c R : ℕ} (l : c + 5 ≤ R) : ∃ B : ℕ, 9 ≤ B ∧ w731930 1 R ≤ B ∧ w731930 1 (R * R) ≤ B ∧ w731930 3 R ≤ B ∧ ((2 * 1 + 1) ^ c * (2 * 1 + 1) ^ c) ^ 2 ≤ B ∧ B ^ 4 ≤ w731930 5 R := by
  obtain ⟨t1, t2, w823203, w748634, -⟩ := w420966
  have a := t2 3 R
  have b := t1 1 3 R R (by omega) le_rfl
  have r : R * R ≤ w731930 1 R := (sq R).ge.trans ((w857491 (by omega) (Nat.le_mul_self R |>.trans' (by omega))).trans (w823203 0 R R ((Nat.le_add_right _ _).trans (t2 0 R))))
  have d := (t1 1 1 _ _ le_rfl r).trans (w748634 1 1 R)
  have e := (w823203 3 R _ le_rfl).trans (t1 4 5 R R (by omega) le_rfl)
  replace d : w731930 1 (R * R) ≤ w731930 3 R := d
  generalize w731930 3 R = A at a b d e
  generalize w731930 5 R = E at e
  generalize w731930 1 (R * R) = a₂ at d
  generalize w731930 1 R = a₁ at b
  have s : A ≤ A ^ A := Nat.le_self_pow (by omega) A
  exact ⟨A ^ A, le_trans (by omega) s, b.trans s, d.trans s, s, w741510 (by omega), (pow_mul A A 4).ge.trans ((w857491 (by omega) (Nat.mul_le_mul_left A (by omega))).trans e)⟩
end w249175.P.w958293

open w249175.P.w958293 Module Matrix in
theorem w249175.P.w329105 (w420966 : w249175.w573538) (hk : w249175.w678707) (ql : w249175.v675595) (w395834 : w249175.w864606) (w626871 : w249175.w183713) (w884758 : w249175.w214240) (sep : w249175.w973852) (w457948 : w249175.v824674) (w309444 : w249175.w741569) (w454723 : w249175.w681509) : w249175.w523965 := by
  intro ι T D _ _ _ k R β x ξ τ m K G _ ρ ψ S t H i t0 j h
  obtain ⟨L, E, e, w012489, b⟩ := w457948 ι T D k R β x ξ τ m
  obtain ⟨⟨-, w087246⟩, w105579⟩ := w309444 ι T D k R β x ξ τ m L E e
  have g := w454723 ι T D k R β x ξ τ m L E e
  have c := e.w778835
  have w383179 : Fintype.card ι + 5 ≤ R := (Nat.add_le_add_right (Nat.le_add_right _ β) 5).trans m.le.1
  have fd := m.fd
  have H0 : 0 ≤ H := (hk _ Unit _ 0).1.trans (j 0 Fin.elim0)
  have h0 : 0 ≤ ht (co L E) := (hk _ Unit _ 0).1
  replace b := b H j
  obtain ⟨B, s1, s2, w624511, w886459, w407511, w215507⟩ := v115716 w420966 (c := Fintype.card ι) (R := R) w383179
  have ch := fun (s : Q ≃ₐ[K] Q) p => w626871 ι ι G _ _ _ _ 1 1 p S (w144888 c (ψ.comp (ρ s).toAddMonoidHom)) (v015092 (w144888 c ψ) s.toRingEquiv.toRingHom)
  generalize (2 * 1 + 1) ^ Fintype.card ι * (2 * 1 + 1) ^ Fintype.card ι = n at w407511 ch
  generalize ht (co L E) = η at w105579 g h0 b
  generalize w731930 3 R = a₃ at w105579 g w886459
  generalize w731930 1 R = a₁ at b s2
  generalize w731930 5 R = a₅ at w215507 ⊢
  have w : ∀ a ∈ AddSubgroup.closure S, (∀ s, ρ s a = a) ∧ w878349 k (x (ψ a)) := fun a u => by
    induction u using AddSubgroup.closure_induction with
    | mem a u => exact ⟨(h a u).1, (h a u).2.1⟩
    | zero => exact ⟨fun s => map_zero _, by rw [map_zero]; exact w012489⟩
    | add a a' _ _ p p' => exact ⟨fun s => by rw [map_add, p.1, p'.1], by rw [map_add]; exact ((w884758 ι T x L c).2 k e.w824653 _ _ p.2 p'.2).1⟩
    | neg a _ p => exact ⟨fun s => by rw [map_neg, p.1], by rw [map_neg, ← zero_sub]; exact ((w884758 ι T x L c).2 k e.w824653 _ _ w012489 p.2).2⟩
  have ws : ∀ a : w689164 S n, a.1 ∈ AddSubgroup.closure S := by
    rintro ⟨_, l, -, u, rfl⟩
    exact list_sum_mem fun a p => (u a p).elim (fun z => AddSubgroup.subset_closure z) fun z => neg_mem_iff.1 (AddSubgroup.subset_closure z)
  choose y o w223984 y2 w501625 using fun a : w689164 S n => w225675 (c.ne _) (w _ (ws a)).2
  have hy : ∀ a, ht (y a) ≤ n ^ 2 * t + a₃ * (η + 1) := fun a => ((hk ι ι _ 0).2.1 _ (y2 a)).ge.trans ((w105579 _).trans (add_le_add
    ((ql G (fun a => w626589 (ht ∘ x) (ψ a)) ⟨fun _ => w087246.1 _, fun a a' => by
      simp only [map_add, map_sub]
      exact w087246.2 _ _⟩).2.2 S n t t0 (fun a u => (h a u).2.2) _ a.2) le_rfl))
  obtain ⟨A, _, f, F, w085608, f1, w816711⟩ := w397363 k
  have z0 : 0 ≤ 2 * (n ^ 2 * t + a₃ * (η + 1)) := by positivity
  have sp := fun σ => w395834 _ (ι × ι) (F σ) (R * R) _ (fun a => w401430 (y a) (f σ ∘ y a)) (f1 σ).1 ((Fintype.card_prod ι ι).trans_le
    (Nat.mul_self_le_mul_self ((Nat.le_add_right _ 5).trans w383179))) z0 fun a => ⟨fun p => mul_mem ((f1 σ).2.2 _ (w223984 a p.1)).1 ((f1 σ).2.2 _ (w223984 a p.2)).2,
      (hb hk (w501625 a) _).trans (mul_le_mul_of_nonneg_left (hy a) zero_le_two)⟩
  generalize w731930 1 (R * R) = a₂ at sp w624511
  obtain ⟨N, w314287, w966260, N2⟩ := w490058 g (v187697 sp)
  refine ⟨N, w314287, w966260.trans ((le_trans (add_le_add le_rfl ?_) (v952775 (Nat.one_le_cast.2 finrank_pos) (Nat.ofNat_le_cast.2 s1) H0 t0 h0 b
    (Nat.cast_le.2 s2) (Nat.cast_le.2 w624511) (Nat.cast_le.2 w886459) (Nat.cast_nonneg _) (n := n ^ 2) (by exact_mod_cast w407511) (by exact_mod_cast w215507)))), fun v u e' s r a p r1 w575353 z => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ _ fun σ _ => ?_).trans ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w085608) (by positivity)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (f1 σ).2.1) (Nat.cast_nonneg _)) (add_nonneg z0 zero_le_one)
  obtain ⟨σ, w337210⟩ := w816711 s.toRingEquiv.toRingHom fun c => (congrArg _ (eq_ratCast _ c)).trans ((map_ratCast _ c).trans (eq_ratCast _ c).symm)
  have w419095 := (N2 v u e').2 σ
  have fs : ∀ a, f σ ∘ y a = s ∘ y a := fun a => funext fun l => w337210 _ (w223984 a l)
  simp only [fs] at w419095
  have w669737 : w401430 (x (ψ (ρ s a))) (s ∘ x (ψ a)) ∈ Submodule.span Q (Set.range fun a => w401430 (y a) (s ∘ y a)) := v757872 fun φ d => (v881710 φ _).symm.trans (z 1 _ fun a' l =>
    (v881710 φ _).trans ((w066881 φ (x (ψ (ρ s a'))) (s ∘ x (ψ a'))).symm.trans (ch s _ (fun a' l => (w066881 φ (x (ψ (ρ s a'))) (s ∘ x (ψ a'))).trans (by
      obtain ⟨γ, -, e⟩ := y2 ⟨a', l⟩
      replace e : x (ψ a') = γ • y ⟨a', l⟩ := e
      have : w401430 (x (ψ (ρ s a'))) (s ∘ x (ψ a')) = (γ * s γ) • w401430 (y ⟨a', l⟩) (s ∘ y ⟨a', l⟩) := by
        rw [(w a' (ws ⟨a', l⟩)).1, e]
        funext q
        show γ * y _ q.1 * s (γ * y _ q.2) = γ * s γ * (y _ q.1 * s (y _ q.2))
        rw [map_mul, mul_mul_mul_comm]
      exact (congrArg (φ ⬝ᵥ ·) this).trans ((dotProduct_smul _ _ _).trans (smul_eq_zero_of_right _ (d _))))) a' l)))
  have nz : w401430 (x (ψ (ρ s a))) (s ∘ x (ψ a)) ≠ 0 := (Function.ne_iff.1 (c.ne (ψ (ρ s a)))).elim fun l p => (Function.ne_iff.1 (c.ne (ψ a))).elim fun l' p' =>
    Function.ne_iff.2 ⟨(l, l'), mul_ne_zero p ((map_ne_zero s).2 p')⟩
  refine i (sub_eq_zero.1 (m.inj _ _ (sep ι T x L v r _ _ c u (N2 v u e').1 r1 (by rw [← map_sub, ← map_nsmul, smul_sub, ← map_nsmul, w575353, map_zero, sub_zero, map_zero])
    fun l l' => w811618 (s := s.toRingEquiv.toRingHom) u p (c.ne _) (c.ne _) (w419095 (l, l') (l', l) (fun a d => ?_) _ w669737 nz))))
  have d' : ∀ l, v (y a l) ≤ 1 := fun l => by simpa only [w401430, Function.comp_apply, w501625, map_one, mul_one] using d (l, o a)
  exact sym (s := s.toRingEquiv.toRingHom) u p (d' l) (d' l')

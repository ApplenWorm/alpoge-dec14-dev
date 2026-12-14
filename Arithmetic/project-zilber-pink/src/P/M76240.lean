import P.M44305
import P.M79974
import P.M65558
import P.M32523

set_option autoImplicit false
noncomputable section
namespace w837530.w166941
open w175273 MvPolynomial
open w399838 (w524132 A w123946 v071449 w671894 v405338)
open w399838.w060607 (w758391 w031921 w919638)
open w810138 (w478944)
open w810138.w250134 (w418758)
open w299695 (Le w938564)
variable {σ τ : Type} {R d : ℕ}

theorem w807417 {P : MvPolynomial σ ℂ} (h : v071449 R P) (l : R ≤ d) (p : 1 ≤ d) {e : σ → τ} (i : Function.Injective e) : v071449 d (rename e P) :=
  ⟨((totalDegree_rename_le _ _).trans h.1).trans l, fun m => by
    by_cases z : (rename e P).coeff m = 0
    · rw [z]; exact w031921 p
    obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero _ _ _ z
    rw [coeff_rename_mapDomain _ i]
    exact w758391 (h.2 u) l⟩
theorem w322167 [Fintype σ] [Fintype τ] {S : (σ → ℂ) × (τ → ℂ) → Prop} (h : w671894 R S) (l : R ≤ d) (p : 1 ≤ d) :
    w671894 d fun w : Unit × (σ ⊕ τ → ℂ) => S (w.2 ∘ .inl, w.2 ∘ .inr) := fun _ w _ w' u => h () _ () _ fun P Q a b => by
  let e : σ × Unit ⊕ τ × Unit → Empty ⊕ (σ ⊕ τ) × Unit := fun x => .inr (x.map Prod.fst Prod.fst, ())
  have i : Function.Injective e := by rintro (⟨x, _⟩ | ⟨x, _⟩) (⟨y, _⟩ | ⟨y, _⟩) c <;> simp_all [e]
  have v : ∀ (w : Unit × (σ ⊕ τ → ℂ)) P, w399838.ev (K := ℂ) w (rename e P) = w399838.ev (K := ℂ) (w.2 ∘ Sum.inl, w.2 ∘ Sum.inr) P := fun w P =>
    (eval_rename e _ P).trans (congrArg (eval · P) (funext (by rintro (x | x) <;> rfl)))
  rw [← v, ← v, ← v, ← v]
  exact u _ _ (w807417 a l p i) (w807417 b l p i)
theorem lift [Fintype σ] (ζ : ℂ) {N : ℕ} {f : MvPolynomial σ ℂ} (h : f.totalDegree ≤ d) (n : (σ →₀ ℕ) → ℕ → ℤ) (c : ℂ)
    (b : ∀ m i, |n m i| ≤ N) (e : ∀ m, c * f.coeff m = ∑ i ∈ Finset.range (d + 1), n m i * ζ ^ i) :
    ∃ F : MvPolynomial (Unit ⊕ σ) ℤ, w418758 F (d + d) (f.support.card * ((d + 1) * N) : ℕ) ∧
      ∀ w, aeval (Sum.elim (fun _ => ζ) w) F = c * eval w f := by
  refine ⟨∑ m ∈ f.support, ∑ i ∈ Finset.range (d + 1), C (n m i) * (X (.inl ()) ^ i * ∏ k ∈ m.support, X (.inr k) ^ m k),
    fun t ρ r1 r2 => ?_, fun w => ?_⟩
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ ((d + 1) * N * ρ ^ (d + d)) fun m u => ((norm_sum_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ (N * ρ ^ (d + d)) fun i v => ?_)).trans (by simp [mul_assoc]))).trans (by simp [mul_assoc])
    have a : ‖∏ k ∈ m.support, t (.inr k) ^ m k‖ ≤ ρ ^ d := by
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (g := fun k => ρ ^ m k) (fun _ _ => norm_nonneg _) fun k _ => (norm_pow _ _).trans_le
        (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ r1 ((le_totalDegree u).trans h)
    have a' : ‖t (.inl ()) ^ i‖ ≤ ρ ^ d := ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans
      (pow_le_pow_right₀ r1 (Nat.le_of_lt_succ (Finset.mem_range.1 v)))
    rw [norm_mul, norm_mul, pow_add, Complex.norm_intCast]
    exact mul_le_mul (by exact_mod_cast b m i) (mul_le_mul a' a (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast, Sum.elim_inl, Sum.elim_inr]
    rw [eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
theorem v343061 (w085240 : w399838.K.w061500) {q : ℚ} (h : w123946 d q) : ∃ n : ℤ, |n| ≤ (d.factorial * d : ℕ) ∧ (n : ℂ) = d.factorial * q := by
  obtain ⟨P, a, b, c, e⟩ := h
  obtain ⟨u, v⟩ := (w085240 d q ⟨P, a, b, c, (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans
    ((congrArg _ e).trans (map_zero _))⟩).2.2.2.2.2.2 q rfl
  obtain ⟨k, hk⟩ := Nat.dvd_factorial q.den_pos u
  refine ⟨k * q.num, ?_, ?_⟩
  · rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 (hk ▸ Nat.le_mul_of_pos_left _ q.den_pos)) v (abs_nonneg _) (Nat.cast_nonneg _)
  · have : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
    rw [hk, Rat.cast_def]
    push_cast
    field_simp
theorem w373349 (S : w014075) {p : S.A} (m : p ∈ S.X) {u x : S.κ → ℂ} (a : w478944 (S.θ p) u) (n : ∀ i, u i ≠ 0 → x i ≠ 0)
    (h : ∀ P : MvPolynomial S.κ ℂ, (∀ q ∈ S.X, ∀ y, w478944 (S.θ q) y → eval y P = 0) → eval x P = 0) : ∃ T ∈ S.X, w478944 (S.θ T) x := by
  obtain ⟨s, s0, rfl⟩ := a
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (S.model.ne p m)
  obtain ⟨T, t1, t2⟩ := S.model.w344779 p m
  refine S.model.image x (fun z => n i (mul_ne_zero s0 hi) (congrFun z i)) ⟨T, t1, Finset.prod_ne_zero_iff.2 fun i v =>
    n i (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 i v))⟩ fun k P b c => h P ?_
  rintro q v _ ⟨t, -, rfl⟩
  rw [w228282.w145791 b, c q v, mul_zero]
theorem w400815 (m n R : ℕ) : A m (A n R) = A (m + n) R := (Function.iterate_add_apply _ _ _ _).symm
theorem w214441 {a : ℕ} (b : w524132 R) (h : Le 99 R a) : a ≤ A 1 R :=
  have : 65536 ≤ R := b
  (w938564 b h).trans (w978724 (by omega) (by omega))
theorem w921215 (k R : ℕ) : R ≤ A k R := w599283 (Nat.zero_le k) R
attribute [local irreducible] w399838.A

theorem w777002 (w085240 : w399838.K.w061500) : w531121 := fun w001567 w397363 b B => by
  have w971503 : ∀ k, w524132 (A k b) := fun k => le_trans B (w921215 k b)
  obtain ⟨-, -, ζ, w617143, w020316, w209388, w574720, w251368⟩ := w397363 (A 10 b) {z | w123946 (A 10 b) z} (w971503 10) fun _ h => h
  rw [w400815] at w617143 w574720 w251368
  have l1 : A (1 + 10) b ≤ A 20 b := w599283 (by norm_num) b
  have w079641 : A 10 b ≤ A (1 + 10) b := w599283 (by norm_num) b
  have w166225 : A 1 (A (1 + 10) b) ≤ A 20 b := (w400815 _ _ _).trans_le (w599283 (by norm_num) b)
  have w488775 := w971503 (1 + 10)
  generalize A (1 + 10) b = d at *
  refine ⟨ζ, ?_, fun s e x h => ?_, fun S S' w287700 c c' w685942 p p' u u' x x' r a a' hf n n' => ?_⟩
  · rw [← w209388] at w251368
    have : NumberField (IntermediateField.adjoin ℚ {ζ}) :=
      { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional w020316.tower_top }
    refine ⟨_, this, fun _ => ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩, w251368.1.trans l1, fun _ => rfl, ?_⟩
    have h := w581521.w209888.w119390.w161048 (H := d + 1) (algebraMap (IntermediateField.adjoin ℚ {ζ}) ℂ)
      (x := (⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩ : IntermediateField.adjoin ℚ {ζ})) one_ne_zero (by
        rw [map_one, one_mul]
        rintro _ (rfl | rfl)
        · exact ⟨isIntegral_one, fun s => by rw [map_one, norm_one]; exact le_add_of_nonneg_left d.cast_nonneg⟩
        · exact ⟨w020316, fun s => (w085240 _ _ ((w085240 _ _ w617143).2.2.2.1 s)).1⟩)
    have h' := Real.log_le_log (Height.mulHeight₁_pos _) h
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d + 1 by positivity)
    rw [Real.log_pow] at h'
    rw [w228282.w642562.ht, Fintype.sum_unique, div_le_iff₀' (Nat.cast_pos.2 Module.finrank_pos)]
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_le (α := ℝ)).2 l1]) (Nat.cast_nonneg _))
  · obtain ⟨q, -, -, rfl⟩ := w574720 x (w758391 h (w921215 10 b))
    exact (Polynomial.aeval_algHom_apply (s : ℂ →+* ℂ).toRatAlgHom ζ q).symm.trans (congrArg (Polynomial.aeval · q) e)
  have c2 : Fintype.card (S.κ ⊕ S'.κ) ≤ A 1 b := w214441 B (by rw [Fintype.card_sum]; exact Le.add (Le.v570375 c) (Le.v570375 c'))
  have id := ((w001567 Unit _ (A 1 b) _ () (w971503 1) (Nat.zero_le _) c2 (w322167 w685942 (w921215 1 b) (le_trans (by norm_num) (w971503 1)))).2 _
    (Or.inl rfl)).2 (·.elim)
  rw [w400815] at id
  have key : ∀ f : MvPolynomial (S.κ ⊕ S'.κ) ℂ, (∀ q q' y y', w287700.R q q' → w478944 (S.θ q) y → w478944 (S'.θ q') y' →
      eval (Sum.elim y y') f = 0) → eval (Sum.elim x x') f = 0 := fun f h => by
    refine (id.le.trans (Ideal.span_le.2 ?_) : _ ≤ RingHom.ker (eval (Sum.elim x x'))) fun w ⟨q, q', r, a, a'⟩ =>
      (congrArg (eval · f) (Sum.elim_comp_inl_inr w).symm).trans (h q q' _ _ r a a')
    rintro g ⟨g1, g2, w731638⟩
    choose q w087246 w105579 w358612 using fun m => w574720 _ (w731638 m)
    choose k w456038 w475049 using fun m i => v343061 w085240 (w105579 m i)
    obtain ⟨F, f1, f2⟩ := lift ζ (g2.trans w079641) k d.factorial w456038 fun m => by
      rw [← w358612, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (w087246 m)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [w475049, Rat.smul_def, mul_assoc]
    have w586492 : eval (Sum.elim u u') g = 0 := g1 _ ⟨p, p', r, a, a'⟩
    have D : ∀ {j}, Le j d d := Le.v570375 le_rfl
    have := hf F (fun t ρ r1 r2 => (f1 t ρ r1 r2).trans (mul_le_mul (by
      exact_mod_cast ((w214441 w488775 (Le.mul (Le.v558824 (w919638 (c2.trans ((w599283 (by norm_num) b).trans w079641)) (g2.trans w079641))
        (Le.pow (Le.add D Le.v952775) (Le.add D Le.v952775))) (Le.mul (Le.add D Le.v952775) (Le.mul (Le.v576702 D) D)))).trans w166225).trans
        Nat.lt_two_pow_self.le) (pow_le_pow_right₀ r1 ((w214441 w488775 (Le.add D D)).trans w166225)) (by positivity) (by positivity)))
      (by rw [f2, w586492, mul_zero])
    rw [f2] at this
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 d.factorial_ne_zero)
  obtain ⟨T, t1, t2⟩ := w373349 S (w287700.mem _ _ r).1 a n fun P h => (eval_rename Sum.inl (Sum.elim x x') P).symm.trans
    (key _ fun q q' y y' r a _ => (eval_rename _ _ _).trans (h q (w287700.mem _ _ r).1 y a))
  obtain ⟨T', w823203, w748634⟩ := w373349 S' (w287700.mem _ _ r).2.1 a' n' fun P h => (eval_rename Sum.inr (Sum.elim x x') P).symm.trans
    (key _ fun q q' y y' r _ a => (eval_rename _ _ _).trans (h q' (w287700.mem _ _ r).2.1 y' a))
  obtain ⟨𝓡, -, cl⟩ := w287700.cl
  refine ⟨T, T', ?_, t2, w748634⟩
  obtain ⟨s, s0, rfl⟩ := t2
  obtain ⟨s', s1, rfl⟩ := w748634
  refine (cl T t1 T' w823203 s s' s0 s1).1 fun f m => key f ?_
  rintro q q' _ _ r ⟨t, t0, rfl⟩ ⟨t', t1, rfl⟩
  exact (cl q (w287700.mem _ _ r).1 q' (w287700.mem _ _ r).2.1 t t' t0 t1).2 r f m
end w837530.w166941

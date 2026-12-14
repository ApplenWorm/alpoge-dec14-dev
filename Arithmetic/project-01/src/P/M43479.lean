import P.M96989
import P.M01514
set_option autoImplicit false

namespace w456828.C
open MvPolynomial w439130.V.w618655 w439130.v734797 w816339 Height
open E291425 (w687479)
open w955610 (v818239 v896959 w466653)
open Fintype (card)
noncomputable section
variable {γ : Type} {g : ℕ}

theorem w125260 {j R a : ℕ} (h : Le j R (a + 3)) : Le (j + 4) R (w429958 a a) :=
  (((h.add h).mono (Nat.le_succ _)).pow ((h.mul h).mul ((Le.v952775 (a := 4)).mul h))).v558824
    ((Nat.pow_le_pow_left (show a + a + 3 ≤ a + 3 + (a + 3) by omega) _).trans (Nat.pow_le_pow_right (by omega)
      ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (show a + 2 ≤ a + 3 by omega) 3)).trans_eq (by ring))))
theorem w006661 {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (h : v992012 a p) (l : a ≤ b) : v992012 b p :=
  ⟨h.1.trans l, h.2.trans (Nat.pow_le_pow_right two_pos l)⟩
theorem w444177 {σ τ : Type} {f : σ → τ} (i : Function.Injective f) {p : MvPolynomial σ ℤ} (h : v992012 g p) :
    v992012 g (rename f p) := ⟨(totalDegree_rename_le f p).trans h.1, (w249719 i p).trans_le h.2⟩
theorem w750784 (Ω : Type) [Field Ω] [Algebra w687479 Ω] : CharZero Ω := charZero_of_injective_algebraMap (algebraMap w687479 Ω).injective
theorem gen {P : w386578 (Option γ)} (h : w108942 g P) (c : γ → w687479) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra w687479 Ω] {a : Ω}
    (t : ¬IsAlgebraic w687479 a) : ∃ μ, v992012 (w429958 g g) μ ∧ v642264 c μ ≠ 0 ∧
      ∀ (Ω' : Type) [Field Ω'] [IsAlgClosed Ω'] [Algebra w687479 Ω'] (b : Ω'), Polynomial.aeval b (v642264 c μ) ≠ 0 →
        (P Ω' (fun o => o.elim b fun j => algebraMap w687479 Ω' (c j)) ↔ P Ω fun o => o.elim a fun j => algebraMap w687479 Ω (c j)) := by
  obtain ⟨ι, κ, _, _, Y, w223984, y2, w501625⟩ := h
  have := w750784 Ω
  obtain ⟨μ, R, r1, r2, w080042, w773159⟩ := w456828.v301926 _ ι κ Ω g g Y (fun o : Option γ => o.elim a fun j => algebraMap w687479 Ω (c j)) w223984 y2
  refine ⟨μ, w006661 r1 (Nat.sub_le _ _), fun z => r2 ((w384744 a).symm.trans (by rw [z, map_zero])), fun Ω' _ _ _ b n => ?_⟩
  have := w750784 Ω'
  rw [w501625, w501625]
  exact w773159 Ω' _ (fun z => n ((w384744 b).trans z)) fun r m => (w384744 b).symm.trans (by
    rw [show v642264 c r = 0 from by_contra fun z => t ⟨_, z, (w384744 a).trans (w080042 r m).2⟩, map_zero])
theorem w674843 (d : w396564) {μ : MvPolynomial γ ℤ} (h : v992012 g μ) : w108942 (g + 2) fun Ω _ (c : γ → Ω) => aeval c μ ≠ 0 := by
  have a : v921748 (τ := Empty) g fun Ω _ (c : γ → Ω) => C (aeval c μ) :=
    ⟨_, w444177 Sum.inr_injective h, fun Ω _ c => w970074 c μ⟩
  have b := d.ne a
  rw [Fintype.card_eq_zero, add_zero] at b
  exact d.iff (fun Ω _ c => by simp only [eval_C, exists_const]) b
theorem w873941 {R : Finset (MvPolynomial γ ℤ)} (h : ∀ r ∈ R, v992012 g r) :
    w108942 g fun Ω _ (c : γ → Ω) => ∀ r ∈ R, aeval c r = 0 :=
  ⟨Empty, R, inferInstance, inferInstance, fun r => rename Sum.inl r.1, Fintype.card_eq_zero.trans_le g.zero_le,
    fun r => w444177 Sum.inl_injective (h _ r.2), fun Ω _ c => by
      simp only [w721449, aeval_rename, Sum.elim_comp_inl, exists_const, Subtype.forall]⟩
theorem v480196 (d : w396564) {P : w386578 γ} (h : w108942 g P) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {c : γ → F} (n : ¬P F c) :
    ∃ N : w386578 γ, w108942 (2 * w429958 g g + 2) N ∧ N F c ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (c' : γ → Ω), N Ω c' → ¬P Ω c' := by
  obtain ⟨ι, κ, _, _, Y, w223984, y2, w501625⟩ := h
  obtain ⟨μ, R, r1, r2, w080042, w773159⟩ := w456828.v301926 _ ι κ F g g Y c w223984 y2
  have a := d.and (w674843 d (w006661 r1 (Nat.sub_le _ _))) (w873941 fun r m => (w080042 r m).1)
  rw [add_right_comm, ← two_mul] at a
  exact ⟨_, a, ⟨r2, fun r m => (w080042 r m).2⟩, fun Ω _ _ _ c' u p => n ((w501625 F c).2 ((w773159 Ω c' u.1 u.2).1 ((w501625 Ω c').1 p)))⟩
theorem v362421 (K : v896959) (x : K.F) : logHeight ![1, x] = Module.finrank ℚ K.F * v818239 ![1, (x : w687479)] := by
  rw [show ![1, (x : w687479)] = fun i => ((![1, x] i : K.F) : w687479) from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), w466653,
    mul_div_cancel₀ _ (w901613.v778051 K.F).ne']
theorem w560014 (n : ℕ) : v818239 ![1, (n : w687479)] ≤ n + 1 := by
  have := w863812 (K := (v896959.gen ![0]).F) n
  rw [v362421] at this
  exact le_of_mul_le_mul_left this (w901613.v778051 _)
theorem w774368 [Fintype γ] {μ : MvPolynomial (Option γ) ℤ} (b : v992012 g μ) {c : γ → w687479} (n : v642264 c μ ≠ 0) {a : w687479}
    (h : (v642264 c μ).eval a = 0) : v818239 ![1, a] ≤ g + (2 ^ g : ℕ) + g * ∑ j, v818239 ![1, c j] := by
  obtain ⟨K, a, c, rfl, rfl⟩ : ∃ (K : v896959) (a' : K.F) (c' : γ → K.F), a = algebraMap K.F w687479 a' ∧ c = algebraMap K.F w687479 ∘ c' :=
    ⟨.gen fun o : Option γ => o.elim a c, ⟨_, v896959.w551681 _ none⟩, fun j => ⟨_, v896959.w551681 _ (some j)⟩, rfl, rfl⟩
  rw [← w554614] at n h
  have := v485831 b.1 b.2 (fun z => n (by rw [z, Polynomial.map_zero])) ((algebraMap K.F w687479).injective
    ((Polynomial.eval_map_apply _ _).symm.trans (h.trans (map_zero _).symm)))
  simp only [v362421] at this
  rw [← Finset.mul_sum, mul_left_comm, ← mul_add] at this
  exact le_of_mul_le_mul_left this (w901613.v778051 _)

theorem v939934 : w007594 := fun γ _ g P c H l d H1 hc al => by
  classical
  obtain ⟨t, ht⟩ : ∃ t : AlgebraicClosure (RatFunc w687479), ¬IsAlgebraic w687479 t :=
    ⟨algebraMap (RatFunc w687479) _ RatFunc.X, (transcendental_algebraMap_iff (RingHom.injective _)).2 RatFunc.transcendental_X⟩
  obtain ⟨μ, m1, w066881, w894543⟩ := gen d c ht
  have e := w125260 (Le.v570375 (j := 0) (show g + 3 ≤ T 0 g from Nat.add_le_add_left (by norm_num) g))
  generalize w429958 g g = n at m1 e
  have b : 2 ^ n + n * (g + 1) ≤ T 6 g := w560616 6 0 (Le.add (fun r => Nat.pow_le_pow_right two_pos (e r))
    (e.mul (Le.v570375 (Nat.add_le_add_left (by norm_num) g))))
  refine ⟨(v642264 c μ).roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
    (w592832.trans (m1.1.trans (w560616 4 0 e)))), fun a m => ?_, fun a p => Multiset.mem_toFinset.2 ((Polynomial.mem_roots w066881).2
      (by_contra fun z => ht (al _ t ((w894543 w687479 a (by rwa [Polynomial.coe_aeval_eq_eval])).1 p))))⟩
  have s : ∑ j, v818239 ![1, c j] ≤ g * H := (Finset.sum_le_card_nsmul _ _ H fun j _ => hc j).trans (by
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (by linarith))
  refine ((w774368 m1 w066881 ((Polynomial.mem_roots w066881).1 (Multiset.mem_toFinset.1 m))).trans ?_).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by linarith))
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left s n.cast_nonneg, mul_le_mul_of_nonneg_left H1 n.cast_nonneg,
    mul_le_mul_of_nonneg_left H1 (2 ^ n : ℕ).cast_nonneg]

end
end w456828.C

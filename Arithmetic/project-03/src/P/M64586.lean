import P.M58505
import P.M89814

namespace w595962

open w242173.K w242173.K.w561525 MvPolynomial Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N k k' : ℕ} {F G : V ν → ℂ}

structure w884518 (N : ℕ) (Ω : Matrix ν ν ℂ) (k : ℕ) (F : V ν → ℂ) : Prop where
  w499379 : w750543 Ω k F
  period : ∀ l, v159054 k ((N : ℝ) • w502884 l) F = F

omit [DecidableEq ν] in
theorem w268921 (h : Ω.IsSymm) (a : V ν) (L : ν → ℂ) :
    (fun i => L i + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => L i + a.1 i) + (fun i => 2 * L i + a.1 i) ⬝ᵥ w040329 a.2 =
      w040329 a.1 ⬝ᵥ w443008 Ω a + L ⬝ᵥ (Ω *ᵥ L + 2 • w443008 Ω a) := by
  have e₁ : (fun i => L i + a.1 i) = L + w040329 a.1 := rfl
  have e₂ : (fun i => 2 * L i + a.1 i) = L + L + w040329 a.1 := by funext i; simp [w040329, two_mul]
  rw [e₁, e₂, w443008]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, two_smul, w860235 h (w040329 a.1) L]
  ring

omit [DecidableEq ν] in
theorem w791820 (h : w421579 Ω) (a : V ν) (b : w529675 ν N) : v779970 N Ω a b = v159054 1 (v749107 b) (w385834 Ω) a := by
  simp only [v779970, v761929, of_apply, v159054, w324956, w385834, v384309, Option.elim, one_mul, Complex.ofReal_one, ← tsum_mul_left,
    ← w340837]
  exact tsum_congr fun l => by rw [w268921 h.1 (a + v749107 b) fun i => l i]

theorem w971493 (h : w421579 Ω) (hN : Even N) (N₀ : N ≠ 0) (a : V ν) : v779970 N Ω a ≠ 0 := by
  have e : v779970 N Ω a = v821038 N Ω ((N : ℝ)⁻¹ • a) := funext fun b => by
    rw [w791820 h, w242173.K.v821038, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀)]
  exact e ▸ h.w937067 hN N₀ _

theorem w727009 (h : w421579 Ω) (hN : Even N) (b : w529675 ν N) : w884518 N Ω 1 fun a => v779970 N Ω a b := by
  simp only [w791820 h]
  refine ⟨by simpa using h.w499379.v159054 h (v749107 b), fun l => funext fun a => ?_⟩
  obtain ⟨u, hu⟩ := w827110 b
  obtain ⟨j, hj⟩ := hN
  have e := w296844 h (v749107 b) a ((N : ℤ) • l)
  rw [w586524, Int.cast_natCast, w542873, ← w370283 (v749107 b), hu, w319795, ← w158689] at e
  rw [v159054, e, ← mul_assoc, ← w958366, ← w958366, ← w958366, w001669 (t := 0)
    (j * N * (l.1 ⬝ᵥ l.2) + (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1)), w287139, one_mul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [show (N : ℂ) = j + j by exact_mod_cast hj]
  ring

namespace w884518

section
omit [DecidableEq ν]

theorem const (c : ℂ) : w884518 N Ω 0 fun _ => c :=
  ⟨⟨fun _ => c, differentiable_const _, by simp [w287139]⟩, fun l => funext fun a => by simp [v159054, w287139]⟩

theorem v665726 : w884518 N Ω k 0 :=
  ⟨⟨fun _ => 0, differentiable_const _, by simp⟩, fun l => funext fun a => by simp [v159054]⟩

theorem mul (hF : w884518 N Ω k F) (hG : w884518 N Ω k' G) : w884518 N Ω (k + k') (F * G) := by
  obtain ⟨f, f₁, f₂⟩ := hF.w499379
  obtain ⟨g, g₁, g₂⟩ := hG.w499379
  refine ⟨⟨f * g, f₁.mul g₁, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [Pi.mul_apply, f₂, g₂, Nat.cast_add, Complex.ofReal_add, add_mul, w958366]
    ring
  · rw [Pi.mul_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [v159054, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, w958366]
    ring

theorem v227210 {α : Type} (s : Finset α) {d : α → ℕ} {F : α → V ν → ℂ} (hF : ∀ i ∈ s, w884518 N Ω (d i) (F i)) :
    w884518 N Ω (∑ i ∈ s, d i) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact const 1
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    exact (hF i (by simp)).mul (ih fun j hj => hF j (by simp [hj]))

theorem pow (hF : w884518 N Ω k F) (n : ℕ) : w884518 N Ω (n * k) (F ^ n) := by
  simpa using v227210 (Finset.range n) fun _ _ => hF

end

theorem add (hF : w884518 N Ω k F) (hG : w884518 N Ω k G) : w884518 N Ω k (F + G) :=
  ⟨hF.w499379.add hG.w499379, fun l => funext fun a => by
    rw [Pi.add_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [v159054, Pi.add_apply, mul_add]⟩

theorem eval {σ : Type} {w : σ → ℕ} {x : V ν → σ → ℂ} (hx : ∀ v, w884518 N Ω (w v) fun a => x a v)
    {Q : MvPolynomial σ ℂ} (hQ : Q.IsWeightedHomogeneous w k) : w884518 N Ω k fun a => eval (x a) Q := by
  have e : (fun a => MvPolynomial.eval (x a) Q) =
      ∑ d ∈ Q.support, (fun _ => Q.coeff d) * ∏ v ∈ d.support, (fun a => x a v) ^ d v := by
    funext a
    simp [eval_eq]
  rw [e]
  refine Finset.sum_induction _ _ (fun _ _ => add) v665726 fun d hd => ?_
  have := (const (Q.coeff d)).mul (v227210 d.support fun v _ => (hx v).pow (d v))
  rwa [zero_add, show ∑ v ∈ d.support, d v * w v = k from hQ (mem_support_iff.1 hd)] at this

theorem v364800 (h : w421579 Ω) {α : Type} (s : Finset α) {d : α → ℕ} {F : α → V ν → ℂ}
    (hF : ∀ i ∈ s, w884518 N Ω (d i) (F i)) (F₀ : ∀ i ∈ s, F i ≠ 0) : ∏ i ∈ s, F i ≠ 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    exact (hF i (by simp)).w499379.v930846 h (v227210 s fun j hj => hF j (by simp [hj])).w499379 (F₀ i (by simp))
      (ih (fun j hj => hF j (by simp [hj])) fun j hj => F₀ j (by simp [hj]))

theorem v728609 (h : w421579 Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {α : Type} [Fintype α] {F : α → V ν → ℂ}
    (hF : ∀ i, w884518 N Ω k (F i)) (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (k * N ^ 2) ^ Fintype.card ν := by
  refine h.v815322 (F := fun i a => F i ((N : ℝ) • a)) (by positivity) (fun i => ?_) (fun i l => funext fun a => ?_) ?_
  · obtain ⟨f, f₁, f₂⟩ := (hF i).w499379
    refine ⟨fun z => f ((N : ℂ) • z), f₁.comp (by fun_prop), fun a => ?_⟩
    simp only [f₂, w371225, Prod.smul_fst, w024670, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    ring
  · rw [Even.neg_one_zpow (by
      push_cast
      exact ((((Int.even_coe_nat N).2 hN).pow_of_ne_zero two_ne_zero).mul_left _).mul_right _), one_smul,
      ← congrFun ((hF i).period l) _]
    simp only [v159054, smul_add, w370283, w542873]
    push_cast
    congr 2
    ring
  · rw [Fintype.linearIndependent_iff] at hi ⊢
    refine fun c hc => hi c (funext fun a => ?_)
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀ : (N : ℝ) ≠ 0)] using congrFun hc ((N : ℝ)⁻¹ • a)

end w884518

theorem w960212 (h : w421579 Ω) (hN : Even N) {σ : Type} (f : σ → w529675 ν N) {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) : w884518 N Ω k fun a => eval (v779970 N Ω a ∘ f) Q :=
  w884518.eval (w := 1) (fun v => w727009 h hN (f v)) hQ

theorem w131308 (h : w421579 Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {σ α : Type} [Fintype α] (f : σ → w529675 ν N)
    {Q : α → MvPolynomial σ ℂ} (hQ : ∀ i, (Q i).IsHomogeneous k)
    (hc : (k * N ^ 2) ^ Fintype.card ν < Fintype.card α) :
    ∃ c : α → ℂ, c ≠ 0 ∧ ∀ a, ∑ i, c i * eval (v779970 N Ω a ∘ f) (Q i) = 0 := by
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun hi =>
    (w884518.v728609 h hN N₀ k₀ (fun i => w960212 h hN f (hQ i)) hi).not_gt hc
  exact ⟨c, Function.ne_iff.2 ⟨i, hi⟩, fun a => by simpa using congrFun hc a⟩

theorem w676693 (h : w421579 Ω) (hN : Even N) {σ : Type} (f : σ → w529675 ν N) {Q Q' : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (hQ' : Q'.IsHomogeneous k') (Q₀ : ∃ a, eval (v779970 N Ω a ∘ f) Q ≠ 0)
    (Q₁ : ∃ a, eval (v779970 N Ω a ∘ f) Q' ≠ 0) : ∃ a, eval (v779970 N Ω a ∘ f) (Q * Q') ≠ 0 := by
  simpa [Function.ne_iff] using (w960212 h hN f hQ).w499379.v930846 h (w960212 h hN f hQ').w499379
    (Function.ne_iff.2 Q₀) (Function.ne_iff.2 Q₁)

end w595962

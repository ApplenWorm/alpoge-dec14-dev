import P.M94179
import P.M31616

section

open w403962.w732699
namespace w595962

open MvPolynomial Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N k k' : ℕ}
    {F G : w340506 ν → ℂ}

structure w884518 (N : ℕ) (Ω : Matrix ν ν ℂ) (k : ℕ) (F : w340506 ν → ℂ) : Prop where
  w499379 : w547856 Ω k F
  period : ∀ l, w360844 k ((N : ℝ) • w099752 l) F = F

omit [DecidableEq ν] in
theorem w268921 (h : Ω.IsSymm) (a : w340506 ν) (L : ν → ℂ) :
    (fun i => L i + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => L i + a.1 i) + (fun i =>
      2 * L i + a.1 i) ⬝ᵥ w903786 a.2 =
      w903786 a.1 ⬝ᵥ w635763 Ω a + L ⬝ᵥ (Ω *ᵥ L + 2 • w635763 Ω a) := by
  have e₁ : (fun i => L i + a.1 i) = L + w903786 a.1 := rfl
  have e₂ : (fun i => 2 * L i + a.1 i) = L + L + w903786 a.1 := by
    funext i; simp [w903786, two_mul]
  rw [e₁, e₂, w635763]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, two_smul,
    w121944 h (w903786 a.1) L]
  ring

omit [DecidableEq ν] in
theorem w944069 (h : w021954 Ω) (a : w340506 ν) (b : v892385 ν N) :
    v779970 N Ω a b = w360844 1 (w680086 b) (w498431 Ω) a := by
  simp only [v779970, v761929, of_apply, w360844, w767398, w498431, w798998, Option.elim,
    one_mul, Complex.ofReal_one, ← tsum_mul_left,
    ← w928827]
  exact tsum_congr fun l => by rw [w268921 h.1 (a + w680086 b) fun i => l i]

theorem w971493 (h : w021954 Ω) (hN : Even N) (N₀ : N ≠ 0) (a : w340506 ν) :
    v779970 N Ω a ≠ 0 := by
  have e : v779970 N Ω a = w456002 N Ω ((N : ℝ)⁻¹ • a) := funext fun b => by
    rw [w944069 h, w456002, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀)]
  exact e ▸ h.w023966 hN N₀ _

theorem w727009 (h : w021954 Ω) (hN : Even N) (b : v892385 ν N) :
    w884518 N Ω 1 fun a => v779970 N Ω a b := by
  simp only [w944069 h]
  refine ⟨by simpa using h.w515119.w360844 h (w680086
    b), fun l => funext fun a => ?_⟩
  obtain ⟨u, hu⟩ := w182677 b
  obtain ⟨j, hj⟩ := hN
  have e := w060287 h (w680086 b) a ((N : ℤ) • l)
  rw [w896139, Int.cast_natCast, w844390,
    ← w478646 (w680086 b), hu, w699023,
    ← w667545] at e
  rw [w360844, e, ← mul_assoc, ← w928827, ← w928827, ← w928827,
    w205253 (t := 0)
    (j * N * (l.1 ⬝ᵥ l.2) + (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1)), w922061, one_mul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [show (N : ℂ) = j + j by exact_mod_cast hj]
  ring

namespace w884518

section
omit [DecidableEq ν]

theorem const (c : ℂ) : w884518 N Ω 0 fun _ => c :=
  ⟨⟨fun _ => c, differentiable_const _, by simp [w922061]⟩, fun l => funext fun a => by
    simp [w360844, w922061]⟩

theorem v665726 : w884518 N Ω k 0 :=
  ⟨⟨fun _ => 0, differentiable_const _, by simp⟩, fun l => funext fun a => by simp [w360844]⟩

theorem mul (hF : w884518 N Ω k F) (hG : w884518 N Ω k' G) :
    w884518 N Ω (k + k') (F * G) := by
  obtain ⟨f, f₁, f₂⟩ := hF.w499379
  obtain ⟨g, g₁, g₂⟩ := hG.w499379
  refine ⟨⟨f * g, f₁.mul g₁, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [Pi.mul_apply, f₂, g₂, Nat.cast_add, Complex.ofReal_add, add_mul, w928827]
    ring
  · rw [Pi.mul_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [w360844, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, w928827]
    ring

theorem v227210 {α : Type} (s : Finset α) {d : α → ℕ} {F : α → w340506 ν → ℂ} (hF : ∀ i ∈ s,
    w884518 N Ω (d i) (F i)) :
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
    simp only [w360844, Pi.add_apply, mul_add]⟩

theorem eval {σ : Type} {w : σ → ℕ} {x : w340506 ν → σ → ℂ} (hx : ∀ v,
    w884518 N Ω (w v) fun a => x a v)
    {Q : MvPolynomial σ ℂ} (hQ : Q.IsWeightedHomogeneous w k) :
      w884518 N Ω k fun a => eval (x a) Q := by
  have e : (fun a => MvPolynomial.eval (x a) Q) =
      ∑ d ∈ Q.support, (fun _ => Q.coeff d) * ∏ v ∈ d.support, (fun a => x a v) ^ d v := by
    funext a
    simp [eval_eq]
  rw [e]
  refine Finset.sum_induction _ _ (fun _ _ => add) v665726 fun d hd => ?_
  have := (const (Q.coeff d)).mul (v227210 d.support fun v _ => (hx v).pow (d v))
  rwa [zero_add, show ∑ v ∈ d.support, d v * w v = k from hQ (mem_support_iff.1 hd)] at this

theorem v364800 (h : w021954 Ω) {α : Type} (s : Finset α) {d : α → ℕ} {F : α →
    w340506 ν → ℂ}
    (hF : ∀ i ∈ s, w884518 N Ω (d i) (F i)) (F₀ : ∀ i ∈ s, F i ≠ 0) : ∏ i ∈ s, F i ≠ 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    exact (hF i (by simp)).w499379.v930846 h (v227210 s fun j hj => hF j (by simp [hj])).w499379 (F₀ i (by
      simp))
      (ih (fun j hj => hF j (by simp [hj])) fun j hj => F₀ j (by simp [hj]))

theorem v728609 (h : w021954 Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {α : Type}
    [Fintype α] {F : α → w340506 ν → ℂ}
    (hF : ∀ i, w884518 N Ω k (F i)) (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (k * N ^ 2) ^ Fintype.card ν := by
  refine h.w666902 (F := fun i a => F i ((N : ℝ) • a)) (by
    positivity) (fun i => ?_) (fun i l => funext fun a => ?_) ?_
  · obtain ⟨f, f₁, f₂⟩ := (hF i).w499379
    refine ⟨fun z => f ((N : ℂ) • z), f₁.comp (by fun_prop), fun a => ?_⟩
    simp only [f₂, w731808, Prod.smul_fst, w985513, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    ring
  · rw [Even.neg_one_zpow (by
      push_cast
      exact ((((Int.even_coe_nat N).2 hN).pow_of_ne_zero two_ne_zero).mul_left _).mul_right _),
        one_smul,
      ← congrFun ((hF i).period l) _]
    simp only [w360844, smul_add, w478646, w844390]
    push_cast
    congr 2
    ring
  · rw [Fintype.linearIndependent_iff] at hi ⊢
    refine fun c hc => hi c (funext fun a => ?_)
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀ : (N : ℝ) ≠ 0)] using congrFun hc ((N : ℝ)⁻¹ • a)

end w884518

theorem w960212 (h : w021954 Ω) (hN : Even N) {σ : Type} (f : σ →
    v892385 ν N) {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) : w884518 N Ω k fun a => eval (v779970 N Ω a ∘ f) Q :=
  w884518.eval (w := 1) (fun v => w727009 h hN (f v)) hQ

theorem w676693 (h : w021954 Ω) (hN : Even N) {σ : Type} (f : σ →
    v892385 ν N) {Q Q' : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (hQ' : Q'.IsHomogeneous k') (Q₀ : ∃ a, eval (v779970 N Ω a ∘ f) Q ≠ 0)
    (Q₁ : ∃ a, eval (v779970 N Ω a ∘ f) Q' ≠ 0) : ∃ a, eval (v779970 N Ω a ∘ f) (Q * Q') ≠ 0 := by
  simpa [Function.ne_iff] using (w960212 h hN f hQ).w499379.v930846 h
    (w960212 h hN f hQ').w499379
    (Function.ne_iff.2 Q₀) (Function.ne_iff.2 Q₁)

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N M k m : ℕ}
    {F G G' : w340506 ν → ℂ}

structure w515894 (m : ℕ) (Ω : Matrix ν ν ℂ) (G : w340506 ν → ℂ) : Prop where
  w499379 : w547856 Ω 1 G
  period : ∀ l, w360844 1 ((m : ℝ) • w099752 l) G = G
  w706681 : ∀ u, w360844 1 (w099752 (u, 0)) G = G

theorem w710395 (l l' : (ν → ℤ) × (ν → ℤ)) (G : w340506 ν → ℂ) :
    w360844 1 (w099752 l) (w360844 1 (w099752 l') G) = w360844 1
      (w099752 l') (w360844 1 (w099752 l) G) := by
  rw [w089151, w089151, add_comm,
    w925503 (w099752 l), w699023,
    w205253 (l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1)]
  push_cast
  ring

theorem w515894.w936816 [NeZero m] (hG : w515894 m Ω G) (h : w021954 Ω)
    (hm : Even m) {b : v892385 ν m}
    (hb : w377745 b G ≠ 0) : b.2 = 0 := by
  obtain ⟨c, hc⟩ := w783622 h hm hG.w499379 hG.period b
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hb
  funext i
  have e : w360844 1 (w099752 (Pi.single i 1, 0)) (w377745 b G) = w377745 b G := by
    rw [w377745, w823110]
    exact Finset.sum_congr rfl fun c _ => by
      rw [w007435, w001789, w001789,
        w710395, hG.w706681]
  have e₁ := congrFun e w
  rw [hc] at hw e₁
  rw [w360844, Pi.smul_apply, w060287 h, smul_eq_mul, Pi.smul_apply,
    smul_eq_mul] at e₁
  have e₂ : w244397 ((1 : ℝ) * w040172 (w099752 (Pi.single i 1, 0)) w) * w244397
    (-(w040172 (w099752 (Pi.single i 1, 0)) w : ℝ)) = 1 := by
    rw [← w928827, Complex.ofReal_one, one_mul, add_neg_cancel, w922061]
  obtain ⟨z, hz⟩ :=
    w739347 (r := w040172 (w680086 b)
    (w099752 (Pi.single i 1, 0))) (mul_right_cancel₀ hw (by
    simp only [dotProduct_zero, zpow_zero, one_mul, Pi.smul_apply, smul_eq_mul] at e₁ ⊢
    linear_combination e₁ - w244397 ((2 * w040172 (w680086 b)
      (w099752 (Pi.single i 1, 0)) : ℝ) :
      ℂ) * c * w360844 1 (w680086 b) (w498431 Ω) w * e₂))
  rw [w180692] at hz
  simp only [w040172, dotProduct_zero, dotProduct_single, mul_one, zero_sub,
    w680086] at hz
  have m₀ : (m : ℝ) ≠ 0 := NeZero.ne _
  have e₃ : ((b.2 i : ℕ) : ℝ) = m * -z := by
    field_simp at hz
    linear_combination -hz
  have e₄ : ((b.2 i : ℕ) : ℤ) = m * -z := by exact_mod_cast e₃
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e₄⟩) (b.2 i).2)

theorem w515894.v490705 (hG : w515894 m Ω G) (hG' : w515894 m Ω G')
    (h : w021954 Ω) (hm : Even m)
    (m₀ : m ≠ 0) (G₀ : G ≠ 0) (hz : ∀ u v : ν → ℤ, G (fun i => u i / m, fun i => v i) = 0) :
      G' 0 = 0 := by
  have := NeZero.mk m₀
  have m₁ : (m : ℝ) ≠ 0 := NeZero.ne _
  have card : (Fintype.card (v892385 ν m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((w929528 (m := m) (F := G)).trans_ne (smul_ne_zero card G₀))
  obtain ⟨c, hc⟩ := w783622 h hm hG.w499379 hG.period b
  have hP : ∀ u : ν → ℤ, w377745 b G (fun i => u i / m, 0) = 0 := fun u => by
    rw [w377745, Finset.sum_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    have e : ((fun i => u i / m, 0) : w340506 ν) + w099752 (w881019 d) =
        (fun i => (((u + (m : ℤ) • (w881019 d).1) i : ℤ) : ℝ) / m, fun i =>
          ((w881019 d).2 i : ℝ)) := by
      ext i
      · simp only [w099752, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
      · simp [w099752]
    simp only [w007435, w360844, Pi.smul_apply, e, hz, mul_zero, smul_zero]
  refine (smul_eq_zero.1 ((congrFun (w929528 (m := m) (F := G')) 0).symm.trans
    ?_)).resolve_left card
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun b' _ => by_contra fun hb' => hb' ?_
  obtain ⟨c', hc'⟩ := w783622 h hm hG'.w499379 hG'.period b'
  have e : ((fun i => ((w881019 b').1 - (w881019 b).1) i / m,
    0) : w340506 ν) + w680086 b = 0 + w680086 b' := by
    ext i
    · simp [w680086, w881019, sub_div]
    · simp [w680086, hG.w936816 h hm hb, hG'.w936816 h hm (Function.ne_iff.2 ⟨0,
        hb'⟩)]
  have e' := hP ((w881019 b').1 - (w881019 b).1)
  rw [hc] at hb e'
  rw [Pi.smul_apply, w360844, e, smul_eq_zero_iff_right (left_ne_zero_of_smul hb),
    mul_eq_zero_iff_left (w232323 _)] at e'
  rw [hc', Pi.smul_apply, w360844, e', mul_zero, smul_zero]

omit [DecidableEq ν] in
theorem w884518.w208834 (hF : w884518 N Ω k F) (N₀ : N ≠ 0) (k₀ : k ≠ 0) :
    w515894 (k * N ^ 2) ((k * N ^ 2 : ℂ) • Ω) fun a =>
      F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) := by
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₁ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have key : ∀ (y : w340506 ν) l,
    ((N : ℝ) • y.1, (k * N : ℝ)⁻¹ • y.2) = (N : ℝ) • w099752 l →
      (w360844 1 y fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2)) = fun a =>
        F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) :=
    fun y l e => funext fun a => by
      rw [← congrFun (hF.period l) _, ← e]
      simp only [w360844, w040172, Prod.fst_add, Prod.snd_add, smul_add,
        Prod.mk_add_mk, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      push_cast
      congr 2
      field_simp
  obtain ⟨f, f₁, f₂⟩ := hF.w499379
  refine ⟨⟨fun z => f ((k * N : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩,
    fun l => key _ (((k * N ^ 2 : ℕ) : ℤ) • l.1, l.2) ?_, fun u => key _ (u, 0) ?_⟩
  · have e : w635763 Ω ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) = (k * N : ℂ)⁻¹ • w635763
      ((k * N ^ 2 : ℂ) • Ω) a := by
      simp only [w635763, w985513, mulVec_smul, smul_mulVec, smul_add, smul_smul]
      push_cast
      congr 2
      field_simp
    simp only [f₂, e, w985513, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · ext i
    · simp [w099752]
    · simp only [w099752, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
  · ext i <;> simp [w099752]

theorem w884518.w163248 (hF : w884518 N Ω k F) (h : w021954 Ω) (hN : Even N)
    (M₀ : M ≠ 0) (hM : N * k ∣ M)
    (F₀ : F ≠ 0) : ∃ l, F (v422919 M l) ≠ 0 := by
  obtain ⟨j, rfl⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have k₀ : k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have j₂ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  have h' : w021954 ((k * N ^ 2 : ℂ) • Ω) := ⟨h.1.smul _, by
    convert h.2.smul (a := (k * N ^ 2 : ℝ)) (by positivity) using 1
    ext u v
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, ← Complex.im_ofReal_mul]
    push_cast
    rfl⟩
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (w971493 h hN N₀ 0)
  have hF' := (w727009 h hN b).pow k
  rw [mul_one] at hF'
  by_contra! hz
  have e := (hF.w208834 N₀ k₀).v490705 (hF'.w208834 N₀ k₀) h'
    ((hN.pow_of_ne_zero two_ne_zero).mul_left _) (by positivity)
    (fun e => F₀ (funext fun a => by
      simpa only [smul_inv_smul₀ N₂, inv_smul_smul₀ (mul_ne_zero k₂ N₂), Pi.zero_apply] using
        congrFun e ((N : ℝ)⁻¹ • a.1, (k * N : ℝ) • a.2)))
    fun u v => (congrArg F (by
      ext i <;> simp only [v422919, w099752, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul] <;> push_cast <;>
        field_simp)).trans (hz ((j : ℤ) • (u, v)))
  simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, Pi.pow_apply] at e
  exact pow_ne_zero k hb e

theorem w884518.w553762 (hF : w884518 N Ω k F) (h : w021954 Ω) (hN : Even N)
    (M₀ : M ≠ 0) {K : ℕ}
    (hM : N * K.factorial ∣ M) (hk : k ≤ K) (F₀ : F ≠ 0) : ∃ l, F (v422919 M l) ≠ 0 := by
  obtain rfl | k₀ := k.eq_zero_or_pos
  · obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (w971493 h hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) 0)
    have hb' := w727009 h hN b
    exact ((hF.mul hb').w163248 h hN M₀ ((mul_dvd_mul_left N (one_dvd _)).trans hM)
      (hF.w499379.v930846 h hb'.w499379 F₀ (Function.ne_iff.2 ⟨0, hb⟩))).imp fun l =>
        left_ne_zero_of_mul
  · exact hF.w163248 h hN M₀ ((mul_dvd_mul_left N (Nat.dvd_factorial k₀ hk)).trans hM) F₀

end w595962

end

section

open w403962.w732699
namespace w595962

open MvPolynomial

variable {ν ρ : Type} [Fintype ν] [DecidableEq ν] [DecidableEq ρ] {Ω : Matrix ν ν ℂ} {N : ℕ}

theorem w982579 (h : w021954 Ω) (hN : Even N)
    {H : MvPolynomial (ρ × v892385 ν N) ℂ} {d : ρ → ℕ}
    (hH : H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) (a : ρ → w340506 ν) (i : ρ) :
    w884518 N Ω (d i) fun t => eval (fun v => v779970 N Ω (Function.update a i t v.1) v.2) H := by
  refine w884518.eval (w := fun v => (Pi.single v.1 1 : ρ → ℕ) i) (fun v => ?_) fun e he => ?_
  · by_cases w573381 : v.1 = i
    · simpa [w573381] using w727009 h hN v.2
    · simpa [w573381, Ne.symm w573381] using w884518.const _
  · simp [← hH he, Finsupp.weight_apply, Finsupp.sum]

omit [Fintype ν] [DecidableEq ν] in
theorem w635087 {H : MvPolynomial (ρ × v892385 ν N) ℂ} {d : ρ →
    ℕ}
    (hH : H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) (H₀ : H ≠ 0) (i : ρ) :
      d i ≤ H.totalDegree := by
  obtain ⟨e, he⟩ := exists_coeff_ne_zero H₀
  refine le_trans ?_ (le_totalDegree (mem_support_iff.2 he))
  simp only [← hH he, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    Pi.single_apply]
  exact Finset.sum_le_sum fun v _ => by split_ifs <;> simp

theorem w111656 : w278816 := by
  intro g N M k r Ω S h hN M₀ hM hk hS
  choose! d hd using fun H m => (hS H m).1
  have key : ∀ s : Finset (Fin r), ∃ l : Fin r → _, ∀ H ∈ S, ∃ a : Fin r → w340506 (Fin g),
      (∀ i ∈ s, a i = v422919 M (l i)) ∧ eval (fun v => v779970 N Ω (a v.1) v.2) H ≠ 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun H m => (hS H m).2.imp fun a ha => ⟨by simp, ha⟩⟩
    | insert i s hi ih =>
      obtain ⟨l, hl⟩ := ih
      choose! a ha ha' using hl
      have sec := fun H m => w982579 h hN (hd H m) (a H) i
      obtain ⟨t, ht⟩ := (w884518.v227210 S sec).w553762 h hN M₀ hM
        ((Finset.sum_le_sum fun H m => w635087 (hd H m)
          (fun e => ha' H m (by rw [e, map_zero])) i).trans hk)
        (w884518.v364800 h S sec fun H m => Function.ne_iff.2 ⟨a H i, by
          simpa using ha' H m⟩)
      rw [Finset.prod_apply, Finset.prod_ne_zero_iff] at ht
      refine ⟨Function.update l i t, fun H m => ⟨_, fun j hj => ?_, ht H m⟩⟩
      by_cases e : j = i
      · simp [e]
      · simp [e, ha H m j (Finset.mem_of_mem_insert_of_ne hj e)]
  obtain ⟨l, hl⟩ := key Finset.univ
  refine ⟨l, fun H m => ?_⟩
  obtain ⟨a, ha, ha'⟩ := hl H m
  simpa only [ha _ (Finset.mem_univ _)] using ha'

end w595962

end

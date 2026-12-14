import P.M73946
import P.M13102
import P.M24861
import P.M65830

set_option autoImplicit false
noncomputable section
namespace w581521.H.U.w310518
open Matrix Complex w810138.w250134 w810138.w527224.w456837
open MvPolynomial (aeval)
open w810138.F (v343061)
open w810138.w527224 (w521768)
open w228282.w642562 (ht w654877)
open w175273.R (v921748)
open NumberField w581521.H.w933133 Height Module

abbrev v139598 (O : ValuationSubring ℂ) : Prop := ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1
theorem v791575 {O : ValuationSubring ℂ} {N : ℕ} (h : ¬ O.valuation (N : ℂ) < 1) : O.valuation (N : ℂ) = 1 :=
  le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O N)) (not_lt.1 h)
theorem w427383 {k : w870640} {O O' : ValuationSubring ℂ} (h : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ)) {N : ℕ}
    (e : O.valuation (N : ℂ) = 1) : O'.valuation (N : ℂ) = 1 := by
  have := (w810138.w557246.v930350 O (algebraMap k ℂ) (N : k) 1).2 (by simpa using e)
  rw [← h, w810138.w557246.v930350] at this
  simpa using this
def w886707 (k : w870640) (x : k) (A : ℕ) : v921748 := fun O =>
  ∃ π : k, O.valuation (π : ℂ) < 1 ∧ O.valuation (x : ℂ) ≤ O.valuation (π : ℂ) ^ A
def w448691 (η : ℝ) (x : ℂ) : Prop := ∀ (k : w870640) [NumberField k] (a : k), (a : ℂ) = x → logHeight₁ a ≤ finrank ℚ k * η
section
variable {k : w870640} [NumberField k]
theorem v778051 : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 finrank_pos
theorem w322135 {P Q : v921748} {t t' : ℝ} (h : w654877 k P t) (i : ∀ O, Q O → P O) (le : t ≤ t') : w654877 k Q t' := fun S hS =>
  (h S fun v w573381 => (hS v w573381).imp fun O x => ⟨i O x.1, x.2⟩).trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))
theorem w854878 (wt : w228282.w642562.w930260) {Q : v921748} (h : ∀ O, ¬ Q O) : w654877 k Q 0 :=
  (wt k).1 Empty ∅ (·.elim) (·.elim) Q (·.elim) fun O _ q => (h O q).elim
theorem w613431 (wt : w228282.w642562.w930260) {N : ℕ} (h : 0 < N) : w654877 k (fun O => O.valuation (N : ℂ) < 1) N :=
  w322135 ((wt k).2.1 N h) (fun _ => id) (Real.log_le_self N.cast_nonneg)
theorem w641148 (wt : w228282.w642562.w930260) {k' : w870640} [NumberField k'] {x : k'} {A e : ℕ} {H : ℝ} (le : k ≤ k') (r : finrank ℚ k' ≤ e * finrank ℚ k)
    (w160042 : 0 < A) (x0 : x ≠ 0) (h : logHeight₁ x ≤ finrank ℚ k' * H) : w654877 k (w886707 k' x A) (e * H / A) :=
  w322135 (((wt k).2.2.2 k' _ _ e le).2 r ((wt k').2.2.1 x A x0 w160042)) (fun _ => id) (by
    have := (div_le_iff₀' v778051).2 h
    rw [mul_div_assoc]; gcongr)
variable (k) in
def v426013 (W : v921748 → Prop) (n : ℕ) (b : ℝ) (𝒬 : v921748) : Prop :=
  ∃ ℱ : Finset v921748, ℱ.card ≤ n ∧ w654877 k (fun O => 𝒬 O ∧ ∀ s ∈ ℱ, ¬ s O) b ∧ ∀ s ∈ ℱ, W s
namespace v426013
variable {W W' : v921748 → Prop} {n n' : ℕ} {b b' : ℝ} {𝒬 : v921748}
theorem v122109 (wt : w228282.w642562.w930260) (h : W 𝒬) : v426013 k W 1 0 𝒬 :=
  ⟨{𝒬}, by simp, w854878 wt fun O a => a.2 _ (Finset.mem_singleton_self _) a.1, by simpa⟩
theorem mono (h : v426013 k W n b 𝒬) (w : ∀ s, W s → W' s) (e : n ≤ n') (f : b ≤ b') : v426013 k W' n' b' 𝒬 :=
  let ⟨F, x, y, z⟩ := h; ⟨F, x.trans e, w322135 y (fun _ => id) f, fun s a => w s (z s a)⟩
theorem v005054 (wt : w228282.w642562.w930260) {ι : Type} [Fintype ι] (R : ι → v921748) (w277002 : 0 ≤ b) (h : ∀ O, v139598 O → 𝒬 O → ∃ i, R i O)
    (o : ∀ i, (∃ O, R i O) → v426013 k W n b (R i)) : v426013 k W (Fintype.card ι * n) (Fintype.card ι * b) 𝒬 := by
  classical
  choose F x y z using fun i => show v426013 k W n b (R i) from (em _).elim (o i) fun e =>
    ⟨∅, Nat.zero_le _, w322135 (w854878 wt (not_exists.1 e)) (fun _ a => a.1) w277002, by simp⟩
  exact ⟨Finset.univ.biUnion F, Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ => x i).trans (by simp)),
    w322135 ((wt k).1 ι Finset.univ _ (fun _ => b) _ (fun i _ => y i) fun O p a => (h O p a.1).imp fun i d => ⟨Finset.mem_univ i, d,
      fun s c => a.2 s (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, c⟩)⟩) (fun _ => id) (by simp),
    fun s a => let ⟨i, _, c⟩ := Finset.mem_biUnion.1 a; z i s c⟩
theorem v458903 (wt : w228282.w642562.w930260) {R : v921748} (o : w654877 k R b) (o' : v426013 k W n b' fun O => 𝒬 O ∧ ¬ R O) : v426013 k W n (b + b') 𝒬 :=
  let ⟨F, x, y, z⟩ := o'
  ⟨F, x, w322135 ((wt k).1 Bool Finset.univ (cond · R fun O => (𝒬 O ∧ ¬ R O) ∧ ∀ s ∈ F, ¬ s O) (cond · b b')
    (fun O => 𝒬 O ∧ ∀ s ∈ F, ¬ s O) (fun t _ => by cases t; exacts [y, o]) fun O _ a => (em (R O)).elim
      (fun r => ⟨true, Finset.mem_univ _, r⟩) fun r => ⟨false, Finset.mem_univ _, ⟨a.1, r⟩, a.2⟩) (fun _ => id) (by simp), z⟩
end v426013

theorem w353116 (h0 : w228282.w642562.v019152) (x : k) : w228282.w642562.w958879 ![(x : ℂ), 1] = logHeight₁ x / finrank ℚ k :=
  ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun c => by simpa using congrFun c 1,
    fun i => by fin_cases i <;> simp, by rw [div_mul_cancel₀ _ v778051.ne', logHeight₁_eq_logHeight]⟩).1
theorem w856249 (h0 : w228282.w642562.v019152) {κ : Type} [Fintype κ] (ξ : κ → k) (i : κ) (σ : ℂ ≃+* ℂ) : w448691 (ht ξ) (σ (ξ i)) := fun k' _ a e => by
  have := (h0.1 _ ![(ξ i : ℂ), 1]).2.2.1 σ
  rw [show (fun j => σ (![(ξ i : ℂ), 1] j)) = ![(a : ℂ), 1] from funext fun j => by fin_cases j <;> simp [e], w353116 h0, w353116 h0] at this
  exact (div_le_iff₀' v778051).1 (this.trans_le (div_le_div_of_nonneg_right (Finset.single_le_sum (f := fun i => logHeight₁ (ξ i))
    (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ i)) v778051.le))
theorem w463965 {κ : Type} [Fintype κ] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _) v778051.le
theorem w161048 {m : ℕ} {y : Fin m → k} {H b : ℝ} (h : ∀ i, logHeight₁ (y i) ≤ H) (e : m * H ≤ finrank ℚ k * b) : ht y ≤ b :=
  (div_le_iff₀' v778051).2 ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans (by simpa using e))
theorem w081924 {H : ℝ} (d : (finrank ℚ k : ℝ) ≤ H) (x y : k) : logHeight₁ (x + y) ≤ logHeight₁ x + logHeight₁ y + H := by
  have a := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at a
  have := mul_le_of_le_one_right (v778051 (k := k)).le (show Real.log 2 ≤ 1 by have := Real.log_two_lt_d9; linarith)
  linarith
theorem w758821 {H : ℝ} (d : (finrank ℚ k : ℝ) ≤ H) (b : k) (n : ℕ) : ∀ c : ℕ → k, (∀ i ≤ n, logHeight₁ (c i) ≤ H) →
    logHeight₁ (∑ i ∈ Finset.range (n + 1), c i * b ^ i) ≤ n * logHeight₁ b + (2 * n + 1) * H := by
  induction n with
  | zero => intro c h; simpa using h 0 le_rfl
  | succ n ih =>
    intro c h
    have := ih (fun i => c (i + 1)) fun i a => h _ (Nat.succ_le_succ a)
    simp only [Finset.sum_range_succ' _ (n + 1), pow_zero, mul_one, pow_succ b, ← mul_assoc, ← Finset.sum_mul]
    generalize ∑ i ∈ Finset.range (n + 1), c (i + 1) * b ^ i = S at this ⊢
    push_cast
    linarith [w081924 d (S * b) (c 0), logHeight₁_mul_le S b, h 0 (Nat.zero_le _)]
end
def w421579 (κ : Type) : Subring (MvPolynomial κ ℤ) where
  carrier := {f | ∃ g : ℕ, ∀ (k : w870640) [NumberField k] (u : κ → k) (H : ℝ), (finrank ℚ k : ℝ) ≤ H → (∀ c, logHeight₁ (u c) ≤ H) →
    logHeight₁ (aeval u f) ≤ g * H}
  mul_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g + g', fun k _ u H d h => by
    rw [map_mul, Nat.cast_add, add_mul]; exact (logHeight₁_mul_le _ _).trans (add_le_add (a k u H d h) (b k u H d h))⟩
  one_mem' := ⟨0, fun k _ u H d h => by simp⟩
  add_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g + g' + 1, fun k _ u H d h => by
    rw [map_add]; push_cast; exact (w081924 d _ _).trans (by linarith [a k u H d h, b k u H d h])⟩
  zero_mem' := ⟨0, fun k _ u H d h => by simp⟩
  neg_mem' := fun ⟨g, a⟩ => ⟨g, fun k _ u H d h => by rw [map_neg, logHeight₁_neg]; exact a k u H d h⟩
theorem w920755 {κ : Type} (f : MvPolynomial κ ℤ) : f ∈ w421579 κ := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [eq_intCast]; exact intCast_mem _ a
  | add p q a b => exact add_mem a b
  | mul_X p i a => exact mul_mem a ⟨1, fun k _ u H d h => by simpa using h i⟩
theorem w098450 {κ : Type} {q : Polynomial (MvPolynomial κ ℤ)} (hq : q.Monic) : ∃ g : ℕ, ∀ (k : w870640) [NumberField k] (u : κ → k) (b : k)
    (H : ℝ), (finrank ℚ k : ℝ) ≤ H → (∀ c, logHeight₁ (u c) ≤ H) → q.eval₂ (w059768 u) b = 0 → logHeight₁ b ≤ g * H := by
  choose g hg using fun i => w920755 (q.coeff i)
  obtain ⟨G, hG⟩ : ∃ G, ∀ i < q.natDegree, g i ≤ G :=
    ⟨(Finset.range q.natDegree).sup g, fun i a => Finset.le_sup (Finset.mem_range.2 a)⟩
  refine ⟨(2 * q.natDegree + 1) * (G + 1), fun k _ u b H d h e => ?_⟩
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree, map_one, one_mul] at e
  generalize q.natDegree = n at hG e ⊢
  rcases n with _ | n
  · simp at e
  have H0 := (v778051.trans_le d).le
  have w400965 := mul_nonneg G.cast_nonneg H0
  have := w758821 (H := (G + 1) * H) (by linarith) b n (fun i => w059768 u (q.coeff i)) fun i a => (hg i k u H d h).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (hG i (Nat.lt_succ_of_le a)).trans (Nat.le_succ G)) H0)
  rw [eq_neg_of_add_eq_zero_left e, logHeight₁_neg, logHeight₁_pow] at this
  push_cast at this ⊢
  linarith

variable {D : w063846} (C : D.v410370) (ζ : ℂ) (m₀ m c : ℕ)
def w056596 (B : ℕ) (η : ℝ) (k : w870640) (y : w295602 D.n ℝ) (s : v921748) : Prop :=
  ∃ (I : v167553 C m) (x : _) (k' : w870640) (_ : NumberField k') (y' : Fin m → k'), k ≤ k' ∧ x false = y ∧ w588642 I ζ x (fun i => y' i) ∧
    y' I.z ≠ 0 ∧ finrank ℚ k' ≤ B * finrank ℚ k ∧ ht y' ≤ B * (η + 1) ∧ ∀ P', B ≤ P' → Is I P' y' ∧ w175273.R.w806987 I ζ m₀ c P' x y' s
variable {C ζ m₀ m c}
theorem w056596.mono {B B' c' : ℕ} {η : ℝ} {k y s} (h : w056596 C ζ m₀ m c B η k y s) (w512593 : 0 ≤ η) (e : B ≤ B') (f : c ≤ c') :
    w056596 C ζ m₀ m c' B' η k y s := by
  obtain ⟨I, x, k, _, y', w, a1, a2, a3, w560602, w531508, w142267⟩ := h
  refine ⟨I, x, k, ‹_›, y', w, a1, a2, a3, w560602.trans (Nat.mul_le_mul_right _ e), w531508.trans (by gcongr),
    fun P p => (w142267 P (e.trans p)).imp_right fun g => ⟨g.1, fun l Y Λ w747348 w583709 w462446 => ?_⟩⟩
  obtain ⟨N, d1, d2, d3⟩ := g.2 l Y Λ w747348 w583709 w462446
  exact ⟨N, d1, d2.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) f)), d3⟩
theorem w761352 (h0 : w228282.w642562.v019152) {y} {k : w870640} [NumberField k] {ξ} (h : w175273.w830832 C y k ξ) (c₀ c) (σ : ℂ ≃+* ℂ) :
    w448691 (ht ξ) (σ (v343061 (C.θ 3) c₀ y c)) := (show (ξ (c, c₀) : ℂ) = v343061 (C.θ 3) c₀ y c from h.2 _) ▸ w856249 h0 ξ _ σ

end w581521.H.U.w310518

module

public import P.M05191

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w136327
variable {B Z W V A M Q : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A] [Fintype M]
  {T : w889322 B Z W V X}

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem w825182 (h0 : T ≠ 0) (n : ℕ) : T.w857491 n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  exact Function.ne_iff.2 ⟨_, Function.ne_iff.2 ⟨_, Function.ne_iff.2 ⟨_,
    prod_ne_zero_iff.2 fun _ _ => hx⟩⟩⟩

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
open Classical in
theorem w139982 (T : w889322 B Z W V X) (node : A → B) (w801339 : B → Finset M)
    (u : B → Z × M → W) (θ : B → Z × M → ℚ) (x : ∀ p, w933840 X (fun _ : A => M) p) :
    (T.v829320 node w801339).v038025 u θ x = ∑ m ∈ Fintype.piFinset w801339,
      if ∀ a, x (.inr a) = m (node a) then
      T.v038025 (fun b z => u b (z, m b)) (fun b z => θ b (z, m b)) fun v => x (.inl v) else 0 := by
  rw [w889322.v038025, ← (Equiv.arrowProdEquivProdArrow B (fun _ => Z) (fun _ => M)).symm.sum_comp,
    Fintype.sum_prod_type, sum_comm]
  refine (sum_subset (subset_univ (Fintype.piFinset w801339)) fun m _ hm => ?_).symm.trans
    (sum_congr rfl fun m hm => ?_)
  · have : ¬ ∀ b, m b ∈ w801339 b := fun h => hm (Fintype.mem_piFinset.2 h)
    simp [Equiv.arrowProdEquivProdArrow, w889322.v829320, this]
  · by_cases h : ∀ a, x (.inr a) = m (node a) <;>
      simp [Equiv.arrowProdEquivProdArrow, w889322.v829320, w889322.v038025, h, Fintype.mem_piFinset.1 hm]

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
theorem w098546 {node : A → B} {w801339 : B → Finset M} {u : B → Z × M → W}
    {θ : B → Z × M → ℚ} (h : (T.v829320 node w801339).v038025 u θ ≠ 0) (b : B) : (w801339 b).Nonempty := by
  by_contra hb
  refine h (funext fun x => ?_)
  rw [w139982, Fintype.piFinset_eq_empty.2 ⟨b, not_nonempty_iff_eq_empty.1 hb⟩, sum_empty]
  rfl

omit [Fintype W] in
theorem w882349 (F : v412880 Q) (y : V → Q) (node : A → B) (pos : A → Q) {s G : ℝ}
    (hG : F.g (Sum.elim y pos) ≤ G)
    (h : ∀ u θ, T.v038025 u θ ≠ 0 → F.val (w156992 (T.v038025 u θ) y) ≤ s) :
    w952187 F T y node pos s fun _ => G := by
  classical
  intro M _ w801339 u θ h0
  have w713276 := w098546 h0
  have hS := funext (w139982 T node w801339 u θ)
  simp only [← Finset.sum_fn] at hS
  rw [hS, ← sum_coe_sort] at h0 ⊢
  refine (F.v812981 _ _ (fun m hm => (F.w493881 Sum.inl _
    (T.v038025 (fun b z => u b (z, m.1 b)) (fun b z => θ b (z, m.1 b)))
    (fun p => p.rec (fun _ _ => 1) fun a x => if x = m.1 (node a) then 1 else 0) (fun _ x => x)
    (fun z => ?_) _).trans
    (h _ _ fun hc => hm (funext fun z => ?_))) h0).trans ?_
  · by_cases hc : ∀ a, z (.inr a) = m.1 (node a) <;>
      simp [hc, Fintype.prod_sum_type, Fintype.prod_boole]
  · simp [hc]
  · rw [Fintype.card_coe, Fintype.card_piFinset, Nat.cast_prod,
      Real.log_prod fun b _ => Nat.cast_ne_zero.2 (w713276 b).card_pos.ne', mul_sum]
    exact add_le_add le_rfl
      (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right hG (Real.log_natCast_nonneg _))

open Classical in
private def w942867 (node : A → B) (w801339 : B → Finset M) (u : B → Z × M → W)
    (θ : B → Z × M → ℚ) (z : B → Z) (w : B → W) :
    V ⊕ B → (∀ p, w933840 X (fun _ : A => M) p) → ℚ
  | .inl _, _ => 1
  | .inr b, ξ => ∑ m ∈ w801339 b,
    if (∀ a, node a = b → ξ (.inr a) = m) ∧ u b (z b, m) = w b then θ b (z b, m) else 0

omit [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
private theorem w388189 (T : w889322 B Z W V X) (node : A → B) (w801339 : B → Finset M)
    (u : B → Z × M → W) (θ : B → Z × M → ℚ) (ξ : V ⊕ B → ∀ p, w933840 X (fun _ : A => M) p) :
    push (Sum.map id node) ((T.v829320 node w801339).v038025 u θ) ξ = ∑ l : (B → Z) × (B → W),
      (∏ p, w942867 node w801339 u θ l.1 l.2 p (ξ p)) * T l.1 l.2 fun v => ξ (.inl v) (.inl v) := by
  classical
  rw [w357961.push, w139982]
  symm
  rw [Fintype.sum_prod_type]
  trans ∑ z : B → Z, ∑ m ∈ Fintype.piFinset w801339, if ∀ a, ξ (.inr (node a)) (.inr a) = m (node a)
    then (∏ b, θ b (z b, m b)) * T z (fun b => u b (z b, m b)) fun v => ξ (.inl v) (.inl v) else 0
  · refine sum_congr rfl fun z _ => ?_
    simp only [Fintype.prod_sum_type, w942867, prod_const_one, one_mul, prod_univ_sum,
      Fintype.prod_ite_zero, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [Fintype.sum_eq_single (fun b => u b (z b, m b))
      fun w hw => ite_eq_right fun h => hw (funext fun b => (h b).2.symm)]
    exact if_congr ⟨fun h a => (h _).1 a rfl, fun h b => ⟨fun a ha => ha ▸ h a, rfl⟩⟩ rfl rfl
  · rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    by_cases h : ∀ a, ξ (.inr (node a)) (.inr a) = m (node a) <;> simp [h, w889322.v038025]

theorem w675012 (F : v412880 Q) (y : V → Q) (node : A → B) (c : B → Q) {s : ℝ}
    (h : ∀ z w, F.val (w156992 (T z w) y) ≤ s) : w952187 F T y node (c ∘ node)
      (s + F.g (Sum.elim y c) * Real.log (Fintype.card ((B → Z) × (B → W)))) 0 := by
  intro M _ w801339 u θ h0
  set S : (B → Z) × (B → W) → (V ⊕ B → ∀ p, w933840 X (fun _ : A => M) p) → ℚ := fun l ξ =>
    (∏ p, w942867 node w801339 u θ l.1 l.2 p (ξ p)) * T l.1 l.2 fun v => ξ (.inl v) (.inl v)
  have hp : w357961.push (Sum.map id node) ((T.v829320 node w801339).v038025 u θ) = ∑ l, S l := by
    funext ξ
    rw [w388189, Finset.sum_apply]
  have e : Sum.elim y (c ∘ node) = Sum.elim y c ∘ Sum.map id node := by
    rw [Sum.elim_comp_map, Function.comp_id]
  rw [e, ← F.push' (Sum.map id node), hp]
  refine (F.v812981 S _ (fun l _ => (F.w493881 Sum.inl (S l) (T l.1 l.2)
    (w942867 node w801339 u θ l.1 l.2) (fun v w665346 => w665346 (.inl v)) (fun _ => rfl) _).trans (h _ _))
    (by rw [← hp]; exact w081962 h0 _)).trans ?_
  simp

theorem w555932 (F : v412880 Q) (S : (∀ v, X v) → ℚ) (y : V → Q) :
    F.val (w156992 S y) ≤ F.g y * ∑ v, Real.log (Fintype.card (X v)) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · rw [F.w995867 S y fun u => isEmptyElim u]
    exact mul_nonneg (F.v881741 y) (sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
  · exact F.w273074 (w156992 S y).w099673 (y v₀) (F.v881741 y) fun v => F.w657617 y v₀ v

theorem w596258 (F : v412880 Q) (T : w889322 B Z W V X) (y : V → Q) (c : B → Q) :
    ∃ C, 0 ≤ C ∧ ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      w952187 F (T.w857491 n) y node (c ∘ node) (n * C) 0 := by
  refine ⟨F.g y * ∑ v, Real.log (Fintype.card (X v)) +
    F.g (Sum.elim y c) * Real.log (Fintype.card ((B → Z) × (B → W))),
    add_nonneg (mul_nonneg (F.v881741 y) (sum_nonneg fun _ _ => Real.log_natCast_nonneg _))
      (mul_nonneg (F.v881741 _) (Real.log_natCast_nonneg _)), fun A _ _ node n => ?_⟩
  have hc : (Fintype.card ((B → Fin n → Z) × (B → Fin n → W)) : ℝ) =
      (Fintype.card ((B → Z) × (B → W)) : ℝ) ^ n := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  have hs : ∀ z w, F.val (w156992 (T.w857491 n z w) y) ≤ n * (F.g y * ∑ v, Real.log (Fintype.card (X v))) :=
    fun z w => (w555932 F _ y).trans_eq (by
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_sum]
      ring)
  convert w675012 F y node c hs using 1
  rw [hc, Real.log_pow]
  ring

omit [Fintype W] in
theorem w069489 {F : Flat} {y : V → v297605} {node : A → B} {pos pos' : A → v297605}
    {s s' τ : ℝ} {r r' : B → ℝ} (h : w952187 F.tov412880 T y node pos s r)
    (h' : w952187 F.tov412880 T y node pos' s' r') (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    w952187 F.tov412880 T y node (fun a => (1 - τ) • pos a + τ • pos' a) ((1 - τ) * s + τ * s')
      fun b => (1 - τ) * r b + τ * r' b := by
  intro M _ w801339 u θ w918091
  have e : Sum.elim y (fun a => (1 - τ) • pos a + τ • pos' a) =
      (1 - τ) • Sum.elim y pos + τ • Sum.elim y pos' := by
    funext p
    cases p <;> simp [← add_smul]
  rw [e]
  refine ((F.v851777 ((T.v829320 node w801339).v038025 u θ)).2 (Set.mem_univ (Sum.elim y pos))
    (Set.mem_univ (Sum.elim y pos')) (sub_nonneg.2 h1) h0 (by ring)).trans ?_
  simp only [smul_eq_mul, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (h _ _ _ _ w918091) (sub_nonneg.2 h1),
    mul_le_mul_of_nonneg_left (h' _ _ _ _ w918091) h0]

end w357961.v174784.w136327

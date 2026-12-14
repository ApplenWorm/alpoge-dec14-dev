module

public import P.M88323

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w918413
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A]

theorem w980683 (T : w889322 B Z W V X) (y : V → P) (n m : ℕ) :
    w671985 (w661838 (T.w857491 n) (T.w857491 m)) (Sum.elim y y) (T.w857491 (n + m)) y :=
  (w685236 ..).trans <| w671985.w030617 (Fin.appendEquiv n m) (fun w => Fin.append w.1 w.2)
    (w163708.v074346 (h := id) (fun _ => rfl) fun v (a : (Fin n → X v) × (Fin m → X v)) => Fin.append a.1 a.2)
    fun z w x => by
      simp only [w889322.w595371, w595371, w889322.w857491, Fin.prod_univ_add, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, id]

theorem w237801 (T : w889322 B Z W V X) (y : V → P) : w671985 T y (T.w857491 1) y :=
  w671985.w030617 (Equiv.funUnique (Fin 1) Z).symm (fun w _ => w)
    (w163708.v074346 (h := id) (fun _ => rfl) fun v (a : X v) (_ : Fin 1) => a) fun z w x => by simp [w889322.w857491]

theorem w825182 {T : w889322 B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.w857491 n ≠ 0 :=
  w006447 (T := fun _ => T) fun _ => h0

variable {P₀ : Type} {F : v412880 P₀} (w736210 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G)
include w736210 hG

theorem w758484 {J : Type} [Fintype J] (p₀ : P₀) {T : w889322 B Z W V X} (h0 : T ≠ 0) (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → w320931 y φ → w699384 y φ ((T.w857491 n).v038025 u θ) ≠ 0 →
      F.val (w156992 (w699384 y φ ((T.w857491 n).v038025 u θ)) (w570199 p₀ y)) ≤ n * s) :
    ∃ ψ : w838692 (P₀ ⊕ J) B G, ψ.w024565 F id Sum.inl ∧ ψ.val T y ≤ s := by
  let o : ℕ → v011500 (P₀ ⊕ J) B × ℝ := fun n => (⟨_, _, _, _, T.w857491 n, y⟩, n * s)
  have b : v798222 F (Set.range o) := by
    refine ⟨⟨o 0, ⟨0, rfl⟩, w825182 h0 0, by simp [o]⟩, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      exact ⟨o (n + m), ⟨_, rfl⟩, w980683 T y n m, by simp [o, add_mul]⟩
    · rintro _ ⟨n, rfl⟩ R hR H
      rcases n.eq_zero_or_pos with rfl | hn
      · have e : w671985 (T.w857491 0) y (w443571 B 1) (Empty.elim : Empty → P₀ ⊕ J) :=
          w671985.w030617 (Equiv.ofUnique ..) default (g := default) (fun v => v.elim) fun _ _ _ => by
            simp [w889322.w857491, w443571, w889322.w842520]
        obtain ⟨u, θ, φ, -, -, hle⟩ := w841625 F p₀ (w671985.trans H e) hR
        rw [F.w995867 (V := Empty) _ _ fun v => v.elim] at hle
        exact hle.trans_eq (by simp [o])
      · obtain ⟨u, θ, φ, hφ, w713276, hle⟩ := w841625 F p₀ H hR
        exact hle.trans (h n u θ φ hn hφ w713276)
  obtain ⟨ψ, hψ, hb⟩ := w599980 p₀ w736210 hG b
  exact ⟨ψ, hψ, (w743379 ψ (w237801 T y)).trans ((hb _ ⟨1, rfl⟩ (w825182 h0 1)).trans_eq (by simp [o]))⟩

omit w736210 hG in
theorem w664004 (y : V → P₀) (φ : Empty → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    w699384 (Sum.inl ∘ y) φ S = S := by
  funext x
  rw [w699384, sum_eq_single x (fun x' _ hx => ite_eq_right fun h => hx (funext fun v => h v rfl)) (by simp)]
  simp

omit w736210 hG in
theorem w165836 {M' : Type} [Fintype M] [Fintype M'] (T : w889322 B Z W V X) (y : V → P) (node : A → B)
    (pos : A → P) (n m : ℕ) (w801339 : B → Finset M) (w363959 : B → Finset M') :
    w671985 (w661838 ((T.w857491 n).v829320 node w801339) ((T.w857491 m).v829320 node w363959)) (Sum.elim (Sum.elim y pos) (Sum.elim y pos))
      ((T.w857491 (n + m)).v829320 node fun b => w801339 b ×ˢ w363959 b) (Sum.elim y pos) := by
  refine ((w355205 ..).w159772.trans (w355205 ..).w368135).trans (w671985.trans ?_ (w247832 ..))
  refine w671985.trans ?_ ((w980683 T y n m).w159772.trans
    ((w685236 ..).trans (w285551 node pos w801339 w363959).2).w368135)
  refine w671985.w030617 (Equiv.prodProdProdComm ..) (Equiv.prodProdProdComm ..)
    (g := fun a => v569708 (v569708 (fun v => a (.inl (.inl v))) fun v => a (.inr (.inl v)))
      (v569708 (fun v => a (.inl (.inr v))) fun v => a (.inr (.inr v)))) (fun v a a' H => ?_)
    fun _ _ _ => mul_mul_mul_comm ..
  rcases v with (v | v) | v | v
  exacts [H (.inl (.inl v)) rfl, H (.inr (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr (.inr v)) rfl]

theorem w421789 [Nonempty V] {T : w889322 B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B) (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, w952187 F (T.w857491 n) y node pos (n * s) r) :
    ∃ ψ : w838692 P₀ B G, ψ.w024565 F id id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have p₀ : P₀ := y (Classical.arbitrary V)
  let y' : V ⊕ A → P₀ ⊕ Empty := Sum.elim (Sum.inl ∘ y) (Sum.inl ∘ pos)
  have hy : y' = Sum.inl ∘ Sum.elim y pos := (Sum.comp_elim ..).symm
  let o : ∀ (n : ℕ) (M : Type) [Fintype M] (w801339 : B → Finset M), v011500 (P₀ ⊕ Empty) B × ℝ := fun n M _ w801339 =>
    (⟨_, _, _, _, (T.w857491 n).v829320 node w801339, y'⟩, n * s + ∑ b, r b * Real.log (w801339 b).card)
  have ne : ∀ (n : ℕ) {M : Type} [Fintype M] {w801339 : B → Finset M}, (∀ b, (w801339 b).Nonempty) →
      (T.w857491 n).v829320 node w801339 ≠ 0 := fun n M _ w801339 hM =>
    (w247832 _ node w801339 y').v915263 (w438654 (w825182 h0 n) (w631541 node hM))
  have b : v798222 F {w | ∃ (n : ℕ) (M : Type) (_ : Fintype M) (w801339 : B → Finset M),
      (∀ b, (w801339 b).Nonempty) ∧ w = o n M w801339} := by
    refine ⟨⟨_, ⟨0, Unit, inferInstance, fun _ => univ, fun _ => univ_nonempty, rfl⟩, ne 0 fun _ => univ_nonempty,
      by simp [o]⟩, ?_, ?_⟩
    · rintro _ ⟨n, M, _, w801339, hM, rfl⟩ _ ⟨m, M', _, w363959, hM', rfl⟩
      refine ⟨_, ⟨n + m, M × M', inferInstance, fun b => w801339 b ×ˢ w363959 b,
        fun b => (hM b).product (hM' b), rfl⟩,
        w165836 T _ node _ n m w801339 w363959, le_of_eq ?_⟩
      have e : ∀ b, Real.log (w801339 b ×ˢ w363959 b).card = Real.log (w801339 b).card + Real.log (w363959 b).card := fun b => by
        rw [card_product, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 (hM b).card_pos.ne')
          (Nat.cast_ne_zero.2 (hM' b).card_pos.ne')]
      simp only [o, e, mul_add, sum_add_distrib, Nat.cast_add]
      ring
    · rintro _ ⟨n, M, _, w801339, hM, rfl⟩ R hR H
      have H' : w671985 (w889322.w842520 B R.T) (Sum.inl ∘ R.y) ((T.w857491 n).v829320 node w801339) y' := H
      rw [hy] at H'
      obtain ⟨u, θ, φ, -, w713276, hle⟩ := w841625 F p₀ H' hR
      rw [w664004] at w713276 hle
      exact hle.trans (h n M w801339 u θ w713276)
  obtain ⟨ψ, hψ, hb⟩ := w599980 p₀ w736210 hG b
  have val : ∀ (n : ℕ) {M : Type} [Fintype M] {w801339 : B → Finset M}, (∀ b, (w801339 b).Nonempty) →
      n * ψ.val T (Sum.inl ∘ y) + ψ.val (w501155 node w801339) (Sum.inl ∘ pos) ≤
        n * s + ∑ b, r b * Real.log (w801339 b).card := fun n M _ w801339 hM => by
    rw [← pow, ← w621277 ψ (w825182 h0 n) (w631541 node hM)]
    exact (w743379 ψ (w247832 ..)).trans (hb _ ⟨n, M, _, w801339, hM, rfl⟩ (ne n hM))
  refine ⟨ψ.v663963 Sum.inl, hψ, ?_, fun b => ?_⟩
  · have := val 1 (w801339 := fun _ => (univ : Finset Unit)) fun _ => univ_nonempty
    have h1 := v479103 ψ (w501155 node fun _ => (univ : Finset Unit)) (Sum.inl ∘ pos)
    simp only [Nat.cast_one, one_mul, card_univ, Fintype.card_unique, Real.log_one, mul_zero, sum_const_zero,
      add_zero] at this
    exact le_trans (le_add_of_nonneg_right h1) this
  · have := val 0 (w801339 := w644123 b) fun b' => ⟨false, by unfold w644123; split_ifs <;> simp⟩
    rw [Nat.cast_zero, zero_mul, zero_mul, zero_add, zero_add,
      sum_eq_single b (fun b' _ hb => by simp [w644123, hb]) (by simp)] at this
    rw [w838692.I, div_le_iff₀ (Real.log_pos one_lt_two)]
    exact (w743379 ψ (w937361 node (Sum.inl ∘ pos) b)).trans (this.trans_eq (by simp [w644123]))

end w357961.v174784.w918413

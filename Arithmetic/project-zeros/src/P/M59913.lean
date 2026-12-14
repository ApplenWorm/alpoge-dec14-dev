module

public import P.M88323

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w918413
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A]

theorem w980683 (T : w889322 B Z W V X) (y : V → P) (n m : ℕ) :
    w671985 (w661838 (T.w857491 n) (T.w857491 m)) (Sum.elim y y) (T.w857491 (n + m)) y :=
  (w685236 _ _ y).trans <| w671985.w030617 (Fin.appendEquiv n m) (Fin.appendEquiv n m)
    (g := fun a v => Fin.append (a v).1 (a v).2) (fun v a a' H => by simp only [H v rfl])
    fun z w x => by
      simp [w889322.w595371, w357961.w595371, w889322.w857491, Fin.prod_univ_add, Fin.appendEquiv]

theorem w237801 (T : w889322 B Z W V X) (y : V → P) : w671985 T y (T.w857491 1) y :=
  w671985.w030617 (Equiv.funUnique (Fin 1) Z).symm (fun w _ => w) (g := fun a v _ => a v)
    (fun v a a' H => by simp only [H v rfl]) fun z w x => by simp [w889322.w857491]

theorem w825182 {T : w889322 B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.w857491 n ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := w198727.1 h0
  exact w198727.2 ⟨fun b _ => z b, fun b _ => w b, fun v _ => x v,
    by simpa [w889322.w857491] using pow_ne_zero n hx⟩

variable {P₀ : Type} {F : v412880 P₀} (w736210 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G)
include w736210 hG

theorem w758484 {J : Type} [Fintype J] (p₀ : P₀) {T : w889322 B Z W V X} (h0 : T ≠ 0)
    (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → w320931 y φ → w699384 y φ ((T.w857491 n).v038025 u θ) ≠ 0 →
      F.val (w156992 (w699384 y φ ((T.w857491 n).v038025 u θ)) (w570199 p₀ y)) ≤ n * s) :
    ∃ ψ : w838692 (P₀ ⊕ J) B G, ψ.w024565 F id Sum.inl ∧ ψ.val T y ≤ s := by
  let 𝒲 : Set (v011500 (P₀ ⊕ J) B × ℝ) := Set.range fun n : ℕ =>
    (⟨_, _, _, _, T.w857491 n, y⟩, n * s)
  have hB : v798222 F 𝒲 := by
    refine ⟨⟨_, ⟨0, rfl⟩, w825182 h0 0, by simp⟩, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      exact ⟨_, ⟨n + m, rfl⟩, w980683 T y n m, le_of_eq (by push_cast; ring)⟩
    · rintro _ ⟨n, rfl⟩ R hR hle
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h1 : w671985 (T.w857491 0) y (w443571 B 1) (Empty.elim : Empty → P₀ ⊕ J) :=
          w671985.w030617 (Equiv.ofUnique _ _) (fun _ => ()) (g := fun _ e => e.elim)
            (fun v => v.elim) fun _ _ _ => by simp [w889322.w857491, w443571, w889322.w842520]
        obtain ⟨u, θ, φ, -, -, hR'⟩ := w841625 F p₀ (w671985.trans hle h1) hR
        exact hR'.trans ((F.w995867 _ _ fun u => u.elim).le.trans (by simp))
      · obtain ⟨u, θ, φ, hφ, w713276, hR'⟩ := w841625 F p₀ hle hR
        exact hR'.trans (h n u θ φ hn hφ w713276)
  obtain ⟨ψ, hψ, hb⟩ := w599980 p₀ w736210 hG hB
  exact ⟨ψ, hψ, (w743379 ψ (w237801 T y)).trans (by simpa using hb _ ⟨1, rfl⟩ (w825182 h0 1))⟩

omit w736210 hG in
theorem w664004 (y : V → P₀) (φ : Empty → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    w699384 (Sum.inl ∘ y) φ S = S := by
  funext x
  rw [w699384, Fintype.sum_eq_single x fun x' hx' => if_neg fun H => hx' (funext fun v => H v rfl),
    if_pos fun _ _ => rfl]
  simp

omit w736210 hG in
theorem w165836 {M' : Type} [Fintype M] [Fintype M'] (T : w889322 B Z W V X) (y : V → P)
    (node : A → B) (pos : A → P) (n m : ℕ) (w801339 : B → Finset M) (w363959 : B → Finset M') :
    w671985 (w661838 ((T.w857491 n).v829320 node w801339) ((T.w857491 m).v829320 node w363959))
      (Sum.elim (Sum.elim y pos) (Sum.elim y pos))
      ((T.w857491 (n + m)).v829320 node fun b => w801339 b ×ˢ w363959 b) (Sum.elim y pos) := by
  refine (((w355205 _ node w801339 _).w159772.trans
    (w355205 _ node w363959 _).w368135).trans
    (w671985.w030617 (.prodProdProdComm ..) (Equiv.prodProdProdComm ..)
      (g := fun x => v569708 (v569708 (fun v => x (.inl (.inl v))) fun v => x (.inr (.inl v)))
        (v569708 (fun a => x (.inl (.inr a))) fun a => x (.inr (.inr a)))) (fun p x x' H => ?_)
      fun z w x => ?_)).trans ((w980683 T y n m).w159772.trans
      ((((w685236 _ _ pos).trans (w285551 node pos w801339 w363959).2).w368135).trans
        (w247832 _ node _ _)))
  · rcases p with (v | v) | (v | v)
    exacts [H (.inl (.inl v)) rfl, H (.inr (.inl v)) rfl, H (.inl (.inr v)) rfl,
      H (.inr (.inr v)) rfl]
  · simp only [w661838, w668941, w182072, w460323, Equiv.prodProdProdComm_apply]
    exact mul_mul_mul_comm ..

theorem w421789 [Nonempty V] {T : w889322 B Z W V X} (h0 : T ≠ 0) (y : V → P₀)
    (node : A → B) (pos : A → P₀) (s : ℝ) (r : B → ℝ)
    (h : ∀ n : ℕ, w952187 F (T.w857491 n) y node pos (n * s) r) :
    ∃ ψ : w838692 P₀ B G, ψ.w024565 F id id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have p₀ : P₀ := y (Classical.arbitrary V)
  have w713276 : ∀ n (M : Type) [Fintype M] (w801339 : B → Finset M), (∀ b, (w801339 b).Nonempty) →
      (T.w857491 n).v829320 node w801339 ≠ 0 := fun n M _ w801339 hM =>
    (w247832 _ _ _ (Sum.elim y pos)).v915263
      (w438654 (w825182 h0 n) (w631541 node hM))
  let 𝒲 : Set (v011500 (P₀ ⊕ Empty) B × ℝ) := {w | ∃ (n : ℕ) (M : Type) (_ : Fintype M)
    (w801339 : B → Finset M), (∀ b, (w801339 b).Nonempty) ∧ w = (⟨_, _, _, _, (T.w857491 n).v829320 node w801339,
      Sum.elim (Sum.inl ∘ y) (Sum.inl ∘ pos)⟩, n * s + ∑ b, r b * Real.log (w801339 b).card)}
  have hB : v798222 F 𝒲 := by
    refine ⟨⟨_, ⟨0, Unit, inferInstance, fun _ => univ, fun _ => univ_nonempty, rfl⟩,
      w713276 0 Unit _ fun _ => univ_nonempty, by simp⟩, ?_, ?_⟩
    · rintro _ ⟨n, M, _, w801339, hM, rfl⟩ _ ⟨m, M', _, w363959, hM', rfl⟩
      refine ⟨_, ⟨n + m, M × M', inferInstance, fun b => w801339 b ×ˢ w363959 b,
        fun b => (hM b).product (hM' b), rfl⟩, w165836 T _ node _ n m w801339 w363959, le_of_eq ?_⟩
      have hl : ∀ b, Real.log (w801339 b ×ˢ w363959 b).card =
          Real.log (w801339 b).card + Real.log (w363959 b).card := fun b => by
        rw [card_product, Nat.cast_mul, Real.log_mul (by exact_mod_cast (hM b).card_pos.ne')
          (by exact_mod_cast (hM' b).card_pos.ne')]
      simp only [hl, mul_add, sum_add_distrib]
      push_cast
      ring
    · rintro _ ⟨n, M, _, w801339, hM, rfl⟩ R hR hle
      rw [← Sum.comp_elim] at hle
      obtain ⟨u, θ, φ, -, hne', hR'⟩ := w841625 F p₀ hle hR
      rw [w664004] at hne' hR'
      exact hR'.trans (h n M w801339 u θ hne')
  obtain ⟨ψ, hψ, hb⟩ := w599980 p₀ w736210 hG hB
  have key : ∀ (n : ℕ) (M : Type) [Fintype M] (w801339 : B → Finset M), (∀ b, (w801339 b).Nonempty) →
      n * ψ.val T (Sum.inl ∘ y) + ψ.val (w501155 node w801339) (Sum.inl ∘ pos) ≤
        n * s + ∑ b, r b * Real.log (w801339 b).card := by
    intro n M _ w801339 hM
    have := hb _ ⟨n, M, inferInstance, w801339, hM, rfl⟩ (w713276 n M w801339 hM)
    rwa [w715016 ψ (w355205 _ _ _ _) (w247832 _ _ _ _),
      w621277 ψ (w825182 h0 n) (w631541 node hM), pow ψ] at this
  refine ⟨ψ.v663963 Sum.inl, hψ, ?_, fun b => ?_⟩
  · have := key 1 Unit (fun _ => univ) fun _ => univ_nonempty
    simp at this
    exact (le_add_of_nonneg_right (v479103 ψ _ _)).trans this
  · have hs : ∑ b', r b' * Real.log (w644123 b b').card = r b * Real.log 2 := by
      rw [Fintype.sum_eq_single b fun b' hb' => by simp [w644123, hb']]
      simp [w644123]
    have := key 0 Bool (w644123 b) fun b' => by by_cases hb : b' = b <;> simp [w644123, hb]
    simp only [hs, Nat.cast_zero, zero_mul, zero_add] at this
    rw [w838692.I, div_le_iff₀ (Real.log_pos one_lt_two)]
    exact (w743379 ψ (w937361 node _ b)).trans this

end w357961.v174784.w918413

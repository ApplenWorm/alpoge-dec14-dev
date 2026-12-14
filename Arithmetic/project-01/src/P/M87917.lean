import P.M91307
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace w258468.w213030
open MvPolynomial w419881.w688233 w341306.w618655.w963808
open w341306.w618655 (w787591 w851393 v810589 v375591 w310941 v511422 w641148)

theorem v050325 {σ : Type} (A : MvPolynomial σ ℂ) : (¬ ∀ x, eval x A = 0) ↔ A ≠ 0 :=
  not_congr ⟨fun h => MvPolynomial.funext fun x => (h x).trans (map_zero _).symm, fun h x => by rw [h, map_zero]⟩

variable {Γ : w632472} {n m C N s r u : Γ.α → ℕ} {κ : ∀ a, Fin (C a) → ℂ} {e : Γ.α → ℕ → ℂ} {ξ : ∀ a, Fin (N a) → ℂ} {η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ}
  {f : ∀ a, Option (Fin (r a)) → ℂ} (K : w419881.w688233.w032377)
include K
theorem w290123 (h : w417231 Γ n) (h' : w417231 Γ u) : w417231 Γ fun a => (n a).pair (u a) := (K.num.1 Γ n u h h').1 Nat.pair Primrec₂.natPair
theorem w789252 (hn : w417231 Γ n) {Φ : Γ.α → ℕ → Prop} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ i, w417231 Δ i → w418122 Δ fun z => Φ (σ z) (i z)) : w418122 Γ fun a => ∀ i < n a, Φ a i := by
  refine v694194 (o153732 K (w111197 K hn (Φ := fun a i => i + 1 ≤ n a ∧ ¬ Φ a i) fun Δ σ μ i hi => ?_))
    fun _ => ⟨fun H i l => by_contra fun z => H ⟨i, l.le, l, z⟩, fun H ⟨i, _, l, z⟩ => z (H i l)⟩
  have n₁ := w408590 K μ hn
  have a1 := le K (w579685 hi) n₁
  have a2 := o153732 K (h Δ σ μ i hi)
  exact (w464246 K a1 a2 :)
theorem w606174 (he : w295602 Γ e) : w295602 Γ fun a => pre (e a) (n a) :=
  w574786 K (x := fun a => pre (e a) (n a)) fun Δ σ μ i hi => by
    have i' : w417231 Δ fun z => (i z).1 := (w899587 K (n := fun z => n (σ z))).1 hi
    have a := w002448 K (ι := fun _ => ℕ) μ he i'
    exact a
theorem w763813 (hC : w417231 Γ C) (hκ : w295602 Γ κ) (he : w295602 Γ e) (hu : w417231 Γ u) : w295602 Γ fun a => v749107 (N a) (κ a) (e a) (u a) := by
  have y := w869698 K hC
  refine w574786 K (x := fun a => v749107 (N a) (κ a) (e a) (u a)) fun Δ σ μ j hj => ?_
  have y₁ := v685860 K μ y
  have j' : w417231 Δ fun z => (j z).1 := (w899587 K (n := fun z => N (σ z))).1 hj
  have u₁ := w408590 K μ hu
  have w := w290123 K u₁ j'
  refine w642934 K y₁ (Φ := fun z l => κ (σ z) l * e (σ z) (((u (σ z)).pair (j z)).pair l)) fun Θ θ μ' l hl => ?_
  have M := v879687 K μ μ'
  have l' : w417231 Θ fun z => (l z).1 := (w899587 K (n := fun z => C (σ (θ z)))).1 hl
  have w₂ := w408590 K μ' w
  have w₃ := w290123 K w₂ l'
  have w747348 := w002448 K M hκ hl
  have w583709 := w002448 K (ι := fun _ => ℕ) M he w₃
  exact (w716089 K w747348 w583709 :)
theorem w726112 (hm : w417231 Γ m) (hC : w417231 Γ C) (hN : w417231 Γ N) (hs : w417231 Γ s) (hr : w417231 Γ r) (hκ : w295602 Γ κ) (hξ : w295602 Γ ξ) (hη : w295602 Γ η) (hf : w295602 Γ f) :
    w418122 Γ fun a => w947202 (m a) (κ a) (ξ a) (η a) (f a) := by
  have w436532 := w869698 K hC
  have w603554 := w869698 K hN
  have yr := w869698 K hr
  have ye := w942729 K (w869698 K hs) yr
  have a1 := o153732 K (w317680 K (w820234 K hf (w960033 K (Γ := Γ) (ι := fun a => Fin (r a)))))
  have a2 := w811987 K (w942729 K w436532 yr) ye hC (v602622 K w436532 hκ (v958399 K hη)) hη
  have a3 := w950658 K (w942729 K w436532 w603554) ye hC (v602622 K w436532 hκ hξ) hη
  have w560602 := w950658 K (w942729 K w436532 ye) (w465199 K yr) hC (v602622 K w436532 hκ hη) hf
  have w531508 := v694194 (w464246 K a2 a3) fun _ => forall_and.symm
  have a := w464246 K (w759908 K hr) (w464246 K (w759908 K hm) (w464246 K a1 (w464246 K w531508 w560602)))
  exact a
theorem w070637 {R : ℕ → ℕ → ℕ} (hR : Primrec₂ R) (hn : w417231 Γ n) (he : w295602 Γ e) : w418122 Γ fun a => ∃ b ≤ n a, R (n a) b ≠ 0 ∧ w433119 (R (n a) b - 1) b (n a) (pre (e a) (n a)) := by
  have y := w869698 K hn
  have p := w606174 K (n := n) he
  refine w111197 K hn fun Δ σ μ b hb => ?_
  have y₁ := v685860 K μ y
  have n₁ := w408590 K μ hn
  have p₁ := w427383 K μ p
  have v : w417231 Δ fun z => R (n (σ z)) (b z) := (K.num.1 Δ _ _ n₁ hb).1 R hR
  have w : w417231 Δ fun z => R (n (σ z)) (b z) - 1 := (K.num.1 Δ _ _ v (w220534 1)).1 _ Primrec.nat_sub
  have a1 := o153732 K (w158654 K (ι := fun _ => ℕ) v (w220534 0))
  have a2 := w782739 K y₁ w hb n₁ p₁
  exact (w464246 K a1 a2 :)
section
variable {ι : Γ.α → Type} [∀ a, w707904 (ι a)] [∀ a, Fintype (ι a)] (t : w568236 Γ ι) (hn : w417231 Γ n) {y : ∀ a, ι a → ℂ} (hy : w295602 Γ y)
include t hn hy
theorem w574545 (hr : w417231 Γ r) (hf : w295602 Γ f) : w418122 Γ fun a => ∃ A ≠ 0, w201609 (n a) (y a) A ∧ eval (fun i => f a (some i) / f a none) A = 0 := by
  have yr := w869698 K hr
  have d := w820234 K hf (w960033 K (Γ := Γ) (ι := fun a => Fin (r a)))
  have v : w295602 Γ fun a (i : Fin (r a)) => f a (some i) / f a none :=
    w574786 K (x := fun a (i : Fin (r a)) => f a (some i) / f a none) fun Δ σ μ i hi => by
      have j := w853378 K hi
      have w747348 := w002448 K μ hf j
      have w583709 := v401834 K μ d
      exact (w042891 K w747348 w583709 :)
  refine v694194 (w065349 K t yr hn hy (Φ := fun a A => (¬ ∀ x, eval x A = 0) ∧ eval (fun i => f a (some i) / f a none) A = 0) fun Δ σ μ A hA => ?_)
    fun _ => exists_congr fun A => ⟨fun h => ⟨(v050325 A).1 h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, (v050325 A).2 h.1, h.2.2⟩⟩
  have y₁ := v685860 K μ yr
  have v₁ := w427383 K μ v
  have a1 : w418122 Δ fun z => ∀ x, eval x (A z) = 0 :=
    w248713 K y₁ (Φ := fun z x => eval x (A z) = 0) fun Θ θ μ' x hx => by
      have y₂ := v685860 K μ' y₁
      have A₂ := w978985 K μ' hA
      have b := w801414 K y₂ A₂ hx
      exact (w317680 K b :)
  have a2 := w317680 K (w801414 K y₁ hA v₁)
  exact (w464246 K (o153732 K a1) a2 :)
theorem w034856 (hm : w417231 Γ m) (hs : w417231 Γ s) (hr : w417231 Γ r) (hη : w295602 Γ η) (hf : w295602 Γ f) : w418122 Γ fun a => ∃ o, w497977 (n a) (y a) (η a) (m a) (f a o) := by
  have yo := w465199 K (w869698 K hr)
  refine w031658 K yo (Φ := fun a o => w497977 (n a) (y a) (η a) (m a) (f a o)) fun Δ σ μ o ho => ?_
  have t₁ := v685860 K μ t
  have n₁ := w408590 K μ hn
  have m₁ := w408590 K μ hm
  have s₁ := w408590 K μ hs
  have r₁ := w408590 K μ hr
  have y₁ := w427383 K μ hy
  have η₁ := w427383 K μ hη
  have f₁ := w002448 K μ hf ho
  have a := w315378 K t₁ n₁ m₁ s₁ r₁ y₁ η₁ f₁
  exact a
theorem w423211 (hC : w417231 Γ C) (hN : w417231 Γ N) (hκ : w295602 Γ κ) (he : w295602 Γ e) (hξ : w295602 Γ ξ) : w418122 Γ fun a => ∃ P, w201609 (n a) (y a) P ∧
    ((eval (ξ a) P = 0 ∧ ∃ i ≤ n a, eval (v749107 (N a) (κ a) (e a) i) P ≠ 0) ∨ eval (ξ a) P ≠ 0 ∧ ∀ i < (N a + 2) ^ (n a + 1), eval (v749107 (N a) (κ a) (e a) i) P = 0) := by
  have w603554 := w869698 K hN
  have b : w417231 Γ fun a => (N a + 2) ^ (n a + 1) := (w900923 K (w579996 K hN (w220534 2)) (w579685 hn) :)
  refine w065349 K t w603554 hn hy fun Δ σ μ P hP => ?_
  have y₁ := v685860 K μ w603554
  have n₁ := w408590 K μ hn
  have b₁ := w408590 K μ b
  have ξ₁ := w427383 K μ hξ
  have a1 := w317680 K (w801414 K y₁ hP ξ₁)
  have w : ∀ Θ θ, v838904 Δ Θ θ → ∀ i, w417231 Θ i → w418122 Θ fun z => eval (v749107 (N (σ (θ z))) (κ (σ (θ z))) (e (σ (θ z))) (i z)) (P (θ z)) = 0 := fun Θ θ μ' i hi => by
    have M := v879687 K μ μ'
    have y₂ := v685860 K M w603554
    have C₂ := w408590 K M hC
    have κ₂ := w427383 K M hκ
    have e₂ := w427383 K (ι := fun _ => ℕ) M he
    have P₂ := w978985 K μ' hP
    have x := w763813 K (N := fun z => N (σ (θ z))) C₂ κ₂ e₂ hi
    have v := w801414 K y₂ P₂ x
    exact (w317680 K v :)
  have a2 := w111197 K n₁ (Φ := fun z i => eval (v749107 (N (σ z)) (κ (σ z)) (e (σ z)) i) (P z) ≠ 0) fun Θ θ μ' i hi => o153732 K (w Θ θ μ' i hi)
  have a3 := w789252 K b₁ (Φ := fun z i => eval (v749107 (N (σ z)) (κ (σ z)) (e (σ z)) i) (P z) = 0) w
  have a := w020200 K (w464246 K a1 a2) (w464246 K (o153732 K a1) a3)
  exact a
end
end w258468.w213030

open w341306.w618655.w963808 w258468.w213030 in
theorem w258468.w213030.w660164 (w537204 : w419881.w688233.w032377) : w258468.w482937 := by
  intro Γ R n m C N s r κ e ξ η f hR hn hm hC hN hs hr hκ he hξ hη hf
  have w436532 := w869698 w537204 hC
  have t := w942729 w537204 w436532 (w869698 w537204 hn)
  have y := v602622 w537204 w436532 hκ (w606174 w537204 (n := n) he)
  have a0 := w726112 w537204 hm hC hN hs hr hκ hξ hη hf
  have a1 := w574545 w537204 t hn y hr hf
  have a2 := w034856 w537204 t hn y hm hs hr hη hf
  have a3 := w423211 w537204 t hn y hC hN hκ he hξ
  have w560602 := w070637 w537204 hR hn he
  have a := v825352 w537204 a0 (w020200 w537204 a1 (w020200 w537204 a2 (w020200 w537204 a3 w560602)))
  exact a

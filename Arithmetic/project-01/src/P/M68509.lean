import P.M86899
import P.M91966
import P.M03796
import P.M30588
import P.M76371
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace w258468.w213030
open MvPolynomial w419881.w688233 w341306.w618655.w963808
open w341306.w618655 (w787591 w851393 v810589 v375591 w310941 v511422 w641148)

def v972529 {p c : ℕ} (b m : ℕ) (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ) (f : ℂ) (v : Fin c → Fin p → Fin p → ℂ) : Prop :=
  (∀ j, v511422 (u j) (v j) ≠ 0 ∧ ∀ i, v375591 b τ (u j i) fun a => v j a i) ∧ w310941 b (fun _ : Unit => (0 : ℂ)) (fun j => w641148 (v511422 (u j) (v j) ^ m / f) τ (u j) 1) fun _ _ => 0
def v804937 {ι : Type} [Fintype ι] {p c : ℕ} (E b n m : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ) (f : ℂ) : Prop :=
  w859874 E b m τ u f ∧ w787591 n y f ∧ ∀ i, w787591 n y (τ i) ∧ ∀ j, w787591 n y (u j i)
theorem w160964 {ι : Type} [Fintype ι] (E b n : ℕ) (y : ι → ℂ) :
    (∃ m ≤ b, ∃ p ≤ b, ∃ c ≤ b, ∃ (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ) (f : ℂ), v804937 E b n m y τ u f) ↔ w433119 E b n y :=
  ⟨fun ⟨m, _, p, _, c, _, h⟩ => ⟨m, p, c, h⟩, fun ⟨m, p, c, τ, u, f, h⟩ => ⟨m, h.1.2.2.2.1, p, h.1.2.1, c, h.1.2.2.1, τ, u, f, h⟩⟩

variable {Γ : w632472} {ι κ : Γ.α → Type} [∀ a, w707904 (ι a)] [∀ a, w707904 (κ a)] {E b n m p c : Γ.α → ℕ} {f g : Γ.α → ℂ} (K : w419881.w688233.w032377)
include K
theorem w446102 : w193074 Γ fun _ => (0 : ℂ) := w789581 (K.w780666.2.1 Γ (fun _ => 0) (w685942 (0 : ℤ))) fun _ => Int.cast_zero
theorem w661802 : w295602 Γ fun a (_ : ι a) => (0 : ℂ) := w446102 K
theorem w042891 (hf : w193074 Γ f) (hg : w193074 Γ g) : w193074 Γ fun a => f a / g a := w341306.w618655.w261417.w269440 (w341306.w618655.w857470 K) hf hg
theorem w759908 (h : w417231 Γ n) : w418122 Γ fun a => 0 < n a := v694194 (le K (w220534 1) h) fun _ => Nat.succ_le_iff
theorem w250341 {x : ∀ a, ι a × κ a → ℂ} (h : w295602 Γ x) {j : ∀ a, κ a} (hj : w063846 Γ j) : w295602 Γ fun a l => x a (l, j a) :=
  w574786 K (x := fun a l => x a (l, j a)) fun Δ σ μ l hl => by
    have j' := w479058 K μ hj
    have q := v159405 K hl j'
    exact (w002448 K μ h q :)
theorem w352945 {x : ∀ a, Option (ι a) → ℂ} (h : w295602 Γ x) : w295602 Γ fun a => x a ∘ some :=
  w574786 K (x := fun a => x a ∘ some) fun Δ σ μ l hl => by
    have q := w853378 K hl
    have a := w002448 K μ h q
    exact a
theorem w789607 (hp : w417231 Γ p) {u : ∀ a, Fin (p a) → ℂ} (hu : w295602 Γ u) {x : ∀ a, Fin (p a) × Fin (p a) → ℂ} (hx : w295602 Γ x) : w193074 Γ fun a => v511422 (u a) fun l i => x a (l, i) :=
  w341306.w618655.w261417.w132479 K (w341306.w618655.w857470 K) (v := fun a l i => x a (l, i)) hp hu hx
section
variable [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] (t : w568236 Γ ι) (t' : w568236 Γ κ) (hn : w417231 Γ n) {y : ∀ a, ι a → ℂ} (hy : w295602 Γ y) {x : ∀ a, κ a → ℂ} (hx : w295602 Γ x)
include t t' hn hy hx
theorem w811987 : w418122 Γ fun a => ∀ w, w851393 (n a) (y a) (x a w) :=
  w405410 K t' (Φ := fun a w => w851393 (n a) (y a) (x a w)) fun Δ σ μ w hw => by
    have t₁ := v685860 K μ t
    have n₁ := w408590 K μ hn
    have y₁ := w427383 K μ hy
    have v := w002448 K μ hx hw
    exact (w362915 K t₁ n₁ y₁ v :)
theorem w950658 : w418122 Γ fun a => ∀ w, w787591 (n a) (y a) (x a w) :=
  w405410 K t' (Φ := fun a w => w787591 (n a) (y a) (x a w)) fun Δ σ μ w hw => by
    have t₁ := v685860 K μ t
    have n₁ := w408590 K μ hn
    have y₁ := w427383 K μ hy
    have v := w002448 K μ hx hw
    exact (w606920 K t₁ n₁ y₁ v :)
end

section
variable (hb : w417231 Γ b) (hm : w417231 Γ m) (hp : w417231 Γ p) (hc : w417231 Γ c) {τ : ∀ a, Fin (p a) → ℂ} (hτ : w295602 Γ τ) {u : ∀ a, Fin (c a) → Fin (p a) → ℂ} (hu : w892880 Γ u) (hf : w193074 Γ f)
include hb hm hp hc hτ hu hf
theorem w908055 {x : ∀ a, Fin (c a) → Fin (p a) × Fin (p a) → ℂ} (hx : w892880 Γ x) : w418122 Γ fun a => v972529 (b a) (m a) (τ a) (u a) (f a) fun j l i => x a j (l, i) := by
  have yp := w869698 K hp
  have w281531 := w869698 K hc
  have J : w295602 Γ fun a j => v511422 (u a j) fun l i => x a j (l, i) :=
    w574786 K (x := fun a j => v511422 (u a j) fun l i => x a j (l, i)) fun Δ σ μ j hj => by
      have p₁ := w408590 K μ hp
      have u₁ := w211175 K (w843459 K μ hu) hj
      have x₁ := w211175 K (w843459 K μ hx) hj
      exact (w789607 K p₁ u₁ x₁ :)
  have a1 : w418122 Γ fun a => ∀ j, (v511422 (u a j) fun l i => x a j (l, i)) ≠ 0 ∧ ∀ i, v375591 (b a) (τ a) (u a j i) fun l => x a j (l, i) :=
    w405410 K w281531 (Φ := fun a j => (v511422 (u a j) fun l i => x a j (l, i)) ≠ 0 ∧ ∀ i, v375591 (b a) (τ a) (u a j i) fun l => x a j (l, i)) fun Δ σ μ j hj => by
      have p₁ := v685860 K μ yp
      have u₁ := w211175 K (w843459 K μ hu) hj
      have x₁ := w211175 K (w843459 K μ hx) hj
      have w747348 := o153732 K (w317680 K (w002448 K μ J hj))
      have w583709 : w418122 Δ fun z => ∀ i, v375591 (b (σ z)) (τ (σ z)) (u (σ z) (j z) i) fun l => x (σ z) (j z) (l, i) :=
        w405410 K p₁ (Φ := fun z i => v375591 (b (σ z)) (τ (σ z)) (u (σ z) (j z) i) fun l => x (σ z) (j z) (l, i)) fun Θ θ μ' i hi => by
          have M := v879687 K μ μ'
          have p₂ := v685860 K M yp
          have b₂ := w408590 K M hb
          have τ₂ := w427383 K M hτ
          have w188269 := w002448 K μ' u₁ hi
          have x₂ := w427383 K μ' x₁
          have x₃ := w250341 K x₂ hi
          exact (w718318 K p₂ b₂ τ₂ w188269 x₃ :)
      exact (w464246 K w747348 w583709 :)
  have yb := w942729 K (w465199 K yp) (w465199 K (w942729 K yp yp))
  have B : w295602 Γ fun a (q : Fin (c a) × (Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a)))) =>
      w641148 ((v511422 (u a q.1) fun l i => x a q.1 (l, i)) ^ m a / f a) (τ a) (u a q.1) 1 q.2 :=
    w574786 K (x := fun a (q : Fin (c a) × (Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a)))) =>
      w641148 ((v511422 (u a q.1) fun l i => x a q.1 (l, i)) ^ m a / f a) (τ a) (u a q.1) 1 q.2) fun Δ σ μ q hq => by
      have d := (w718701 K).1 hq
      have p₁ := w408590 K μ hp
      have m₁ := w408590 K μ hm
      have f₁ := v401834 K μ hf
      have τ₁ := w427383 K μ hτ
      have u₁ := w211175 K (w843459 K μ hu) d.1
      have j₁ := w002448 K μ J d.1
      have s := w042891 K (w829698 K j₁ m₁) f₁
      have w := w341306.w618655.w261417.w774495 K (w341306.w618655.w857470 K) p₁ s τ₁ u₁ (w582824 K)
      have a := w820234 K w d.2
      exact a
  have a2 := w341306.w618655.w028316 K (w341306.w618655.w857470 K) (w087246 K) Γ (fun _ => Unit) (v482476 K) (fun a => Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a))) b c (fun _ _ => 0)
    (fun a j => w641148 ((v511422 (u a j) fun l i => x a j (l, i)) ^ m a / f a) (τ a) (u a j) 1) (fun _ _ _ => 0) yb hb hc (w446102 K) B (w446102 K)
  have a := w464246 K a1 a2
  exact a
theorem w436965 (hE : w417231 Γ E) : w418122 Γ fun a => w859874 (E a) (b a) (m a) (τ a) (u a) (f a) := by
  have yp := w869698 K hp
  have w281531 := w869698 K hc
  have a1 : w418122 Γ fun a => ∀ i, τ a i ≠ 0 := w405410 K yp (Φ := fun a i => τ a i ≠ 0) fun Δ σ μ i hi => (o153732 K (w317680 K (w002448 K μ hτ hi)) :)
  have a2 : w418122 Γ fun a => ∃ v, v972529 (b a) (m a) (τ a) (u a) (f a) v := by
    refine v694194 (w994915 K (w785533 K yp yp) w281531 (Φ := fun a x => v972529 (b a) (m a) (τ a) (u a) (f a) fun j l i => x j (l, i)) fun Δ σ μ x hx => ?_)
      fun _ => ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨v, h⟩ => ⟨fun j q => v j q.1 q.2, h⟩⟩
    have b₁ := w408590 K μ hb
    have m₁ := w408590 K μ hm
    have p₁ := w408590 K μ hp
    have c₁ := w408590 K μ hc
    have τ₁ := w427383 K μ hτ
    have u₁ := w843459 K μ hu
    have f₁ := v401834 K μ hf
    have a := w908055 K b₁ m₁ p₁ c₁ τ₁ u₁ f₁ hx
    exact a
  have a := w464246 K (w759908 K hp) (w464246 K (le K hp hb) (w464246 K (le K hc hb) (w464246 K (le K hm hb) (w464246 K (w547878 K yp hE hτ) (w464246 K (o153732 K (w317680 K hf)) (w464246 K a1 a2))))))
  exact a
theorem w400131 [∀ a, Fintype (ι a)] (t : w568236 Γ ι) (hE : w417231 Γ E) (hn : w417231 Γ n) {y : ∀ a, ι a → ℂ} (hy : w295602 Γ y) :
    w418122 Γ fun a => v804937 (E a) (b a) (n a) (m a) (y a) (τ a) (u a) (f a) := by
  have yp := w869698 K hp
  have w659559 := w785533 K (w869698 K hc) yp
  have a1 := w436965 K hb hm hp hc hτ hu hf hE
  have a2 := w606920 K t hn hy hf
  have a3 := w950658 K t yp hn hy hτ
  have w560602 := w950658 K t w659559 hn hy (x := fun a q => u a q.1 q.2) hu
  exact v694194 (w464246 K a1 (w464246 K a2 (w464246 K a3 w560602))) fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h i => ⟨h.1 i, fun j => h.2 (j, i)⟩, fun h => ⟨fun i => (h i).1, fun q => (h q.2).2 q.1⟩⟩
end

theorem w782739 [∀ a, Fintype (ι a)] (t : w568236 Γ ι) (hE : w417231 Γ E) (hb : w417231 Γ b) (hn : w417231 Γ n) {y : ∀ a, ι a → ℂ} (hy : w295602 Γ y) :
    w418122 Γ fun a => w433119 (E a) (b a) (n a) (y a) := by
  refine v694194 ?_ fun a => w160964 (E a) (b a) (n a) (y a)
  refine w111197 K hb fun Δ₁ σ₁ m₁ m hm => ?_
  have b₁ := w408590 K m₁ hb
  refine w111197 K b₁ fun Δ₂ σ₂ m₂ p hp => ?_
  have b₂ := w408590 K m₂ b₁
  refine w111197 K b₂ fun w364811 σ₃ m₃ c hc => ?_
  have p₃ := w408590 K m₃ hp
  have y₃ := w869698 K p₃
  refine w746138 K y₃ fun w390952 σ₄ m₄ τ hτ => ?_
  have y₄ := v685860 K m₄ y₃
  have c₄ := v685860 K m₄ (w869698 K hc)
  refine w994915 K y₄ c₄ fun w093345 σ₅ w825593 u hu => ?_
  refine w580957 K fun Δ σ w321962 f hf => ?_
  have M₅ := v879687 K w825593 w321962
  have M₄ := v879687 K m₄ M₅
  have M₃ := v879687 K m₃ M₄
  have M₂ := v879687 K m₂ M₃
  have M := v879687 K m₁ M₂
  have b' := w408590 K M hb
  have m' := w408590 K M₂ hm
  have p' := w408590 K M₃ hp
  have c' := w408590 K M₄ hc
  have τ' := w427383 K M₅ hτ
  have u' := w843459 K w321962 hu
  have t' := v685860 K M t
  have E' := w408590 K M hE
  have n' := w408590 K M hn
  have y' := w427383 K M hy
  have a := w400131 K b' m' p' c' τ' u' hf t' E' n' y'
  exact a
end w258468.w213030

theorem w258468.w213030.w786445 (w537204 : w419881.w688233.w032377) : w258468.w838790 := fun _ _ _ _ t _ _ _ _ hE hb hn hy => w258468.w213030.w782739 w537204 t hE hb hn hy

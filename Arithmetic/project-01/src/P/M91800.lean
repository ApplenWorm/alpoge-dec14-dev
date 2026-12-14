import P.M45289
import P.M91966
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace w675311.E.w710869
open MvPolynomial w419881.w688233 w341306.w618655.w963808

theorem w338839 {V : Type} {c : ℕ} (f : MvPolynomial V ℂ) (G : Fin c → MvPolynomial V ℂ) (i : Fin (c + 1)) :
    C (if (i : ℕ) = 0 then 1 else 0) * f + ∑ j : Fin c, C (if (i : ℕ) = j + 1 then 1 else 0) * G j = (Fin.cons f G : Fin (c + 1) → MvPolynomial V ℂ) i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.val_inj, apply_ite C]
theorem w542950 {V : Type} {c : ℕ} (f : MvPolynomial V ℂ) (j : V) (κ : Fin c → V) (i : Fin (c + 1)) :
    (Fin.cons (pderiv j f) fun k => pderiv (κ k) f : Fin (c + 1) → MvPolynomial V ℂ) i = pderiv ((Fin.cons j κ : Fin (c + 1) → V) i) f :=
  Fin.cases rfl (fun _ => rfl) i

variable {Γ Δ : w632472} {σ : Δ.α → Γ.α} {J J' V : Γ.α → Type} [∀ a, w707904 (J a)] [∀ a, w707904 (J' a)] [∀ a, w707904 (V a)] {G : ∀ a, J a → MvPolynomial (V a) ℂ}
  {f g : ∀ a, MvPolynomial (V a) ℂ} {n u c : Γ.α → ℕ} {F : Γ.α → ℂ}
section
variable (K : w032377)
include K
theorem w929688 (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ i : ∀ b, J (σ b), w063846 Δ i → w309431 Δ fun b => G (σ b) (i b)) : w727035 Γ G := h _ _ (m768693 K) _ (w945577 K)
theorem w616971 (m : v838904 Γ Δ σ) (h : w727035 Γ G) {i : ∀ b, J (σ b)} (hi : w063846 Δ i) : w309431 Δ fun b => G (σ b) (i b) := by
  have a := w978985 K (w899098 K m hi) h
  exact a
theorem w943359 (h : w727035 Γ G) {i : ∀ a, J a} (hi : w063846 Γ i) : w309431 Γ fun a => G a (i a) := w616971 K (w677318 K) h hi
theorem w561526 (m : v838904 Γ Δ σ) (h : w727035 Γ G) : w727035 Δ fun b => G (σ b) :=
  w929688 K (G := fun b => G (σ b)) fun Θ θ μ i hi => by
    have a := w616971 K (v879687 K m μ) h hi
    exact a
theorem w018323 (m : v838904 Γ Δ σ) {Z : Γ.α → Set ℂ} (h : w117227 Γ Z) : w117227 Δ fun b => Z (σ b) := by
  have a := v512875 K m h
  exact a
theorem w112039 (h : w727035 Γ G) {ι : ∀ a, Fin (c a) → J a} (hι : w063846 Γ ι) : w727035 Γ fun a => G a ∘ ι a :=
  w929688 K (G := fun a => G a ∘ ι a) fun Δ σ μ i hi => by
    have s := w479058 K μ hι
    have d := w607872 K s hi
    have a := w616971 K μ h d
    exact a
theorem w981155 {v : ∀ a, J a} (h : w063846 Γ v) : w063846 Γ fun a => (.inr (v a) : J' a ⊕ J a) := ((K.w698839 Γ J J' fun _ => 0).2.2.2.2.2.2.1 v h).2.2.1
theorem w446102 : w193074 Γ fun _ => (0 : ℂ) := w789581 (K.w780666.2.1 Γ (fun _ => 0) (w685942 (0 : ℤ))) fun _ => Int.cast_zero
theorem w177552 (h : w417231 Γ n) (h' : w417231 Γ u) : w193074 Γ fun a => if n a = u a then 1 else 0 :=
  (K.w780666.1 Γ _ _ (w582824 K) (w446102 K)).2.2.2.2.2 (fun a => n a = u a) (w158654 K (ι := fun _ => ℕ) h h')
theorem w920965 (h : w417231 Γ n) (h' : w417231 Γ u) : w417231 Γ fun a => n a - u a := (K.num.1 Γ n u h h').1 _ Primrec.nat_sub
end

variable [∀ a, Fintype (V a)] [∀ a, Fintype (J a)]
section
variable (P : w813794) (t : w568236 Γ V)
include P t
theorem w130748 {i : ∀ a, V a} (h : w063846 Γ i) : w309431 Γ fun a => (X (i a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).1 i h
theorem w593578 (h : w193074 Γ F) : w309431 Γ fun a => (C (F a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).2.1 F h
theorem w322669 (h : w309431 Γ f) (h' : w309431 Γ g) : w309431 Γ fun a => f a + g a := ((P.1 Γ V t).2.2.1 f g h h').1
theorem w509097 (h : w309431 Γ f) (h' : w309431 Γ g) : w309431 Γ fun a => f a * g a := ((P.1 Γ V t).2.2.1 f g h h').2.1
theorem w685068 (h : w309431 Γ f) (h' : w309431 Γ g) : w309431 Γ fun a => f a - g a := ((P.1 Γ V t).2.2.1 f g h h').2.2.1
theorem w390154 (h : w309431 Γ f) (h' : w417231 Γ n) : w309431 Γ fun a => f a ^ n a := ((P.1 Γ V t).2.2.1 f f h h).2.2.2.1 n h'
theorem w989136 (hn : w417231 Γ n) {A : ∀ a, Fin (n a) × Fin (n a) → MvPolynomial (V a) ℂ} (h : w727035 Γ A) : w309431 Γ fun a => (Matrix.of fun i j => A a (i, j)).det :=
  (P.1 Γ V t).2.2.2.1 n A hn h
theorem w008750 (t' : w568236 Γ J) (h : w727035 Γ G) : w309431 Γ fun a => ∑ j, G a j := ((P.1 Γ V t).2.2.2.2 J G t' h).1
theorem w094228 (t' : w568236 Γ J) (h : w727035 Γ G) : w309431 Γ fun a => ∏ j, G a j := ((P.1 Γ V t).2.2.2.2 J G t' h).2.1
theorem w651459 (t' : w568236 Γ J) (h : w727035 Γ G) {G' : ∀ a, J' a → MvPolynomial (V a) ℂ} (h' : w727035 Γ G') : w727035 Γ fun a => Sum.elim (G a) (G' a) :=
  ((P.1 Γ V t).2.2.2.2 J G t' h).2.2.2 J' G' h'
end

variable (K : w032377) (P : w813794)
include K P
theorem w909573 (t : w568236 Γ V) (hc : w417231 Γ c) (hf : w309431 Γ f) {H : ∀ a, Fin (c a) → MvPolynomial (V a) ℂ} (hH : w727035 Γ H) {i : ∀ a, Fin (c a + 1)} (hi : w063846 Γ i) :
    w309431 Γ fun a => (Fin.cons (f a) (H a) : Fin (c a + 1) → MvPolynomial (V a) ℂ) (i a) := by
  have i₁ : w417231 Γ fun a => (i a).1 := (w899587 K (n := fun a => c a + 1)).1 hi
  have c₁ := w869698 K hc
  have e₁ := w177552 K i₁ (w220534 0)
  have a1 := w509097 P t (w593578 P t e₁) hf
  have a2 : w727035 Γ fun a (j : Fin (c a)) => C (if (i a : ℕ) = j + 1 then 1 else 0) * H a j :=
    w929688 K (G := fun a (j : Fin (c a)) => C (if (i a : ℕ) = j + 1 then 1 else 0) * H a j) fun Δ σ μ j hj => by
      have t₂ := v685860 K μ t
      have i₂ := w408590 K μ i₁
      have j₁ : w417231 Δ fun b => (j b).1 := (w899587 K (n := fun b => c (σ b))).1 hj
      have e₂ := w177552 K i₂ (w579685 j₁)
      have h₂ := w616971 K μ hH hj
      have a := w509097 P t₂ (w593578 P t₂ e₂) h₂
      exact a
  have a := w322669 P t a1 (w008750 P t c₁ a2)
  exact w464025 a fun b => w338839 (f b) (H b) (i b)
theorem w375047 (t : w568236 Γ V) (hc : w417231 Γ c) (hf : w309431 Γ f) {j : ∀ a, V a} (hj : w063846 Γ j) {κ : ∀ a, Fin (c a) → V a} (hκ : w063846 Γ κ) {i : ∀ a, Fin (c a + 1)} (hi : w063846 Γ i) :
    w309431 Γ fun a => pderiv ((Fin.cons (j a) (κ a) : Fin (c a + 1) → V a) (i a)) (f a) := by
  have a1 := w113901 K t hf hj
  have a2 : w727035 Γ fun a (k : Fin (c a)) => pderiv (κ a k) (f a) :=
    w929688 K (G := fun a (k : Fin (c a)) => pderiv (κ a k) (f a)) fun Δ σ μ k hk => by
      have t₂ := v685860 K μ t
      have f₂ := w978985 K μ hf
      have κ₂ := w479058 K μ hκ
      have d := w607872 K κ₂ hk
      have a := w113901 K t₂ f₂ d
      exact a
  have a := w909573 K P t hc a1 a2 hi
  exact w464025 a fun b => w542950 (f b) (j b) (κ b) (i b)

variable {N : Γ.α → ℕ} (hN : w417231 Γ N) (hc : w417231 Γ c) {H : ∀ a, Fin (c a) → v288669 (N a) ℂ} (hH : w727035 Γ H) {κ : ∀ a, Fin (c a) → Fin (N a)} (hκ : w063846 Γ κ)
include hN hc hH hκ
theorem w605188 {j s : ∀ a, Fin (N a)} (hj : w063846 Γ j) (hs : w063846 Γ s) : w309431 Γ fun a => w627130 (H a) (κ a) (j a) (X (s a)) := by
  have t := w869698 K hN
  have x := w130748 P t hs
  have A : w727035 Γ fun a (q : Fin (c a + 1) × Fin (c a + 1)) => pderiv ((Fin.cons (j a) (κ a) : Fin (c a + 1) → Fin (N a)) q.2)
      ((Fin.cons (X (s a)) (H a) : Fin (c a + 1) → v288669 (N a) ℂ) q.1) :=
    w929688 K (G := fun a (q : Fin (c a + 1) × Fin (c a + 1)) => pderiv ((Fin.cons (j a) (κ a) : Fin (c a + 1) → Fin (N a)) q.2)
      ((Fin.cons (X (s a)) (H a) : Fin (c a + 1) → v288669 (N a) ℂ) q.1)) fun Δ σ μ q hq => by
      have d := (w718701 K).1 hq
      have t₂ := v685860 K μ t
      have c₂ := w408590 K μ hc
      have x₂ := w978985 K μ x
      have H₂ := w561526 K μ hH
      have j₂ := w479058 K μ hj
      have κ₂ := w479058 K μ hκ
      have b := w909573 K P t₂ c₂ x₂ H₂ d.1
      have a := w375047 K P t₂ c₂ b j₂ κ₂ d.2
      exact a
  have a := w989136 P t (w579685 hc) A
  exact a
theorem w376387 (hn : w417231 Γ n) (hu : w417231 Γ u) {ν : ∀ a, Fin (n a) → Fin (N a)} (hν : w063846 Γ ν) {S : ∀ a, Fin (u a) → Fin (n a) → Fin (N a)} (hS : w063846 Γ S) :
    w309431 Γ fun a => ∏ r, (Matrix.of fun i j => w627130 (H a) (κ a) (ν a i) (X (S a r j))).det := by
  have t := w869698 K hN
  have A : w727035 Γ fun a (r : Fin (u a)) => (Matrix.of fun i j => w627130 (H a) (κ a) (ν a i) (X (S a r j))).det :=
    w929688 K (G := fun a (r : Fin (u a)) => (Matrix.of fun i j => w627130 (H a) (κ a) (ν a i) (X (S a r j))).det) fun Δ σ μ r hr => by
      have t₂ := v685860 K μ t
      have n₂ := w408590 K μ hn
      have S₂ := w479058 K μ hS
      have S₃ := w607872 K S₂ hr
      have B : w727035 Δ fun b (q : Fin (n (σ b)) × Fin (n (σ b))) => w627130 (H (σ b)) (κ (σ b)) (ν (σ b) q.1) (X (S (σ b) (r b) q.2)) :=
        w929688 K (G := fun b (q : Fin (n (σ b)) × Fin (n (σ b))) => w627130 (H (σ b)) (κ (σ b)) (ν (σ b) q.1) (X (S (σ b) (r b) q.2))) fun Θ θ μ' q hq => by
          have M := v879687 K μ μ'
          have d := (w718701 K).1 hq
          have N₃ := w408590 K M hN
          have c₃ := w408590 K M hc
          have H₃ := w561526 K M hH
          have κ₃ := w479058 K M hκ
          have w585252 := w479058 K M hν
          have S₄ := w479058 K μ' S₃
          have j := w607872 K w585252 d.1
          have s := w607872 K S₄ d.2
          have a := w605188 K P N₃ c₃ H₃ κ₃ j s
          exact a
      have a := w989136 P t₂ n₂ B
      exact a
  have a := w094228 P t (w869698 K hu) A
  exact a
theorem w678116 (hn : w417231 Γ n) (hu : w417231 Γ u) {e : Γ.α → ℕ} (he : w417231 Γ e) {γ : ∀ a, Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a)) → v288669 (N a) ℂ} (hγ : w727035 Γ γ)
    {ν : ∀ a, Fin (n a + 1) → Fin (N a)} (hν : w063846 Γ ν) {v w : ∀ a, Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a))} (w573381 : w063846 Γ v) (hw : w063846 Γ w) :
    w309431 Γ fun a => rel (e a) (fun l S => γ a (l, S)) (H a) (κ a) (ν a) (v a).1 (w a).1 (v a).2 (w a).2 := by
  have t := w869698 K hN
  have n₁ := w579685 hn
  have d := (w718701 K).1 w573381
  have d' := (w718701 K).1 hw
  have p := w376387 K P hN hc hH hκ n₁ hu hν d.2
  have p' := w376387 K P hN hc hH hκ n₁ hu hν d'.2
  have x := w390154 P t (w130748 P t d.1) he
  have x' := w390154 P t (w130748 P t d'.1) he
  have g₁ := w943359 K hγ w573381
  have g₂ := w943359 K hγ hw
  have a := w685068 P t (w509097 P t (w509097 P t x' p') g₁) (w509097 P t (w509097 P t x p) g₂)
  exact a

end w675311.E.w710869

import P.M40018
import P.M36641

set_option autoImplicit false
noncomputable section
namespace w341306.w618655
open w419881.w688233 w419881.w351627 w935852
namespace w261417

def w017481 {ι : Type} [Fintype ι] {p c : ℕ} (E b m : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ)
    (v : Fin c → Fin p → Fin p → ℂ) (ξ : Fin c → ℂ) (f : ℂ) : Prop :=
  v810589 E τ ∧ f ≠ 0 ∧ w787591 b y f ∧ (∀ a, τ a ≠ 0 ∧ w787591 b y (τ a)) ∧
  (∀ j, ξ j ≠ 0 ∧ v511422 (u j) (v j) ≠ 0 ∧ w787591 b y (ξ j) ∧ ∀ i, w787591 b y (u j i) ∧ v375591 b τ (u j i) fun a => v j a i) ∧
  w310941 b (fun _ : Unit => (0 : ℂ)) (fun j (i : Option (Fin p)) => v511422 (u j) (v j) ^ m / f / i.elim 1 τ) (fun _ _ => 0) ∧
  w310941 b y (fun j => w641148 ((v511422 (u j) (v j) * ξ j) ^ m / f) τ (u j) (ξ j)) fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹

structure w947202 (Γ : w632472) {ι : Γ.α → Type} [∀ a, w707904 (ι a)] (E b m c : Γ.α → ℕ) {p : Γ.α → ℕ} (y : ∀ a, ι a → ℂ)
    (τ : ∀ a, Fin (p a) → ℂ) : Prop where
  t : w568236 Γ ι
  E : w417231 Γ E
  b : w417231 Γ b
  m : w417231 Γ m
  c : w417231 Γ c
  p : w417231 Γ p
  y : w295602 Γ y
  τ : w295602 Γ τ

variable (K : w032377) (M : w803312) (V : w348858) (R : w066210) (C : w544939) {Γ Δ : w632472} {σ : Δ.α → Γ.α} {ι : Γ.α → Type}
  [∀ a, w707904 (ι a)] {E b m c p : Γ.α → ℕ} {y : ∀ a, ι a → ℂ} {τ : ∀ a, Fin (p a) → ℂ} {f g : Γ.α → ℂ}

include M in
theorem w269440 (hf : w193074 Γ f) (hg : w193074 Γ g) : w193074 Γ fun a => f a / g a := (M.2.1 Γ f g hf hg).2
include M in
theorem w136914 (hf : w193074 Γ f) : w193074 Γ fun a => (f a)⁻¹ := (M.2.1 Γ f f hf hf).1

include K
theorem w947202.v024928 (h : w947202 Γ E b m c y τ) (w : v838904 Γ Δ σ) : w947202 Δ (fun e => E (σ e)) (fun e => b (σ e)) (fun e => m (σ e))
    (fun e => c (σ e)) (fun e => y (σ e)) fun e => τ (σ e) :=
  ⟨w864074 K w h.t, w408590 K w h.E, w408590 K w h.b, w408590 K w h.m, w408590 K w h.c, w408590 K w h.p, (w119351 K w h.y :), (w119351 K w h.τ :)⟩

include M
theorem w132479 {u : ∀ a, Fin (p a) → ℂ} {v : ∀ a, Fin (p a) → Fin (p a) → ℂ} (hp : w417231 Γ p) (hu : w295602 Γ u)
    (w573381 : w295602 Γ fun a (q : Fin (p a) × Fin (p a)) => v a q.1 q.2) : w193074 Γ fun a => v511422 (u a) (v a) :=
  M.2.2.2 Γ p (fun a q => v a q.1 q.2 / u a q.2) hp
    (w909490 K fun _ _ w _ hq => (w269440 M (w191004 K w w573381 hq :) (w191004 K w hu (w714907 K hq).2 :) :))

theorem w774495 {u : ∀ a, Fin (p a) → ℂ} (hp : w417231 Γ p) (hf : w193074 Γ f) (hτ : w295602 Γ τ) (hu : w295602 Γ u) (hg : w193074 Γ g) :
    w295602 Γ fun a => w641148 (f a) (τ a) (u a) (g a) := by
  have y := w616670 K hp
  have s1 : w295602 Γ fun a (i : Option (Fin (p a))) => f a / i.elim 1 (τ a) :=
    w269440 M (w485854 K (v653153 K Γ fun a => Option (Fin (p a))) hf) (w205563 K y hτ)
  have s2 : w295602 Γ fun a i => (u a i)⁻¹ := w136914 M hu
  have s := w219778 K (w983405 K y) s1 (w789893 K (w597710 K y y) (w219778 K y hu s2) (w136914 M hg))
  exact s

theorem w007793 (hp : w417231 Γ p) (hg : w193074 Γ g) : w295602 Γ fun a =>
    (Sum.elim (fun _ => 0) fun _ => (g a)⁻¹ : Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a)) → ℂ) :=
  w219778 K (w983405 K (w616670 K hp)) (x := fun _ _ => 0) (z := fun a (_ : Option (Fin (p a) ⊕ Fin (p a))) => (g a)⁻¹) (v356603 K _)
    (w485854 K (v653153 K Γ fun a => Option (Fin (p a) ⊕ Fin (p a))) (w136914 M hg))

variable [∀ a, Fintype (ι a)]
omit K M in
include V in
theorem w972899 (h : w947202 Γ E b m c y τ) (hf : w193074 Γ f) : w418122 Γ fun a => w787591 (b a) (y a) (f a) := (V Γ ι h.t b y f h.b h.y hf).2.1

omit M in
include V R in
theorem w022064 {u : ∀ a, Fin (p a) → ℂ} {v : ∀ a, Fin (p a) → Fin (p a) → ℂ} (h : w947202 Γ E b m c y τ) (hu : w295602 Γ u)
    (w573381 : w295602 Γ fun a (q : Fin (p a) × Fin (p a)) => v a q.1 q.2) :
    w418122 Γ fun a => ∀ i, w787591 (b a) (y a) (u a i) ∧ v375591 (b a) (τ a) (u a i) fun l => v a l i :=
  w465623 K (w616670 K h.p) (Φ := fun a i => w787591 (b a) (y a) (u a i) ∧ v375591 (b a) (τ a) (u a i) fun l => v a l i) fun Δ σ w i hi => by
    have h' := h.v024928 K w
    have x := w191004 K w hu hi
    have z : w295602 Δ fun e l => v (σ e) l (i e) := w909490 K fun _ _ w' _ hl => (w191004 K (v879687 K w w') w573381 (w237790 K hl (w184345 K w' hi :) :) :)
    exact w464246 K (w972899 V h' x) ((R Δ (fun e => Fin (p (σ e))) (w616670 K h'.p) _ _ h'.b h'.τ).2 _ _ x z)

variable {u : ∀ a, Fin (c a) → Fin (p a) → ℂ} {v : ∀ a, Fin (c a) → Fin (p a) → Fin (p a) → ℂ} {ξ : ∀ a, Fin (c a) → ℂ}
include V R C

theorem w517334 (h : w947202 Γ E b m c y τ) (hu : w295602 Γ fun a (q : Fin (c a) × Fin (p a)) => u a q.1 q.2)
    (w573381 : w295602 Γ fun a (q : Fin (c a) × Fin (p a) × Fin (p a)) => v a q.1 q.2.1 q.2.2) (hξ : w295602 Γ ξ) (hf : w193074 Γ f) :
    w418122 Γ fun a => w017481 (E a) (b a) (m a) (y a) (τ a) (u a) (v a) (ξ a) (f a) := by
  have yp := w616670 K h.p
  have w513829 : w295602 Γ fun a j => v511422 (u a j) (v a j) := w909490 K fun _ σ w j hj =>
    w132479 K M (u := fun e => u (σ e) (j e)) (v := fun e => v (σ e) (j e)) (w408590 K w h.p) (w834566 K (w119351 K w hu :) hj :)
      (w834566 K (w119351 K w w573381 :) hj :)
  have s1 := (R Γ (fun a => Fin (p a)) yp E τ h.E h.τ).1
  have s2 := w465623 K yp (Φ := fun a i => τ a i ≠ 0 ∧ w787591 (b a) (y a) (τ a i)) fun _ _ w _ hi =>
    w464246 K (v989661 K (w191004 K w h.τ hi :) :) (w972899 V (h.v024928 K w) (w191004 K w h.τ hi :) :)
  have w624511 := w465623 K (w616670 K h.c) (Φ := fun a j => ξ a j ≠ 0 ∧ v511422 (u a j) (v a j) ≠ 0 ∧ w787591 (b a) (y a) (ξ a j) ∧
      ∀ i, w787591 (b a) (y a) (u a j i) ∧ v375591 (b a) (τ a) (u a j i) fun l => v a j l i) fun _ σ w j hj =>
    w464246 K (v989661 K (w191004 K w hξ hj :) :) (w464246 K (v989661 K (w191004 K w w513829 hj :) :) (w464246 K (w972899 V (h.v024928 K w) (w191004 K w hξ hj :) :)
      (w022064 K V R (u := fun e => u (σ e) (j e)) (v := fun e => v (σ e) (j e)) (h.v024928 K w) (w834566 K (w119351 K w hu :) hj :)
        (w834566 K (w119351 K w w573381 :) hj :))))
  have w886459 := C Γ (fun _ => Unit) (w349486 K Γ) (fun a => Option (Fin (p a))) b c (fun _ _ => 0)
    (fun a j i => v511422 (u a j) (v a j) ^ m a / f a / i.elim 1 (τ a)) (fun _ _ _ => 0) (w983405 K yp) h.b h.c (v356603 K _)
    (w909490 K fun _ _ w _ hq => (w269440 M (w269440 M (w857491 K (w191004 K w w513829 (w714907 K hq).1 :) (w408590 K w h.m)) (w485854 K w hf))
      (w191004 K w (w205563 K yp h.τ) (w714907 K hq).2 :) :)) (v356603 K _)
  have w407511 := C Γ ι h.t (fun a => Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a))) b c y
    (fun a j => w641148 ((v511422 (u a j) (v a j) * ξ a j) ^ m a / f a) (τ a) (u a j) (ξ a j))
    (fun a j => Sum.elim (fun _ => 0) fun _ => (ξ a j)⁻¹) (w597710 K (w983405 K yp) (w983405 K (w597710 K yp yp))) h.b h.c h.y
    (w909490 K fun _ _ w _ hq => by
      have j := (w714907 K hq).1
      have x := w191004 K w hξ j
      have s := w156992 K (w774495 K M (w408590 K w h.p) (w269440 M (w857491 K (v665522 K (w191004 K w w513829 j :) x) (w408590 K w h.m)) (w485854 K w hf)) (w119351 K w h.τ :)
        (w834566 K (w119351 K w hu :) j :) x) (w714907 K hq).2
      exact s)
    (w909490 K fun _ _ w _ hq => (w156992 K (w007793 K M (w408590 K w h.p) (w191004 K w hξ (w714907 K hq).1 :)) (w714907 K hq).2 :))
  have s := w464246 K s1 (w464246 K (v989661 K hf) (w464246 K (w972899 V h hf) (w464246 K s2 (w464246 K w624511 (w464246 K w886459 w407511)))))
  exact s

theorem w105579 (h : w947202 Γ E b m c y τ) (hu : w295602 Γ fun a (q : Fin (c a) × Fin (p a)) => u a q.1 q.2)
    (w573381 : w295602 Γ fun a (q : Fin (c a) × Fin (p a) × Fin (p a)) => v a q.1 q.2.1 q.2.2) :
    w418122 Γ fun a => ∃ ξ f, w017481 (E a) (b a) (m a) (y a) (τ a) (u a) (v a) ξ f :=
  w139685 K (w616670 K h.c) (Φ := fun a ξ => ∃ f, w017481 (E a) (b a) (m a) (y a) (τ a) (u a) (v a) ξ f) fun _ σ w ξ hξ =>
    w972207 K (Φ := fun e f => w017481 (E (σ e)) (b (σ e)) (m (σ e)) (y (σ e)) (τ (σ e)) (u (σ e)) (v (σ e)) (ξ e) f)
      fun _ ρ w' _ hf => w517334 K M V R C (u := fun e => u (σ (ρ e))) (v := fun e => v (σ (ρ e))) (ξ := fun e => ξ (ρ e))
        (h.v024928 K (v879687 K w w')) (w119351 K (v879687 K w w') hu :) (w119351 K (v879687 K w w') w573381 :) (w119351 K w' hξ :) hf

theorem w862949 (h : w947202 Γ E b m c y τ) : w418122 Γ fun a => ∃ (u : Fin (c a) → Fin (p a) → ℂ) (v : _) (ξ : _) (f : ℂ),
    w017481 (E a) (b a) (m a) (y a) (τ a) u v ξ f := by
  have yp := w616670 K h.p
  have w281531 := w616670 K h.c
  have s := w139685 K (w917920 K w281531 yp) (Φ := fun a U => ∃ W : Fin (c a) × Fin (p a) × Fin (p a) → ℂ, ∃ ξ f,
      w017481 (E a) (b a) (m a) (y a) (τ a) (fun j i => U (j, i)) (fun j l i => W (j, l, i)) ξ f) fun _ σ w U hU =>
    w139685 K (w864074 K w (w917920 K w281531 (w917920 K yp yp)) :) (Φ := fun e W => ∃ ξ f, w017481 (E (σ e)) (b (σ e)) (m (σ e)) (y (σ e)) (τ (σ e))
      (fun j i => U e (j, i)) (fun j l i => W (j, l, i)) ξ f) fun _ ρ w' W hW =>
        w105579 K M V R C (u := fun e j i => U (ρ e) (j, i)) (v := fun e j l i => W e (j, l, i)) (h.v024928 K (v879687 K w w'))
          (w119351 K w' hU :) hW
  exact v694194 s fun a => ⟨fun ⟨u, v, r⟩ => ⟨fun q => u q.1 q.2, fun q => v q.1 q.2.1 q.2.2, r⟩, fun ⟨_, _, r⟩ => ⟨_, _, r⟩⟩
end w261417

theorem w588979 : w032377 → w803312 → w348858 → w066210 → w544939 → w730402 := by
  intro K M V R C Γ ι _ _ t E b p y τ hE hb hp hy hτ
  have s := w106960 K hb (Φ := fun a c => ∃ m ≤ b a, ∃ (u : Fin c → Fin (p a) → ℂ) (v : _) (ξ : _) (f : ℂ),
      w261417.w017481 (E a) (b a) m (y a) (τ a) u v ξ f) fun _ σ w c hc =>
    w106960 K (w408590 K w hb) (Φ := fun e m => ∃ (u : Fin (c e) → Fin (p (σ e)) → ℂ) (v : _) (ξ : _) (f : ℂ),
      w261417.w017481 (E (σ e)) (b (σ e)) m (y (σ e)) (τ (σ e)) u v ξ f) fun _ ρ w' _ hm =>
        w261417.w862949 K M V R C (y := fun e => y (σ (ρ e))) (τ := fun e => τ (σ (ρ e)))
          ⟨w864074 K (v879687 K w w') t, w408590 K (v879687 K w w') hE, w408590 K (v879687 K w w') hb, hm, w408590 K w' hc, w408590 K (v879687 K w w') hp,
            (w119351 K (v879687 K w w') hy :), (w119351 K (v879687 K w w') hτ :)⟩
  exact s

end w341306.w618655

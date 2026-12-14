import P.M17918
import P.M62707

set_option autoImplicit false
noncomputable section
namespace w675311.C
open w419881.w688233 w419881.w351627 w341306 w341306.w618655 w341306.w618655.w935852 w675311.E w675311.E.w948205
namespace w367924

def w488775 {ι : Type} [Fintype ι] {p q c m : ℕ} (E k : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (z : Fin q → ℂ) (v : Fin q → Fin p → ℂ) (Ξ : Fin c → Fin p × Fin q → ℂ)
    (t : Fin c → Fin p → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ) : Prop :=
  w618655.v810589 E τ ∧ π ≠ 0 ∧ (∀ I, w787591 k y (π I)) ∧ (∀ a, τ a ≠ 0 ∧ w787591 k y (τ a)) ∧
    (∀ l, z l ≠ 0 ∧ w787591 k y (z l) ∧ w618655.v375591 k τ (z l) (v l)) ∧ (∀ h, (∀ u, w787591 k y (Ξ h u)) ∧ ∀ a b, w787591 k y (t h a b) ∧
      ∑ j, t h j a * ∑ l, Ξ h (j, l) * (v l b / z l) = if b = a then 1 else 0) ∧ v665085 k y τ π z Ξ t

variable (K : w032377) (M : w803312) (V : w348858) (R : w066210) (C : w544939) {Γ : w632472} {ι : Γ.α → Type}
  [∀ a, w707904 (ι a)] {E b q c m p : Γ.α → ℕ} {y : ∀ a, ι a → ℂ} {τ : ∀ a, Fin (p a) → ℂ} {z : ∀ a, Fin (q a) → ℂ} {v : ∀ a, Fin (q a) → Fin (p a) → ℂ}

include K
theorem w538570 {f g : Γ.α → ℂ} (hf : w193074 Γ f) (hg : w193074 Γ g) : w193074 Γ fun a => w407273 ![f a] (g a) :=
  w789581 (w008551 K (P := fun a => f a = 0) (fun _ => Classical.propDecidable _) (eq K hf (v356603 K Γ)) (v379739 K Γ) hg) fun a => by
    by_cases e : f a = 0 <;> simp [w407273, e]

include M
theorem v482476 {Ξ : ∀ a, Fin (p a) × Fin (q a) → ℂ} (hp : w417231 Γ p) (hq : w417231 Γ q) (hz : w295602 Γ z) (w943557 : w295602 Γ Ξ) :
    (w295602 Γ fun a (u : Fin (p a) × Fin (q a) ⊕ Fin (p a) × Fin (q a)) => w407273 ![Ξ a (u.elim id id)] (u.elim (fun u => z a u.2) fun u => (z a u.2)⁻¹)) ∧
      w295602 Γ fun a (u : Fin (p a) × Fin (q a) ⊕ Fin (p a) × Fin (q a)) => (Ξ a (u.elim id id))⁻¹ := by
  have s : ∀ {x : ∀ a, Fin (q a) → ℂ}, w295602 Γ x → w295602 Γ fun a (u : Fin (p a) × Fin (q a)) => w407273 ![Ξ a u] (x a u.2) := fun hx => w909490 K fun _ _ w _ hu =>
    w538570 K (w191004 K w w943557 hu :) (w191004 K w hx (w714907 K hu).2 :)
  have s2 : w295602 Γ fun a l => (z a l)⁻¹ := (M.2.1 _ _ _ hz hz).1
  have w624511 : w295602 Γ fun a u => (Ξ a u)⁻¹ := (M.2.1 _ _ _ w943557 w943557).1
  exact ⟨w789581 (w935852.w219778 K (w917920 K (w616670 K hp) (w616670 K hq)) (s hz) (s s2)) (by rintro ⟨a, l | l⟩ <;> rfl),
    w789581 (w935852.w219778 K (w917920 K (w616670 K hp) (w616670 K hq)) w624511 w624511) (by rintro ⟨a, l | l⟩ <;> rfl)⟩

variable [∀ a, Fintype (ι a)]
include V
theorem row {Ξ : ∀ a, Fin (p a) × Fin (q a) → ℂ} {t : ∀ a, Fin (p a) → Fin (p a) → ℂ} (h : w947202 Γ E b b q c m y τ) (hz : w295602 Γ z)
    (w573381 : w295602 Γ fun a (r : Fin (q a) × Fin (p a)) => v a r.1 r.2) (w943557 : w295602 Γ Ξ) (ht : w295602 Γ fun a (r : Fin (p a) × Fin (p a)) => t a r.1 r.2) :
    w418122 Γ fun a => (∀ u, w787591 (b a) (y a) (Ξ a u)) ∧ ∀ i k, w787591 (b a) (y a) (t a i k) ∧ ∑ j, t a j i * ∑ l, Ξ a (j, l) * (v a l k / z a l) = if k = i then 1 else 0 :=
  w464246 K (w465623 K (w917920 K (w616670 K h.p) (w616670 K h.q)) (Φ := fun a u => w787591 (b a) (y a) (Ξ a u)) fun _ _ w _ hi => (w972899 V (h.v024928 K w) (w191004 K w w943557 hi :) :))
    (w465623 K (w616670 K h.p) (Φ := fun a i => ∀ k, w787591 (b a) (y a) (t a i k) ∧ ∑ j, t a j i * ∑ l, Ξ a (j, l) * (v a l k / z a l) = if k = i then 1 else 0) fun _ σ s i hi =>
      w465623 K (w616670 K (w408590 K s h.p)) (Φ := fun e k => w787591 (b (σ e)) (y (σ e)) (t (σ e) (i e) k) ∧
          ∑ j, t (σ e) j (i e) * ∑ l, Ξ (σ e) (j, l) * (v (σ e) l k / z (σ e) l) = if k = i e then 1 else 0) fun _ ρ s' k hk => by
        have s₂ := v879687 K s s'
        have a := w606828 K (w616670 K (w408590 K s₂ h.p)) (x := fun e j => t (σ (ρ e)) j (i (ρ e)) * ∑ l, Ξ (σ (ρ e)) (j, l) * (v (σ (ρ e)) l (k e) / z (σ (ρ e)) l))
          fun _ θ s₃ j hj => v665522 K (w191004 K (v879687 K s₂ s₃) ht (w237790 K hj (w184345 K (v879687 K s' s₃) hi :)) :)
            (w606828 K (w616670 K (w408590 K (v879687 K s₂ s₃) h.q)) (x := fun e l => Ξ (σ (ρ (θ e))) (j e, l) * (v (σ (ρ (θ e))) l (k (θ e)) / z (σ (ρ (θ e))) l)) fun _ _ s₄ _ hl =>
              v665522 K (w191004 K (v879687 K (v879687 K s₂ s₃) s₄) w943557 (w237790 K (w184345 K s₄ hj :) hl) :)
                (M.2.1 _ _ _ (w191004 K (v879687 K (v879687 K s₂ s₃) s₄) w573381 (w237790 K hl (w184345 K (v879687 K s₃ s₄) hk :)) :) (w191004 K (v879687 K (v879687 K s₂ s₃) s₄) hz hl :)).2)
        exact w464246 K (w972899 V (h.v024928 K s₂) (w191004 K s₂ ht (w237790 K (w184345 K s' hi :) hk) :) :) (eq K a (w008551 K _ (w544493 K hk (w184345 K s' hi :)) (v379739 K _) (v356603 K _))))

variable {Ξ : ∀ a, Fin (c a) → Fin (p a) × Fin (q a) → ℂ} {t : ∀ a, Fin (c a) → Fin (p a) → Fin (p a) → ℂ} {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ}
include R C
theorem w236842 (h : w947202 Γ E b b q c m y τ) (hz : w295602 Γ z) (w573381 : w295602 Γ fun a (r : Fin (q a) × Fin (p a)) => v a r.1 r.2)
    (w943557 : w295602 Γ fun a (r : Fin (c a) × Fin (p a) × Fin (q a)) => Ξ a r.1 r.2)
    (ht : w295602 Γ fun a (r : Fin (c a) × Fin (p a) × Fin (p a)) => t a r.1 r.2.1 r.2.2) (hπ : w295602 Γ π) :
    w418122 Γ fun a => w488775 (E a) (b a) (y a) (τ a) (z a) (v a) (Ξ a) (t a) (π a) := by
  have yp := w616670 K h.p
  have w659559 := w917920 K yp (w616670 K h.q)
  have w885804 := w354098 K yp h.m
  have w619415 := w917920 K (w983405 K yp) w885804
  have w281531 := w597710 K w619415 w659559
  have s1 := (R Γ (fun a => Fin (p a)) yp E τ h.E h.τ).1
  have w407511 := w465623 K w885804 (Φ := fun a I => w787591 (b a) (y a) (π a I)) fun _ _ w _ hi => (w972899 V (h.v024928 K w) (w191004 K w hπ hi :) :)
  have w215507 := w465623 K yp (Φ := fun a i => τ a i ≠ 0 ∧ w787591 (b a) (y a) (τ a i)) fun _ _ w _ hi =>
    w464246 K (v989661 K (w191004 K w h.τ hi :) :) (w972899 V (h.v024928 K w) (w191004 K w h.τ hi :) :)
  have w550863 := w465623 K (w616670 K h.q) (Φ := fun a l => z a l ≠ 0 ∧ w787591 (b a) (y a) (z a l) ∧ w618655.v375591 (b a) (τ a) (z a l) (v a l)) fun Δ σ w l hl => by
    have x := w191004 K w hz hl
    have w838305 : w295602 Δ fun e => v (σ e) (l e) := (w834566 K (w119351 K w w573381 :) hl :)
    exact w464246 K (v989661 K x) (w464246 K (w972899 V (h.v024928 K w) x) ((R Δ (fun e => Fin (p (σ e))) (w616670 K (w408590 K w h.p)) _ _ (w408590 K w h.b) (w119351 K w h.τ :)).2 _ _ x w838305))
  have r : ∀ (Δ : w632472) (σ : Δ.α → Γ.α), v838904 Γ Δ σ → ∀ j : ∀ e, Fin (c (σ e)), w063846 Δ j → w295602 Δ fun e => Ξ (σ e) (j e) := fun _ _ w _ hj => (w834566 K (w119351 K w w943557 :) hj :)
  have w228407 := w465623 K (w616670 K h.c) (Φ := fun a j => (∀ u, w787591 (b a) (y a) (Ξ a j u)) ∧ ∀ i k, w787591 (b a) (y a) (t a j i k) ∧
      ∑ r, t a j r i * ∑ l, Ξ a j (r, l) * (v a l k / z a l) = if k = i then 1 else 0) fun Δ σ w j hj =>
    row K M V (t := fun e => t (σ e) (j e)) (v := fun e => v (σ e)) (h.v024928 K w) (w119351 K w hz :) (w119351 K w w573381 :) (r Δ σ w j hj) (w834566 K (w119351 K w ht :) hj :)
  have a : ∀ (Δ : w632472) (σ : Δ.α → Γ.α), v838904 Γ Δ σ → ∀ j : ∀ e, Fin (c (σ e)), w063846 Δ j →
      w295602 Δ fun e => v382616 (τ (σ e)) (π (σ e)) (Ξ (σ e) (j e)) (t (σ e) (j e)) := fun Δ σ w j hj => by
    have a1 : w295602 Δ fun e (u : Option (Fin (p (σ e))) × (Fin (m (σ e)) → Fin (p (σ e)))) => w439204 (u.1.elim 1 (τ (σ e)) * w668941 (π (σ e)) (t (σ e) (j e) ∘ u.2)) :=
      w674330 K M (w676138 K (t := fun e => t (σ e) (j e)) (w408590 K w h.m) (w408590 K w h.p) (w119351 K w h.τ :) (w119351 K w hπ :) (w834566 K (w119351 K w ht :) hj :))
    have a2 : w295602 Δ fun e u => w439204 (Ξ (σ e) (j e) u) := w674330 K M (r Δ σ w j hj)
    have s := w935852.w219778 K (w864074 K w w619415 :) a1 a2
    exact s
  have w092168 := C Γ (fun _ => Unit) (w349486 K Γ) (fun a => Option (Fin (p a)) × (Fin (m a) → Fin (p a)) ⊕ Fin (p a) × Fin (q a)) b c (fun _ _ => 0)
    (fun a j => v382616 (τ a) (π a) (Ξ a j) (t a j)) (fun _ _ _ => 0) w281531 h.b h.c (v356603 K _)
    (w909490 K fun Δ σ w _ hr => (w156992 K (a Δ σ w _ (w714907 K hr).1) (w714907 K hr).2 :)) (v356603 K _)
  have w380798 := C Γ ι h.t (fun a => (Option (Fin (p a)) × (Fin (m a) → Fin (p a)) ⊕ Fin (p a) × Fin (q a)) ⊕ (Fin (p a) × Fin (q a) ⊕ Fin (p a) × Fin (q a))) b c y
    (fun a j => Sum.elim (v382616 (τ a) (π a) (Ξ a j) (t a j)) fun u => w407273 ![Ξ a j (u.elim id id)] (u.elim (fun u => z a u.2) fun u => (z a u.2)⁻¹))
    (fun a j => Sum.elim (fun _ => 0) fun u => (Ξ a j (u.elim id id))⁻¹) (w597710 K w281531 (w597710 K w659559 w659559)) h.b h.c h.y
    (w909490 K fun Δ σ w _ hr => by
      have j := (w714907 K hr).1
      have s := w156992 K (w935852.w219778 K (w864074 K w w281531 :) (a Δ σ w _ j) (v482476 K M (w408590 K w h.p) (w408590 K w h.q) (w119351 K w hz :) (r Δ σ w _ j)).1) (w714907 K hr).2
      exact s)
    (w909490 K fun Δ σ w _ hr => by
      have z0 : w295602 Δ fun e (_ : Option (Fin (p (σ e))) × (Fin (m (σ e)) → Fin (p (σ e))) ⊕ Fin (p (σ e)) × Fin (q (σ e))) => (0 : ℂ) := v356603 K _
      have s := w156992 K (w935852.w219778 K (w864074 K w w281531 :) z0 (v482476 K M (w408590 K w h.p) (w408590 K w h.q) (w119351 K w hz :) (r Δ σ w _ (w714907 K hr).1)).2) (w714907 K hr).2
      exact s)
  have s := w464246 K s1 (w464246 K (v713283 K (w569478 K w885804 hπ)) (w464246 K w407511 (w464246 K w215507 (w464246 K w550863 (w464246 K w228407 (w464246 K w092168 w380798))))))
  exact s

theorem w105579 (h : w947202 Γ E b b q c m y τ) (hz : w295602 Γ z) (w573381 : w295602 Γ fun a (r : Fin (q a) × Fin (p a)) => v a r.1 r.2)
    (w943557 : w295602 Γ fun a (r : Fin (c a) × Fin (p a) × Fin (q a)) => Ξ a r.1 r.2) :
    w418122 Γ fun a => ∃ (t : Fin (c a) → Fin (p a) → Fin (p a) → ℂ) (π : (Fin (m a) → Fin (p a)) → ℂ), w488775 (E a) (b a) (y a) (τ a) (z a) (v a) (Ξ a) t π := by
  have s := w139685 K (w917920 K (w616670 K h.c) (w917920 K (w616670 K h.p) (w616670 K h.p))) (Φ := fun a T => ∃ π : (Fin (m a) → Fin (p a)) → ℂ,
      w488775 (E a) (b a) (y a) (τ a) (z a) (v a) (Ξ a) (fun j l i => T (j, l, i)) π) fun _ σ w T hT =>
    w139685 K (w864074 K w (w354098 K (w616670 K h.p) h.m) :) (Φ := fun e π => w488775 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (z (σ e)) (v (σ e)) (Ξ (σ e))
      (fun j l i => T e (j, l, i)) π) fun _ ρ w' _ hπ =>
        w236842 K M V R C (v := fun e => v (σ (ρ e))) (Ξ := fun e => Ξ (σ (ρ e))) (t := fun e j l i => T (ρ e) (j, l, i)) (h.v024928 K (v879687 K w w'))
          (w119351 K (v879687 K w w') hz :) (w119351 K (v879687 K w w') w573381 :) (w119351 K (v879687 K w w') w943557 :) (w119351 K w' hT :) hπ
  exact v694194 s fun a => ⟨fun ⟨t, r⟩ => ⟨fun u => t u.1 u.2.1 u.2.2, r⟩, fun ⟨_, r⟩ => ⟨_, r⟩⟩

theorem w862949 (h : w947202 Γ E b b q c m y τ) (hz : w295602 Γ z) :
    w418122 Γ fun a => ∃ (v : Fin (q a) → Fin (p a) → ℂ) (Ξ : Fin (c a) → Fin (p a) × Fin (q a) → ℂ) (t : Fin (c a) → Fin (p a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), w488775 (E a) (b a) (y a) (τ a) (z a) v Ξ t π := by
  have s := w139685 K (w917920 K (w616670 K h.q) (w616670 K h.p)) (Φ := fun a U => ∃ (W : Fin (c a) × Fin (p a) × Fin (q a) → ℂ) (t : Fin (c a) → Fin (p a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), w488775 (E a) (b a) (y a) (τ a) (z a) (fun l i => U (l, i)) (fun j u => W (j, u)) t π) fun _ σ w U hU =>
    w139685 K (w864074 K w (w917920 K (w616670 K h.c) (w917920 K (w616670 K h.p) (w616670 K h.q))) :) (Φ := fun e W => ∃ (t : Fin (c (σ e)) → Fin (p (σ e)) → Fin (p (σ e)) → ℂ)
      (π : (Fin (m (σ e)) → Fin (p (σ e))) → ℂ), w488775 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (z (σ e)) (fun l i => U e (l, i)) (fun j u => W (j, u)) t π)
      fun _ ρ w' W hW => w105579 K M V R C (v := fun e l i => U (ρ e) (l, i)) (Ξ := fun e j u => W e (j, u)) (h.v024928 K (v879687 K w w')) (w119351 K (v879687 K w w') hz :) (w119351 K w' hU :) hW
  exact v694194 s fun a => ⟨fun ⟨v, Ξ, r⟩ => ⟨fun u => v u.1 u.2, fun u => Ξ u.1 u.2, r⟩, fun ⟨_, _, r⟩ => ⟨_, _, r⟩⟩

omit K M V R C in
def w860522 {ι : Type} [Fintype ι] {p : ℕ} (E e : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (q c m : ℕ) : Prop := ∃ (z : Fin q → ℂ) (v : Fin q → Fin p → ℂ)
  (Ξ : Fin c → Fin p × Fin q → ℂ) (t : Fin c → Fin p → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ), w488775 E e y τ z v Ξ t π

theorem w092675 (h : w947202 Γ E b b q b b y τ) : w418122 Γ fun a => ∃ c ≤ b a, ∃ m ≤ b a, w860522 (E a) (b a) (y a) (τ a) (q a) c m :=
  w106960 K h.b (Φ := fun a c => ∃ m ≤ b a, w860522 (E a) (b a) (y a) (τ a) (q a) c m) fun _ σ w c hc =>
    w106960 K (w408590 K w h.b) (Φ := fun e m => w860522 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (q (σ e)) (c e) m) fun _ ρ w' m hm =>
      w139685 K (w616670 K (w408590 K (v879687 K w w') h.q)) (Φ := fun e z => ∃ (v : Fin (q (σ (ρ e))) → Fin (p (σ (ρ e))) → ℂ) (Ξ : Fin (c (ρ e)) → Fin (p (σ (ρ e))) × Fin (q (σ (ρ e))) → ℂ)
        (t : Fin (c (ρ e)) → Fin (p (σ (ρ e))) → Fin (p (σ (ρ e))) → ℂ) (π : (Fin (m e) → Fin (p (σ (ρ e)))) → ℂ),
          w488775 (E (σ (ρ e))) (b (σ (ρ e))) (y (σ (ρ e))) (τ (σ (ρ e))) z v Ξ t π) fun _ _ w₃ _ hz =>
        have h' := h.v024928 K (v879687 K (v879687 K w w') w₃)
        w862949 K M V R C ⟨h'.t, h'.E, h'.b, h'.b, h'.q, w408590 K (v879687 K w' w₃) hc, w408590 K w₃ hm, h'.p, h'.y, h'.τ⟩ hz
end w367924

theorem w245136 : w202431 → w849825 := by
  intro o Γ ι _ _ t E b p y τ hE hb hp hy hτ
  have K := o.tow032377
  have h : w948205.w947202 Γ E b b b b b y τ := ⟨t, hE, hb, hb, hb, hb, hb, hp, hy, hτ⟩
  have s := w106960 K hb (Φ := fun a q => ∃ c ≤ b a, ∃ m ≤ b a, w367924.w860522 (E a) (b a) (y a) (τ a) q c m) fun _ _ w _ hq =>
    have h' := h.v024928 K w
    w367924.w092675 K o.more o.w377076 o.w477816 o.w187804 ⟨h'.t, h'.E, h'.b, h'.b, hq, h'.b, h'.b, h'.p, h'.y, h'.τ⟩
  exact s

end w675311.C

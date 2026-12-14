import P.M45289
import P.M79793

set_option autoImplicit false
noncomputable section
namespace w675311.E
open w419881.w688233 w419881.w351627 w341306 w341306.w618655 w341306.w618655.w935852
namespace w948205

def w017481 {ι : Type} [Fintype ι] {p k q c m : ℕ} (E e : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (f : Fin p → Fin k) (ξ : Fin k → ℂ)
    (z : Fin q → ℂ) (v : Fin q → Fin k → ℂ) (t : Fin c → Fin q → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ) : Prop :=
  w618655.v810589 E ξ ∧ f.Injective ∧ τ = ξ ∘ f ∧ π ≠ 0 ∧ (∀ I, w787591 e y (π I)) ∧ (∀ i, ξ i ≠ 0 ∧ w787591 e y (ξ i)) ∧
    (∀ l, z l ≠ 0 ∧ w787591 e y (z l) ∧ w618655.v375591 e ξ (z l) (v l) ∧ ∀ h a, w787591 e y (t h l a)) ∧
    (∀ h a i, ∑ l, t h l a * (v l i / z l) = if i = f a then 1 else 0) ∧
    w310941 e (fun _ : Unit => (0 : ℂ)) (fun h (u : Option (Fin p) × (Fin m → Fin q)) =>
      w439204 (u.1.elim 1 τ * w668941 π (t h ∘ u.2))) (fun _ _ => 0) ∧
    w310941 e y (fun h => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => w439204 (u.1.elim 1 τ * w668941 π (t h ∘ u.2)))
      fun l : Fin q ⊕ Fin q => w407273 (t h (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) fun _ _ => 0

structure w947202 (Γ : w632472) {ι : Γ.α → Type} [∀ a, w707904 (ι a)] (E b k q c m : Γ.α → ℕ) {p : Γ.α → ℕ} (y : ∀ a, ι a → ℂ)
    (τ : ∀ a, Fin (p a) → ℂ) : Prop where
  t : w568236 Γ ι
  E : w417231 Γ E
  b : w417231 Γ b
  k : w417231 Γ k
  q : w417231 Γ q
  c : w417231 Γ c
  m : w417231 Γ m
  p : w417231 Γ p
  y : w295602 Γ y
  τ : w295602 Γ τ

variable (K : w032377) (M : w803312) (V : w348858) (R : w066210) (C : w544939) {Γ Δ : w632472} {σ : Δ.α → Γ.α} {ι : Γ.α → Type}
  [∀ a, w707904 (ι a)] {E b k q c m p : Γ.α → ℕ} {y : ∀ a, ι a → ℂ} {τ : ∀ a, Fin (p a) → ℂ} {g : Γ.α → ℂ}

include K
theorem w947202.v024928 (h : w947202 Γ E b k q c m y τ) (w : v838904 Γ Δ σ) : w947202 Δ (fun e => E (σ e)) (fun e => b (σ e)) (fun e => k (σ e))
    (fun e => q (σ e)) (fun e => c (σ e)) (fun e => m (σ e)) (fun e => y (σ e)) fun e => τ (σ e) :=
  ⟨w864074 K w h.t, w408590 K w h.E, w408590 K w h.b, w408590 K w h.k, w408590 K w h.q, w408590 K w h.c, w408590 K w h.m, w408590 K w h.p, (w119351 K w h.y :), (w119351 K w h.τ :)⟩

theorem w802905 (hp : w417231 Γ p) (hτ : w295602 Γ τ) (hg : w193074 Γ g) : w193074 Γ fun a => w407273 (τ a) (g a) :=
  w789581 (w008551 K (P := fun a => τ a = 0) (fun _ => Classical.propDecidable _) (w569478 K (w616670 K hp) hτ) (v379739 K Γ) hg) fun a => by
    unfold w407273
    split_ifs <;> rfl

include M
theorem w674330 (hg : w193074 Γ g) : w193074 Γ fun a => w439204 (g a) :=
  w008551 K (P := fun a => g a = 0) (fun _ => Classical.propDecidable _) (eq K hg (v356603 K Γ)) (v379739 K Γ) (M.2.1 Γ g g hg hg).1

theorem w317477 {z : ∀ a, Fin (q a) → ℂ} {t : ∀ a, Fin (q a) → Fin (p a) → ℂ} (hp : w417231 Γ p) (hq : w417231 Γ q) (hz : w295602 Γ z)
    (ht : w295602 Γ fun a (r : Fin (q a) × Fin (p a)) => t a r.1 r.2) : w295602 Γ fun a (l : Fin (q a) ⊕ Fin (q a)) =>
      w407273 (t a (l.elim id id)) (l.elim (z a) fun l => (z a l)⁻¹) := by
  have s : ∀ {x : ∀ a, Fin (q a) → ℂ}, w295602 Γ x → w295602 Γ fun a l => w407273 (t a l) (x a l) := fun hx => w909490 K fun _ σ w l hl =>
    w802905 K (τ := fun e => t (σ e) (l e)) (w408590 K w hp) (w834566 K (w119351 K w ht :) hl :) (w191004 K w hx hl :)
  have s2 : w295602 Γ fun a l => (z a l)⁻¹ := (M.2.1 _ _ _ hz hz).1
  exact w789581 (w935852.w219778 K (w616670 K hq) (s hz) (s s2)) (by rintro ⟨a, l | l⟩ <;> rfl)

variable [∀ a, Fintype (ι a)]
omit K M in
include V in
theorem w972899 (h : w947202 Γ E b k q c m y τ) (hg : w193074 Γ g) : w418122 Γ fun a => w787591 (b a) (y a) (g a) := (V Γ ι h.t b y g h.b h.y hg).2.1

variable {f : ∀ a, Fin (p a) → Fin (k a)} {ξ : ∀ a, Fin (k a) → ℂ} {z : ∀ a, Fin (q a) → ℂ} {v : ∀ a, Fin (q a) → Fin (k a) → ℂ}
  {t : ∀ a, Fin (c a) → Fin (q a) → Fin (p a) → ℂ} {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ}

omit M in
include V in
theorem w020806 {l : ∀ a, Fin (q a)} (h : w947202 Γ E b k q c m y τ)
    (ht : w295602 Γ fun a (r : Fin (c a) × Fin (q a) × Fin (p a)) => t a r.1 r.2.1 r.2.2) (hl : w063846 Γ l) :
    w418122 Γ fun a => ∀ j i, w787591 (b a) (y a) (t a j (l a) i) :=
  w465623 K (w616670 K h.c) (Φ := fun a j => ∀ i, w787591 (b a) (y a) (t a j (l a) i)) fun _ σ w j hj =>
    w465623 K (w616670 K (w408590 K w h.p)) (Φ := fun e i => w787591 (b (σ e)) (y (σ e)) (t (σ e) (j e) (l (σ e)) i)) fun _ _ w' _ hi =>
      (w972899 V (h.v024928 K (v879687 K w w')) (w191004 K (v879687 K w w') ht (w237790 K (w184345 K w' hj :) (w237790 K (w184345 K (v879687 K w w') hl :) hi)) :) :)

include V R C
theorem w517334 (h : w947202 Γ E b k q c m y τ) (hf : w063846 Γ f) (hξ : w295602 Γ ξ) (hz : w295602 Γ z)
    (w573381 : w295602 Γ fun a (r : Fin (q a) × Fin (k a)) => v a r.1 r.2)
    (ht : w295602 Γ fun a (r : Fin (c a) × Fin (q a) × Fin (p a)) => t a r.1 r.2.1 r.2.2) (hπ : w295602 Γ π) :
    w418122 Γ fun a => w017481 (E a) (b a) (y a) (τ a) (f a) (ξ a) (z a) (v a) (t a) (π a) := by
  have yp := w616670 K h.p
  have w659559 := w616670 K h.q
  have w885804 := w354098 K yp h.m
  have w619415 := w917920 K (w983405 K yp) (w354098 K w659559 h.m)
  have s1 := (R Γ (fun a => Fin (k a)) (w616670 K h.k) E ξ h.E hξ).1
  have w407511 := w465623 K w885804 (Φ := fun a I => w787591 (b a) (y a) (π a I)) fun _ _ w _ hi => (w972899 V (h.v024928 K w) (w191004 K w hπ hi :) :)
  have w215507 := w465623 K (w616670 K h.k) (Φ := fun a i => ξ a i ≠ 0 ∧ w787591 (b a) (y a) (ξ a i)) fun _ _ w _ hi =>
    w464246 K (v989661 K (w191004 K w hξ hi :) :) (w972899 V (h.v024928 K w) (w191004 K w hξ hi :) :)
  have w550863 := w465623 K w659559 (Φ := fun a l => z a l ≠ 0 ∧ w787591 (b a) (y a) (z a l) ∧ w618655.v375591 (b a) (ξ a) (z a l) (v a l) ∧
      ∀ j i, w787591 (b a) (y a) (t a j l i)) fun Δ σ w l hl => by
    have x := w191004 K w hz hl
    have w838305 : w295602 Δ fun e => v (σ e) (l e) := (w834566 K (w119351 K w w573381 :) hl :)
    exact w464246 K (v989661 K x) (w464246 K (w972899 V (h.v024928 K w) x) (w464246 K
      ((R Δ (fun e => Fin (k (σ e))) (w616670 K (w408590 K w h.k)) _ _ (w408590 K w h.b) (w119351 K w hξ :)).2 _ _ x w838305)
      (w020806 K V (t := fun e => t (σ e)) (h.v024928 K w) (w119351 K w ht :) hl)))
  have w228407 := w465623 K (w616670 K h.c) (Φ := fun a j => ∀ i l, ∑ r, t a j r i * (v a r l / z a r) = if l = f a i then 1 else 0)
    fun _ σ w j hj => w432453 K M (t := fun e => t (σ e) (j e)) (v := fun e => v (σ e)) (w408590 K w h.p) (w408590 K w h.k) (w408590 K w h.q)
      (w184345 K w hf :) (w119351 K w hz :) (w119351 K w w573381 :) (w834566 K (w119351 K w ht :) hj :)
  have a : ∀ (Δ : w632472) (σ : Δ.α → Γ.α), v838904 Γ Δ σ → ∀ j : ∀ e, Fin (c (σ e)), w063846 Δ j →
      w295602 Δ fun e (u : Option (Fin (p (σ e))) × (Fin (m (σ e)) → Fin (q (σ e)))) =>
        w439204 (u.1.elim 1 (τ (σ e)) * w668941 (π (σ e)) (t (σ e) (j e) ∘ u.2)) := fun _ σ w j hj =>
    w674330 K M (w676138 K (t := fun e => t (σ e) (j e)) (w408590 K w h.m) (w408590 K w h.p) (w119351 K w h.τ :) (w119351 K w hπ :) (w834566 K (w119351 K w ht :) hj :))
  have w092168 := C Γ (fun _ => Unit) (w349486 K Γ) (fun a => Option (Fin (p a)) × (Fin (m a) → Fin (q a))) b c (fun _ _ => 0)
    (fun a j u => w439204 (u.1.elim 1 (τ a) * w668941 (π a) (t a j ∘ u.2))) (fun _ _ _ => 0) w619415 h.b h.c (v356603 K _)
    (w909490 K fun Δ σ w _ hr => (w156992 K (a Δ σ w _ (w714907 K hr).1) (w714907 K hr).2 :)) (v356603 K _)
  have w380798 := C Γ ι h.t (fun a => (Option (Fin (p a)) × (Fin (m a) → Fin (q a))) ⊕ (Fin (q a) ⊕ Fin (q a))) b c y
    (fun a j => Sum.elim (fun u => w439204 (u.1.elim 1 (τ a) * w668941 (π a) (t a j ∘ u.2)))
      fun l => w407273 (t a j (l.elim id id)) (l.elim (z a) fun l => (z a l)⁻¹)) (fun _ _ _ => 0) (w597710 K w619415 (w597710 K w659559 w659559)) h.b h.c h.y
    (w909490 K fun Δ σ w r hr => by
      have j := (w714907 K hr).1
      have s := w156992 K (w935852.w219778 K (w864074 K w w619415 :) (a Δ σ w _ j) (w317477 K M (t := fun e => t (σ e) (r e).1) (w408590 K w h.p) (w408590 K w h.q)
        (w119351 K w hz :) (w834566 K (w119351 K w ht :) j :))) (w714907 K hr).2
      exact s) (v356603 K _)
  have s := w464246 K s1 (w464246 K (inj K h.p hf) (w464246 K (w253926 K yp h.τ (v387518 K hf hξ)) (w464246 K (v713283 K (w569478 K w885804 hπ))
    (w464246 K w407511 (w464246 K w215507 (w464246 K w550863 (w464246 K w228407 (w464246 K w092168 w380798))))))))
  exact s

theorem w105579 (h : w947202 Γ E b k q c m y τ) (hf : w063846 Γ f) (hξ : w295602 Γ ξ) (hz : w295602 Γ z)
    (w573381 : w295602 Γ fun a (r : Fin (q a) × Fin (k a)) => v a r.1 r.2) :
    w418122 Γ fun a => ∃ (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ) (π : (Fin (m a) → Fin (p a)) → ℂ),
      w017481 (E a) (b a) (y a) (τ a) (f a) (ξ a) (z a) (v a) t π := by
  have s := w139685 K (w917920 K (w616670 K h.c) (w917920 K (w616670 K h.q) (w616670 K h.p))) (Φ := fun a T => ∃ π : (Fin (m a) → Fin (p a)) → ℂ,
      w017481 (E a) (b a) (y a) (τ a) (f a) (ξ a) (z a) (v a) (fun j l i => T (j, l, i)) π) fun _ σ w T hT =>
    w139685 K (w864074 K w (w354098 K (w616670 K h.p) h.m) :) (Φ := fun e π => w017481 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (f (σ e)) (ξ (σ e)) (z (σ e)) (v (σ e))
      (fun j l i => T e (j, l, i)) π) fun _ ρ w' _ hπ =>
        w517334 K M V R C (v := fun e => v (σ (ρ e))) (t := fun e j l i => T (ρ e) (j, l, i)) (h.v024928 K (v879687 K w w'))
          (w184345 K (v879687 K w w') hf :) (w119351 K (v879687 K w w') hξ :) (w119351 K (v879687 K w w') hz :) (w119351 K (v879687 K w w') w573381 :) (w119351 K w' hT :) hπ
  exact v694194 s fun a => ⟨fun ⟨t, r⟩ => ⟨fun u => t u.1 u.2.1 u.2.2, r⟩, fun ⟨_, r⟩ => ⟨_, r⟩⟩

theorem w862949 (h : w947202 Γ E b k q c m y τ) (hf : w063846 Γ f) (hξ : w295602 Γ ξ) :
    w418122 Γ fun a => ∃ (z : Fin (q a) → ℂ) (v : Fin (q a) → Fin (k a) → ℂ) (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), w017481 (E a) (b a) (y a) (τ a) (f a) (ξ a) z v t π := by
  have s := w139685 K (w616670 K h.q) (Φ := fun a z => ∃ (U : Fin (q a) × Fin (k a) → ℂ) (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), w017481 (E a) (b a) (y a) (τ a) (f a) (ξ a) z (fun l i => U (l, i)) t π) fun _ σ w z hz =>
    w139685 K (w864074 K w (w917920 K (w616670 K h.q) (w616670 K h.k)) :) (Φ := fun e U => ∃ (t : Fin (c (σ e)) → Fin (q (σ e)) → Fin (p (σ e)) → ℂ)
      (π : (Fin (m (σ e)) → Fin (p (σ e))) → ℂ), w017481 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (f (σ e)) (ξ (σ e)) (z e) (fun l i => U (l, i)) t π)
      fun _ _ w' U hU => w105579 K M V R C (v := fun e l i => U e (l, i)) (h.v024928 K (v879687 K w w')) (w184345 K (v879687 K w w') hf :)
        (w119351 K (v879687 K w w') hξ :) (w119351 K w' hz :) hU
  exact v694194 s fun a => ⟨fun ⟨z, v, r⟩ => ⟨z, fun u => v u.1 u.2, r⟩, fun ⟨z, _, r⟩ => ⟨z, _, r⟩⟩

omit K M V R C in
def w213904 {ι : Type} [Fintype ι] {p : ℕ} (E e : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (k q c m : ℕ) : Prop := ∃ (f : Fin p → Fin k)
  (ξ : Fin k → ℂ) (z : Fin q → ℂ) (v : Fin q → Fin k → ℂ) (t : Fin c → Fin q → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ),
    w017481 E e y τ f ξ z v t π

theorem w330112 (h : w947202 Γ E b k q c m y τ) : w418122 Γ fun a => w213904 (E a) (b a) (y a) (τ a) (k a) (q a) (c a) (m a) :=
  w596062 K (w354098 K (w616670 K h.k) h.p) (Φ := fun a f => ∃ (ξ : Fin (k a) → ℂ) (z : Fin (q a) → ℂ) (v : Fin (q a) → Fin (k a) → ℂ)
      (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ) (π : (Fin (m a) → Fin (p a)) → ℂ), w017481 (E a) (b a) (y a) (τ a) f ξ z v t π)
    fun _ σ w f hf => w139685 K (w616670 K (w408590 K w h.k)) (Φ := fun e ξ => ∃ (z : Fin (q (σ e)) → ℂ) (v : Fin (q (σ e)) → Fin (k (σ e)) → ℂ)
      (t : Fin (c (σ e)) → Fin (q (σ e)) → Fin (p (σ e)) → ℂ) (π : (Fin (m (σ e)) → Fin (p (σ e))) → ℂ),
        w017481 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (f e) ξ z v t π) fun _ _ w' _ hξ => w862949 K M V R C (h.v024928 K (v879687 K w w')) (w184345 K w' hf :) hξ

theorem w092675 (h : w947202 Γ E b k q b b y τ) : w418122 Γ fun a => ∃ c ≤ b a, ∃ m ≤ b a, w213904 (E a) (b a) (y a) (τ a) (k a) (q a) c m :=
  w106960 K h.b (Φ := fun a c => ∃ m ≤ b a, w213904 (E a) (b a) (y a) (τ a) (k a) (q a) c m) fun _ σ w c hc =>
    w106960 K (w408590 K w h.b) (Φ := fun e m => w213904 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (k (σ e)) (q (σ e)) (c e) m) fun _ _ w' _ hm =>
      have h' := h.v024928 K (v879687 K w w')
      w330112 K M V R C ⟨h'.t, h'.E, h'.b, h'.k, h'.q, w408590 K w' hc, hm, h'.p, h'.y, h'.τ⟩
end w948205

theorem w122793 : w806945 → w076604 := by
  intro o Γ ι _ _ t E b p y τ hE hb hp hy hτ
  have K := o.tow032377
  have h : w948205.w947202 Γ E b b b b b y τ := ⟨t, hE, hb, hb, hb, hb, hb, hp, hy, hτ⟩
  have s := w106960 K hb (Φ := fun a k => ∃ q ≤ b a, ∃ c ≤ b a, ∃ m ≤ b a, w948205.w213904 (E a) (b a) (y a) (τ a) k q c m) fun _ σ w k hk =>
    w106960 K (w408590 K w hb) (Φ := fun e q => ∃ c ≤ b (σ e), ∃ m ≤ b (σ e), w948205.w213904 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (k e) q c m) fun _ _ w' _ hq =>
      have h' := h.v024928 K (v879687 K w w')
      w948205.w092675 K o.more o.w377076 o.w477816 o.w187804 ⟨h'.t, h'.E, h'.b, w408590 K w' hk, hq, h'.b, h'.b, h'.p, h'.y, h'.τ⟩
  exact s

end w675311.E

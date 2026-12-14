import P.M40018
import P.M36641
import P.M71206

set_option autoImplicit false
noncomputable section
namespace w675311.E.w948205
open w419881.w688233 w419881.w351627 w341306 w341306.w618655 w341306.w618655.w935852

variable (K : w032377) {Γ : w632472} {ι : Γ.α → Type} [∀ a, w707904 (ι a)] {m p k q c : Γ.α → ℕ} {F G : Γ.α → ℂ}
include K

theorem w008551 {P : Γ.α → Prop} (d : DecidablePred P) (h : w418122 Γ P) (hF : w193074 Γ F) (hG : w193074 Γ G) :
    w193074 Γ fun a => @ite _ (P a) (d a) (F a) (G a) := (K.w780666.1 Γ F G hF hG).2.2.2.2.2 P h

section
variable [∀ a, Fintype (ι a)] (t : w568236 Γ ι)
include t
theorem w596062 {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ i : ∀ b, ι (σ b), w063846 Δ i → w418122 Δ fun b => Φ (σ b) (i b)) :
    w418122 Γ fun a => ∃ i, Φ a i :=
  w758238 K t (P := fun z => Φ z.1 z.2) (h _ _ (v653153 K Γ ι) _ (v933449 K Γ ι))
theorem w606828 {x : ∀ a, ι a → ℂ} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ i : ∀ b, ι (σ b), w063846 Δ i → w193074 Δ fun b => x (σ b) (i b)) :
    w193074 Γ fun a => ∑ i, x a i := (K.w780666.2.2.2 Γ ι t x (w909490 K h)).1
theorem w348426 {x : ∀ a, ι a → ℂ} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ i : ∀ b, ι (σ b), w063846 Δ i → w193074 Δ fun b => x (σ b) (i b)) :
    w193074 Γ fun a => ∏ i, x a i := (K.w780666.2.2.2 Γ ι t x (w909490 K h)).2.1
theorem w569478 {x : ∀ a, ι a → ℂ} (h : w295602 Γ x) : w418122 Γ fun a => x a = 0 := w253926 K t (y := fun _ _ => 0) h (v356603 K _)
end

theorem w597666 {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ} {w : ∀ a, Fin (m a) → Fin (p a) → ℂ} (hm : w417231 Γ m) (hp : w417231 Γ p) (hπ : w295602 Γ π)
    (hw : w295602 Γ fun a (r : Fin (m a) × Fin (p a)) => w a r.1 r.2) : w193074 Γ fun a => w668941 (π a) (w a) :=
  w606828 K (w354098 K (w616670 K hp) hm) (x := fun a I => π a I * ∏ i, w a i (I i)) fun _ σ s I hI =>
    v665522 K (w191004 K s hπ hI :) (w348426 K (w616670 K (w408590 K s hm)) (x := fun e i => w (σ e) i (I e i)) fun _ _ s' _ hi =>
      (w191004 K (v879687 K s s') hw (w237790 K hi (v696560 K (w184345 K s' hI :) hi)) :))

theorem inj {f : ∀ a, Fin (p a) → Fin (k a)} (hp : w417231 Γ p) (hf : w063846 Γ f) : w418122 Γ fun a => (f a).Injective :=
  w465623 K (w616670 K hp) (Φ := fun a i => ∀ j, f a i = f a j → i = j) fun _ σ s i hi =>
    w465623 K (w616670 K (w408590 K s hp)) (Φ := fun e j => f (σ e) (i e) = f (σ e) j → i e = j) fun _ _ s' _ hj =>
      v825352 K (w544493 K (v696560 K (w184345 K (v879687 K s s') hf :) (w184345 K s' hi :)) (v696560 K (w184345 K (v879687 K s s') hf :) hj)) (w544493 K (w184345 K s' hi :) hj)

theorem v387518 {f : ∀ a, Fin (p a) → Fin (k a)} {ξ : ∀ a, Fin (k a) → ℂ} (hf : w063846 Γ f) (hξ : w295602 Γ ξ) : w295602 Γ fun a => ξ a ∘ f a :=
  w909490 K fun _ _ s _ hi => (w191004 K s hξ (v696560 K (w184345 K s hf :) hi) :)

theorem w676138 {τ : ∀ a, Fin (p a) → ℂ} {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ} {t : ∀ a, Fin (q a) → Fin (p a) → ℂ} (hm : w417231 Γ m)
    (hp : w417231 Γ p) (hτ : w295602 Γ τ) (hπ : w295602 Γ π) (ht : w295602 Γ fun a (r : Fin (q a) × Fin (p a)) => t a r.1 r.2) :
    w295602 Γ fun a (u : Option (Fin (p a)) × (Fin (m a) → Fin (q a))) => u.1.elim 1 (τ a) * w668941 (π a) (t a ∘ u.2) :=
  w909490 K fun _ σ s u hu => v665522 K (w191004 K s (w205563 K (w616670 K hp) hτ) (w714907 K hu).1 :)
    (w597666 K (w := fun e => t (σ e) ∘ (u e).2) (w408590 K s hm) (w408590 K s hp) (w119351 K s hπ :) (w909490 K fun _ _ s' _ hr =>
      (w191004 K (v879687 K s s') ht (w237790 K (v696560 K (w184345 K s' (w714907 K hu).2 :) (w714907 K hr).1) (w714907 K hr).2) :)))

theorem w432453 (M : w803312) {f : ∀ a, Fin (p a) → Fin (k a)} {z : ∀ a, Fin (q a) → ℂ} {v : ∀ a, Fin (q a) → Fin (k a) → ℂ}
    {t : ∀ a, Fin (q a) → Fin (p a) → ℂ} (hp : w417231 Γ p) (hk : w417231 Γ k) (hq : w417231 Γ q) (hf : w063846 Γ f) (hz : w295602 Γ z)
    (w573381 : w295602 Γ fun a (r : Fin (q a) × Fin (k a)) => v a r.1 r.2) (ht : w295602 Γ fun a (r : Fin (q a) × Fin (p a)) => t a r.1 r.2) :
    w418122 Γ fun a => ∀ j i, ∑ l, t a l j * (v a l i / z a l) = if i = f a j then 1 else 0 :=
  w465623 K (w616670 K hp) (Φ := fun a j => ∀ i, ∑ l, t a l j * (v a l i / z a l) = if i = f a j then 1 else 0) fun _ σ s j hj =>
    w465623 K (w616670 K (w408590 K s hk)) (Φ := fun e i => ∑ l, t (σ e) l (j e) * (v (σ e) l i / z (σ e) l) = if i = f (σ e) (j e) then 1 else 0)
      fun _ ρ s' i hi => by
        have s₂ := v879687 K s s'
        have a := w606828 K (w616670 K (w408590 K s₂ hq)) (x := fun e l => t (σ (ρ e)) l (j (ρ e)) * (v (σ (ρ e)) l (i e) / z (σ (ρ e)) l))
          fun _ _ s₃ _ hl => v665522 K (w191004 K (v879687 K s₂ s₃) ht (w237790 K hl (w184345 K (v879687 K s' s₃) hj :)) :)
            (M.2.1 _ _ _ (w191004 K (v879687 K s₂ s₃) w573381 (w237790 K hl (w184345 K s₃ hi :)) :) (w191004 K (v879687 K s₂ s₃) hz hl :)).2
        exact eq K a (w008551 K _ (w544493 K hi (v696560 K (w184345 K s₂ hf :) (w184345 K s' hj :))) (v379739 K _) (v356603 K _))

end w675311.E.w948205

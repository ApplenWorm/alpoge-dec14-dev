import P.M36641

set_option autoImplicit false
noncomputable section
namespace w675311.E.w255218
open MvPolynomial w419881 w419881.w688233 w419881.w351627 w341306.w618655.w935852

variable (K : w032377) {Γ Δ : w632472} {σ : Δ.α → Γ.α} {J V : Γ.α → Type} [∀ a, w707904 (J a)] [∀ a, w707904 (V a)] {G : ∀ a, J a → MvPolynomial (V a) ℂ}
  {e : Γ.α → ℕ} {x y : ∀ a, V a → ℂ} {S : ∀ a, Set (V a → ℂ)}
include K
theorem w837989 (m : v838904 Γ Δ σ) (h : w309431 (Γ.w899098 J) fun z => G z.1 z.2) {j : ∀ b, J (σ b)} (hj : w063846 Δ j) : w309431 Δ fun b => G (σ b) (j b) :=
  (w462872 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
theorem w318146 (h : w309431 (Γ.w899098 J) fun z => G z.1 z.2) {j : ∀ a, J a} (hj : w063846 Γ j) : w309431 Γ fun a => G a (j a) := (w837989 K (K.mor Γ J).1 h hj :)
theorem w076372 (m : v838904 Γ Δ σ) (h : w309431 (Γ.w899098 J) fun z => G z.1 z.2) : w309431 (Δ.w899098 fun b => J (σ b)) fun z => G (σ z.1) z.2 :=
  (w837989 K (v879687 K m (v653153 K Δ fun b => J (σ b))) h (v933449 K Δ fun b => J (σ b)) :)
theorem w996693 (h : w309431 (Γ.w899098 J) fun z => G z.1 z.2) {ι : ∀ a, Fin (e a) → J a} (hι : w063846 Γ ι) : w309431 (Γ.w899098 fun a => Fin (e a)) fun z => (G z.1 ∘ ι z.1) z.2 :=
  (w837989 K (v653153 K Γ fun a => Fin (e a)) h (v696560 K (w184345 K (v653153 K Γ fun a => Fin (e a)) hι) (v933449 K Γ fun a => Fin (e a))) :)
theorem w214359 {v : ∀ a, V a} (h : w063846 Γ v) : w063846 Γ fun a => (.inr (v a) : J a ⊕ V a) := ((K.w698839 Γ V J fun _ => 0).2.2.2.2.2.2.1 v h).2.2.1
theorem w974364 (Γ : w632472) : v568754 Γ fun _ => {u : Unit → ℂ | u () ∈ (Set.univ : Set ℂ)} := v694194 (eq K (v356603 K _) (v356603 K _)) fun _ => ⟨fun _ => rfl, fun _ => trivial⟩
theorem w219048 (he : w417231 Γ e) (hx : w295602 Γ x) : w309431 (Γ.w899098 fun a => Fin (e a) → V a) fun z => ∏ i, (X (z.2 i) - C (x z.1 (z.2 i)) : MvPolynomial (V z.1) ℂ) := by
  have m := v653153 K Γ fun a => Fin (e a) → V a
  refine ⟨⟨_, w408590 K m he, fun z => (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ =>
    (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le ((totalDegree_C _).trans_le zero_le_one))).trans (by simp))⟩, ?_⟩
  have m1 := w454046 K (Γ.w899098 fun a => Fin (e a) → V a) fun z => V z.1
  have w066881 := v653153 K ((Γ.w899098 fun a => Fin (e a) → V a).w427383 fun z => V z.1) fun z => Fin (e z.1.1)
  have d := v696560 K (w184345 K (v879687 K m1 w066881) (v933449 K Γ fun a => Fin (e a) → V a)) (v933449 K ((Γ.w899098 fun a => Fin (e a) → V a).w427383 fun z => V z.1) fun z => Fin (e z.1.1))
  have s := w592866 K (w191004 K w066881 (v098781 K (Γ.w899098 fun a => Fin (e a) → V a) fun z => V z.1) d) (w191004 K (v879687 K (v879687 K m m1) w066881) hx d)
  exact w789581 (v780494 K (w616670 K (w408590 K (v879687 K m m1) he)) s) fun z => by simp
variable [∀ a, Fintype (V a)] (t : w568236 Γ V)
include t
theorem w596062 {Φ : ∀ a, V a → Prop} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ i : ∀ b, V (σ b), w063846 Δ i → w418122 Δ fun b => Φ (σ b) (i b)) : w418122 Γ fun a => ∃ i, Φ a i :=
  (w758238 K t (h _ _ (v653153 K Γ V) _ (v933449 K Γ V)) :)
theorem v580090 (hx : w295602 Γ x) (hy : w295602 Γ y) : w193074 Γ fun a => ∑ i, x a i * y a i := (w942729 K t (v665522 K hx hy) :)
theorem w536034 (s : v568754 Γ S) {Φ : ∀ a, (V a → ℂ) → Prop} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ x : ∀ b, V (σ b) → ℂ, w295602 Δ x → w418122 Δ fun b => Φ (σ b) (x b)) :
    w418122 Γ fun a => ∀ x ∈ S a, Φ a x :=
  w691979 K t fun Δ σ m x hx => v825352 K (v509008 K (w864074 K m t) (pS K m s) hx) (h Δ σ m x hx)
theorem w395834 (s : v568754 Γ S) : w418122 Γ fun a => ∀ l : V a → ℂ, (∀ x ∈ S a, ∑ i, l i * x i = 0) → l = 0 :=
  w691979 K t fun Δ _ m _ hl => v825352 K (w536034 K (w864074 K m t) (pS K m s) fun Θ _ m' _ hx => eq K (v580090 K (w864074 K (v879687 K m m') t) (w119351 K m' hl) hx) (v356603 K Θ))
    (w253926 K (w864074 K m t) hl (y := fun _ => 0) (v356603 K _))
theorem w684590 (s : v568754 Γ S) {f : ∀ a, MvPolynomial (V a) ℂ} (hf : w309431 Γ f) : w418122 Γ fun a => ∀ x ∈ S a, eval x (f a) = 0 :=
  w536034 K t s fun Δ _ m _ hx => eq K (w130823 K (w864074 K m t) (w462872 K m hf) hx) (v356603 K Δ)
theorem v957874 (s : v568754 Γ S) (he : w417231 Γ e) {g : ∀ a, V a → MvPolynomial (V a) ℂ} (hg : w309431 (Γ.w899098 V) fun z => g z.1 z.2) :
    w418122 Γ fun a => (∀ x ∈ S a, ∀ l l', x l' ^ e a * eval x (g a l) = x l ^ e a * eval x (g a l')) →
      ∃ f : V a → ℂ, ∀ x ∈ S a, ∀ l, eval x (g a l) = x l ^ e a * ∑ i, f i * x i := by
  have k : ∀ (Δ : w632472) (σ : Δ.α → Γ.α), v838904 Γ Δ σ → ∀ (x : ∀ b, V (σ b) → ℂ) (l l' : ∀ b, V (σ b)), w295602 Δ x → w063846 Δ l → w063846 Δ l' →
      w193074 Δ fun b => x b (l' b) ^ e (σ b) * eval (x b) (g (σ b) (l b)) := fun Δ σ m x l l' hx hl hl' =>
    v665522 K (w857491 K (w156992 K hx hl') (w408590 K m he)) (w130823 K (w864074 K m t) (w837989 K m hg hl) hx)
  refine v825352 K (w536034 K t s fun Δ σ m x hx => w465623 K (w864074 K m t) fun Θ τ m₁ l hl => w465623 K (w864074 K (v879687 K m m₁) t) fun Ξ ρ m₂ l' hl' => ?_)
    (w139685 K t fun Δ σ m f hf => w536034 K (w864074 K m t) (pS K m s) fun Θ τ m₁ x hx => w465623 K (w864074 K (v879687 K m m₁) t) fun Ξ ρ m₂ l hl => ?_)
  · have hx' := w119351 K (v879687 K m₁ m₂) hx
    have hl₂ := w184345 K m₂ hl
    exact (eq K (k Ξ _ (v879687 K (v879687 K m m₁) m₂) _ _ _ hx' hl₂ hl') (k Ξ _ (v879687 K (v879687 K m m₁) m₂) _ _ _ hx' hl' hl₂) :)
  · have M := v879687 K (v879687 K m m₁) m₂
    have hx' := w119351 K m₂ hx
    have hf' := w119351 K (v879687 K m₁ m₂) hf
    exact (eq K (w130823 K (w864074 K M t) (w837989 K M hg hl) hx') (v665522 K (w857491 K (w156992 K hx' hl) (w408590 K M he)) (v580090 K (w864074 K M t) hf' hx')) :)
end w675311.E.w255218

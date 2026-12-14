import P.M45289
import P.M89655

set_option autoImplicit false
noncomputable section
namespace w675311.E
open MvPolynomial w419881 w419881.w688233 w419881.w351627 w341306.w618655.w935852
attribute [local irreducible] v251885 v015178 w300491 w309431 w193074 w418122 w063846 w568236 v838904

theorem w255218.w979730 (K : w032377) (w187845 : w484239) {Γ : w632472} {J : Γ.α → Type} [∀ a, w707904 (J a)] [∀ a, Fintype (J a)] (t : w568236 Γ J) {N b : Γ.α → ℕ} (hN : w417231 Γ N) (hb : w417231 Γ b)
    (Φ : ∀ a, (J a → v288669 (N a) ℂ) → Prop) (h : ∀ Δ σ (q : ∀ z, J (σ z) → v288669 (N (σ z)) ℂ), v838904 Γ Δ σ → w727035 Δ q → w418122 Δ fun z => Φ (σ z) (q z)) :
    w418122 Γ fun a => ∀ g : J a → v288669 (N a) ℂ, (∀ l, (g l).IsHomogeneous (b a)) → Φ a g := by
  have s := w187845.2.2 Γ J t N b (fun a q => (∀ l, (q l).IsHomogeneous (b a)) ∧ ¬ Φ a q) hN hb fun Δ σ q m hq =>
    w464246 K (w465623 K (w864074 K m t) (Φ := fun z l => (q z l).IsHomogeneous (b (σ z))) fun Θ τ m' l hl =>
      ((w187845.1 Θ (fun z => Fin (N (σ (τ z)))) (w616670 K (w408590 K (v879687 K m m') hN) :)).2 (fun _ => Set.univ) (fun z => q (τ z) (l z)) (fun z => b (σ (τ z))) (w255218.w974364 K Θ)
        (w255218.w837989 K m' (G := q) hq hl :) (w408590 K (v879687 K m m') hb :)).2.2.1) (v713283 K (h Δ σ q m hq))
  exact v694194 (v713283 K s) fun a => ⟨fun H ⟨q, _, u, v⟩ => v (H q u), fun H g u => by_contra fun v => H ⟨g, fun l => (u l).totalDegree_le, u, v⟩⟩

section
variable (K : w032377) (w187845 : w484239) (pf : w813794) {Γ : w632472} {J : Γ.α → Type} [∀ a, w707904 (J a)] [∀ a, Fintype (J a)] (t : w568236 Γ J) {N c d e : Γ.α → ℕ}
  {G : ∀ a, J a → v288669 (N a) ℂ} (hN : w417231 Γ N) (hG : w727035 Γ G)
include K t hN hG
include w187845 in
theorem w255218.v124538 {J' : Γ.α → Type} [∀ a, w707904 (J' a)] [∀ a, Fintype (J' a)] (t' : w568236 Γ J') (H : ∀ a, J' a → v288669 (N a) ℂ) (hH : w727035 Γ H) (he : w417231 Γ e) :
    w418122 Γ fun a => ∀ j, v251885 Set.univ (e a) (H a) (G a j) := by
  have m := v653153 K Γ J
  have a1 := w187845.2.1 (Γ.w899098 J) (fun z => J' z.1) (w864074 K m t') (fun z => N z.1) (fun z => H z.1) (w408590 K m hN) (w255218.w076372 K m (G := H) hH :) (fun _ => Set.univ) (fun z => e z.1)
    (fun z => G z.1 z.2) (w255218.w974364 K _) (w408590 K m he) hG
  exact (w379053 K t a1 :)
include w187845 pf in
theorem w255218.w616971 (hc : w417231 Γ c) (hd : w417231 Γ d) (he : w417231 Γ e) {x : ∀ a, Fin (N a) → ℂ} {ι : ∀ a, Fin (c a) → J a} {κ : ∀ a, Fin (c a) → Fin (N a)} (hx : w295602 Γ x) (hι : w063846 Γ ι)
    (hκ : w063846 Γ κ) : w418122 Γ fun a => eval (x a) (v015178 (G a) (ι a) (κ a)) ≠ 0 ∧ ∀ j, v251885 Set.univ (e a + d a)
      (Sum.elim (G a ∘ ι a) fun w : Fin (e a) → Fin (N a) => ∏ i, (X (w i) - C (x a (w i)))) (G a j) := by
  have y := w616670 K hN
  have d1 := w255218.w214359 K (J := J) (w237790 K hι hκ)
  have p1 := w255218.w318146 K (G := fun a => w939442 (c a) (G a)) ((pf.2 Γ J t N G hN hG).2 c hc) d1
  have p2 := v989661 K (w130823 K (x := x) y p1 hx)
  have s1 : w727035 Γ fun a => G a ∘ ι a := (w255218.w996693 K (G := G) hG hι :)
  have s2 : w727035 Γ fun a (w : Fin (e a) → Fin (N a)) => (∏ i, (X (w i) - C (x a (w i))) : v288669 (N a) ℂ) := (w255218.w219048 K (x := x) he hx :)
  have a1 := (pf.1 Γ (fun a => Fin (N a)) y).2.2.2.2 (fun a => Fin (c a)) (fun a => G a ∘ ι a) (w616670 K hc) s1
  have a2 := a1.2.2.2 (fun a => Fin (e a) → Fin (N a)) (fun a (w : Fin (e a) → Fin (N a)) => (∏ i, (X (w i) - C (x a (w i))) : v288669 (N a) ℂ)) s2
  have y2 := w597710 K (w616670 K hc) (w354098 K y he)
  have a3 := w255218.v124538 K w187845 t hN hG y2 (fun a => Sum.elim (G a ∘ ι a) fun w : Fin (e a) → Fin (N a) => ∏ i, (X (w i) - C (x a (w i)))) a2 (w317951 K he hd)
  exact v694194 (w464246 K p2 a3) fun a => and_congr (by rw [w939442, Sum.elim_inr]) Iff.rfl
include w187845 pf in
theorem w255218.w347583 (hc : w417231 Γ c) (hd : w417231 Γ d) (he : w417231 Γ e) : w418122 Γ fun z => w568591 (c z) (d z) (e z) (G z) := by
  have y := w616670 K hN
  refine w255218.w536034 K y (S := fun a => {x | w300491 (G a) x}) (pf.2 Γ J t N G hN hG).1 (Φ := fun a x => ∃ (ι : Fin (c a) → J a) (κ : Fin (c a) → Fin (N a)), eval x (v015178 (G a) ι κ) ≠ 0 ∧ ∀ j, v251885 Set.univ (e a + d a)
    (Sum.elim (G a ∘ ι) fun w : Fin (e a) → Fin (N a) => ∏ i, (X (w i) - C (x (w i)))) (G a j)) fun Δ σ m x hx => ?_
  refine w255218.w596062 K (w864074 K m (w354098 K t hc)) fun Θ τ m₁ ι hι => w255218.w596062 K (w864074 K (v879687 K m m₁) (w354098 K y hc)) fun Ξ ρ m₂ κ hκ => ?_
  have M := v879687 K (v879687 K m m₁) m₂
  have w838305 := w119351 K (x := x) (v879687 K m₁ m₂) hx
  have w399631 := w184345 K m₂ hι
  have g2 := w255218.w076372 K M (G := G) hG
  exact (w255218.w616971 K w187845 pf (w864074 K M t) (G := fun z => G (σ (τ (ρ z)))) (w408590 K M hN) g2 (w408590 K M hc) (w408590 K M hd) (w408590 K M he) (x := fun z => x (τ (ρ z))) w838305 w399631 hκ :)
include w187845 pf in
theorem w255218.w831843 (hd : w417231 Γ d) (he : w417231 Γ e) : w418122 Γ fun z => w030279 (d z) (e z) (G z) := by
  have y := w616670 K hN
  have s := (pf.2 Γ J t N G hN hG).1
  have a1 := w255218.w979730 K w187845 y hN (w317951 K he (w220534 1)) (fun a g => (∀ x, w300491 (G a) x → ∀ l l', x l' ^ e a * eval x (g l) = x l ^ e a * eval x (g l')) →
    ∃ f : Fin (N a) → ℂ, ∀ x, w300491 (G a) x → ∀ l, eval x (g l) = x l ^ e a * ∑ i, f i * x i) fun Δ σ q m hq =>
      (w255218.v957874 K (S := fun z => {x | w300491 (G (σ z)) x}) (w864074 K m y) (pS K m (S := fun a => {x | w300491 (G a) x}) s) (w408590 K m he) (g := q) hq :)
  have a2 := w255218.w979730 K w187845 (w349486 K Γ) hN hd (fun a g => (∀ x, w300491 (G a) x → eval x (g ()) = 0) → v251885 Set.univ 0 (G a) (g ())) fun Δ σ q m hq => by
    have q0 := w255218.w318146 K (G := q) hq (w685942 Δ ())
    have w747348 := w255218.w684590 K (S := fun z => {x | w300491 (G (σ z)) x}) (w864074 K m y) (pS K m (S := fun a => {x | w300491 (G a) x}) s) q0
    have w583709 := w187845.2.1 Δ (fun z => J (σ z)) (w864074 K m t) (fun z => N (σ z)) (fun z => G (σ z)) (w408590 K m hN) (w255218.w076372 K m (G := G) hG :) (fun _ => Set.univ) (fun _ => 0)
      (fun z => q z ()) (w255218.w974364 K Δ) (w220534 0) q0
    exact (v825352 K w747348 w583709 :)
  have a0 := w255218.w395834 K y (S := fun a => {x | w300491 (G a) x}) s
  exact v694194 (w464246 K a0 (w464246 K a1 a2)) fun a => and_congr Iff.rfl (and_congr Iff.rfl ⟨fun H g u => H (g ()) (u ()), fun H g u => H (fun _ => g) fun _ => u⟩)
end

theorem w329574 : w806945 → w484239 → w813794 → w073693 := fun f w187845 pf _ _ _ _ t _ _ hN hG _ _ _ hc hd he =>
  ⟨w255218.w347583 f.tow032377 w187845 pf t hN hG hc hd he, w255218.w831843 f.tow032377 w187845 pf t hN hG hd he⟩

end w675311.E

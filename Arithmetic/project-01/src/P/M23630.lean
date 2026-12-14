import P.M62707
import P.M89655
import P.M28844

set_option autoImplicit false
noncomputable section
namespace w675311.C.w931733
open MvPolynomial w419881.w688233 w419881.w351627 w341306 w341306.w618655 w341306.w618655.w935852 w675311.E

section
variable {N r : ℕ} {J : Type} (Z Z' : Set ℂ) (e k : ℕ) (G : J → v288669 N ℂ) (χ : v288669 r ℂ) (a₀ : v288669 N ℂ) (a : Fin r → v288669 N ℂ) (f : Fin N → v288669 r ℂ) (x : Fin N → ℂ) (t : Fin r → ℂ)
def w588642 : Prop := w300491 G x ∧ eval x a₀ ≠ 0 ∧ ∀ o, eval x (a o) = eval x a₀ * t o
def w186797 : Prop := eval t χ = 0 ∧ ∀ u : Fin N × Fin N, x u.1 * eval t (f u.2) = x u.2 * eval t (f u.1)
def w488775 : Prop := χ ≠ 0 ∧ w231743 Z k χ ∧ (a₀.IsHomogeneous e ∧ w231743 Z' k a₀) ∧ (∀ o, (a o).IsHomogeneous e ∧ w231743 Z' k (a o)) ∧ (∀ i, w231743 Z' k (f i)) ∧
  (∀ x t, w588642 G a₀ a x t → w186797 χ f x t) ∧ ∃ x t, w588642 G a₀ a x t ∧ ∃ i, eval t (f i) ≠ 0
def w643057 : Prop := ∃ (a : Fin r → v288669 N ℂ) (f : Fin N → v288669 r ℂ), w488775 Z Z' e k G χ a₀ a f
end

structure w947202 (Γ : w632472) {J : Γ.α → Type} [∀ z, w707904 (J z)] {N : Γ.α → ℕ} (r e k : Γ.α → ℕ) (Z Z' : Γ.α → Set ℂ) (G : ∀ z, J z → v288669 (N z) ℂ) : Prop where
  t : w568236 Γ J
  N : w417231 Γ N
  r : w417231 Γ r
  e : w417231 Γ e
  k : w417231 Γ k
  Z : w117227 Γ Z
  Z' : w117227 Γ Z'
  G : w727035 Γ G

variable (K : w032377) (w187845 : w484239) (pf : w813794) {Γ Δ : w632472} {σ : Δ.α → Γ.α} {J : Γ.α → Type} [∀ z, w707904 (J z)] {N r e k : Γ.α → ℕ} {Z Z' : Γ.α → Set ℂ} {G : ∀ z, J z → v288669 (N z) ℂ}
  {χ : ∀ z, v288669 (r z) ℂ} {a₀ : ∀ z, v288669 (N z) ℂ} {a : ∀ z, Fin (r z) → v288669 (N z) ℂ} {f : ∀ z, Fin (N z) → v288669 (r z) ℂ} {x : ∀ z, Fin (N z) → ℂ} {t : ∀ z, Fin (r z) → ℂ}
include K
theorem w947202.v024928 (h : w947202 Γ r e k Z Z' G) (w : v838904 Γ Δ σ) : w947202 Δ (fun b => r (σ b)) (fun b => e (σ b)) (fun b => k (σ b)) (fun b => Z (σ b)) (fun b => Z' (σ b)) fun b => G (σ b) :=
  ⟨w864074 K w h.t, w408590 K w h.N, w408590 K w h.r, w408590 K w h.e, w408590 K w h.k, (pS K w h.Z :), (pS K w h.Z' :), (w255218.w076372 K w h.G :)⟩
include w187845 in
theorem w857745 (hN : w417231 Γ N) (w512847 : w117227 Γ Z) (h : w309431 Γ a₀) (hk : w417231 Γ k) : (w418122 Γ fun z => w231743 (Z z) (k z) (a₀ z)) ∧ (w418122 Γ fun z => (a₀ z).IsHomogeneous (k z)) ∧ w418122 Γ fun z => a₀ z = 0 :=
  ((w187845.1 Γ _ (w616670 K hN)).2 Z a₀ k w512847 h hk).2
include pf
theorem ev (hN : w417231 Γ N) (h : w309431 Γ a₀) (hx : w295602 Γ x) : w193074 Γ fun z => eval (x z) (a₀ z) := ((pf.1 Γ _ (w616670 K hN)).2.2.1 a₀ a₀ h h).2.2.2.2 x hx
theorem w041880 (h : w947202 Γ r e k Z Z' G) (hχ : w309431 Γ χ) (hf : w727035 Γ f) (hx : w295602 Γ x) (ht : w295602 Γ t) : (w418122 Γ fun z => w186797 (χ z) (f z) (x z) (t z)) ∧ w418122 Γ fun z => ∃ i, eval (t z) (f z i) ≠ 0 := by
  have v : w295602 Γ fun z i => eval (t z) (f z i) := w909490 K fun _ _ w _ hi => ev K pf (w408590 K w h.r) (w255218.w837989 K w hf hi) (w119351 K w ht :)
  exact ⟨w464246 K (eq K (ev K pf h.r hχ ht) (v356603 K Γ)) (w465623 K (w917920 K (w616670 K h.N) (w616670 K h.N)) (Φ := fun z u => x z u.1 * eval (t z) (f z u.2) = x z u.2 * eval (t z) (f z u.1))
    fun _ _ w _ hu => eq K (v665522 K (w191004 K w hx (w714907 K hu).1 :) (w191004 K w v (w714907 K hu).2 :)) (v665522 K (w191004 K w hx (w714907 K hu).2 :) (w191004 K w v (w714907 K hu).1 :))),
    w948205.w596062 K (w616670 K h.N) (Φ := fun z i => eval (t z) (f z i) ≠ 0) fun _ _ w _ hi => v989661 K (w191004 K w v hi :)⟩
variable [∀ z, Fintype (J z)]
theorem w809962 (h : w947202 Γ r e k Z Z' G) (h0 : w309431 Γ a₀) (ha : w727035 Γ a) (hx : w295602 Γ x) (ht : w295602 Γ t) : w418122 Γ fun z => w588642 (G z) (a₀ z) (a z) (x z) (t z) :=
  w464246 K (w464246 K (v713283 K (w948205.w569478 K (w616670 K h.N) hx)) (w465623 K h.t (Φ := fun z j => eval (x z) (G z j) = 0) fun _ _ w _ hj =>
    eq K (ev K pf (w408590 K w h.N) (w255218.w837989 K w h.G hj) (w119351 K w hx :)) (v356603 K _))) (w464246 K (v989661 K (ev K pf h.N h0 hx))
      (w465623 K (w616670 K h.r) (Φ := fun z o => eval (x z) (a z o) = eval (x z) (a₀ z) * t z o) fun _ _ w _ ho =>
        eq K (ev K pf (w408590 K w h.N) (w255218.w837989 K w ha ho) (w119351 K w hx :)) (v665522 K (w485854 K w (ev K pf h.N h0 hx) :) (w191004 K w ht ho :))))
include w187845
theorem w236842 (h : w947202 Γ r e k Z Z' G) (hχ : w309431 Γ χ) (h0 : w309431 Γ a₀) (ha : w727035 Γ a) (hf : w727035 Γ f) : w418122 Γ fun z => w488775 (Z z) (Z' z) (e z) (k z) (G z) (χ z) (a₀ z) (a z) (f z) := by
  have w886459 := w465623 K (w616670 K h.r) (Φ := fun z o => (a z o).IsHomogeneous (e z) ∧ w231743 (Z' z) (k z) (a z o)) fun _ _ w _ ho =>
    w464246 K (w857745 K w187845 (w408590 K w h.N) (h.v024928 K w).Z' (w255218.w837989 K w ha ho) (w408590 K w h.e)).2.1 (w857745 K w187845 (w408590 K w h.N) (h.v024928 K w).Z' (w255218.w837989 K w ha ho) (w408590 K w h.k)).1
  have w407511 := w465623 K (w616670 K h.N) (Φ := fun z i => w231743 (Z' z) (k z) (f z i)) fun _ _ w _ hi => (w857745 K w187845 (w408590 K w h.r) (h.v024928 K w).Z' (w255218.w837989 K w hf hi) (w408590 K w h.k)).1
  have w215507 := w691979 K (w616670 K h.N) (Φ := fun z x => ∀ t, w588642 (G z) (a₀ z) (a z) x t → w186797 (χ z) (f z) x t) fun _ σ w x hx =>
    w691979 K (w616670 K (w408590 K w h.r)) (Φ := fun b t => w588642 (G (σ b)) (a₀ (σ b)) (a (σ b)) (x b) t → w186797 (χ (σ b)) (f (σ b)) (x b) t) fun _ _ w' _ ht =>
      have m := v879687 K w w'
      v825352 K (w809962 K pf (h.v024928 K m) (w462872 K m h0 :) (w255218.w076372 K m ha :) (w119351 K w' hx :) ht) (w041880 K pf (h.v024928 K m) (w462872 K m hχ :) (w255218.w076372 K m hf :) (w119351 K w' hx :) ht).1
  have w550863 := w139685 K (w616670 K h.N) (Φ := fun z x => ∃ t, w588642 (G z) (a₀ z) (a z) x t ∧ ∃ i, eval t (f z i) ≠ 0) fun _ σ w x hx =>
    w139685 K (w616670 K (w408590 K w h.r)) (Φ := fun b t => w588642 (G (σ b)) (a₀ (σ b)) (a (σ b)) (x b) t ∧ ∃ i, eval t (f (σ b) i) ≠ 0) fun _ _ w' _ ht =>
      have m := v879687 K w w'
      w464246 K (w809962 K pf (h.v024928 K m) (w462872 K m h0 :) (w255218.w076372 K m ha :) (w119351 K w' hx :) ht) (w041880 K pf (h.v024928 K m) (w462872 K m hχ :) (w255218.w076372 K m hf :) (w119351 K w' hx :) ht).2
  have c := w857745 K w187845 h.r h.Z hχ h.k
  have s := w464246 K (v713283 K c.2.2) (w464246 K c.1 (w464246 K (w464246 K (w857745 K w187845 h.N h.Z' h0 h.e).2.1 (w857745 K w187845 h.N h.Z' h0 h.k).1) (w464246 K w886459 (w464246 K w407511 (w464246 K w215507 w550863)))))
  exact s
theorem w583709 (h : w947202 Γ r e k Z Z' G) (hχ : w309431 Γ χ) (h0 : w309431 Γ a₀) : w418122 Γ fun z => w643057 (Z z) (Z' z) (e z) (k z) (G z) (χ z) (a₀ z) := by
  have s := w187845.2.2 Γ (fun z => Fin (r z)) (w616670 K h.r) N k (fun z a => ∃ f : Fin (N z) → v288669 (r z) ℂ, (∀ i, (f i).totalDegree ≤ k z) ∧
      w488775 (Z z) (Z' z) (e z) (k z) (G z) (χ z) (a₀ z) a f) h.N h.k fun Δ σ a w ha =>
    w187845.2.2 Δ (fun b => Fin (N (σ b))) (w616670 K (w408590 K w h.N)) (fun b => r (σ b)) (fun b => k (σ b))
      (fun b f => w488775 (Z (σ b)) (Z' (σ b)) (e (σ b)) (k (σ b)) (G (σ b)) (χ (σ b)) (a₀ (σ b)) (a b) f) (w408590 K w h.r) (w408590 K w h.k) fun _ _ _ w' hf =>
        w236842 K w187845 pf (h.v024928 K (v879687 K w w')) (w462872 K (v879687 K w w') hχ :) (w462872 K (v879687 K w w') h0 :) (w255218.w076372 K w' ha :) hf
  exact v694194 s fun z => ⟨fun ⟨a, f, u⟩ => ⟨a, fun o => (u.2.2.2.1 o).2.1, f, fun i => (u.2.2.2.2.1 i).1, u⟩, fun ⟨a, _, f, _, u⟩ => ⟨a, f, u⟩⟩
theorem w810668 (h : w947202 Γ r e k Z Z' G) : w418122 Γ fun z => ∃ (χ : v288669 (r z) ℂ) (a₀ : v288669 (N z) ℂ), w643057 (Z z) (Z' z) (e z) (k z) (G z) χ a₀ := by
  have s := w187845.2.2 Γ (fun _ => Unit) (w349486 K Γ) r k (fun z χ => ∃ a₀ : Unit → v288669 (N z) ℂ, (∀ i, (a₀ i).totalDegree ≤ k z) ∧
      w643057 (Z z) (Z' z) (e z) (k z) (G z) (χ ()) (a₀ ())) h.r h.k fun Δ σ χ w hχ =>
    w187845.2.2 Δ (fun _ => Unit) (w349486 K Δ) (fun b => N (σ b)) (fun b => k (σ b))
      (fun b a₀ => w643057 (Z (σ b)) (Z' (σ b)) (e (σ b)) (k (σ b)) (G (σ b)) (χ b ()) (a₀ ())) (w408590 K w h.N) (w408590 K w h.k) fun Θ _ _ w' h0 =>
        w583709 K w187845 pf (h.v024928 K (v879687 K w w')) (w255218.w837989 K w' hχ (w685942 Θ ()) :) (w255218.w318146 K h0 (w685942 Θ ()) :)
  exact v694194 s fun z => ⟨fun ⟨χ, a₀, a, f, u⟩ => ⟨fun _ => χ, fun _ => u.2.1.1, fun _ => a₀, fun _ => u.2.2.1.2.1, a, f, u⟩, fun ⟨_, _, _, _, u⟩ => ⟨_, _, u⟩⟩
theorem v044035 (w393737 : w348858) {T p : Γ.α → ℕ} {y : ∀ z, Fin (T z) → ℂ} {τ : ∀ z, Fin (p z) → ℂ} (w737277 : w568236 Γ J) (hN : w417231 Γ N) (hr : w417231 Γ r) (hk : w417231 Γ k) (hT : w417231 Γ T) (hp : w417231 Γ p)
    (hG : w727035 Γ G) (hy : w295602 Γ y) (hτ : w295602 Γ τ) : w418122 Γ fun z => ∃ e ≤ k z, ∃ (χ : v288669 (r z) ℂ) (a₀ : v288669 (N z) ℂ),
      w643057 {s | w618655.Val (k z) (τ z) s} {s | w851393 (k z) (y z) s} e (k z) (G z) χ a₀ := by
  have h : w947202 Γ r k k (fun z => {s | w618655.Val (k z) (τ z) s}) (fun z => {s | w851393 (k z) (y z) s}) G := ⟨w737277, hN, hr, hk, hk,
    w735868.w973183 K (Z := fun z => {s | w618655.Val (k z) (τ z) s}) fun Δ _ w c hc => ((w393737 Δ _ (w864074 K w (w616670 K hp) :) _ _ c (w408590 K w hk :) (w119351 K w hτ :) hc).1 :),
    w735868.w973183 K (Z := fun z => {s | w851393 (k z) (y z) s}) fun Δ _ w c hc => ((w393737 Δ _ (w864074 K w (w616670 K hT) :) _ _ c (w408590 K w hk :) (w119351 K w hy :) hc).2.2 :), hG⟩
  exact w106960 K hk (Φ := fun z e => ∃ (χ : v288669 (r z) ℂ) (a₀ : v288669 (N z) ℂ), w643057 {s | w618655.Val (k z) (τ z) s} {s | w851393 (k z) (y z) s} e (k z) (G z) χ a₀) fun _ _ w _ he =>
    have h' := h.v024928 K w
    w810668 K w187845 pf ⟨h'.t, h'.N, h'.r, he, h'.k, h'.Z, h'.Z', h'.G⟩

end w675311.C.w931733

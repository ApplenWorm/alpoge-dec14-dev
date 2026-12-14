import P.M90557

set_option autoImplicit false
noncomputable section
namespace w341306.w618655.w935852
open MvPolynomial w419881 w419881.w688233 w419881.w351627

variable (K : w032377) {Γ Δ Θ : w632472} {σ : Δ.α → Γ.α} {τ : Θ.α → Δ.α} {ι κ : Γ.α → Type} [∀ a, w707904 (ι a)] [∀ a, w707904 (κ a)]
  {n n' : Γ.α → ℕ} {x : ∀ a, ι a → ℂ} {F : Γ.α → ℂ}

theorem w220534 (c : ℕ) : w417231 Γ fun _ => c := w685942 Γ c
include K
theorem v879687 (m : v838904 Γ Δ σ) (m' : v838904 Δ Θ τ) : v838904 Γ Θ fun c => σ (τ c) := w871141 K m m'
theorem w408590 (m : v838904 Γ Δ σ) (h : w417231 Γ n) : w417231 Δ fun b => n (σ b) := (w184345 K m h :)
theorem w597710 (h : w568236 Γ ι) (h' : w568236 Γ κ) : w568236 Γ fun a => ι a ⊕ κ a := (((K.w698839 Γ ι κ fun _ => 0).2.2.1 h).2.2 h').2
theorem w983405 (h : w568236 Γ ι) : w568236 Γ fun a => Option (ι a) := ((K.w698839 Γ ι ι fun _ => 0).2.2.1 h).1
theorem w354098 (t : w568236 Γ ι) (hn : w417231 Γ n) : w568236 Γ fun a => Fin (n a) → ι a := ((K.w698839 Γ ι ι n).2.2.1 t).2.1 hn
theorem w714907 {v : ∀ a, ι a × κ a} (h : w063846 Γ v) : (w063846 Γ fun a => (v a).1) ∧ w063846 Γ fun a => (v a).2 :=
  ((K.w698839 Γ ι κ fun _ => 0).2.2.2.2.1 _).1 h
theorem v696560 {w : ∀ a, Fin (n a) → ι a} {i : ∀ a, Fin (n a)} (hw : w063846 Γ w) (hi : w063846 Γ i) : w063846 Γ fun a => w a (i a) :=
  (K.w698839 Γ ι (fun _ => Unit) n).2.2.2.2.2.1 w i hw hi
theorem w909490 (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ i : ∀ b, ι (σ b), w063846 Δ i → w193074 Δ fun b => x (σ b) (i b)) : w295602 Γ x :=
  h _ _ (v653153 K Γ ι) _ (v933449 K Γ ι)
theorem w834566 {p : ∀ a, κ a × ι a → ℂ} {r : ∀ a, κ a} (hp : w295602 Γ p) (hr : w063846 Γ r) : w295602 Γ fun a k => p a (r a, k) :=
  w909490 K fun _ _ m _ hi => w191004 K m hp (w237790 K (w184345 K m hr) hi)
theorem v989661 (h : w193074 Γ F) : w418122 Γ fun a => F a ≠ 0 := v713283 K (eq K h (v356603 K Γ))
theorem w619901 (h : w417231 Γ n) (h' : w417231 Γ n') : w417231 Γ fun a => n a ^ n' a := (K.num.1 Γ n n' h h').2.1
theorem w482155 (h : w417231 Γ n) : w193074 Γ fun a => (n a : ℂ) :=
  w789581 (K.w780666.2.1 Γ (fun a => (n a : ℤ)) (K.num.1 Γ n n h h).2.2.1) fun a => (Int.cast_natCast (n a)).symm
theorem v514491 (Γ : w632472) : w193074 (Γ.w427383 fun _ => Unit) fun z => z.2 () :=
  (w156992 K (v098781 K Γ fun _ => Unit) (w685942 (Γ.w427383 fun _ => Unit) ()) :)
theorem w106960 (hn : w417231 Γ n) {Φ : Γ.α → ℕ → Prop}
    (h : ∀ (Δ : w632472) (σ : Δ.α → Γ.α), v838904 Γ Δ σ → ∀ m : Δ.α → ℕ, w417231 Δ m → w418122 Δ fun b => Φ (σ b) (m b)) :
    w418122 Γ fun a => ∃ m ≤ n a, Φ a m :=
  (K.bdd Γ (fun _ => Unit) (w349486 K Γ) n hn).1 Φ
    (h (Γ.w899098 fun _ => ℕ) Sigma.fst (v653153 K Γ fun _ => ℕ) (fun z => z.2) (v933449 K Γ fun _ => ℕ))
theorem w972207 {Φ : Γ.α → ℂ → Prop}
    (h : ∀ (Δ : w632472) (σ : Δ.α → Γ.α), v838904 Γ Δ σ → ∀ c : Δ.α → ℂ, w193074 Δ c → w418122 Δ fun b => Φ (σ b) (c b)) :
    w418122 Γ fun a => ∃ c, Φ a c :=
  v694194 (w604243 K (w349486 K Γ) (P := fun z => Φ z.1 (z.2 ()))
    (h (Γ.w427383 fun _ => Unit) Sigma.fst (w454046 K Γ fun _ => Unit) (fun z => z.2 ()) (v514491 K Γ)))
    fun _ => ⟨fun ⟨c, h⟩ => ⟨fun _ => c, h⟩, fun ⟨x, h⟩ => ⟨x (), h⟩⟩

variable [∀ a, Fintype (ι a)] (t : w568236 Γ ι)
include t
theorem w691979 {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, w295602 Δ x → w418122 Δ fun b => Φ (σ b) (x b)) :
    w418122 Γ fun a => ∀ x, Φ a x :=
  w623312 K t (P := fun z => Φ z.1 z.2) (h _ _ (w454046 K Γ ι) _ (v098781 K Γ ι))
theorem w139685 {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, w295602 Δ x → w418122 Δ fun b => Φ (σ b) (x b)) :
    w418122 Γ fun a => ∃ x, Φ a x :=
  w604243 K t (P := fun z => Φ z.1 z.2) (h _ _ (w454046 K Γ ι) _ (v098781 K Γ ι))
theorem w465623 {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ i : ∀ b, ι (σ b), w063846 Δ i → w418122 Δ fun b => Φ (σ b) (i b)) :
    w418122 Γ fun a => ∀ i, Φ a i :=
  w379053 K t (P := fun z => Φ z.1 z.2) (h _ _ (v653153 K Γ ι) _ (v933449 K Γ ι))
theorem w219778 {z : ∀ a, κ a → ℂ} (hx : w295602 Γ x) (hz : w295602 Γ z) : w295602 Γ fun a => Sum.elim (x a) (z a) :=
  (K.w780666.2.2.2 Γ ι t x hx).2.2.2.1 κ z hz
theorem w205563 (hx : w295602 Γ x) : w295602 Γ fun a (o : Option (ι a)) => o.elim 1 (x a) := (K.w780666.2.2.2 Γ ι t x hx).2.2.1
theorem w789893 (hx : w295602 Γ x) (hu : w193074 Γ F) : w295602 Γ fun a (o : Option (ι a)) => o.elim (F a) (x a) := by
  have s := ad K (w205563 K t hx) (v665522 K (w485854 K (v653153 K Γ fun a => Option (ι a)) (w592866 K hu (v379739 K Γ)))
    (w205563 K t (x := fun _ _ => 0) (v356603 K _)))
  exact w789581 s (by rintro ⟨a, _ | i⟩ <;> simp)

end w341306.w618655.w935852

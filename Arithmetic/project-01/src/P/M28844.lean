import P.M36641

set_option autoImplicit false
noncomputable section
namespace w675311.E.w735868
open MvPolynomial w419881.w688233 w419881.w351627 w341306.w618655.w935852

variable (K : w032377) {Γ Δ : w632472} {σ : Δ.α → Γ.α} {ι κ : Γ.α → Type} [∀ a, w707904 (ι a)] [∀ a, w707904 (κ a)] {Z : Γ.α → Set ℂ}
include K

theorem w646542 (m : v838904 Γ Δ σ) (w512847 : v568754 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) {F : Δ.α → ℂ} (h : w193074 Δ F) :
    w418122 Δ fun b => F b ∈ Z (σ b) :=
  ((K.w710044.2.2 Δ (fun _ => Unit) (w349486 K Δ)).2 (fun b x => x () ∈ Z (σ b)) (pS K m w512847 :)).2 (fun b _ => F b)
    (w485854 K (v653153 K Δ fun _ => Unit) h :)

theorem w973183 (h : ∀ (Δ : w632472) (σ : Δ.α → Γ.α), v838904 Γ Δ σ → ∀ c : Δ.α → ℂ, w193074 Δ c → w418122 Δ fun b => c b ∈ Z (σ b)) :
    v568754 Γ fun a => {u : Unit → ℂ | u () ∈ Z a} :=
  h (Γ.w427383 fun _ => Unit) Sigma.fst (w454046 K Γ fun _ => Unit) (fun z => z.2 ()) (v514491 K Γ)

theorem w794211 {G : ∀ a, κ a → MvPolynomial (ι a) ℂ}
    (h : ∀ (Δ : w632472) (σ : Δ.α → Γ.α), v838904 Γ Δ σ → ∀ j : ∀ b, κ (σ b), w063846 Δ j → w309431 Δ fun b => G (σ b) (j b)) :
    w309431 (Γ.w899098 κ) fun z => G z.1 z.2 := h _ _ (v653153 K Γ κ) _ (v933449 K Γ κ)

theorem e2 (m : v838904 Γ Δ σ) {g : ∀ a, κ a → ι a → ℂ} (hg : w295602 Γ fun a (u : κ a × ι a) => g a u.1 u.2) {i : ∀ b, κ (σ b)}
    {j : ∀ b, ι (σ b)} (hi : w063846 Δ i) (hj : w063846 Δ j) : w193074 Δ fun b => g (σ b) (i b) (j b) := (w191004 K m hg (w237790 K hi hj :) :)

theorem row (m : v838904 Γ Δ σ) {g : ∀ a, κ a → ι a → ℂ} (hg : w295602 Γ fun a (u : κ a × ι a) => g a u.1 u.2) {i : ∀ b, κ (σ b)}
    (hi : w063846 Δ i) : w295602 Δ fun b => g (σ b) (i b) := (w834566 K (w119351 K m hg :) hi :)

variable [∀ a, Fintype (ι a)] (t : w568236 Γ ι)
include t

theorem v940888 {x : ∀ a, ι a → ℂ} (h : ∀ (Δ : w632472) (σ : Δ.α → Γ.α), v838904 Γ Δ σ → ∀ i : ∀ b, ι (σ b), w063846 Δ i → w193074 Δ fun b => x (σ b) (i b)) :
    w193074 Γ fun a => ∑ i, x a i := (K.w780666.2.2.2 Γ ι t x (w909490 K h)).1

theorem w078504 [∀ a, DecidableEq (ι a)] {g g' : ∀ a, Matrix (ι a) (ι a) ℂ} (hg : w295602 Γ fun a (u : ι a × ι a) => g a u.1 u.2)
    (hg' : w295602 Γ fun a (u : ι a × ι a) => g' a u.1 u.2) : w418122 Γ fun a => g a * g' a = 1 := by
  refine v694194 (P := fun a => ∀ i j, (i = j → ∑ k, g a i k * g' a k j = 1) ∧ (¬ i = j → ∑ k, g a i k * g' a k j = 0))
    (w465623 K t fun Δ σ m i hi => w465623 K (w864074 K m t :) fun Θ τ m' j hj => ?_) fun a => Matrix.ext_iff.symm.trans
      (forall₂_congr fun i j => by rw [Matrix.mul_apply, Matrix.one_apply]; by_cases e : i = j <;> simp [e])
  have M := v879687 K m m'
  have s : w193074 Θ fun c => ∑ k, g (σ (τ c)) (i (τ c)) k * g' (σ (τ c)) k (j c) := v940888 K (w864074 K M t :) fun Ξ ρ m'' k hk =>
    (v665522 K (e2 K (v879687 K M m'' :) hg (w184345 K (v879687 K m' m'' :) hi :) hk :) (e2 K (v879687 K M m'' :) hg' hk (w184345 K m'' hj :) :) :)
  have d := w544493 K (w184345 K m' hi :) hj
  exact (w464246 K (v825352 K d (eq K s (v379739 K Θ))) (v825352 K (v713283 K d) (eq K s (v356603 K Θ))) :)

variable [∀ a, Fintype (κ a)] (t' : w568236 Γ κ) {Φ : ∀ a, (κ a → ι a → ℂ) → Prop}
  (h : ∀ (Δ : w632472) (σ : Δ.α → Γ.α), v838904 Γ Δ σ → ∀ x : ∀ b, κ (σ b) → ι (σ b) → ℂ,
    (w295602 Δ fun b (u : κ (σ b) × ι (σ b)) => x b u.1 u.2) → w418122 Δ fun b => Φ (σ b) (x b))
include t' h

theorem w790841 : w418122 Γ fun a => ∃ x, Φ a x :=
  v694194 (w139685 K (w917920 K t' t) (Φ := fun a x => Φ a fun i j => x (i, j)) fun Δ σ m x hx => h Δ σ m (fun b i j => x b (i, j)) hx)
    fun _ => ⟨fun ⟨x, e⟩ => ⟨fun u => x u.1 u.2, e⟩, fun ⟨_, e⟩ => ⟨_, e⟩⟩

theorem v104270 : w418122 Γ fun a => ∀ x, Φ a x :=
  v694194 (w691979 K (w917920 K t' t) (Φ := fun a x => Φ a fun i j => x (i, j)) fun Δ σ m x hx => h Δ σ m (fun b i j => x b (i, j)) hx)
    fun _ => ⟨fun e _ => e _, fun e x => e fun u => x u.1 u.2⟩

end w675311.E.w735868

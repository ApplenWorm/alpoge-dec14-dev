import P.M45289
import P.M36641

set_option autoImplicit false

noncomputable section

open MvPolynomial w419881.w688233 w419881.w351627 w341306 w341306.w618655 w341306.w618655.w935852

namespace w675311.E

attribute [local irreducible] w837877 w492574 w704127.w207321 w138718 w073324

theorem w327557.v233583 (K : w032377) (ge : w833130) (go : w998480) (w097175 : w589933) (R : ℕ → Prop)
    (hR : ∀ (Γ : w632472) (b : Γ.α → ℕ), w417231 Γ b → w418122 Γ fun z => R (b z)) (Q : ∀ T p : ℕ, ℕ → ℕ → (Fin T → ℂ) → (Fin p → ℂ) → Prop)
    (hQ : ∀ (Γ : w632472) (T E b p : Γ.α → ℕ) (y : ∀ a, Fin (T a) → ℂ) (τ : ∀ a, Fin (p a) → ℂ), w417231 Γ T → w417231 Γ E → w417231 Γ b → w417231 Γ p →
      w295602 Γ y → w295602 Γ τ → w418122 Γ fun a => Q (T a) (p a) (E a) (b a) (y a) (τ a)) :
    w119500 fun D k E => 0 < D.a ∧ R D.b → D.w207321 k → w837877 (w536605 D.y) (D.N - (D.n + 1)) D.e (w258717 D.G) →
      ∃ p ≤ k, ∃ τ : Fin p → ℂ, Q D.T p E k D.y τ ∧ w492574 k (w258717 D.G) D.y τ := by
  intro Γ D k hs hN hn hd ha hb he hT hk hG hy hg E hE
  have h1 : w418122 Γ fun z => 0 < (D z).a ∧ R (D z).b := w464246 K (w968726 K (w220534 1) ha) (hR Γ _ hb)
  have h2 := ge Γ D k hs hN hn hd ha hb he hT hk hG hy hg
  have h3 := go Γ D (fun z => (D z).N - ((D z).n + 1)) hs hN hn hd ha hb he hT (w588168 K hN (w317951 K hn (w220534 1))) hG hy hg
  have h5 : ∀ (Θ : w632472) (σ : Θ.α → Γ.α), v838904 Γ Θ σ → ∀ (p : Θ.α → ℕ) (τ : ∀ c, Fin (p c) → ℂ), w417231 Θ p → w295602 Θ τ → w418122 Θ fun c =>
      Q (D (σ c)).T (p c) (E (σ c)) (k (σ c)) (D (σ c)).y (τ c) ∧ w492574 (k (σ c)) (w258717 (D (σ c)).G) (D (σ c)).y (τ c) := by
    intro Θ σ m p τ hp hτ
    have m' : v838904 (Γ.w899098 fun z => Fin ((D z).s + 1)) (Θ.w899098 fun c => Fin ((D (σ c)).s + 1)) fun b => ⟨σ b.1, b.2⟩ :=
      ((K.mor Γ fun z => Fin ((D z).s + 1)).2.2.2.2.2 _ _ (v879687 K m (v653153 K Θ fun c => Fin ((D (σ c)).s + 1)))).2.1 _
        (v933449 K Θ fun c => Fin ((D (σ c)).s + 1))
    have g1 : w727035 Θ fun c => (D (σ c)).G := (w462872 K m' hG :)
    have g2 : w295602 Θ fun c => (D (σ c)).y := (w119351 K m hy :)
    have w731638 : w295602 Θ fun c (u : Fin (D (σ c)).N × Fin (D (σ c)).N) => (D (σ c)).g u.1 u.2 := (w119351 K m hg :)
    exact w464246 K (hQ Θ _ _ _ p _ τ (w408590 K m hT) (w408590 K m hE) (w408590 K m hk) hp g2 hτ)
      (w097175 Θ (fun c => D (σ c)) (fun c => k (σ c)) (w408590 K m hs) (w408590 K m hN) (w408590 K m hn) (w408590 K m hd) (w408590 K m ha) (w408590 K m hb)
        (w408590 K m he) (w408590 K m hT) (w408590 K m hk) g1 g2 w731638 p τ hp hτ)
  have h4 : w418122 Γ fun z => ∃ p ≤ k z, ∃ τ : Fin p → ℂ, Q (D z).T p (E z) (k z) (D z).y τ ∧ w492574 (k z) (w258717 (D z).G) (D z).y τ :=
    w106960 K hk (Φ := fun z p => ∃ τ : Fin p → ℂ, Q (D z).T p (E z) (k z) (D z).y τ ∧ w492574 (k z) (w258717 (D z).G) (D z).y τ)
      fun Δ σ m p hp => w139685 K (w616670 K hp) (Φ := fun b τ => Q (D (σ b)).T (p b) (E (σ b)) (k (σ b)) (D (σ b)).y τ ∧
        w492574 (k (σ b)) (w258717 (D (σ b)).G) (D (σ b)).y τ) fun Θ σ' m' τ hτ =>
          h5 Θ (fun c => σ (σ' c)) (v879687 K m m') (fun c => p (σ' c)) τ (w408590 K m' hp) hτ
  exact v825352 K h1 (v825352 K h2 (v825352 K h3 h4))

theorem w241482 : w806945 → w833130 → w998480 → w589933 → w119500 w093909 ∧ (w076604 → w119500 w726573) := fun f ge go w097175 =>
  ⟨w327557.v233583 f.tow032377 ge go w097175 (· = 0) (fun _ _ h => v694194 (w968726 f.tow032377 h (w220534 0)) fun _ => Nat.le_zero.symm)
      (fun _ _ E k y τ => w138718 E k y τ) fun Γ _ E b p y τ hT => f.w610128 Γ _ (w616670 f.tow032377 hT) E b p y τ,
    fun t => w327557.v233583 f.tow032377 ge go w097175 (0 < ·) (fun _ _ h => w968726 f.tow032377 (w220534 1) h)
      (fun _ _ E k y τ => w073324 E k y τ) fun Γ _ E b p y τ hT => t Γ _ (w616670 f.tow032377 hT) E b p y τ⟩

end w675311.E

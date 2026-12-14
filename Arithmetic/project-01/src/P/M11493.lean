import P.M74378
set_option autoImplicit false
noncomputable section
namespace w419881.v801397
open MvPolynomial w848704 w957154.A w419881.w688233
def w895075 (Γ : w632472) {N d : Γ.α → ℕ} (f : ∀ a, w201436 ℂ (N a) (d a)) : Prop := w417231 Γ N ∧ w417231 Γ d ∧ w309431 (Γ.w899098 fun a => Fin (N a + 1)) fun z => (f z.1).F z.2
def w362864 : Prop := w032377 → w817750 fun Γ ι _ _ => ∀ n, w417231 Γ n →
  (∀ Φ : Γ.α → ℕ → Prop, (∀ Δ σ, v838904 Γ Δ σ → ∀ m, w417231 Δ m → w418122 Δ fun b => Φ (σ b) (m b)) → w418122 Γ fun a => ∃ m ≤ n a, Φ a m) ∧
  (∀ (κ : Γ.α → Type) [∀ a, w707904 (κ a)] [∀ a, Fintype (κ a)] (Φ : ∀ a, (κ a → v921748 (ι a)) → Prop), w568236 Γ κ →
    (∀ Δ σ, v838904 Γ Δ σ → ∀ P : ∀ b, κ (σ b) → v921748 (ι (σ b)), (w309431 (Δ.w899098 fun b => κ (σ b)) fun z => P z.1 z.2) → w418122 Δ fun b => Φ (σ b) (P b)) →
      w418122 Γ fun a => ∃ P : κ a → v921748 (ι a), (∀ k, (P k).totalDegree ≤ n a) ∧ Φ a P) ∧
  ∀ (U : ∀ a, Set (ι a → ℂ)) (Φ : ∀ a, Set (ι a → ℂ) → Prop), v568754 Γ U → (∀ Δ σ, v838904 Γ Δ σ → ∀ S : ∀ b, Set (ι (σ b) → ℂ), v568754 Δ S → w418122 Δ fun b => Φ (σ b) (S b)) →
    w418122 Γ fun a => ∃ S, w779472 (n a) (U a) S ∧ Φ a S
def w226213 : Prop := w032377 → (∀ Γ n F, w417231 Γ n → w193074 Γ F → w418122 Γ fun a => v074912 (n a) (F a)) ∧ (w817750 fun Γ ι _ _ => ∀ n (P : ∀ a, v921748 (ι a)), w417231 Γ n → w309431 Γ P →
    (w418122 Γ fun a => P a = 0) ∧ (w418122 Γ fun a => w024526 (n a) (P a)) ∧ w418122 Γ fun a => (P a).IsHomogeneous (n a)) ∧
  (∀ Γ n N (Z : ∀ a, Set (w300491 (N a))), w417231 Γ n → w417231 Γ N → v568754 Γ Z → (w418122 Γ fun a => v686540 (n a) (Z a)) ∧ v568754 Γ fun a => v954721 (n a) (Z a)) ∧
  ∀ k N (Y : Set (w300491 N)), N ≤ k → v686540 k Y → w779472 ((k + 2) ^ (k + 1)) {x | x ≠ 0} Y
def w668061 : Prop := w032377 → ∀ (Γ : w632472) (N d : Γ.α → ℕ), (∀ Φ : ∀ a, w201436 ℂ (N a) (d a) → Prop, w417231 Γ N → w417231 Γ d →
    (∀ Δ σ, v838904 Γ Δ σ → ∀ f : ∀ b, w201436 ℂ (N (σ b)) (d (σ b)), w895075 Δ f → w418122 Δ fun b => Φ (σ b) (f b)) → w418122 Γ fun a => ∃ f, Φ a f) ∧
  ∀ f : ∀ a, w201436 ℂ (N a) (d a), w895075 Γ f → (∀ Δ σ, v838904 Γ Δ σ → w895075 Δ fun b => f (σ b)) ∧ ∀ n, w417231 Γ n →
    (∀ x, w295602 Γ x → w295602 Γ fun a => (f a).v987712^[n a] (x a)) ∧ (v568754 Γ fun a => w149864 (f a) (n a)) ∧ (w418122 Γ fun a => w658092 (n a) (f a)) ∧ w418122 Γ fun a => w434997 (n a) (f a)
def w036985 : Prop := w032377 → (w817750 fun Γ ι _ _ => ∀ n (U Z : ∀ a, Set (ι a → ℂ)), w417231 Γ n → v568754 Γ U → v568754 Γ Z → (w418122 Γ fun a => w779472 (n a) (U a) (Z a)) ∧ w418122 Γ fun a => w346320 (n a) (Z a)) ∧
  ∀ Γ n N M, w417231 Γ n → w417231 Γ N → w417231 Γ M → (∀ Z : ∀ a, Set (w300491 (N a)), v568754 Γ Z → w418122 Γ fun a => w772616 (n a) (Z a)) ∧ (v568754 Γ fun a => w140197 ℂ (N a) (M a)) ∧
    ∀ Z : ∀ a, Set (w962288 (N a) (M a)), v568754 Γ Z → w418122 Γ fun a => w144611 (n a) (Z a)
def w625077 (Φ : ∀ (Γ : w632472) {N d : Γ.α → ℕ}, (∀ a, w201436 ℂ (N a) (d a)) → (∀ a, Set (w300491 (N a))) → (Γ.α → ℕ) → Prop) : Prop :=
  w032377 → ∀ (Γ : w632472) (N d : Γ.α → ℕ) (f : ∀ a, w201436 ℂ (N a) (d a)) Z n, w895075 Γ f → v568754 Γ Z → w417231 Γ n → Φ Γ f Z n
def w814788 : Prop := w625077 fun Γ _ _ f Z n => w418122 Γ fun a => w413656 (n a) (f a) (Z a)
def w253865 : Prop := w625077 fun Γ _ _ f Z n => (w418122 Γ fun a => w943200 (n a) (f a) (Z a)) ∧ w418122 Γ fun a => w265173 (n a) (f a) (Z a)
def w622648 : Prop := w032377 → w817750 fun Γ ι _ _ => ∀ n Λ (y : ∀ a, ι a → ℂ), w417231 Γ n → w417231 Γ Λ → w295602 Γ y → w418122 Γ fun a => w518530 (n a) (Λ a) (y a)
def w585574 : Prop := w032377 → w979360 ∧ v511044
end w419881.v801397

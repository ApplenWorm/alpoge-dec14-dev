import P.M95363
import P.M61568

set_option autoImplicit false
noncomputable section
namespace w581521.w851932
open Matrix Polynomial w063846
open w692049 (w793557 w277309 Eqv v080436 w269440)
open w306800 (w767388 w943200)
open w293723 (w686899)
open Top (w559729)
open w380013 (w871026 w036862)

variable (D : w063846)
def v405171 (𝔱 : w508236 D.n) (δ₀ : w427199 D.n ℚ) : Prop := w036862 D 𝔱 δ₀ ∧ (∀ a, δ₀ *ᵥ a = a → a ∈ 𝔱) ∧ (minpoly ℚ δ₀).Separable ∧
  D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱
variable {D}
def w973852 : Prop := ∀ (D : w063846) 𝔱 x, w871026 D 𝔱 x → ∃ δ₀, v405171 D 𝔱 δ₀ ∧ (∀ δ, w036862 D 𝔱 δ → ∃ P : ℚ[X], δ = aeval δ₀ P) ∧
  ∃ P : ℂ[X], D.w046811 x = aeval (w933418.v083616 δ₀) P
def w851079 : Prop := ∀ (D : w063846), ∀ x ∈ D.X, ∀ δ, (∀ a, δ * ad D.L ℚ a = ad D.L ℚ (δ *ᵥ a) * δ) → δ.det ≠ 0 → w343542 δ *ᵥ x = x →
  D.v463352 D δ ∧ (minpoly ℚ δ).Separable ∧ (∀ b ∈ w022064 δ, ‖b‖ = 1) ∧ ∀ P, w068089 (w022064 δ) P → D.v463352 D (aeval δ P) ∧
    ∀ a, δ *ᵥ a = a → aeval δ P *ᵥ a = a
def w383877 : Prop := ∀ (D : w063846) (C : D.v410370) k y, C.w231743 k y → ∀ M, 0 < M → (∀ σ u u', C.w180751 σ y y u → C.w180751 σ y y u' →
  w217210 M (u M) (u' M)) ∧ ∃ E : w559729, FiniteDimensional ℚ E ∧ ∀ σ u, v050344 E σ → C.w180751 σ y y u → w217210 M (u M) 1
def w101002 : Prop := ∀ (D : w063846) (C : D.v410370), (∀ k y, C.w231743 k y → ∃ N, 0 < N ∧ ∀ p (v : w793557 p), ¬ p ∣ N → One v k → w767388 C v y) ∧
  ∀ x, D.w296332 x → ∃ k, C.w231743 k x ∧ ∀ τ u, τ (C.ζ 3) = C.ζ 3 → C.w180751 τ x x u → v050344 k τ
def w382237 : Prop := ∀ (n l : ℕ) (H : w692049.w555103 n l) (μ : Fin l → ℤ) (F : Type) [Field F] (σ : F →+* F) (G c : w427199 n F)
  (s : ℤ → Finset F), (∀ i, ∀ a ∈ s i, σ a = a ∧ ∀ j, a ∈ s j → j = i) → w380013.w925180 H μ c → w380013.w697109 σ G G c →
  (∀ i j, H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ → aeval c (∏ a ∈ s (H.wt i ⬝ᵥ μ), (Polynomial.X - Polynomial.C a)) i j = 0) → w380013.w925180 H μ G
section
variable {C : D.v410370} {p : ℕ} [Fact p.Prime] (e : w380013.w579524 D C p)
def w799124 (x : w295602 D.n ℝ) (δ₀ : w427199 D.n ℚ) : Prop := w933418.w605271 e.w C x ∧ (∃ d, d.Coprime p ∧ w933418.w940399 D D d δ₀) ∧ w933418.v159054 δ₀ x = x ∧
  ∃ wt : ℂ → ℤ, (∀ z b, w933418.v083616 δ₀ *ᵥ z = b • z → ad D.L ℂ (Complex.I • v337716 x) *ᵥ z = (wt b : ℂ) • z) ∧
    ∀ b ∈ w022064 δ₀, (∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν (b - q) < ε) ∧ ∀ b' ∈ w022064 δ₀, e.v.ν (b - b') < 1 → wt b = wt b'
def w612089 (x : w295602 D.n ℝ) : Prop := ∀ x' u, C.w180751 e.v.σ x x' u → ∃ α, (∃ j, w933418.w940399 D D (p ^ j) α) ∧ w933418.v159054 α x = x' ∧
  (∀ M, 0 < M → M.Coprime p → Eqv p M α (w277309 (u M))) ∧ ∀ d β, Nat.Coprime d p → w933418.w940399 D D d β → w933418.v159054 β x' = x →
    ∀ (z : w295602 D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 → ad D.L ℂ (Complex.I • v337716 x) *ᵥ z = (k : ℂ) • z → w933418.v083616 (β * α) *ᵥ z = a • z →
      e.v.ν a = e.v.ν p ^ k
end
def w850733 : Prop := w380013.w632955 fun e _ => ∀ M, ∀ a ∈ e.𝒜 M, ∀ (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R),
  IsUnit (x (Matrix.of fun i j => a.d i (f j)).det) → (∀ j, x (f j) ∈ e.ι.range) → ∃ ξ : a.R →+* e.W, e.ι.comp ξ = x
def w790826 : Prop := w380013.w632955 fun e _ => ∀ x δ₀, w799124 e x δ₀ → w612089 e x
def w238141 : Prop := w380013.w183076 → w380013.w460388 → w850733
def w923579 : Prop := F.w249175 → F.w171972 → w234091.v132643 → w851079 → w382237 → w380013.w183076 → w380013.w460388 → w380013.w090124 → w380013.w670887 → w380013.w920562 → w380013.w366161 → w850733 → w790826
def w453838 (S : w911996) : Prop := ∀ D, Top.w976102 D → ∃ k : w559729, FiniteDimensional ℚ k ∧ ∀ 𝔱 x δ₀, w871026 D 𝔱 x → v405171 D 𝔱 δ₀ → ∃ N, 0 < N ∧
  ∀ q (w : w793557 q) u, ¬ q ∣ N → One w (k ⊔ IntermediateField.adjoin ℚ (w022064 δ₀)) → (S.C D).w180751 w.σ x x u → ∃ ψ, w036862 D 𝔱 ψ ∧
    (∀ M, 0 < M → M.Coprime q → Eqv q M ψ (w277309 (u M))) ∧ ∀ (z : w295602 D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 →
      ad D.L ℂ (Complex.I • v337716 x) *ᵥ z = (k : ℂ) • z → w933418.v083616 ψ *ᵥ z = a • z → w.ν a = w.ν q ^ k
def w357193 : Prop := w700457 → w973852 → w851079 → w101002 → w790826 → ∀ S, w380013.w007045 S → w453838 S
def w429750 : Prop := w234091.v132643 → w234091.w276988 → w700457 → w973852 → w851079 → w383877 → w101002 → w313396 → ∀ S, w453838 S → w380013.w220669 S
def w162414 : Prop := w234091.v132643 → w234091.w276988 → w973852 → w851079 → w383877 → w101002 → w250404 → w969794 → ∀ S, w453838 S → w380013.w065527 S
def w533332 : Prop := w851079 → w607806 → w180689 → w380013.w028416

variable (C : D.v410370) (l : ℕ) [Fact l.Prime]
def w878481 (y : w295602 D.n ℝ) (σ : w509195) (a : w427199 D.n ℤ_[l]) : Prop := ∃ u, C.w180751 σ y y u ∧
  ∀ (j : ℕ) i i', (l : ℤ_[l]) ^ j ∣ a i i' - u (l ^ j) i i'
variable {l} in
def w929671 {n : ℕ} {F : Type} [Field F] [Algebra ℚ_[l] F] (Q : MvPolynomial (Fin n × Fin n) F) (a : w427199 n ℤ_[l]) : Prop :=
  MvPolynomial.eval (fun i => algebraMap ℚ_[l] F (a i.1 i.2)) Q = 0
def w212039 (S : w911996) : Prop := ∀ D, Top.w976102 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∀ y k, w943200 D r₀ y → (S.C D).w231743 k y → ∃ c, 0 < c ∧
  ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [Algebra ℚ_[l] F] (Q : MvPolynomial (Fin D.n × Fin D.n) F) (E : w559729) (r : ℕ),
    FiniteDimensional ℚ E → 0 < r → (∀ p (v : w793557 p) a, ¬ p ∣ r → One v E → w878481 (S.C D) l y v.σ a → w929671 Q a) →
    ∀ σ a, v050344 k σ → w878481 (S.C D) l y σ a → w929671 Q (a ^ c)
def w961810 : Prop := w234091.v132643 → w234091.w276988 → w969626 → w851079 → w383877 → w101002 → w555942 → w035105 → ∀ S, w293723.w021439 S → w212039 S

end w581521.w851932

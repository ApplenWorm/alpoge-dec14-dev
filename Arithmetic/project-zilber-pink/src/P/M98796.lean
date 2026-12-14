import P.M42851
import P.M86607
import P.M41873
import P.M93829
import P.M58312
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w438664
open Matrix w581521.w380013 Filter Topology
open w692049 (w793557 v080436)
open W (w134706)
def w040738 : Prop := w786381 (w185926 := (w399838.Y.v836415 16)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => ∀ (P : w300491 e) b γ η j (t : w295602 D.n ℤ), w053045 P b γ → w728383 P γ η j → w234091.w776185 D P.y (w684624 t) →
  η *ᵥ w929975 p (w684624 t) = w929975 p (w684624 t) → ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔
    ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ e.C j *ᵥ a = 0
def w268244 : Prop := w786381 (w185926 := (w399838.Y.v836415 15)) (Sₜ := w399838.Y.w632472.top) fun {_ C p _} e _ => ∀ (P : w300491 e) h, w925012 P h → ∃ (i : _) (G : Fin (C.r 3) → MvPowerSeries (Fin e.s.m) e.w.V),
  Function.Injective (of fun a k => (MvPowerSeries.coeff (Finsupp.single k 1) (G a)).1).mulVec ∧
  ∀ (ev : MvPowerSeries (Fin e.s.m) e.w.V →ₐ[e.w.V] e.w.V) Q y E,
    v010796 P h (∑ k, ((p : ℂ) * (ev (.X k)).1) • Pi.single (e.s.low k).1 1) Q → w765278 3 1 Q y E →
      C.θ 3 y i ≠ 0 ∧ ∀ a, w810138.F.v343061 (C.θ 3) i y a = (ev (G a)).1
def w482295 : Prop := w786381 (w185926 := (w399838.Y.v836415 17)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => ∀ U t Λ (P : w300491 e) b γ η j, v893965 D U t P.y → w714334 U t Λ P → w053045 P b γ → w728383 P γ η j →
  η *ᵥ w929975 p (w684624 t) = w929975 p (w684624 t) → (∀ a ∈ U, η *ᵥ w929975 p a ∈ Submodule.span (w119390 p) (w929975 p '' (U : Set (w295602 D.n ℚ)))) →
  ∃ n : ℕ, 0 < n ∧ ∀ a, e.C j ^ n *ᵥ a ∈ w778375 e.tow681938 Λ → w599387 e.tow681938 Λ a
def w806429 : Prop := w843167 → w982080 → w030203 → w186554 → w314186 → w988332 → w195365 → w108165 → w273784 → w455410 → w268244 → w914429 → w758099 → w482295
def w248811 : Prop := w921096 (w185926 := (w399838.Y.v836415 3)) (Sₜ := w399838.Y.w632472.top) fun e _ => ∀ Λ b j ϱ (n : ℕ), 0 < n → (∃ k ∈ w476069.G e.H ⊤ e.W.toSubring, b = k * e.H.w857491 e.μ e.ϖ) → e.v261831 ⊤ ϱ →
  e.w036862 ϱ b → e.w036862 ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → (∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) →
  (∀ a, e.C j ^ n *ᵥ a ∈ w778375 e.tow681938 Λ → a ∈ w778375 e.tow681938 Λ) →
  (∃ k ∈ w476069.G e.H Λ e.W.toSubring, b = k * e.H.w857491 e.μ e.ϖ) ∧ ∃ w457498, e.v261831 Λ w457498 ∧ ∀ g, e.w036862 ϱ g → e.w036862 w457498 g
def w254765 : Prop := w476069.w537828 → w273784 → w470008 → w040738 → w482295 → w248811 → w408255
def w036056 : Prop := ∀ d J : ℕ, w399838.Y.w213904 ((w399838.Y.w943200 d).v873474 (w399838.Y.w943200 J)) (w399838.Y.v836415 1) w399838.Y.w943200 fun (c : ℕ) => ∀ (X : ℝ) (τ : Fin d → ℂ) (φ : MvPowerSeries (Fin d) ℂ) (P : MvPolynomial (Option (Fin d)) ℂ),
  2 ≤ X → P ≠ 0 → (P.totalDegree : ℝ) ≤ X → (∀ μ, w134706 X (P.coeff μ)) → (∀ i, w630828 X (τ i)) →
  MvPolynomial.aeval (fun o : Option _ => o.elim φ fun i => .C (τ i) + .X i) P = 0 →
  ∀ ν : _ →₀ ℕ, ν.degree ≤ J → w630828 (X ^ c) (φ.coeff ν)
def w218091 : Prop := ∀ (D : w063846) (C : D.v410370) (s : w681938) K N (g : w933418.w132440 C s.s K N) (d J : ℕ), FiniteDimensional ℚ K → w399838.Y.w213904 ((w399838.Y.w943200 C).v873474 ((w399838.Y.w943200 s).v873474 ((w399838.Y.w943200 g).v873474 ((w399838.Y.w943200 d).v873474 (w399838.Y.w943200 J))))) (w399838.Y.v836415 1) w399838.Y.w943200 fun (c : ℕ) =>
  ∀ (X : ℝ) (x : g.R →+* ℂ) (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : w295602 s.s.N (MvPowerSeries (Fin d) ℂ)), 2 ≤ X →
    (∀ a, x (g.o a) = (a : K)) → w651995 (d := d) s g x ψ W →
    (∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → w630828 X ((ψ (g.f j)).coeff ν)) → ∀ i (ν : _ →₀ ℕ), ν.degree ≤ J → w630828 (X ^ c) ((W i).coeff ν)
def w001713 : Prop := ∀ s : w681938, (∀ a : w295602 s.s.N ℂ, (∀ Z, w135607 s.H s.μ ⊤ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (ex s.H Z *ᵥ a) i = 0) → a = 0) →
  w399838.Y.w213904 (w399838.Y.w943200 s) (w399838.Y.v836415 1) w399838.Y.w943200 fun (c : ℕ) => ∀ (X : ℝ) Λ (q : w427199 s.s.N ℂ) (W Z : w295602 s.s.N (MvPowerSeries (Fin (v231836 s Λ)) ℂ)), 2 ≤ X → Lie.v298013 s.H.L q → w135607 s.H s.μ ⊤ W →
    w135607 s.H s.μ Λ Z → (∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0) →
    Function.Injective (of fun a k => MvPowerSeries.coeff (Finsupp.single k 1) (Z a)).mulVec →
    w925180 s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → w630828 X ((W i).coeff ν)) →
    (∃ L : w427199 s.s.N ℂ, (∀ i j, w630828 (X ^ c) (L i j)) ∧ ∀ a, w599387 s Λ (q *ᵥ a) ↔ L *ᵥ a = 0) ∧
      (Λ = ⊤ → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → w630828 X ((Z i).coeff ν)) → ∀ i j, w630828 (X ^ c) (q i j))
def w034340 (S : w911996) : Prop := ∀ D (g : w837581 D (S.C D)), Top.w976102 D → w926680.v782114 D → w399838.Y.w213904 ((w399838.w814828.w859874 S D).v873474 ((w399838.Y.w943200 D).v873474 (w399838.Y.w943200 g))) (w399838.Y.v836415 3) w399838.Y.w943200 fun (c : ℕ) => ∀ a ∈ g.𝒢, ∀ x y E k η U t (B : ℕ), a.w662836 x y E →
  (S.C D).w231743 k y → (S.C D).v489348 k y η → v893965 D U t y → D.v699124 U B → (∀ i, |t i| ≤ B) → ∃ L : Fin 2 → w427199 g.s.N ℂ,
    (∀ l i j, w630828 ((Module.finrank ℚ k + η + B + 2) ^ c) (L l i j)) ∧ ∀ z, z ∈ E.mulVec '' w341874 D U t y ↔ ∀ l, L l *ᵥ z = 0
def w576935 : Prop := ∀ S, w209888.w582333 S → w209888.w772020 → w359152 → w314186 → w988332 → w144233 → w470008 → w036056 → w476440 → w218091 → w001713 → w034340 S
def w277987 : Prop := ∀ s : w681938, w399838.Y.w213904 (w399838.Y.w943200 s) (w399838.Y.v836415 1) w399838.Y.w943200 fun (c : ℕ) => w399838.Y.w213904 (w399838.Y.w943200 s) (w399838.Y.v836415 1) w399838.Y.w943200 fun (r : ℕ) => ∀ (k : H.w870640) (X : ℝ) (L : Fin 2 → w427199 s.s.N ℂ) Λ, ∀ q ∈ w476069.G s.H ⊤ (⊤ : Subring ℂ), FiniteDimensional ℚ k →
  2 ≤ X → (∀ l i j, w630828 X (L l i j)) → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) →
  w925180 s.H s.μ q → (∀ z, q *ᵥ z ∈ w778375 s Λ ↔ ∀ l, L l *ᵥ z = 0) → ∃ (k' : H.w870640) (b : Fin r → ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ (∀ i, b i ∈ k' ∧ w630828 ((Module.finrank ℚ k + X) ^ c) (b i)) ∧
    ∃ q' ∈ w476069.G s.H ⊤ (Subring.closure (Set.range b)), w925180 s.H s.μ q' ∧ ∀ z, q' *ᵥ z ∈ w778375 s Λ ↔ ∀ l, L l *ᵥ z = 0
def w865747 : Prop := ∀ n : ℕ, w399838.Y.w213904 (w399838.Y.w943200 n) (w399838.Y.v836415 1) w399838.Y.w943200 fun (c : ℕ) => ∀ (k : H.w870640) (X : ℝ) (b : Fin n → ℂ), FiniteDimensional ℚ k → 2 ≤ X → (∀ i, b i ∈ k ∧ w630828 X (b i)) →
  ∃ (r : ℕ) (_ : NumberField (IntermediateField.adjoin ℚ (Set.range b))), 0 < r ∧ Real.log r ≤ (Module.finrank ℚ k + X) ^ c ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr (IntermediateField.adjoin ℚ (Set.range b)) → q ∣ r) ∧
    ∀ p (v : w793557 p), ¬ p ∣ r → (∀ i, v.ν (b i) ≤ 1) ∧ ((∀ i, v.σ (b i) = b i) →
      ∀ a ∈ IntermediateField.adjoin ℚ (Set.range b), ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε)
def w111059 : Prop := ∀ S, w399838.w814828.w408907 → w476069.w537828 → w460388 → w181655 → w010274 → w380013.w450873 → w030203 → w507043 → w224932 → w144233 → w673791 S → w034340 S → w277987 → w865747 → w233547 S
end w581521.w438664

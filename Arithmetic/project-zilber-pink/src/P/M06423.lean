import P.M50531
import P.M91580

set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open Matrix Complex
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open Metric Filter Topology

def w283547 {n : ℕ} (v : w295602 n ℤ) : w295602 n ℝ := w729349 (w684624 v)
def w047011 : Prop := ∀ n, ∃ c : ℕ, ∀ (B : ℕ) (R : Set (w295602 n ℤ)), (∀ r ∈ R, ∀ i, |r i| ≤ B) → ∃ v : Fin n → w295602 n ℤ,
  (∀ j, (∀ i, |v j i| ≤ (B + 2) ^ c) ∧ ∀ r ∈ R, r ⬝ᵥ v j = 0) ∧ (∀ x : w295602 n ℝ, (∀ r ∈ R, w283547 r ⬝ᵥ x = 0) →
    x ∈ Submodule.span ℝ (Set.range fun j => w283547 (v j))) ∧ ∀ K : w427199 n ℤ, (∀ i j, |K i j| ≤ B) → Kᵀ = K →
    (∀ x, (∀ r ∈ R, r ⬝ᵥ x = 0) → (∀ j, x ⬝ᵥ K *ᵥ v j = 0) → x = 0) → ∃ N : ℕ, 0 < N ∧ N ≤ (B + 2) ^ c ∧
      ∀ a : w295602 n ℤ, ∃ b, (∀ r ∈ R, r ⬝ᵥ b = 0) ∧ ∀ j, (N • a - b) ⬝ᵥ K *ᵥ v j = 0
def w288750 : Prop := w741866 fun c D => ∀ x ∈ D.X, ∀ v, c * v974390 D x v ≤ 1 → ∃ x' ∈ D.X, v974390 D x x' ≤ c * v974390 D x v ∧
  (∀ y ∈ D.X, ad D.L ℝ v *ᵥ y = 0 ↔ y = x') ∧ ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ x' *ᵥ w = 0
def w867210 : Prop := w181703 → w264673 → w047011 → w288750 → w797037
def w879594 : Prop := w181703 → w264673 → w008321

def w915701 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c₀ : ℕ, ∀ C : ℕ, ∃ e : Fin c₀ → ℕ, ∀ (τ : ℝ) (l : ι → ℝ), 0 < τ →
  ∃ (s : Fin c₀) (a : ι → ℤ) (φ : ι → ℝ), 0 < e s ∧ (∀ i, |l i - φ i| ≤ e s * τ) ∧ ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
    (∑ i, m i * a i = 0 → ∑ i, m i * φ i = 0) ∧ (0 < ∑ i, m i * a i → C * e s * τ ≤ ∑ i, m i * φ i)
def w696482 {n : ℕ} (P : w473129 n) (a : Fin n → ℤ) (b : ℤ) : w508236 n := Submodule.span ℚ ((fun i => w684624 (P.1ᵀ i)) '' {i | b ≤ a i})
structure w421579 (D : w063846) (T C : ℕ) (y y₁ h : w295602 D.n ℝ) : Prop where
  pt : 2 ≤ T ∧ w739545 D T y₁ ∧ h ∈ D.pp y₁ ∧ y = NormedSpace.exp (ad D.L ℝ h) *ᵥ y₁
  w392085 : ∃ (P : w473129 D.n) (a : Fin D.n → ℤ) (ψ : ℤ → ℝ), N.w560912 D (w696482 P a) ∧ (∀ i, w770535 D y₁ (w283547 (P.1ᵀ i)) ≤ T ∧
    ad D.L ℝ h *ᵥ w283547 (P.1ᵀ i) - ψ (a i) • w283547 (P.1ᵀ i) ∈ w398963 (w696482 P a (a i + 1))) ∧ ψ 0 = 0 ∧
    ∀ b ∈ insert 0 (Set.range a), ∀ c ∈ insert 0 (Set.range a), c < b → C * Real.log T ≤ ψ b - ψ c
def w905967 : Prop := ∀ n, ∃ c₀ : ℕ, ∀ C : ℕ, w139441 fun c D X => D.n ≤ n → ∃ 𝒯 : Finset ℕ, 𝒯.card ≤ c₀ ∧ ∀ y ∈ D.X, ∃ T ∈ 𝒯,
  X + 2 ≤ T ∧ T ≤ (X + 2) ^ c ∧ ∃ y₁ h, w421579 D T C y y₁ h
def w179232 : Prop := w181703 → w915701 → w905967
def w827736 : Prop := w741866 fun c D => ∀ T C y y₁ h t, c ≤ C → w421579 D T C y y₁ h → w379299 D (w093127 t) → w921278 T t → w039537 t y = y → w039537 t h = h
def w767859 : Prop := w741866 fun c D => ∀ T C y y₁ h s τ κ, 0 < C → w421579 D T C y y₁ h → Lie.w387038 D.L y₁ h (s := s) τ κ →
  (∀ j, C * Real.log T ≤ τ j) ∧ (∀ μ : ℝ, ∃ S : Set (w295602 D.n ℤ), (∀ v ∈ S, w770535 D y₁ (w283547 v) ≤ T ^ c) ∧
    ⨆ ν ≥ μ, Module.End.eigenspace (ad D.L ℝ (∑ j, κ j)).mulVecLin ν = Submodule.span ℝ (w283547 '' S)) ∧
  (∃ b : D.w498032, w964983.w653137 b y₁ (∑ j, κ j) ∧ ∀ j, w770535 D y₁ (w283547 (b.N j)) ≤ T ^ c) ∧ ∀ t, 0 < s → w379299 D (w093127 t) → t * t = 1 → w921278 T t →
    w039537 t y₁ = y₁ → w039537 t h = h → ∃ (a : D.w498032) (j : Fin a.m), w039537 t (w283547 (a.N j)) = w283547 (a.N j) ∧ T ^ C * w770535 D y (w283547 (a.N j)) ≤ T ^ c
def w476761 : Prop := w181703 → w047011 → w767859
def w182721 : Prop := w905967 → w827736 → w767859 → w769829
def w920719 : Prop := w181703 → w879153 → w905967 → w329354
def w335350 : Prop := w139441 fun c D X => ∀ B l y, D.v463352 D l → w921278 B l → y ∈ w409063 D (w093127 l) → ∃ y₁ ∈ w409063 D (w093127 l),
  w739545 D ((X + B + 2) ^ c) y₁ ∧ ∀ Z, w739545 D Z y → v974390 D y₁ y ≤ (X + B + Z + 2) ^ c
def w819412 : Prop := w181703 → w905967 → w827736 → w335350

def w751264 : Prop := ∀ (F : ℂ → ℂ) (s p M : ℝ), 0 < s → 0 < p → DifferentiableOn ℂ F {z | -2 * s < z.im} →
  (∀ z, -2 * s < z.im → F (z + p) = F z) → (∀ z : ℂ, z.im = -s → ‖F z‖ ≤ M) → Tendsto F (comap im atTop) (𝓝 0) →
    ‖F 0‖ ≤ M * Real.exp (-(2 * Real.pi * s / p))
def w568767 : Prop := w741866 fun c D => ∀ (a : D.w498032) (j : Fin a.m) (s : ℝ), ∀ y ∈ D.X, 0 < s → c * s ^ 2 * w770535 D y (w283547 (a.N j)) ≤ 1 →
  ∃ (β : ℂ → w295602 D.n ℝ) (p : ℝ → ℝ), Tendsto p atTop atTop ∧ 1 / 2 ≤ p (-s) ∧
    (∀ f, D.w750543 f → DifferentiableOn ℂ (fun z => f (β z)) {z | -2 * s < z.im}) ∧ ∀ z : ℂ, -2 * s < z.im →
      D.w062698 (a.w366591 (Pi.single j z)) y (β z) ∧ v376252 D (β z) * ‖D.w825404 (D.e2 (a.w366591 (Pi.single j z))) y‖ ^ 2 = p z.im * v376252 D y
def w979048 : Prop := w738794 → w181703 → w786125 → w568767
def w636012 : Prop := w975152 → w905967 → w827736 → w767859 → w751264 → w568767 → w024916

def w883935 : Prop := w741866 fun c D => ∀ T y y₁ h M, w421579 D T c y y₁ h → 3 ∣ M → T ^ c ≤ M → ∃ E, D.w387038 M c E ∧
  1 ≤ w225675 D c E y * √(w687699 D y y₁ ^ c) ∧ ∀ Z x, w739545 D Z x → w225675 D c E x ≤ (T + Z) ^ c ^ 2
def w380648 : Prop := ∀ (D : w063846) y h s τ κ (m : ℕ) (W : Submodule ℝ ((Fin m → Fin D.n) → ℝ)) (χ : ℝ), y ∈ D.X →
  Lie.w387038 D.L y h (s := s) τ κ → (∀ w ∈ W, w964983.G.w387857 (Fin m) (ad D.L ℝ h) *ᵥ w = χ • w ∧ ∀ (ν : ℝ) x, 0 ≤ ν →
    ad D.L ℝ (∑ j, κ j) *ᵥ x = ν • x → w964983.G.w387857 (Fin m) (ad D.L ℝ x) *ᵥ w ∈ W) → ∃ V ≥ W,
    (∀ γ ∈ D.w499190 3, ∀ v ∈ V, w964983.G.w687699 (Fin m) (w093127 (w277309 γ)) *ᵥ v ∈ V) ∧ ∀ v ∈ V, v ⬝ᵥ w964983.G.w687699 (Fin m) (D.w569409 y) *ᵥ v ≤
      Real.exp (2 * χ) * (v ⬝ᵥ w964983.G.w687699 (Fin m) (D.w569409 (NormedSpace.exp (ad D.L ℝ h) *ᵥ y)) *ᵥ v)
def w741165 : Prop := v508713 → w355281 → w380648
def w942323 : Prop := w738794 → w181703 → w879153 → w047011 → w767859 → w380648 → w883935
def w944365 : Prop := ∀ (D : w063846) (T M k : ℕ) f, 0 < M → D.w387038 M k f → ∃ C : ℝ, ∀ y y₁ h, w421579 D T 1 y y₁ h →
  w225675 D k f y * √(w687699 D y y₁ ^ k) ≤ C
def w450513 : Prop := ∀ (r : ℕ) (G : Type) [Fintype G] (A : G → w427199 r ℂ), (∀ g, (A g).det ≠ 0) → ∃ (s : Finset (w295602 r ℂ)) (C : ℝ),
  ∀ x : w295602 r ℂ, ‖x‖ ^ Fintype.card G ≤ C * ∑ b ∈ s, ‖∏ g, b ⬝ᵥ A g *ᵥ x‖
def w218074 : Prop := w181703 → w905967 → w883935 → w944365 → w450513 → w412839

def w265480 {e : ℕ} (Ω : Set (Fin e → ℂ)) (a : ℕ) (f : (Fin e → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ f Ω ∧ ∃ C : ℝ, ∀ z ∈ Ω, ‖f z‖ * infDist z Ωᶜ ^ a ≤ C
def w177841 : Prop := ∀ e (Ω : Set (Fin e → ℂ)) a f, IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω → 0 ∈ Ω → 0 < a → w265480 Ω a f →
  ∃ g : Fin e → _, (∀ j, w265480 Ω a (g j)) ∧ ∀ z ∈ Ω, f z = f 0 + ∑ j, z j * g j z
def w714418 : Prop := ∀ e (Ω : Set (Fin e → ℂ)) a m μ (l : Fin m → (Fin e → ℂ) → ℂ), IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω →
  0 ∈ Ω → 0 < a → (∀ i, w265480 Ω a (l i)) → (∀ j, ∃ b : Fin m → (Fin e → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧
    ∀ᶠ z in 𝓝 0, z j ^ μ = ∑ i, b i z * l i z) → ∃ G, w265480 Ω (m * a) G ∧ G 0 ≠ 0 ∧ ∀ z ∈ Ω, z ≠ 0 → (∀ i, l i z = 0) → G z = 0
def w722179 : Prop := w177841 → w714418
def w153551 : Prop := w741866 fun c D => (∀ M k f, 0 < M → D.w387038 M k f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (c * k)) ∧
  ∀ β, w053045 D β → ∃ C : ℝ, ∀ y ∈ D.X, ∀ z : Fin (v426578 D) → ℂ, D.co D.y₀ y = ∑ i, z i • β i → 0 < v426578 D →
    let d := infDist z {w | ∑ i, w i • β i ∉ D.co D.y₀ '' D.X}
    (1 + ‖y‖) * d ≤ C ∧ 1 ≤ C * (1 + ‖y‖) * d
def w633249 : Prop := w741866 fun c D => ∀ M a k h (C : ℝ), 0 < M → 3 ∣ M → D.w750543 h → (∀ y ∈ D.X, ‖h y‖ ≤ C * (1 + ‖y‖) ^ a) →
  c * (a + 1) ≤ k → D.w387038 M k (v568754.w488423 D (D.w499190 M) k h) ∧ w488775 D k (v568754.w488423 D (D.w499190 M) k h) ∧ ∀ y ∈ D.X, ∀ v, D.pm D.y₀ *ᵥ v = v →
    HasSum (fun γ : D.w499190 M => v592540 D v (w964983.v276258 D γ.1 k h) y) (v592540 D v (v568754.w488423 D (D.w499190 M) k h) y)
def w509530 : Prop := w738794 → w181703 → w484133 → w633249
def w757318 : Prop := w006228 → w714418 → w153551 → w633249 → w078078

def w162434 : Prop := ∀ (D : w063846) (a : D.w498032) (j : Fin a.m), v699051 D → w524132 D → ∀ φ : w427199 D.n ℚ →ₗ[ℚ] ℚ, φ 1 < 0 → ∀ m : ℚ,
  ∃ γ ∈ D.w499190 3, ∃ ε ∈ w137743 D, φ ε < m ∧ ∀ ω ∈ w137743 D, w277309 γ *ᵥ ω *ᵥ w684624 (a.N j) = (ε * ω) *ᵥ w684624 (a.N j)
def w182054 : Prop := w476069.w334230 → w175548 → w162434
def w979720 : Prop := ∀ (D : w063846) (a : D.w498032) (j : Fin a.m) k φ (m : ℕ), v699051 D → w524132 D → D.w750543 φ → v568754.w403676 D (D.w499190 3) k φ →
  let c := fun (r : ℤ) x => ∫ t in (0 : ℝ)..1, w810138.ex (-(r * t)) * φ (NormedSpace.exp (ad D.L ℝ ((6 * t) • w283547 (a.N j))) *ᵥ x) /
    w917840 D (NormedSpace.exp (ad D.L ℝ ((6 * t) • w283547 (a.N j)))) x ^ k
  (∀ r < -(m : ℤ), ∀ x ∈ D.X, c r x = 0) → ∀ r < 0, ∀ x ∈ D.X, c r x = 0
def w681770 : Prop := w975152 → w175548 → w162434 → w979720
def w616826 : Prop := w979720 → w558388
def w584338 : Prop := ∀ D₀ D ι D' ι' N X N' X', v699051 D₀ → v699051 D → v699051 D' → w748115 D₀ D ι N X → w748115 D₀ D' ι' N' X' → D.n = D'.n →
  ∃ g, w945785 D D' g ∧ g * w343542 ι = w343542 ι' ∧ ∀ ω ∈ w137743 D, ∃ ω' ∈ Submodule.span ℝ (w093127 '' w137743 D'), g * w093127 ω = ω' * g
def w683901 : Prop := ∀ D₀, v699051 D₀ → ∀ n, ∃ c : ℕ, ∀ D ι X k j (f : Fin j → w295602 D.n ℝ → ℂ), v699051 D → D.n ≤ n → w748115 D₀ D ι X X →
  (∀ i, D.w387038 3 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ^ 2 ≤ (X + 2) ^ c * (k + 1) ^ (2 * v426578 D + 1)
def w530621 : Prop := w975152 → w738794 → v508713 → w181703 → w786125 → w584338 → w335350 → w024916 → w278384 → w642604 → w008321 → w683901
def w766569 : Prop := ∀ (D : w063846) M w r (z : w295602 D.n ℝ → Fin r → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.w387038 M w (z · i)) →
  (∀ k f, D.w387038 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) → Dense {A : Matrix (Fin (v426578 D + 1)) (Fin r) ℂ |
    v658437 D.X (fun x => A *ᵥ z x) ∧ ∀ Γ Y k f, w816164 D Γ Y → w380327 D Γ 1 (w * k) f → Int D.X Set.univ k f fun x => A *ᵥ z x}
def w475120 : Prop := w006228 → w412839 → w766569 → w078078 → w683901 → E.v019152 → w711017
def w487890 : Prop := ∀ (D : w063846) M w r (z : w295602 D.n ℝ → Fin r → ℂ) β J, 0 < M → 3 ∣ M → (∀ i, D.w387038 M w (z · i)) → w053045 D β →
  D.w387038 M (w * (v426578 D + 1) + 1) (v778588 D β fun x => z x ∘ J) ∧ w488775 D (w * (v426578 D + 1) + 1) (v778588 D β fun x => z x ∘ J) ∧
    ∀ C : ℝ, 0 < w → (∀ k f, D.w387038 M (w * k) f → ∃ C' : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C' * ‖z y‖ ^ k) → ∃ K ⊆ D.X, IsCompact K ∧
      ∀ y ∈ D.X \ w059429 (D.w499190 M) K, C ≤ ‖z y‖ * √(v376252 D y ^ w)
def w427251 : Prop := w412839 → w766569 → w078078 → w558388 → w711017 → w487890 → w303248

end w581521.w926680

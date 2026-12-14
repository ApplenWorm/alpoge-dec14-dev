import P.M06423
import P.M89270
import P.M44838
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open Matrix Complex
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open Metric Filter Topology
def w017897 : Prop := ∀ n, w399838.w930260.w213904 (w399838.w930260.w943200 n) (w399838.w930260.v836415 8) w399838.w930260.w943200 fun (c : ℕ) => ∀ (B : ℕ) (R : Set (w295602 n ℤ)), (∀ r ∈ R, ∀ i, |r i| ≤ B) → ∃ v : Fin n → w295602 n ℤ,
  (∀ j, (∀ i, |v j i| ≤ (B + 2) ^ c) ∧ ∀ r ∈ R, r ⬝ᵥ v j = 0) ∧ (∀ x : w295602 n ℝ, (∀ r ∈ R, w283547 r ⬝ᵥ x = 0) →
    x ∈ Submodule.span ℝ (Set.range fun j => w283547 (v j))) ∧ ∀ K : w427199 n ℤ, (∀ i j, |K i j| ≤ B) → Kᵀ = K →
    (∀ x, (∀ r ∈ R, r ⬝ᵥ x = 0) → (∀ j, x ⬝ᵥ K *ᵥ v j = 0) → x = 0) → ∃ N : ℕ, 0 < N ∧ N ≤ (B + 2) ^ c ∧
      ∀ a : w295602 n ℤ, ∃ b, (∀ r ∈ R, r ⬝ᵥ b = 0) ∧ ∀ j, (N • a - b) ⬝ᵥ K *ᵥ v j = 0
theorem w017897.w570199 : w017897  → w047011  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w017897.coe : Coe (w017897 ) (w047011 ) := ⟨w017897.w570199⟩
def w003085 : Prop := w961785 (w185926 := (w399838.w930260.v836415 8)) (Sₜ := w399838.w930260.w632472.top) fun c D => ∀ x ∈ D.X, ∀ v, c * v974390 D x v ≤ 1 → ∃ x' ∈ D.X, v974390 D x x' ≤ c * v974390 D x v ∧
  (∀ y ∈ D.X, ad D.L ℝ v *ᵥ y = 0 ↔ y = x') ∧ ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ x' *ᵥ w = 0
theorem w003085.w570199 : w003085  → w288750  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w003085.coe : Coe (w003085 ) (w288750 ) := ⟨w003085.w570199⟩
def w240647 : Prop := w386569 → w349292 → w017897 → w003085 → w190459
def w335450 : Prop := w386569 → w349292 → w537372
def w752216 : Prop := ∀ (ι : Type) [Fintype ι], w399838.w930260.w213904 (w399838.w930260.w943200 (Fintype.card ι)) (w399838.w930260.v836415 8) w399838.w930260.w943200 fun (c₀ : ℕ) => ∀ C : ℕ, w399838.w930260.w213904 ((w399838.w930260.w943200 (Fintype.card ι)).v873474 (w399838.w930260.w943200 C)) (w399838.w930260.v836415 8) w399838.w930260.w943200 fun (e : Fin c₀ → ℕ) => ∀ (τ : ℝ) (l : ι → ℝ), 0 < τ →
  ∃ (s : Fin c₀) (a : ι → ℤ) (φ : ι → ℝ), 0 < e s ∧ (∀ i, |l i - φ i| ≤ e s * τ) ∧ ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
    (∑ i, m i * a i = 0 → ∑ i, m i * φ i = 0) ∧ (0 < ∑ i, m i * a i → C * e s * τ ≤ ∑ i, m i * φ i)
theorem w752216.w570199 : w752216  → w915701  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w752216.coe : Coe (w752216 ) (w915701 ) := ⟨w752216.w570199⟩
def w444407 : Prop := ∀ n, w399838.w930260.w213904 (w399838.w930260.w943200 n) (w399838.w930260.v836415 24) w399838.w930260.w943200 fun (c₀ : ℕ) => ∀ C : ℕ, w278842 (w185926 := (w399838.w930260.v836415 24)) (Sₜ := (w399838.w930260.w943200 n).v873474 (w399838.w930260.w943200 C)) fun c D X => D.n ≤ n → ∃ 𝒯 : Finset ℕ, 𝒯.card ≤ c₀ ∧ ∀ y ∈ D.X, ∃ T ∈ 𝒯,
  X + 2 ≤ T ∧ T ≤ (X + 2) ^ c ∧ ∃ y₁ h, w421579 D T C y y₁ h
theorem w444407.w570199 : w444407  → w905967  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w444407.coe : Coe (w444407 ) (w905967 ) := ⟨w444407.w570199⟩
def w815268 : Prop := w386569 → w752216 → w444407
def w415280 : Prop := w961785 (w185926 := (w399838.w930260.v836415 8)) (Sₜ := w399838.w930260.w632472.top) fun c D => ∀ T C y y₁ h t, c ≤ C → w421579 D T C y y₁ h → w379299 D (w093127 t) → w921278 T t → w039537 t y = y → w039537 t h = h
theorem w415280.w570199 : w415280  → w827736  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w415280.coe : Coe (w415280 ) (w827736 ) := ⟨w415280.w570199⟩
def w660183 : Prop := w961785 (w185926 := (w399838.w930260.v836415 8)) (Sₜ := w399838.w930260.w632472.top) fun c D => ∀ T C y y₁ h s τ κ, 0 < C → w421579 D T C y y₁ h → Lie.w387038 D.L y₁ h (s := s) τ κ →
  (∀ j, C * Real.log T ≤ τ j) ∧ (∀ μ : ℝ, ∃ S : Set (w295602 D.n ℤ), (∀ v ∈ S, w770535 D y₁ (w283547 v) ≤ T ^ c) ∧
    ⨆ ν ≥ μ, Module.End.eigenspace (ad D.L ℝ (∑ j, κ j)).mulVecLin ν = Submodule.span ℝ (w283547 '' S)) ∧
  (∃ b : D.w498032, w964983.w653137 b y₁ (∑ j, κ j) ∧ ∀ j, w770535 D y₁ (w283547 (b.N j)) ≤ T ^ c) ∧ ∀ t, 0 < s → w379299 D (w093127 t) → t * t = 1 → w921278 T t →
    w039537 t y₁ = y₁ → w039537 t h = h → ∃ (a : D.w498032) (j : Fin a.m), w039537 t (w283547 (a.N j)) = w283547 (a.N j) ∧ T ^ C * w770535 D y (w283547 (a.N j)) ≤ T ^ c
theorem w660183.w570199 : w660183  → w767859  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w660183.coe : Coe (w660183 ) (w767859 ) := ⟨w660183.w570199⟩
def w325972 : Prop := w278842 (w185926 := (w399838.w930260.v836415 32)) (Sₜ := w399838.w930260.w632472.top) fun c D X => ∀ B l y, D.v463352 D l → w921278 B l → y ∈ w409063 D (w093127 l) → ∃ y₁ ∈ w409063 D (w093127 l),
  w739545 D ((X + B + 2) ^ c) y₁ ∧ ∀ Z, w739545 D Z y → v974390 D y₁ y ≤ (X + B + Z + 2) ^ c
theorem w325972.w570199 : w325972  → w335350  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w325972.coe : Coe (w325972 ) (w335350 ) := ⟨w325972.w570199⟩
def w301979 : Prop := w386569 → w444407 → w415280 → w325972
def w104656 : Prop := w961785 (w185926 := (w399838.w930260.v836415 8)) (Sₜ := w399838.w930260.w632472.top) fun c D => ∀ (a : D.w498032) (j : Fin a.m) (s : ℝ), ∀ y ∈ D.X, 0 < s → c * s ^ 2 * w770535 D y (w283547 (a.N j)) ≤ 1 →
  ∃ (β : ℂ → w295602 D.n ℝ) (p : ℝ → ℝ), Tendsto p atTop atTop ∧ 1 / 2 ≤ p (-s) ∧
    (∀ f, D.w750543 f → DifferentiableOn ℂ (fun z => f (β z)) {z | -2 * s < z.im}) ∧ ∀ z : ℂ, -2 * s < z.im →
      D.w062698 (a.w366591 (Pi.single j z)) y (β z) ∧ v376252 D (β z) * ‖D.w825404 (D.e2 (a.w366591 (Pi.single j z))) y‖ ^ 2 = p z.im * v376252 D y
theorem w104656.w570199 : w104656  → w568767  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w104656.coe : Coe (w104656 ) (w568767 ) := ⟨w104656.w570199⟩
def w049892 : Prop := w975152 → w444407 → w415280 → w660183 → w751264 → w104656 → w731156
def w400219 : Prop := w961785 (w185926 := (w399838.w930260.v836415 8)) (Sₜ := w399838.w930260.w632472.top) fun c D => ∀ M a k h (C : ℝ), 0 < M → 3 ∣ M → D.w750543 h → (∀ y ∈ D.X, ‖h y‖ ≤ C * (1 + ‖y‖) ^ a) →
  c * (a + 1) ≤ k → D.w387038 M k (v568754.w488423 D (D.w499190 M) k h) ∧ w488775 D k (v568754.w488423 D (D.w499190 M) k h) ∧ ∀ y ∈ D.X, ∀ v, D.pm D.y₀ *ᵥ v = v →
    HasSum (fun γ : D.w499190 M => v592540 D v (w964983.v276258 D γ.1 k h) y) (v592540 D v (v568754.w488423 D (D.w499190 M) k h) y)
theorem w400219.w570199 : w400219  → w633249  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w400219.coe : Coe (w400219 ) (w633249 ) := ⟨w400219.w570199⟩
def w010761 : Prop := ∀ D₀, v699051 D₀ → ∀ n, w399838.w930260.w213904 ((w399838.w930260.w943200 D₀).v873474 (w399838.w930260.w943200 n)) (w399838.w930260.v836415 40) w399838.w930260.w943200 fun (c : ℕ) => ∀ D ι X k j (f : Fin j → w295602 D.n ℝ → ℂ), v699051 D → D.n ≤ n → w748115 D₀ D ι X X →
  (∀ i, D.w387038 3 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ^ 2 ≤ (X + 2) ^ c * (k + 1) ^ (2 * v426578 D + 1)
theorem w010761.w570199 : w010761  → w683901  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w010761.coe : Coe (w010761 ) (w683901 ) := ⟨w010761.w570199⟩
def w119009 : Prop := w975152 → w738794 → v508713 → w386569 → w289018 → w584338 → w325972 → w731156 → w278384 → w294860 → w537372 → w010761
end w581521.w926680

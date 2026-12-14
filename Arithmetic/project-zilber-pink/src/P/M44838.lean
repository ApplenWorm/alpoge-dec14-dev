import P.M35830
import P.M89270
import P.M34262
import P.M20282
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
open MeasureTheory Metric
section
variable (D : w063846)
end
def w961785 (w185926 : ℕ) (Sₜ : w399838.w930260.w632472) (P : ℕ → w063846 → Prop) : Prop := ∀ n, w399838.w930260.w213904 ((w399838.w930260.w943200 n).v873474 (Sₜ)) w185926 w399838.w930260.w943200 fun (c : ℕ) => 0 < c ∧ ∀ D : w063846, D.n ≤ n → P c D
def w386569 : Prop := w961785 (w185926 := (w399838.w930260.v836415 8)) (Sₜ := w399838.w930260.w632472.top) fun c D => ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < w687699 D x y ∧ w687699 D x y * (1 + v974390 D y x / c) ≤ 1 ∧
  1 ≤ w687699 D x y * (1 + v974390 D y x) ^ c ∧ (∀ v, w770535 D x v ≤ (1 + √(v974390 D y x)) ^ c * w770535 D y v) ∧
  (∀ T : ℝ, (∀ v, w770535 D x v ≤ T * w770535 D y v) → 0 ≤ T → v974390 D y x ≤ c * (1 + T)) ∧
  ‖star (D.co y x) ⬝ᵥ (D.w569409 y).map ofReal *ᵥ D.co y x‖ ≤ c * min 1 (v974390 D y x) ∧ w770535 D y y ≤ c ∧
  ∀ v w, w770535 D y (ad D.L ℝ v *ᵥ w) ≤ w770535 D y v * w770535 D y w ∧ (v ⬝ᵥ w825663 D.L ℝ *ᵥ w) ^ 2 ≤ w770535 D y v * w770535 D y w
theorem w386569.w570199 : w386569  → w181703  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w386569.coe : Coe (w386569 ) (w181703 ) := ⟨w386569.w570199⟩
def w289018 : Prop := w961785 (w185926 := (w399838.w930260.v836415 8)) (Sₜ := w399838.w930260.w632472.top) fun c D => ∀ t y, v601406 D t y → ∃ d ≤ v426578 D, (t = 1 → d = v426578 D) ∧ ∃ β χ, w151962 c D t y (d := d) β χ
theorem w289018.w570199 : w289018  → w786125  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w289018.coe : Coe (w289018 ) (w786125 ) := ⟨w289018.w570199⟩
def w574838 : Prop := w738794 → w386569 → w289018 → w753326
def w995911 : Prop := w961785 (w185926 := (w399838.w930260.v836415 16)) (Sₜ := w399838.w930260.w632472.top) fun c D => ∀ (δ R : ℝ) (k : ℕ) (s : Finset (w295602 D.n ℝ)), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 → 0 ≤ R → c ≤ k →
  (∀ y ∈ s, y ∈ D.X ∧ R ≤ v974390 D x y ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ v974390 D y y') →
    ∑ y ∈ s, √(w687699 D x y ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
theorem w995911.w570199 : w995911  → w484133  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w995911.coe : Coe (w995911 ) (w484133 ) := ⟨w995911.w570199⟩
def w142868 : Prop := w738794 → w386569 → w879153 → w995911
def w349292 : Prop := w278842 (w185926 := (w399838.w930260.v836415 8)) (Sₜ := w399838.w930260.w632472.top) fun c D X => ∀ (M Z : ℕ) y, w739545 D Z y → (∃ P : w473129 D.n, ∀ i, w770535 D y (w729349 (w684624 (P.1ᵀ i))) ≤ (X + Z + 2) ^ c) ∧
  ∀ γ ∈ D.w499190 M, γ ≠ 1 → 3 ∣ M → 1 ≤ (X + Z + 2) ^ c * v974390 D y (v089970 γ y) ∧ M ≤ (X + Z + 2) ^ c * (1 + v974390 D y (v089970 γ y)) ^ c
theorem w349292.w570199 : w349292  → w264673  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w349292.coe : Coe (w349292 ) (w264673 ) := ⟨w349292.w570199⟩
def w531133 : Prop := w738794 → w386569 → w995911 → w349292 → w294860
def w536955 : Prop := w278842 (w185926 := (w399838.w930260.v836415 8)) (Sₜ := w399838.w930260.w632472.top) fun c D X => IsField (Algebra.adjoin ℚ (w137743 D)) ∧ ∃ S : Set (w427199 D.n ℤ),
  (Submodule.span ℚ (w692049.w277309 '' S) : Set (w427199 D.n ℚ)) = w137743 D ∧ ∀ ω ∈ S, ∀ y ∈ D.X, ∀ v,
    w770535 D y (ω.map Int.cast *ᵥ v) ≤ (X + 2) ^ c * w770535 D y v
theorem w536955.w570199 : w536955  → w175548  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w536955.coe : Coe (w536955 ) (w175548 ) := ⟨w536955.w570199⟩
end w581521.w926680

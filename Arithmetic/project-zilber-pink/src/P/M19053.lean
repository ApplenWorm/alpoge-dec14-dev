import P.M37232
import P.M33608
import P.M58527
set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology Metric
open w299695 (E w524132)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure w387038 (G R : ℕ) : Prop where
  w641148 : w524132 R
  lin : 2 * G + 1 ≤ R
  sq : (G + G) * (G + G) ≤ R
theorem w387038.up {G R : ℕ} (h : w387038 G R) (k : ℕ) : w387038 G (E k R) := ⟨h.w641148.E k, w299695.w718892 k h.lin, w299695.w718892 k h.sq⟩
theorem w387038.mono {G G' R : ℕ} (h : w387038 G R) (e : G' ≤ G) : w387038 G' R :=
  ⟨h.w641148, by have := h.lin; omega, le_trans (by gcongr) h.sq⟩
theorem w387038.v153197 {g r R : ℕ} (h : w387038 (g + r) R) : g ≤ R := by have := h.lin; omega
theorem w387038.r {g r R : ℕ} (h : w387038 (g + r) R) : r ≤ R := by have := h.lin; omega
theorem w387038.s {G R : ℕ} (h : w387038 G R) : G ≤ R := by have := h.lin; omega
theorem w387038.c {G R a b : ℕ} (h : w387038 G R) (ha : a ≤ G + G) (hb : b ≤ G + G) : a * b ≤ R := (Nat.mul_le_mul ha hb).trans h.sq
theorem w732858 {a b c R : ℕ} (h : c ≤ E a (E b R)) : c ≤ E (a + b) R := w299695.w579519 a b R ▸ h

def w568317 : Prop := ∀ g R₀ : ℕ, w524132 R₀ → g ≤ R₀ → ∃ c : ℝ, c⁻¹ ≤ E 1 R₀ ∧ 0 < c ∧
  ∀ τ ∈ w499241 g, ∃ γ : w467740 g, v354052 c (v089970 γ.1 τ)
def w561806 : Prop := ∀ (κ : Type) [Fintype κ], ∀ R₀ : ℕ, w524132 R₀ → Fintype.card κ ≤ R₀ → ∃ e : ℕ, e ≤ E 10 R₀ ∧
  ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def w162501 : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, w524132 R₀ → g ≤ R₀ → r ≤ R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 25 R₀ ∧
  ∀ (𝔩 : Lie (g + r)) T N, w869835 c T → w496948 𝔩 T → w117227 𝔩 N →
  ∃ (q : ℕ) (v₀ : w772616 g r ℤ) (s₀ : w599178 r ℤ) (w431854 : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    w773707 (v453658 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) w431854 𝔩 ∧ v599993 g r ∈ w431854.normalizer ∧
    (w668408 𝔩 T → v599993 g r ∈ w431854) ∧ w591806 (v918797 w431854).toSubmodule ((N + 2) ^ e) ∧ w591806 (v527400 w431854) ((N + 2) ^ e) ∧
    w591806 (v638756 w431854) ((N + 2) ^ e)
namespace w642562
section
open w810138.w527224
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302)
def w778705 : Prop := ∀ R₀ : ℕ, w524132 R₀ → ∃ c : ℕ, c ≤ E 3 R₀ ∧
  ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (X : ℝ) (h : MvPolynomial (Option d) ℤ)
  (S : Set (w052118 G (Option d) e)) (Γ : Subgroup (w467740 G)) (f : w541248 G → w541248 G') (π : Γ →* w467740 G'), 2 ≤ X → v074912 X h →
  MvPolynomial.X none ∣ h → w925139 (w965520 h) S Γ → IsConnected S → w080832 X S Γ → w726812 S Γ f π (Real.exp (X ^ c)) →
  ∃ s y n β w443008 T, ∃ (A : Set Γ) (b o : Option d → ℂ) (σ : ℂ → v996760 G e) (a : w901829 G') (k : ℕ),
    w898273 (w965520 h) S Γ X s y n β w443008 T ∧ (∀ u ∈ v017302, ‖w617739 s y u‖ ≤ Real.exp (X ^ c)) ∧ X ≤ X ^ c ∧
    a.v014755 ∧ a.c = 0 ∧ Real.exp (-X ^ c) ≤ a.R ∧ (∀ t, a.β t = f (σ t).1) ∧
    (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ Real.exp (X ^ c)) ∧
    (∀ m Q : ℕ, 0 < Q → m ≤ Q → w022443 (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)) ∧
    Submonoid.closure A = ⊤ ∧ (k : ℝ) ≤ X ^ c ∧ (∀ γ ∈ A, w175802 v393366 k a (a.map (w177209 (π γ)))) ∧
    ∀ i (G'' : ℕ) (F : w541248 G' → w541248 G''), AnalyticOnNhd ℂ F (w624951 G') → Set.MapsTo F (w624951 G') (w624951 G'') →
      Eqv (Real.exp (X ^ c)) (sym (F (a.β 0))) (sym (F (f (β i I).1)))
end
namespace w641763
open w810138.w468798 (w541248 sym w624951 w177209 w990159 w154094 w919917)
open w810138.w527224 (w488775 w901829 w175802 v393366 w889322 v968609 Eqv w419497)
def w007145 : Prop := ∀ g r, ∀ R₀ : ℕ, w387038 (g + r) R₀ → ∃ c : ℕ, c ≤ E 1 R₀ ∧
  ∀ (lam : ℝ), ∀ w ∈ w624951 (g + r), w905812 lam w ∈ w982834 g r ∧
  (∀ γ : w467740 (g + r), w419489 γ → w905812 lam (w177209 γ w) = v089970 γ.1 (w905812 lam w)) ∧
  ∀ B : ℝ, 2 ≤ B → |lam| ≤ B → w488775 B (w990159 w) → w488775 (B ^ c) (w905812 lam w) ∧ w101995 (B ^ c) (w905812 lam w)
def w232782 : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, w387038 (g + r) R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 4 R₀ ∧
  ∀ T ∈ w982834 g r, ∀ (γ : w467740 (g + r)) (B : ℝ), 2 ≤ B → w101995 B T → w419489 γ →
  w869835 c (v089970 γ.1 T) → w488775 (B ^ e) γ.1 ∧ w488775 (B ^ e) γ⁻¹.1
def w420713 : Prop := ∀ g r, ∀ R₀ : ℕ, w387038 (g + r) R₀ → ∃ e : ℕ, e ≤ E 1 R₀ ∧
  (∀ N q v₀ s₀ 𝔥 B L (𝔮 : Lie (g + r)), w420888 N q v₀ s₀ 𝔥 B L 𝔮 →
    w591806 𝔮.toSubmodule ((N + 2) ^ e)) ∧ ∀ (N : ℕ) (γ : w467740 (g + r)) (𝔮 w271382 : Lie (g + r)), w488775 N γ.1 → w488775 N γ⁻¹.1 →
    w810138.w773707 (v886128 γ.1) 𝔮 w271382 → w591806 w271382.toSubmodule N → w591806 𝔮.toSubmodule ((N + 2) ^ e)
def w928044 : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∀ R₀ : ℕ, w524132 R₀ → Fintype.card m * Fintype.card n ≤ R₀ → ∃ e : ℕ, e ≤ E 11 R₀ ∧
  ∀ N : ℕ,
  (∃ 𝒰 : Finset (Submodule ℚ (Matrix m n ℚ)), 𝒰.card ≤ (N + 2) ^ e ∧ ∀ U, w591806 U N → U ∈ 𝒰) ∧
  ∀ (U : Submodule ℚ (Matrix m n ℚ)) x, w591806 U N → x ∉ U → ∃ l : Matrix m n ℤ, w488775 ((N + 2) ^ e) l ∧ v780494 l x ≠ 0 ∧
    ∀ y ∈ U, v780494 l y = 0
def w312246 : Prop := ∀ g r, ∀ R₀ : ℕ, w387038 (g + r) R₀ → ∃ e : ℕ, e ≤ E 2 R₀ ∧
  ∀ (𝔥 : Lie g) (B : Submodule ℚ (w228282.w772616 g r ℚ)) τ (X : ℝ), 2 ≤ X → w810138.w668408 𝔥 τ →
  w488775 X (w040329 τ) → (∀ A ∈ 𝔥, ∀ v ∈ B, A * v ∈ B) → ∃ P : Fin r → Fin r → v460876 g ℚ, (∀ x, v644959 P x ∈ B) ∧ (∀ x ∈ B, v644959 P x = x) ∧
    ∀ j k, w488775 (X ^ e) (P j k) ∧ ∀ A ∈ 𝔥, A * P j k = P j k * A
def w833472 : Prop := ∀ g r, ∀ R₀ : ℕ, w387038 (g + r) R₀ → ∃ c : ℕ, c ≤ E 14 R₀ ∧
  ∀ (Γ : Type) [Group Γ] (ρ : Γ →* w467740 (g + r)) (π : Γ →* w467740 g) (𝒯 : Set (Bool → w300491 g))
  (A : Set Γ) (B ε : ℝ) (N : ℕ) (𝔥 : Lie g) 𝔮 T₀, w889322 (fun _ => π) 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → (N : ℝ) ≤ B →
  w810138.w527224.w681938 π A B → w591806 𝔥.toSubmodule N → (∀ T, w228282.w668408 𝔮 T → w810138.w668408 𝔥 (v918804 T)) → w228282.w668408 𝔮 T₀ → (fun _ => v918804 T₀) ∈ 𝒯 →
  w529457 B T₀ → (∀ γ, v918804 (v089970 (ρ γ).1 T₀) = v089970 (π γ).1 (v918804 T₀)) → (∀ γ, v968609 A c γ → w929671 𝔮 B ε (v089970 (ρ γ).1 T₀)) → 0 ≤ ε →
  ε * B ^ c ≤ 1 → ∀ τ ∈ 𝒯, w810138.w668408 𝔥 (τ false)
def w155141 : Prop := ∀ g r, ∀ R₀ : ℕ, w387038 (g + r) R₀ → ∃ c : ℕ, c ≤ E 12 R₀ ∧
  ∀ (B ε : ℝ) (N q : ℕ) v₀ s₀ 𝔥 U L (𝔮 : Lie (g + r)) T₀ (γ : w467740 (g + r)), 2 ≤ B → (N : ℝ) ≤ B →
  w420888 N q v₀ s₀ 𝔥 U L 𝔮 → w228282.w668408 𝔮 T₀ → w419489 γ → w929671 𝔮 B ε (v089970 γ.1 T₀) → w810138.w668408 𝔥 (v918804 (v089970 γ.1 T₀)) →
  (∀ x : v460876 g ℚ, (∀ A ∈ 𝔥, A * x = x * A) → v886128 (w769232 γ.1) * x = x * v886128 (w769232 γ.1)) → 0 ≤ ε → ε * B ^ c ≤ 1 →
    w228282.w668408 𝔮 (v089970 γ.1 T₀)
def w837830 : Prop := ∀ g r c₀, ∀ R₀ : ℕ, w387038 (g + r) R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ E 29 R₀ ∧
  ∀ (Γ : Type) [Group Γ] (ρ : Γ →* w467740 (g + r)) π 𝒯 A a (lam Y Z : ℝ) (δ : w467740 (g + r)),
  w431217 c₀ ρ π 𝒯 A a lam Y → w419489 δ → w488775 (Real.exp Y) (w990159 (w177209 δ (a.β 0))) → Y ≤ Z → ∃ (𝔮 : Lie (g + r)) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧ w905812 lam (a.β t) ∈ 𝒯 ∧
      w902915 ⊥ (v089970 δ.1 (w905812 lam (a.β t))) = 𝔮 ∧ ∃ (N N' : ℕ) (γ : w467740 (g + r)), (N : ℝ) ≤ Z ^ c ∧ (N' : ℝ) ≤ Real.exp (Z ^ c) ∧
        w117227 (w902915 ⊥ (w905812 lam (a.β t))) N ∧ w591806 𝔮.toSubmodule N' ∧ w419489 γ ∧ w488775 N' γ.1 ∧ w488775 N' γ⁻¹.1 ∧
        ∃ q v₀ s₀ 𝔥 U L, w420888 N' q v₀ s₀ 𝔥 U L (w902915 ⊥ (v089970 γ.1 (v089970 δ.1 (w905812 lam (a.β t)))))
def w825537 : Prop := ∀ g r c₀, ∀ R₀ : ℕ, w387038 (g + r) R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ E 30 R₀ ∧
  ∀ (Γ : Type) [Group Γ] (ρ : Γ →* w467740 (g + r)) π 𝒯 A a (lam Y : ℝ) (δ : w467740 (g + r)),
  w431217 c₀ ρ π 𝒯 A a lam Y → w419489 δ → w488775 (Real.exp Y) (w990159 (w177209 δ (a.β 0))) → ∃ T ∈ 𝒯, ∃ N N' : ℕ, (N : ℝ) ≤ Y ^ c ∧
    (N' : ℝ) ≤ Real.exp (Y ^ c) ∧ w117227 (w902915 ⊥ T) N ∧ w591806 (w902915 ⊥ (v089970 δ.1 T)).toSubmodule N' ∧ ∀ P ∈ 𝒯, w228282.w668408 (w902915 ⊥ T) P
end w641763
end w642562
end w228282

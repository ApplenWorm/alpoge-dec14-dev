import P.M00384
set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex Filter Topology Metric w810138 w810138.w527224
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302)
open MvPolynomial (eval)

section
variable {G G' : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure w726812 (S : Set (w052118 G d e)) (Γ : Subgroup (w467740 G)) (f : w541248 G → w541248 G') (π : Γ →* w467740 G') (R : ℝ) : Prop where
  w464246 : AnalyticOnNhd ℂ f Set.univ
  mem : ∀ p ∈ S, ‖p.1‖ ≤ R → f p.2.1 ∈ w624951 G'
  w163620 : ∀ γ : Γ, ∀ p ∈ S, f (w177209 γ.1 p.2.1) = w177209 (π γ) (f p.2.1)
structure w898273 (h : MvPolynomial (Option d) ℂ) (S : Set (w052118 G (Option d) e)) (Γ : Subgroup (w467740 G)) (X s : ℝ)
    (y : d → ℂ) (n : ℕ) (β : Fin n → ℂ → v996760 G e) (w443008 : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < s
  ne : ∀ u ∈ v017302, eval (w617739 s y u) h ≠ 0
  card : (n : ℝ) ≤ X
  w059037 : ∀ i, v782116 S s y (β i)
  all : ∀ β', v782116 S s y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ v017302, β' u = w468274 γ (β i u)
  w668957 : ∀ u ∈ v017302, ∀ q, (w617739 s y u, q) ∈ S → ∃ β', v782116 S s y β' ∧ β' u = q
  w443008 : ∀ i, 0 < w443008 i ∧ (w443008 i : ℝ) ≤ X ∧ ∀ u ∈ v017302, β i (u + w443008 i) = w468274 (T i).1 (β i u)
end
def w544818 : Prop := ∃ c : ℕ, ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (X : ℝ) (h : MvPolynomial (Option d) ℤ)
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
end w228282.w642562

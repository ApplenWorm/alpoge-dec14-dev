import P.M71329
import P.M56581
import P.M42851
import P.M67818

set_option autoImplicit false
noncomputable section
namespace w399838.w814828
open Matrix w581521 w581521.w380013 w581521.w438664
open w581521.w692049 (w793557)

def w413139 (R : ℕ) {D : w063846} {C : D.v410370} (g : w837581 D C) : Prop := w224615 D R ∧ C.r 3 ≤ R ∧ v721114 g.s.L R ∧ v721114 g.H₀.L R ∧
  (∀ i j, w123946 R (g.P₀ i j)) ∧ g.N₀ ≤ R ∧ ∀ a ∈ g.𝒢, w399838.C.w294455 R a
variable (F : ℕ → ℕ)
def w007045 (S : w911996) : Prop := ∀ D R, w224615 D R → Top.w976102 D → ∃ (g : w837581 D (S.C D)) (ζ : ℂ), w413139 (F R) g ∧ w123946 (F R) ζ ∧
  ∀ (p : ℕ) [Fact p.Prime] (v : w793557 p), F R < p → w293723.w686899 v → v.σ ζ = ζ → ∃ e : w579524 D (S.C D) p, e.v = v ∧ e.tow837581 = g
def w275361 : Prop := ∀ (σ τ : Type) [Fintype σ] [Fintype τ] R (x : σ → ℂ) (z : τ → ℂ) (X : ℝ), w524132 R → Fintype.card σ ≤ R → 2 ≤ X →
  (∀ i, w630828 X (x i)) → w816339 ℂ R x z → ∀ i, w630828 (X ^ A 1 R) (z i)
def w312445 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] R (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℚ)), w524132 R → Fintype.card κ ≤ R →
  Fintype.card κ' ≤ R → (∀ f ∈ 𝓡, v071449 R f) → ∀ (x : κ → ℂ) (k : H.w870640) (X : ℝ), FiniteDimensional ℚ k → 2 ≤ X →
  (∀ i, x i ∈ k ∧ w630828 X (x i)) → (∃ z : κ' → ℂ, ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0) →
  ∃ (z : κ' → ℂ) (k' : H.w870640), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ A 3 R * Module.finrank ℚ k ∧
    (∀ i, z i ∈ k' ∧ w630828 (X ^ A 3 R) (z i)) ∧ ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0
def w714109 (Q : ∀ {D : w063846} {C : D.v410370} (s : w681938) {K N}, w933418.w132440 C s.s K N → ℕ → Prop) : Prop :=
  ∀ (D : w063846) (C : D.v410370) (s : w681938) K N (g : w933418.w132440 C s.s K N) R, FiniteDimensional ℚ K → w524132 R → C.r 3 ≤ R → v721114 s.s.L R → Q s g R
def w188430 : Prop := w714109 fun _ _ _ g R => ∀ n (υ : Fin n → g.R), w399838.C.w495851 R υ → (∀ l, w399838.C.w901829 R υ (g.f l)) →
  ∀ x : g.R →+* ℂ, w816339 ℂ (A 4 R) (x ∘ g.f) (x ∘ υ)
def w802107 : Prop := w714109 fun {_ C} _ _ _ g R => ∀ ζ : ℂ, w399838.C.w294455 R g → w123946 R ζ → ∃ n ≤ R, ∃ r : Fin n → g.R,
  (∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S) ∧ ∀ x y E k η, g.w662836 x y E → C.w231743 k y → C.v489348 k y η →
    ∃ k' : H.w870640, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ A 5 R * Module.finrank ℚ k ∧
      ∀ i : Option _, i.elim ζ (x ∘ r) ∈ k' ∧ w630828 (A 5 R * (η + 1)) (i.elim ζ (x ∘ r))
def w018287 : Prop := w714109 fun s K _ g R => ∀ d J, w399838.C.w294455 R g → d ≤ R → J ≤ R →
  ∀ (X : ℝ) (x : g.R →+* ℂ) (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : w295602 s.s.N (MvPowerSeries (Fin d) ℂ)), 2 ≤ X →
    (∀ a, x (g.o a) = (a : K)) → w651995 (d := d) s g x ψ W →
    (∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → w630828 X ((ψ (g.f j)).coeff ν)) → ∀ i (ν : _ →₀ ℕ), ν.degree ≤ J → w630828 (X ^ A 7 R) ((W i).coeff ν)
def w482878 : Prop := ∀ (D : w063846) (C : D.v410370) (g : w837581 D C) R, w413139 R g → ∀ (q : ℕ) [Fact q.Prime], F R < q → ∀ a b : (w427199 D.n ℚ_[q])ˣ,
  (∀ x ∈ ({a, b} : Set _), x.1.map (algebraMap _ (PadicAlgCl q)) ∈ w581521.w380013.B.U D.L (PadicAlgCl q)) → (a * b * a⁻¹ * b⁻¹).1 ∈ w581521.w380013.B.U D.L ℚ_[q]

end w399838.w814828

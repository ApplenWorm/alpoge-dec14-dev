module
public import P.M95141

@[expose] public section

namespace w387988

open w351061 Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def w165740 : Prop :=
  ∀ (r : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), w868674 W L f →
    w682200 (W.baseChange ℚ).LFunction G → v732368 f G θ → ∀ Ω : ℝ,
      (Ω = w822358 (W.map (Int.castRingHom ℝ)) ∨ ∃ ω ∈ L.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) →
        ‖iteratedDeriv r G 1‖ ≤
          C * (M : ℝ) ^ (θ + δ) * w019674 (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω

def w898468 : Prop :=
  w224247 → w679609 → w200503 → w516861 → w023566 → w165740

def w505879 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2), w868674 W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ w486777 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        w822249 (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C * (M : ℝ) ^ (1 + δ) * w019674 (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)

def w593627 : Prop :=
  w224247 → w679609 → w369737 → w712928 → w680558 →
    w735541 → w505879

open scoped Classical in
def w427401 : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, w663271 (W.baseChange ℚ) (Q i) ≤ C * v292456 (W.baseChange ℚ) P

def w053273 : Prop :=
  w246043 → w200687 → w905640 → w247894 → w427401

open scoped Classical in
def w242239 : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 → 1 ≤ w263570 W ∧
    (∀ P : W.toAffine.Point, Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop
      (nhds (w663271 W P))) ∧
    ∀ x y h, (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point).naiveHeight =
      log (max |(x.num : ℝ)| x.den)

def w472746 : Prop :=
  ∀ (W : WeierstrassCurve ℝ) (L : PeriodPair) (Ω : ℝ), w266749 (W.map Complex.ofRealHom) L →
    (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) →
      w822358 W = if 0 < W.Δ then 2 * |Ω| else |Ω|

def w050769 : Prop := w513139 → w390926 → w472746

open scoped Classical in
def w367707 : Prop :=
  ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, 1 ≤ C ∧ ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ B : ℝ), w868674 W L f →
    w682200 (W.baseChange ℚ).LFunction G → v732368 f G θ →
    B = C * (w445573 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) →
      (∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (w263570 (W.baseChange ℚ) : ℝ) ^ 2 ≤
          B * w822358 (W.map (Int.castRingHom ℝ)) * v292456 (W.baseChange ℚ) P) ∧
      (G 1 ≠ 0 → ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) ∧
        ∀ s : ℚ, G 1 = s * Ω → ∀ n : ℕ, n ≠ 0 →
          (∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p s) → (n : ℝ) ≤ B)

def w623160 : Prop :=
  w224247 → w679609 → w160331 → w665571 → w369737 → w123443 →
    w422894 → w200503 → w903032 → w246043 → w438369 → w247297 →
      w367707

def w949342 : Prop := w705132 → w367707 ∧ w427401

end w387988

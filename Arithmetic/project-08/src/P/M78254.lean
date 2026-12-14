module

public import P.M92196

@[expose] public section

namespace w387988

open Real Filter Topology WeierstrassCurve

noncomputable def w027482 (L : PeriodPair) : ℂ := L.g₂ ^ 3 - 27 * L.g₃ ^ 2

def w823782 : Prop :=
  ∀ L : PeriodPair, w027482 L ≠ 0 ∧
    ∀ z ∉ L.lattice, (L.derivWeierstrassP z = 0 ↔ 2 * z ∈ L.lattice)

def w838067 : Prop := w513139 → w823782

def w231072 : Prop :=
  ∀ L : PeriodPair, ∀ z ∉ L.lattice, HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z ∧
    HasDerivAt L.derivWeierstrassP (6 * L.weierstrassP z ^ 2 - L.g₂ / 2) z

def w228062 : Prop :=
  ∀ L : PeriodPair, Tendsto (fun z => z ^ 2 * L.weierstrassP z) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun z => z ^ 3 * L.derivWeierstrassP z) (𝓝[≠] 0) (𝓝 (-2))

noncomputable def w492619 (L : PeriodPair) (z w : ℂ) : ℂ :=
  (L.derivWeierstrassP z - L.derivWeierstrassP w) / (L.weierstrassP z - L.weierstrassP w)

def w223270 : Prop :=
  ∀ (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice →
    L.weierstrassP z ≠ L.weierstrassP w →
      L.weierstrassP (z + w) = w492619 L z w ^ 2 / 4 - L.weierstrassP z - L.weierstrassP w

def w296698 : Prop :=
  w513139 → w231072 → w228062 → w223270

def w064552 : Prop :=
  ∀ (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice →
    L.weierstrassP z ≠ L.weierstrassP w → L.derivWeierstrassP (z + w) =
      -(L.derivWeierstrassP z + w492619 L z w * (L.weierstrassP (z + w) - L.weierstrassP z))

def w353104 : Prop := w231072 → w223270 → w064552

noncomputable def w204964 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.weierstrassP z - W.b₂ / 12

noncomputable def w342006 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  (L.derivWeierstrassP z - W.a₁ * w204964 W L z - W.a₃) / 2

def w680432 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), w266749 W L →
    (∀ z ∉ L.lattice, W.toAffine.Nonsingular (w204964 W L z) (w342006 W L z)) ∧
    ∀ x y : ℂ, W.toAffine.Equation x y → ∃ z ∉ L.lattice, w204964 W L z = x ∧ w342006 W L z = y

def w692097 : Prop := w513139 → w823782 → w680432

def w315376 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice →
    L.weierstrassP z ≠ L.weierstrassP w →
      w204964 W L (z + w) = W.toAffine.addX (w204964 W L z) (w204964 W L w)
        (W.toAffine.slope (w204964 W L z) (w204964 W L w) (w342006 W L z) (w342006 W L w)) ∧
      w342006 W L (z + w) = W.toAffine.addY (w204964 W L z) (w204964 W L w) (w342006 W L z)
        (W.toAffine.slope (w204964 W L z) (w204964 W L w) (w342006 W L z) (w342006 W L w))

def w996680 : Prop := w223270 → w064552 → w315376

def w352365 : Prop :=
  w513139 → w680432 → w315376 → w113605

def w601331 : Prop :=
  ∀ (L : PeriodPair) (f g : ℂ → ℂ), Meromorphic f → Meromorphic g →
    (∀ l ∈ L.lattice, ∀ z, f (z + l) = f z) → (∀ l ∈ L.lattice, ∀ z, g (z + l) = g z) →
    (∀ z, meromorphicOrderAt g z ≠ ⊤) → (∀ z, meromorphicOrderAt g z ≤ meromorphicOrderAt f z) →
      ∃ c : ℂ, ∀ z, f =ᶠ[𝓝[≠] z] fun u => c * g u

def w397761 : Prop :=
  ∀ (L : PeriodPair) (z : ℂ),
    (z ∈ L.lattice → meromorphicOrderAt L.derivWeierstrassP z = ((-3 : ℤ) : WithTop ℤ)) ∧
    (z ∉ L.lattice → 2 * z ∈ L.lattice → meromorphicOrderAt L.derivWeierstrassP z = 1) ∧
    (2 * z ∉ L.lattice → meromorphicOrderAt L.derivWeierstrassP z = 0)

def w244602 : Prop := w823782 → w231072 → w397761

def w464293 (L L' : PeriodPair) (s : Finset ℂ) : Prop :=
  L.lattice ≤ L'.lattice ∧ (∀ t ∈ s, t ∈ L'.lattice ∧ t ∉ L.lattice) ∧
    (∀ t ∈ s, ∀ t' ∈ s, t - t' ∈ L.lattice → t = t') ∧
    ∀ z ∈ L'.lattice, z ∈ L.lattice ∨ ∃ t ∈ s, z - t ∈ L.lattice

def w017783 : Prop :=
  ∀ (L L' : PeriodPair) (s : Finset ℂ), w464293 L L' s →
    ∀ x ∈ L'.lattice, ((s.card : ℂ) + 1) * x ∈ L.lattice

def w116697 : Prop :=
  ∀ (L L' : PeriodPair) (s : Finset ℂ), w464293 L L' s → Even s.card → ∀ z ∉ L'.lattice,
    L.derivWeierstrassP z * ∏ t ∈ s, L.derivWeierstrassP (z + t) =
      (∏ t ∈ s, L.derivWeierstrassP t) * L'.derivWeierstrassP z

def w384314 : Prop :=
  w601331 → w397761 → w228062 → w017783 → w116697

def w625776 : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), 2 * a ∈ L.lattice → 2 * b ∈ L.lattice → a ∉ L.lattice →
    b ∉ L.lattice → a + b ∉ L.lattice → ∀ z : ℂ, 2 * z ∉ L.lattice →
      L.derivWeierstrassP z * L.derivWeierstrassP (z + a) * L.derivWeierstrassP (z + b) *
        L.derivWeierstrassP (z + (a + b)) = w027482 L

def w194878 : Prop :=
  w513139 → w823782 → w231072 → w228062 → w601331 →
    w397761 → w625776

def w209190 : Prop :=
  w017783 → w116697 → w625776 → w281037

def w682071 : Prop :=
  ∀ (L : PeriodPair) (p : ℕ) (t : ℂ), p.Prime → t ∉ L.lattice → (p : ℂ) * t ∈ L.lattice →
    ∃ L' : PeriodPair, ∀ z, z ∈ L'.lattice ↔ ∃ k : ℤ, z - k * t ∈ L.lattice

def w879678 : Prop :=
  ∀ (L : PeriodPair) (c : ℂ), c ≠ 0 → ∃ L' : PeriodPair, (∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice) ∧
    w027482 L' = c ^ 12 * w027482 L

def w593398 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair) (p : ℕ) (T : W.toAffine.Point), W.Δ ≠ 0 →
    w266749 W L → p.Prime → 3 ≤ p → addOrderOf T = p →
      ∃ L' : PeriodPair, (∀ ω ∈ L'.lattice, (p : ℂ) * ω ∈ L.lattice) ∧
        w027482 L' * w546650 W p T = W.Δ

def w396873 : Prop := w113605 → w281037 → w682071 → w593398

def w413518 : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℂ) (p : ℕ) (T : W.toAffine.Point), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    addOrderOf T = p → 1 ≤ C * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖w546650 W p T‖

def w247524 : Prop :=
  w778656 → w593398 → w158679 → w023566 → w413518

def w452490 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    ∃ s : Finset W.toAffine.Point, (∀ T, T ∈ s ↔ addOrderOf T = p) ∧ s.card = p ^ 2 - 1 ∧
      (p : ℂ) ^ 12 * ∏ T ∈ s, w526547 W (T.xRep 0) ^ 2 = W.Δ ^ (p ^ 2 - 1)

def w687223 : Prop :=
  w778656 → w113605 → w281037 → w879678 → w452490

def w669465 : Prop := w413518 → w452490 → w596839

end w387988

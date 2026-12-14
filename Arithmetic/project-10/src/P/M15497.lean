module
public import P.M26446
public import P.M95141

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def w506560 (a : ℕ → ℤ) (M : ℕ) : Prop := ∃ f : CuspForm (Gamma0 M) 2, w669086 f a

def w821610 (a : ℕ → ℤ) (M : ℕ) : Prop :=
  1 ≤ M ∧ w506560 a M ∧ ∀ p : ℕ, p.Prime → p ∣ M → ¬ w506560 a (M / p)

def w721539 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (M : ℕ), W.Δ ≠ 0 → w352087 W a → w821610 a M →
    M ∣ 2 ^ 12 * 3 ^ 3 * w445573 W

def w656397 : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 → ∃ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M ∧
    w669086 f W.LFunction ∧ w917580 f

def w573841 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W →
    ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), w868674 W L f ∧
      w445573 W ∣ M ∧ M ∣ 2 ^ 12 * 3 ^ 3 * w445573 W ∧ 1 ≤ c ∧
      w486777 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
      w822249 (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
      (D : ℝ) ≤ C * (w445573 W : ℝ) ^ (2 + δ)

open scoped Classical in
def w860395 : Prop :=
  ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (G : ℂ → ℂ) (θ : ℝ), W.Δ ≠ 0 →
    w588313 W → w682200 (W.baseChange ℚ).LFunction G →
    (θ = 1 / 4 ∨ θ = 0 ∧ ∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (w263570 (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C * (w445573 W : ℝ) ^ (1 / 2 + θ + δ) * w822358 (W.map (Int.castRingHom ℝ)) *
          v292456 (W.baseChange ℚ) P

def w943151 : Prop := w705132 → w656397 → w573841 ∧ w860395

def w161966 : Prop :=
  ∀ (M N : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → 1 ≤ N → w669086 f a →
    (∀ γ ∈ Gamma0 N, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f) → w506560 a N

def w900583 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → w669086 f a → a 1 ≠ 0 →
    w917580 f → w821610 a M

def w504446 : Prop :=
  ∀ N p : ℕ, p.Prime → Gamma0 (p * N) ⊔ Subgroup.zpowers (w851535 N) = Gamma0 N

def w310249 : Prop :=
  ∀ (a : ℕ → ℤ) (M p : ℕ) (e : ℤ), p.Prime → w821610 a M →
    (∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) → ¬ p ∣ M

def w071217 : Prop := w161966 → w504446 → w944073 → w310249

def w189580 : Prop :=
  ∀ (a : ℕ → ℤ) (M p : ℕ) (e : ℤ), p.Prime → w821610 a M → e ≠ 0 → (∀ n, a (p * n) = e * a n) →
    ¬ p ^ 2 ∣ M

def w050653 : Prop := w161966 → w504446 → w189580

noncomputable def w817407 (a : ℕ → ℤ) (h : ℕ) (x : ZMod h) (τ : ℍ) : ℂ :=
  ∑' n : ℕ, if (n : ZMod h) = x then (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n else 0

def w166763 : Prop :=
  ∀ (a : ℕ → ℤ) (M h : ℕ) (x : ZMod h), 1 ≤ M → h ^ 2 ∣ M → w506560 a M →
    ∃ g : CuspForm (Gamma1 M) 2, (g : ℍ → ℂ) = w817407 a h x

noncomputable def w142257 (a : ℕ → ℤ) (M h : ℕ) [NeZero h] (t : ZMod h) : ℍ → ℂ :=
  ∑ x : (ZMod h)ˣ, ∑ k : ZMod h, ((h : ℂ)⁻¹ * ZMod.stdAddChar (-(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k))) •
    w817407 a h x ∣[(2 : ℤ)] (w851535 (M / h) ^ k.val)

def w847448 : Prop :=
  ∀ (a : ℕ → ℤ) (M h : ℕ) [NeZero h], 1 ≤ M → h ^ 3 ∣ M → w506560 a M →
    (∀ (x : ZMod h) (k n : ℕ), (n : ZMod h) ≠ x →
      (qExpansion 1 (w817407 a h x ∣[(2 : ℤ)] (w851535 (M / h) ^ k))).coeff n = 0) ∧
    ∀ t : ZMod h, ∃ g : CuspForm (Gamma0 M) 2, (g : ℍ → ℂ) = w142257 a M h t

def w706377 : Prop := w166763 → w847448

def w800992 : Prop :=
  ∀ (a : ℕ → ℤ) (M h l : ℕ) [NeZero h] (e : ℤ) (t : ZMod h), 1 ≤ M → h ^ 3 ∣ M → w506560 a M →
    l.Prime → ¬ l ∣ h → (∀ n, a (l * n) = e * a n - if l ∣ n ∧ ¬ l ∣ M then l * a (n / l) else 0) →
      ∀ n, (qExpansion 1 (w142257 a M h t)).coeff (l * n) =
        e * (qExpansion 1 (w142257 a M h t)).coeff n -
          if l ∣ n ∧ ¬ l ∣ M then l * (qExpansion 1 (w142257 a M h t)).coeff (n / l) else 0

def w246371 : Prop := w847448 → w800992

def w475546 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (M p α : ℕ) [NeZero (p ^ α)], W.Δ ≠ 0 → w352087 W a →
    w821610 a M → p.Prime → 1 ≤ α → (p ^ α) ^ 3 ∣ M → ∃ t : (ZMod (p ^ α))ˣ,
      w817407 a (p ^ α) 1 ∣[(2 : ℤ)] w851535 (M / p ^ α) =
        ZMod.stdAddChar (t : ZMod (p ^ α)) • w817407 a (p ^ α) 1

def w967382 : Prop :=
  w847448 → w800992 → w310249 → w189580 → w881401 → w161966 →
    w504446 → w475546

def w338548 : Prop :=
  ∀ (M : ℕ) (g : ModularForm (Gamma1 M) 4), 5 ≤ M → ∃ (A B : MvPolynomial (Fin 3) ℂ) (k : ℕ),
    A.IsWeightedHomogeneous ![4, 6, 4] k ∧ B.IsWeightedHomogeneous ![4, 6, 4] (k + 4) ∧
    (∃ τ : ℍ, MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, w202921 M τ] A ≠ 0) ∧
    ∀ τ : ℍ, MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, w202921 M τ] A * g τ =
      MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, w202921 M τ] B

def w412514 : Prop := w383321 → w338548

def w178529 : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (M h : ℕ) [NeZero h], h ∣ M → 2 < M / h → ∃ (b : ℕ → ℤ) (r : ℕ → ZMod h → ℚ),
    (∀ τ : ℍ, HasSum (fun n : ℕ => (b n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (κ * w202921 M τ)) ∧
    ∀ i : ℕ, i.Coprime h → ∀ τ : ℍ, HasSum (fun n : ℕ => (∑ d : ZMod h, (r n (i * d) : ℂ) *
      ZMod.stdAddChar d) * Function.Periodic.qParam h τ ^ n)
        (κ * (w202921 M ∣[(4 : ℤ)] (w851535 (M / h) ^ i)) τ)

def w754281 : Prop :=
  ∀ (M h : ℕ) [NeZero h] (g : CuspForm (Gamma1 M) 2) (b : ℕ → ℤ) (t : ZMod h), h ∣ M → 4 < M / h →
    g ≠ 0 → (∀ n, (qExpansion 1 g).coeff n = b n) →
    (g : ℍ → ℂ) ∣[(2 : ℤ)] w851535 (M / h) = ZMod.stdAddChar t • (g : ℍ → ℂ) →
      ∀ u : (ZMod h)ˣ, 2 * t * ((u : ZMod h) ^ 2 - 1) = 0

def w119954 : Prop := w338548 → w178529 → w754281

def w384297 : Prop :=
  w160331 → w310249 → w189580 → w166763 → w475546 → w754281 →
    w721539

def w027296 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (M p α : ℕ) [NeZero (p ^ α)] (f : CuspForm (Gamma0 M) 2),
    W.Δ ≠ 0 → w352087 W a → w821610 a M → w669086 f a → p.Prime → 1 ≤ α →
    (p ^ α) ^ 3 ∣ M → ∃ t : (ZMod (p ^ α))ˣ, w142257 a M (p ^ α) t = f ∧
      ∀ t' : ZMod (p ^ α), t' ≠ t → w142257 a M (p ^ α) t' = 0

def w477419 : Prop :=
  w847448 → w800992 → w310249 → w189580 → w881401 → w161966 →
    w504446 → w027296

def w066162 : Prop :=
  ∀ (a : ℕ → ℤ) (M h c : ℕ) [NeZero h] (f : CuspForm (Gamma0 M) 2) (L : PeriodPair) (t : ZMod h),
    1 ≤ M → h ^ 3 ∣ M → 1 ≤ c → w669086 f a → a 1 ≠ 0 → w486777 (Gamma0 M) a c L →
    w142257 a M h t = f → ∀ u : (ZMod h)ˣ, w142257 a M h ((u : ZMod h) ^ 2 * t) ≠ 0

def w545648 : Prop := w179665 → w066162

def w393808 : Prop :=
  w160331 → w310249 → w189580 → w778656 → w369737 → w027296 → w066162 →
    w721539

def w790860 : Prop :=
  w778656 → w224247 → w900583 → w665571 → w721539 →
    w516861 → w247297 → w217310 → w916614 → w656397 →
      w573841 ∧ w860395

end w387988

module
public import P.M56327
public import P.M18188
public import P.M21419
public import P.M15497

@[expose] public section

namespace w387988

open w351061 Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def w539971 : ℕ := 128

def w290991 (d s k : ℕ) : ℕ := 2 ^ (k * (k - 1) / 2) * (d * s) ^ k

def w801238 (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (t r k n : ℕ) : ℕ :=
  C r (2 * n + 1) * t ^ 2 * P (2 * n + 1) * R k

def w047993 (m l : ℕ) (C : ℕ → ℕ → ℕ) (P : ℕ → ℕ) (n : ℕ) : ℕ :=
  96 * m * l * (n + 1) ^ 2 * C 0 (4 * n + 3) * P (4 * n + 3)

def w423620 (S : ℕ → ℕ → ℕ → ℕ) (d k n : ℕ) : ℕ :=
  2 ^ (k * (k - 1) / 2) * S k 0 n * (2 * d) ^ (k - 1)

def w064432 (d k : ℕ) : ℕ := 2 ^ (k * (k - 1) / 2) * (2 * d) ^ (k - 1)

def w869483 (m l : ℕ) (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (t r k n : ℕ) : ℕ :=
  1 + w801238 C P R t r k n + w047993 m l C P n

def w753915 (D : ℕ → ℕ) (n : ℕ) : ℕ := D n * (2 ^ 12 * 3 ^ 3) ^ 3

def w969248 (S : ℕ → ℕ → ℕ → ℕ) (r k n : ℕ) : ℕ := S r k n * (2 ^ 12 * 3 ^ 3) ^ 2

def w188810 (K : ℕ → ℕ) : ℕ → ℕ := w290991 (w531394 (K 49)) w539971

def w104436 (K : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  w801238 w890315 (w235752 K) (w188810 K) (w239225 (K 49))

def w275200 (K : ℕ → ℕ) : ℕ → ℕ :=
  w047993 w667882 w313439 w890315 (w235752 K)

def w596194 (K : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  w423620 (w104436 K) (w531394 (K 49))

def w991335 (K : ℕ → ℕ) : ℕ → ℕ := w064432 (w531394 (K 49))

def w291131 (K : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  w869483 w667882 w313439 w890315 (w235752 K) (w188810 K)
    (w239225 (K 49))

def w609521 (K : ℕ → ℕ) : ℕ → ℕ := w753915 (w678670 K)

def w540188 (K : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := w969248 (w104436 K)

open scoped Classical in
def w976194 (C : ℕ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W → ∃ (A B : ℤ)
    (e : (W.baseChange ℚ).toAffine.Point ≃+ w131508 A B), w160820 A B ≠ 0 ∧ w102580 A B ∧
      log (w019674 (W.map (Int.castRingHom ℂ))) ≤ C * w444119 A B ∧
      ∀ P, w663271 (W.baseChange ℚ) P = w633609 (e P)

open scoped Classical in
def w929481 (C : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → w588313 W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      log (w019674 (W.map (Int.castRingHom ℂ))) ^ k ≤ C k * v292456 (W.baseChange ℚ) P

open scoped Classical in
def w482763 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r k n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), w868674 W L f →
    w682200 (W.baseChange ℚ).LFunction G → v732368 f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (w263570 (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C r k n * (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1)) *
          w822358 (W.map (Int.castRingHom ℝ)) * v292456 (W.baseChange ℚ) P

def w325539 (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), w868674 W L f →
    w682200 (W.baseChange ℚ).LFunction G → v732368 f G θ →
    ∀ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ m : ℤ, x = m * Ω) → ∀ r : ℚ, G 1 = r * Ω → G 1 ≠ 0 →
      ∀ m : ℕ, (∀ p : ℕ, p.Prime → p ∣ m → (padicValNat p m : ℤ) ≤ padicValRat p r) → m ≠ 0 →
        (m : ℝ) ≤ C n * (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1))

open scoped Classical in
def w518095 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), w868674 W L f →
    w682200 (W.baseChange ℚ).LFunction G → v732368 f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      w822358 (W.map (Int.castRingHom ℝ)) * v292456 (W.baseChange ℚ) P ≤
        ‖iteratedDeriv k G 1‖ / k.factorial * (w263570 (W.baseChange ℚ) : ℝ) ^ 2 →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, w663271 (W.baseChange ℚ) (Q i) ≤ C k n * (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1))

open scoped Classical in
def w268453 (C : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → w588313 W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, w663271 (W.baseChange ℚ) (Q i) ≤ C k * v292456 (W.baseChange ℚ) P

open scoped Classical in
def w026679 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r k n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ B : ℝ), w868674 W L f →
    w682200 (W.baseChange ℚ).LFunction G → v732368 f G θ →
    B = C r k n * (w445573 W : ℝ) ^ (1 / 2 + 1 / ((n : ℝ) + 1)) *
      (M : ℝ) ^ (θ + 1 / ((n : ℝ) + 1)) →
      (∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (w263570 (W.baseChange ℚ) : ℝ) ^ 2 ≤
          B * w822358 (W.map (Int.castRingHom ℝ)) * v292456 (W.baseChange ℚ) P) ∧
      (G 1 ≠ 0 → ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ m : ℤ, x = m * Ω) ∧
        ∀ s : ℚ, G 1 = s * Ω → ∀ m : ℕ, m ≠ 0 →
          (∀ p : ℕ, p.Prime → p ∣ m → (padicValNat p m : ℤ) ≤ padicValRat p s) → (m : ℝ) ≤ B)

def w885585 (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → w588313 W →
    ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), w868674 W L f ∧
      w445573 W ∣ M ∧ M ∣ 2 ^ 12 * 3 ^ 3 * w445573 W ∧ 1 ≤ c ∧
      w486777 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
      w822249 (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
      (D : ℝ) ≤ C n * (w445573 W : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))

open scoped Classical in
def w401457 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r k n : ℕ) (W : WeierstrassCurve ℤ) (G : ℂ → ℂ) (θ : ℝ), W.Δ ≠ 0 → w588313 W →
    w682200 (W.baseChange ℚ).LFunction G →
    (θ = 1 / 4 ∨ θ = 0 ∧ ∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (w263570 (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C r k n * (w445573 W : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1)) *
          w822358 (W.map (Int.castRingHom ℝ)) * v292456 (W.baseChange ℚ) P

def w797270 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) →
    w482763 (w104436 K) ∧ w325539 (w275200 K) ∧
      w518095 (w596194 K) ∧ w929481 (w188810 K)

def w257352 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) →
    w026679 (w291131 K) ∧ w268453 (w991335 K)

def w720098 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) → w656397 →
    w885585 (w609521 K) ∧ w401457 (w540188 K)

def w322510 : Prop := w880273 → w003640 → w976194 w539971

def w140156 : Prop :=
  ∀ d s : ℕ, w976194 s → w200687 → w615107 (1 / (d : ℝ)) → w247894 →
    w929481 (w290991 d s)

def w483264 : Prop :=
  ∀ (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (s t : ℕ), w224247 → w679609 →
    w665571 → w466499 C → w852817 P → w976194 s →
    w084473 t → w929481 R → w482763 (w801238 C P R t)

def w464558 : Prop :=
  ∀ (m l : ℕ) (C : ℕ → ℕ → ℕ) (P : ℕ → ℕ), w224247 → w679609 → w160331 →
    w665571 → w647721 m → w123443 → w920270 l →
    w466499 C → w852817 P → w325539 (w047993 m l C P)

def w647114 : Prop :=
  ∀ (S : ℕ → ℕ → ℕ → ℕ) (d s : ℕ), w482763 S → w516861 → w976194 s →
    w200687 → w615107 (1 / (d : ℝ)) → w247894 →
    w518095 (w423620 S d)

def w670670 : Prop :=
  ∀ d s : ℕ, w976194 s → w200687 → w615107 (1 / (d : ℝ)) → w247894 →
    w268453 (w064432 d)

def w916261 : Prop :=
  ∀ (m l : ℕ) (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (s t : ℕ), w224247 → w679609 →
    w160331 → w665571 → w647721 m → w123443 → w920270 l →
    w466499 C → w852817 P → w976194 s → w084473 t →
    w929481 R → w026679 (w869483 m l C P R t)

def w638216 : Prop :=
  ∀ (D : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ), w778656 → w224247 → w900583 →
    w665571 → w721539 → w349068 D → w482763 S →
    w656397 → w885585 (w753915 D) ∧
      w401457 (w969248 S)

def w661954 : Prop :=
  ∀ K : ℕ → ℕ, Computable K →
    Computable (fun p : ℕ × ℕ × ℕ => w104436 K p.1 p.2.1 p.2.2) ∧
    Computable (w275200 K) ∧ Computable₂ (w596194 K) ∧
    Computable (w188810 K) ∧ Computable (w991335 K) ∧
    Computable (fun p : ℕ × ℕ × ℕ => w291131 K p.1 p.2.1 p.2.2) ∧
    Computable (w609521 K) ∧
    Computable (fun p : ℕ × ℕ × ℕ => w540188 K p.1 p.2.1 p.2.2)

end w387988

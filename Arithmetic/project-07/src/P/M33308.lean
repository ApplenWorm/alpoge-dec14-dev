module
public import P.M17654
public import P.M82343
public import P.M34407
public import P.M51912
public import P.M66245

@[expose] public section

noncomputable section

namespace w387988

namespace w218170

open NumberField Height IsDedekindDomain Real Module MvPolynomial w351061 w552837 w439130.V.w618655

def w075984 (E m : ℕ) : ℕ := (2 ^ (E + 1) + 1) ^ ((m + 1) ^ E)

def w047158 (E m : ℕ) : ℕ := E * w075984 E m ^ (E + 1)

def w217806 {F σ : Type} [Field F] (E : ℕ) (y : σ → F) : Set F :=
  {c | ∃ q : Polynomial (MvPolynomial σ ℤ), w596923 E q ∧
    q.map (aeval y).toRingHom ≠ 0 ∧ (q.map (aeval y).toRingHom).eval c = 0}

def w874339 {F : Type} {k n : ℕ} (p : Fin k → Fin n → F) (j : Fin k) :
    {l : Fin k × Fin n // l.1 < j} → F :=
  fun l => p l.1.1 l.1.2

def w729326 (n d : ℕ) (H : ℝ) : ℝ :=
  ((d : ℝ) ^ 2 * (2 ^ (d + 2) * exp (d * H)) ^ (d + 1)) ^ n

def w305164 {K : Type} [CommRing K] {r : ℕ} (d : Fin r → Derivation ℤ K K) (α : Fin r → ℕ)
    (y : K) : K :=
  (List.finRange r).foldr (fun a z => (⇑(d a))^[α a] z) y

def w276210 {K : Type} [Field K] {r : ℕ} (d : Fin r → Derivation ℤ K K) (y : K) :
    List (Fin r) → K
  | [] => y
  | s :: w => d s (w276210 d y w) / w276210 d y w

def w910330 (a : ℕ) : ℕ := a * a + a

def w015623 (n b : ℕ) : ℕ := (n + 1).factorial * 2 ^ (n * b + n + 1)

def w132340 (G : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n κ : ℕ) (V : ℝ)
    (w421579 : Finset (HeightOneSpectrum (𝓞 F))), 1 ≤ n → 1 ≤ V → w031990 w421579 ≤ κ * V →
      w768617 (w809017 (n := n) w421579 V κ)
        (G (n + κ + finrank ℚ F + (discr F).natAbs))

def w311044 : Prop := ∀ G : ℕ → ℕ, w132340 G → w754184

def w919003 : Prop :=
  ∀ G G' : ℕ → ℕ, v383889 4 G G' → w811703 G (w300917 G) → v074912.v602443 G → Field.w728494 →
    Field.w955944 → Field.w116457 → w132340 G'

def w620951 : Prop :=
  ∀ (F σ : Type) [Field F] [Fintype σ] (E : ℕ) (y : σ → F),
    (w217806 E y).Finite ∧ (w217806 E y).ncard ≤ w047158 E (Fintype.card σ)

def w874853 : Prop :=
  ∀ (F : Type) [Field F] (n k E : ℕ) (T : Set (Fin n → F)), 1 ≤ n →
    ¬ w768617 T (w047158 E (k * n) ^ n) →
    ∃ p : Fin k → Fin n → F, (∀ j, p j ∈ T) ∧ ∀ (j : Fin k) (c : Fin n → F), c ≠ 0 →
      (∀ i, c i ∈ w217806 E (w874339 p j)) → ∑ i, c i * p j i ≠ 0

def w599580 : Prop := w620951 → w874853

def w119793 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (H : ℝ),
    {t : Fin n → F | w712361 t ≤ H}.Finite ∧
      (({t : Fin n → F | w712361 t ≤ H}.ncard : ℕ) : ℝ) ≤ w729326 n (finrank ℚ F) H

def w970103 : Prop :=
  ∀ (K : Type) [Field K] (r n : ℕ) (d : Fin r → Derivation ℤ K K),
    (∀ a b y, d a (d b y) = d b (d a y)) →
    ∀ u : Fin n → K, (∀ c : Fin n → K, (∀ i a, d a (c i) = 0) → ∑ i, c i * u i = 0 → c = 0) →
      ∃ α : Fin n → Fin r → ℕ, (∀ l, ∑ a, α l a ≤ (l : ℕ)) ∧
        (Matrix.of fun l i => w305164 d (α l) (u i)).det ≠ 0

def w861538 : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (d : Fin r → Derivation ℤ K K),
    (∀ a b y, d a (d b y) = d b (d a y)) → ∀ (α : Fin r → ℕ) (y : K),
      ∃ P : MvPolynomial (List (Fin r)) ℤ, v992012 (w910330 (∑ a, α a)) P ∧
        (∀ w ∈ P.vars, 1 ≤ w.length ∧ w.length ≤ ∑ a, α a) ∧
          w305164 d α y = y * aeval (w276210 d y) P

def w394103 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (y : Fin N → F)
    (w421579 : Finset (HeightOneSpectrum (𝓞 F))) (L : Finset (Fin N)), (∀ l, y l ≠ 0) →
    (∀ l ∉ L, w514986 w421579 (y l)) →
      w275513 y ≤ w031990 w421579 + 2 * ∑ l ∈ L, logHeight₁ (y l) / finrank ℚ F

def w221403 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n b : ℕ) (κ : Type) [Fintype κ]
    (P : Fin n → Fin n → MvPolynomial κ ℤ), (∀ l i, v992012 b (P l i)) →
    ∀ (z : κ → F) (t : Fin n → F), (Matrix.of fun l i => aeval z (P l i)).det ≠ 0 →
      (∀ l, ∑ i, aeval z (P l i) * t i = if (l : ℕ) = 0 then 1 else 0) →
        w712361 t ≤ w015623 n b * (∑ c, logHeight₁ (z c) / finrank ℚ F + 1)

end w218170

end w387988

module
public import P.M91011

@[expose] public section

noncomputable section

namespace w387988.w514921

open w351061 MvPolynomial

def w583790 (m : ℕ) : Type := FractionRing (MvPolynomial (Fin m) ℚ)

instance (m : ℕ) : Field (w583790 m) := inferInstanceAs (Field (FractionRing _))

instance (m : ℕ) : Algebra (MvPolynomial (Fin m) ℚ) (w583790 m) :=
  inferInstanceAs (Algebra _ (FractionRing _))

instance (m : ℕ) : IsFractionRing (MvPolynomial (Fin m) ℚ) (w583790 m) :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

instance (m : ℕ) : CharZero (w583790 m) :=
  (RingHom.charZero_iff (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) (w583790 m))).1
    inferInstance

def w450840 (m : ℕ) : Fin (m + 1) → w583790 m :=
  Fin.cons 1 fun i => algebraMap (MvPolynomial (Fin m) ℚ) (w583790 m) (X i)

def w209013 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ x : Fin n → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i F) = 0) → x = 0

theorem w631990 (m : ℕ) (b : Fin (m + 1)) : w450840 m b ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) b
  · simp [w450840]
  · simp only [w450840, Fin.cons_succ, ne_eq]
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact X_ne_zero i

def w967684 (m N : ℕ)
    (w107538 : Module.Basis (Fin m) (w583790 m) (Derivation ℚ (w583790 m) (w583790 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (w450840 m)) = ⊤)
    (w031074 : aeval (w450840 m) F ≠ 0) : Pair where
  K := w583790 m
  M := m
  x := w450840 m
  x_zero := rfl
  x_ne := w631990 m
  w501751 := hadj
  n := m
  w107538 := w107538
  r := 1
  g := fun _ => F
  deg := fun _ => N
  homogeneous := fun _ => hF
  proper := ⟨0, w031074⟩

def w475886 (m e : ℕ) (F : MvPolynomial (Fin (m + 1)) ℤ) (i : Fin (m + 1)) :
    w583790 m :=
  w450840 m i ^ e / aeval (w450840 m) F

def w252018 (P : Pair) (b : Fin (P.M + 1)) (G : MvPolynomial (Fin (P.M + 1)) ℤ) : P.w667821 b :=
  aeval (fun i => (⟨P.x i / P.x b, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : P.w667821 b)) G

def w049275 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → w209013 F →
    ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∃ c > (0 : ℝ), ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → eval x F ≠ 0 → eval x G ≠ 0 →
        c * ((⨆ i, |x i| : ℤ) : ℝ) ^ ((N : ℝ) - n - ε) ≤ (w856042 (eval x F).natAbs : ℝ)

def w579755 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → w209013 F →
    ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → (eval x F = 1 ∨ eval x F = -1) → eval x G = 0

def w730444 : Prop := w477406 → w049275

def w832421 : Prop := w477406 → w579755

def w782838 : Prop :=
  ∀ m : ℕ, ∃ w107538 : Module.Basis (Fin m) (w583790 m)
      (Derivation ℚ (w583790 m) (w583790 m)),
    ∀ i j : Fin m, w107538 j (w450840 m i.succ) = if i = j then 1 else 0

def w094979 : Prop :=
  ∀ m : ℕ, IntermediateField.adjoin ℚ (Set.range (w450840 m)) = ⊤

def w133250 : Prop :=
  ∀ (m N : ℕ) (F : MvPolynomial (Fin (m + 1)) ℤ), F.IsHomogeneous N → F ≠ 0 →
    aeval (w450840 m) F ≠ 0

def w773875 : Prop :=
  ∀ (m : ℕ) (w107538 : Module.Basis (Fin m) (w583790 m)
      (Derivation ℚ (w583790 m) (w583790 m))),
    (∀ i j : Fin m, w107538 j (w450840 m i.succ) = if i = j then 1 else 0) → ∀ b : Fin (m + 1),
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        (Matrix.of fun l k => w107538 k (w450840 m (b.succAbove l) / w450840 m b)).det =
          s * (w450840 m b)⁻¹ ^ (m + 1)

def w142724 : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] (m : ℕ) (D : Fin m → Derivation ℚ K K) (t : Fin m → K)
    (P : Fin m → MvPolynomial (Fin m) ℚ), (∀ i, aeval t (P i) ≠ 0) →
      (Matrix.of fun i k => D k (aeval t (P i)) / aeval t (P i)).det =
        aeval t (Matrix.of fun i l => pderiv l (P i)).det *
          (Matrix.of fun l k => D k (t l)).det / ∏ i, aeval t (P i)

def w813956 : Prop :=
  ∀ (m N : ℕ) (w107538 : Module.Basis (Fin m) (w583790 m)
      (Derivation ℚ (w583790 m) (w583790 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (w450840 m)) = ⊤)
    (w031074 : aeval (w450840 m) F ≠ 0), w209013 F →
    ∀ (b : Fin (m + 1)) (q : PrimeSpectrum ((w967684 m N w107538 F hF hadj w031074).w667821 b)),
      w252018 _ b F ∈ q.asIdeal →
        ∃ l : Fin m, w252018 _ b (pderiv (b.succAbove l) F) ∉ q.asIdeal

def w135284 : Prop :=
  ∀ (m N : ℕ) (w107538 : Module.Basis (Fin m) (w583790 m)
      (Derivation ℚ (w583790 m) (w583790 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (w450840 m)) = ⊤)
    (w031074 : aeval (w450840 m) F ≠ 0),
    (∀ i j : Fin m, w107538 j (w450840 m i.succ) = if i = j then 1 else 0) → w209013 F →
      m + 1 ≤ N → ∀ i : Fin (m + 1),
        (w967684 m N w107538 F hF hadj w031074).w248041 1 0 (w475886 m (N - (m + 1)) F i)

def w222339 : Prop :=
  w773875 → w142724 → w813956 → w135284

def w968123 : Prop :=
  ∀ (m : ℕ) (A : Subalgebra ℚ (w583790 m)), A.FG →
    ∃ (G : MvPolynomial (Fin (m + 1)) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ y : Fin (m + 1) → ℤ, eval y G ≠ 0 → y 0 ≠ 0 ∧ ∃ φ : A →ₐ[ℚ] ℚ,
        ∀ (i : Fin m) (h : w450840 m i.succ ∈ A), φ ⟨_, h⟩ = (y i.succ : ℚ) / y 0

def w627972 : Prop :=
  ∀ (m N : ℕ) (w107538 : Module.Basis (Fin m) (w583790 m)
      (Derivation ℚ (w583790 m) (w583790 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (w450840 m)) = ⊤)
    (w031074 : aeval (w450840 m) F ≠ 0) (y : Fin (m + 1) → ℤ),
    Finset.univ.gcd y = 1 → y 0 ≠ 0 → eval y F ≠ 0 →
      (w967684 m N w107538 F hF hadj w031074).w372658 (F := ℚ)
          (fun i => (y i : ℚ) / y 0) = Real.log (w856042 (eval y F).natAbs)

def w518830 : Prop :=
  ∀ (n e : ℕ) (y : Fin (n + 1) → ℤ) (s : ℚ), Finset.univ.gcd y = 1 → y 0 ≠ 0 → s ≠ 0 →
    Height.logHeight (fun i => ((y i : ℚ) / y 0) ^ e * s) = e * Real.log ((⨆ i, |y i| : ℤ) : ℝ)

def w738119 : Prop :=
  w477406 → w782838 → w094979 → w133250 →
    w135284 → w968123 → w627972 → w518830 →
      w049275

def w390869 : Prop := w049275 → w579755

end w387988.w514921

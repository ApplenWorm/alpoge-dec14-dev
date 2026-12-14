import Mathlib
import P.M56924

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.Z

open w733392.w556726

noncomputable section

def w364085 : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice →
    PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b →
    PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b → a - b ∈ L.lattice

def w705520 : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice → a + b ∉ L.lattice →
    PeriodPair.weierstrassP L a ≠ PeriodPair.weierstrassP L b →
      PeriodPair.weierstrassP L (a + b) =
        ((PeriodPair.derivWeierstrassP L a - PeriodPair.derivWeierstrassP L b) /
            (PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b)) ^ 2 / 4 -
          PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b

def w301899 : Prop :=
  ∀ (L : PeriodPair) (x y : ℂ), y ^ 2 = 4 * x ^ 3 - L.g₂ * x - L.g₃ →
    ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x ∧ PeriodPair.derivWeierstrassP L z = y

section w538504

variable {l : ℂ} (Λ : v885827 l)

def w177493 : Ideal w704041 :=
  Ideal.span (Set.range fun i : Fin 4 => w491099 i ^ 2 - Polynomial.aeval (w139685 i) (Λ.w249014 i))

def w641319 (F : MvPolynomial (Fin 4) ℂ) (n : ℕ) : Ideal w704041 :=
  w177493 Λ ⊔ Ideal.span {b | ∃ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ n ∧ b = Λ.w635076 κ (w843103 F)}

def w815209 (z : Fin 4 → ℂ) : Prop := ∀ i, z i ∉ (Λ.w683382 i).lattice

def w381933 (p : Ideal w704041) : Set (Fin 4 → ℂ) :=
  {z | w815209 Λ z ∧ ∀ b ∈ p, MvPolynomial.aeval (Λ.v034202 z) b = 0}

theorem w493598 (v w : Fin 4 → ℂ) : Λ.w269440 (v + w) = Λ.w269440 v + Λ.w269440 w := by
  simp [v885827.w269440, add_smul, Finset.sum_add_distrib]

theorem w867374 (c : ℂ) (v : Fin 4 → ℂ) : Λ.w269440 (c • v) = c • Λ.w269440 v := by
  simp [v885827.w269440, Finset.smul_sum, smul_smul]

theorem w131771 : Λ.w269440 0 = 0 := by
  simp [v885827.w269440]

def Stab (p : Ideal w704041) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | ∀ b ∈ p, Λ.w269440 v b ∈ p}
  add_mem' := by
    intro v w w573381 hw b hb
    show Λ.w269440 (v + w) b ∈ p
    rw [w493598, Derivation.add_apply]
    exact p.add_mem (w573381 b hb) (hw b hb)
  zero_mem' := by
    intro b _
    rw [w131771]
    simp
  smul_mem' := by
    intro c v w573381 b hb
    show Λ.w269440 (c • v) b ∈ p
    rw [w867374, Derivation.smul_apply]
    exact Submodule.smul_of_tower_mem p c (w573381 b hb)

end w538504

def v799669 (J : Finset (Fin 4)) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | ∀ i, i ∉ J → v i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' := by
    intro c v w573381 i hi
    simp [w573381 i hi]

def proj {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (v799669 J) V) :
    (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  (v799669 J).subtype ∘ₗ Submodule.projectionOnto (v799669 J) V h

section w361811

variable {l : ℂ} (Λ : v885827 l)

def sig {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (v799669 J) V) : ℕ :=
  Module.finrank ℂ (Λ.w925005.map (proj h))

def w736387 (J : Finset (Fin 4)) : AddSubgroup (Fin 4 → ℂ) :=
  Λ.w156585 ⊓ (v799669 J).toAddSubgroup

end w361811

def w416677 {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (μ : Fin n →₀ ℕ) : B → B :=
  (List.finRange n).foldr (fun j g => (⇑(δ j))^[μ j] ∘ g) id

def w283498 {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (α : B →+* ℂ) (b : B) : MvPowerSeries (Fin n) ℂ :=
  fun μ => (∏ j, ((μ j).factorial : ℂ))⁻¹ * α (w416677 δ μ b)

def w542968 (n : ℕ) : Ideal (MvPowerSeries (Fin n) ℂ) :=
  RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := ℂ))

def wt (σ T' : ℕ) {n : ℕ} : Fin n → ℕ := fun j => if (j : ℕ) < σ then 1 else T'

section w183859

variable {l : ℂ} (Λ : v885827 l)

def w254189 {n : ℕ} (u : Fin n → Fin 4 → ℂ) (w : Fin 4 → ℂ) : w704041 → MvPowerSeries (Fin n) ℂ :=
  w283498 (fun j => Λ.w269440 (u j)) (MvPolynomial.aeval (Λ.v034202 w)).toRingHom

def v893965 (p : Ideal w704041) (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) : Prop :=
  p1 ∈ v799669 J ∧ ∀ i ∈ J, (∀ γ ∈ Γ, 2 * (p1 i + γ i) ∉ (Λ.w683382 i).lattice) ∧
    ∀ c : ℂ, w139685 i - MvPolynomial.C c ∈ p →
      2 * p1 i ∉ (Λ.w683382 i).lattice ∧ Λ.v617636 i (p1 i) ≠ c ∧ Λ.v617636 i (2 * p1 i) ≠ c

def w668408 (p : Ideal w704041) (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 z : Fin 4 → ℂ) :
    Prop :=
  z ∈ w381933 Λ p ∧ w815209 Λ (z - p1) ∧
    ∀ γ ∈ Γ, w815209 Λ (z + γ) ∧ ∀ i ∈ J, Λ.v617636 i (p1 i + γ i) ≠ Λ.v617636 i (z i - p1 i)

def w026291 (F : MvPolynomial (Fin 4) ℂ) (n : ℕ) (p : Ideal w704041) (J : Finset (Fin 4))
    (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ)
    (γ : Fin 4 → ℂ) : Ideal (MvPowerSeries (Fin m) ℂ) :=
  Ideal.span {f | ∃ (z : Fin 4 → ℂ) (b : w704041), w668408 Λ p J Γ p1 z ∧ b ∈ w641319 Λ F n ∧
    f = w254189 Λ u (z + γ) b}

end w183859

abbrev w605389 : Type := MvPolynomial (Fin 8 ⊕ Fin 8) ℂ

def w315688 (i : Fin 4) : w605389 := MvPolynomial.X (Sum.inl (Fin.castAdd 4 i))
def w188252 (i : Fin 4) : w605389 := MvPolynomial.X (Sum.inl (Fin.natAdd 4 i))
def w381392 (i : Fin 4) : w605389 := MvPolynomial.X (Sum.inr (Fin.castAdd 4 i))
def w959806 (i : Fin 4) : w605389 := MvPolynomial.X (Sum.inr (Fin.natAdd 4 i))

def w990159 (J : Finset (Fin 4)) : Set (Fin 8) :=
  {k | ∃ i ∈ J, k = Fin.castAdd 4 i ∨ k = Fin.natAdd 4 i}

def w733580 (l : ℂ) (i : Fin 4) : w605389 :=
  (w188252 i - w959806 i) ^ 2 - (MvPolynomial.C (v150566 l) + w315688 i + w381392 i) * (w315688 i - w381392 i) ^ 2

def spec (a : Fin 8 → ℂ) : w605389 →ₐ[ℂ] w704041 :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X fun k => MvPolynomial.C (a k))

section w079675

variable {l : ℂ} (Λ : v885827 l)

def w511744 (i : Fin 4) : Derivation ℂ w605389 w605389 :=
  (2 * w959806 i) • MvPolynomial.pderiv (Sum.inr (Fin.castAdd 4 i)) +
    (Polynomial.aeval (w381392 i) (Polynomial.derivative (Λ.w249014 i))) •
      MvPolynomial.pderiv (Sum.inr (Fin.natAdd 4 i))

def w279820 (v : Fin 4 → ℂ) : Derivation ℂ w605389 w605389 := ∑ i, v i • w511744 Λ i

def w104618 (κ : Fin 2 → ℕ) : w605389 → w605389 :=
  (⇑(w279820 Λ Λ.w247127))^[κ 0] ∘ (⇑(w279820 Λ Λ.w187560))^[κ 1]

def v037641 (l : ℂ) (J : Finset (Fin 4)) (D : ℕ) (F : MvPolynomial (Fin 4) ℂ) : w605389 :=
  ∑ m ∈ F.support, MvPolynomial.C (F.coeff m) *
    ∏ i : Fin 4, if i ∈ J then (w315688 i - w381392 i) ^ (2 * D - 2 * m i) * w733580 l i ^ m i
      else w381392 i ^ m i

def w125429 (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal w704041) (J : Finset (Fin 4))
    (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) : Set w704041 :=
  {b | ∃ (κ : Fin 2 → ℕ) (z : Fin 4 → ℂ), κ 0 + κ 1 ≤ n ∧ w668408 Λ p J Γ p1 z ∧
    b = spec (Λ.v034202 (z - p1)) (w104618 Λ κ (v037641 l J D F))}

end w079675

def w487929 : Prop :=
  ∀ (I : ℕ → Ideal w704041) (q : Ideal w704041), q.IsPrime → (∀ r < 9, I r ≤ I (r + 1)) → I 9 ≤ q →
    ∃ r < 9, ∃ p : Ideal w704041, p.IsPrime ∧ I (r + 1) ≤ p ∧ p ≤ q ∧
      ∃ e : w704041, e ∉ p ∧ ∃ c : ℕ, Ideal.span {e} * p ^ c ≤ I r

def w736391 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (z : Fin 4 → ℂ), w815209 Λ z →
    ∀ b ∈ w177493 Λ, MvPolynomial.aeval (Λ.v034202 z) b = 0

def w685392 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (z v : Fin 4 → ℂ) (t : ℂ) (b : w704041), w815209 Λ (z + t • v) →
    HasDerivAt (fun s : ℂ => MvPolynomial.aeval (Λ.v034202 (z + s • v)) b)
      (MvPolynomial.aeval (Λ.v034202 (z + t • v)) (Λ.w269440 v b)) t

def w929137 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (p : Ideal w704041) (z v : Fin 4 → ℂ), z ∈ w381933 Λ p → v ∈ Stab Λ p →
    w815209 Λ (z + v) → z + v ∈ w381933 Λ p

def w413734 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (p : Ideal w704041) (F : MvPolynomial (Fin 4) ℂ), F ≠ 0 → w843103 F ∈ p →
    (w381933 Λ p).Nonempty → Stab Λ p ≠ ⊤

def w516325 : Prop :=
  w364085 → ∀ (l : ℂ) (Λ : v885827 l) (i : Fin 4), (Λ.w249014 i).Separable

def w105331 : Prop :=
  w364085 → ∀ (l : ℂ) (Λ : v885827 l) (p : Ideal w704041), p.IsPrime → w177493 Λ ≤ p →
    ∀ (i : Fin 4) (c : ℂ), w139685 i - MvPolynomial.C c ∈ p → ∀ v ∈ Stab Λ p, v i = 0

def w749787 : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B] (n : ℕ) (δ : Fin n → Derivation ℂ B B),
    (∀ i j b, δ i (δ j b) = δ j (δ i b)) → ∀ α : B →+* ℂ,
      ∃ Φ : B →+* MvPowerSeries (Fin n) ℂ, ∀ b, Φ b = w283498 δ α b

def w181284 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal w704041)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ), (∀ i, F.degreeOf i < D) →
      ∀ b ∈ w125429 Λ F D n p J Γ p1,
        b ∈ MvPolynomial.supported ℂ (w990159 J) ∧ b.totalDegree ≤ 12 * D

def w213684 : Prop :=
  w705520 → ∀ (l : ℂ) (Λ : v885827 l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal w704041)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ), (∀ i, F.degreeOf i < D) → (∀ j, u j ∈ v799669 J) →
      (∀ γ ∈ Γ, γ ∈ v799669 J) → v893965 Λ p J Γ p1 →
        ∀ γ ∈ Γ, Ideal.span (w254189 Λ u (p1 + γ) '' w125429 Λ F D n p J Γ p1) =
          w026291 Λ F n p J Γ p1 u γ

def w983124 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (p : Ideal w704041), p.IsPrime →
    ∀ (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)), ∃ p1 : Fin 4 → ℂ, v893965 Λ p J Γ p1

def w592208 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (F : MvPolynomial (Fin 4) ℂ) (T' r : ℕ) (p : Ideal w704041)
    (J : Finset (Fin 4)) (h : IsCompl (v799669 J) (Stab Λ p)) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ),
    w641319 Λ F ((r + 1) * T') ≤ p → (∀ j : Fin m, (j : ℕ) < sig Λ h → u j ∈ Λ.w925005.map (proj h)) →
    (∀ γ ∈ Γ, ∃ la ∈ Λ.w156585, proj h la = γ) →
      ∀ γ ∈ Γ, ∀ f ∈ w026291 Λ F (r * T') p J Γ p1 u γ,
        (T' : ℕ∞) ≤ f.weightedOrder (wt (sig Λ h) T')

def w124077 : Prop :=
  w301899 → w364085 → ∀ (l : ℂ) (Λ : v885827 l) (F : MvPolynomial (Fin 4) ℂ) (n c : ℕ) (p : Ideal w704041)
    (e : w704041) (J : Finset (Fin 4)) (h : IsCompl (v799669 J) (Stab Λ p)) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ),
    p.IsPrime → w177493 Λ ≤ p → w641319 Λ F n ≤ p → e ∉ p → Ideal.span {e} * p ^ c ≤ w641319 Λ F n →
    (w381933 Λ p).Nonempty → m = J.card → (∀ j, u j ∈ v799669 J) → LinearIndependent ℂ u →
    (∀ γ ∈ Γ, ∃ la ∈ Λ.w156585, proj h la = γ) → v893965 Λ p J Γ p1 →
      ∀ γ ∈ Γ, ∀ k : ℕ, w542968 m ^ (4 * c) ≤ w026291 Λ F n p J Γ p1 u γ ⊔ w542968 m ^ k

def w284653 : Prop :=
  w364085 → ∀ (l : ℂ) (Λ : v885827 l) (D T' c σ : ℕ) (J : Finset (Fin 4)) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) (L : Set w704041),
    1 ≤ T' → m = J.card → σ ≤ m → (∀ j, u j ∈ v799669 J) → LinearIndependent ℂ u →
    (∀ γ ∈ Γ, γ ∈ v799669 J) → (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ w736387 Λ J → γ = γ') →
    p1 ∈ v799669 J → (∀ γ ∈ Γ, ∀ i ∈ J, 2 * (p1 i + γ i) ∉ (Λ.w683382 i).lattice) →
    (∀ b ∈ L, b ∈ MvPolynomial.supported ℂ (w990159 J) ∧ b.totalDegree ≤ 12 * D) →
    (∀ γ ∈ Γ, (∀ f ∈ Ideal.span (w254189 Λ u (p1 + γ) '' L),
        (T' : ℕ∞) ≤ f.weightedOrder (wt σ T')) ∧
      ∀ k : ℕ, w542968 m ^ (4 * c) ≤ Ideal.span (w254189 Λ u (p1 + γ) '' L) ⊔ w542968 m ^ k) →
      Γ.card * T' ^ σ ≤ (144 * D) ^ m

def w276141 : Prop :=
  ∀ (l : ℂ) (Λ : v885827 l) (D : ℕ) (V : Submodule ℂ (Fin 4 → ℂ)), V ≠ ⊤ →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k) →
    (∀ (J : Finset (Fin 4)) (h : IsCompl (v799669 J) V) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.w156585, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ w736387 Λ J → γ = γ') →
        Γ.card * ((144 * D) ^ 2 + 1) ^ sig Λ h ≤ (144 * D) ^ J.card) →
      Λ.N ≤ (144 * D) ^ 6


theorem w904177 {l : ℂ} (Λ : v885827 l) : w815209 Λ (fun i => Λ.w722624 i / 2) := by
  intro i
  fin_cases i <;>
    simp [v885827.w722624, v885827.w683382, PeriodPair.ω₁_div_two_notMem_lattice,
      PeriodPair.ω₂_div_two_notMem_lattice]

theorem w749431 {l : ℂ} (Λ : v885827 l) (F : MvPolynomial (Fin 4) ℂ) {n n' : ℕ} (hn : n ≤ n') :
    w641319 Λ F n ≤ w641319 Λ F n' := by
  refine sup_le_sup_left (Ideal.span_mono ?_) _
  rintro b ⟨κ, hκ, rfl⟩
  exact ⟨κ, hκ.trans hn, rfl⟩

def w033300 : Prop :=
  w487929 → w736391 → w413734 → w181284 → w213684 → w983124 → w592208 → w124077 → w284653 → w276141 → w364085 → w705520 → w301899 → w588623

end

end w733392.w556726.Z

import Mathlib
import P.M59773
import P.M09811
import P.M57030

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w047935

open MvPowerSeries w733392.w556726 w733392.w556726.Z w733392.w556726.w649762 w733392.w556726.w123888

noncomputable section

section w731238

variable {B : Type} [CommRing B] [Algebra ℂ B]

theorem w712371 : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (b : B), w416677 δ 0 b = b
  | 0, _, _ => rfl
  | n + 1, δ, b => by
    rw [w585299]
    have : (0 : Fin (n + 1) →₀ ℕ).tail = 0 := by
      ext i
      rfl
    rw [this, w712371]
    rfl

theorem w465682 : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (k : Fin n) (b : B),
    w416677 δ (Finsupp.single k 1) b = δ k b
  | 0, _, k, _ => k.elim0
  | n + 1, δ, k, b => by
    rw [w585299]
    refine Fin.cases ?_ (fun k' => ?_) k
    · have ht : (Finsupp.single (0 : Fin (n + 1)) 1).tail = 0 := by
        ext i
        simp [Finsupp.tail_apply]
      rw [ht, w712371, Finsupp.single_eq_same]
      rfl
    · have ht : (Finsupp.single k'.succ 1).tail = Finsupp.single k' 1 := by
        ext i
        simp [Finsupp.tail_apply, Finsupp.single_apply, Fin.succ_inj]
      have h0 : (Finsupp.single k'.succ 1 : Fin (n + 1) →₀ ℕ) 0 = 0 := by
        simp [Fin.succ_ne_zero]
      rw [ht, h0, w465682]
      rfl

theorem w594260 (D : Derivation ℂ B B) : ∀ k : ℕ, (⇑D)^[k] 0 = 0
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, map_zero, w594260 D k]

theorem w559505 : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (b : B),
    μ ≠ 0 → (∀ k, δ k b = 0) → w416677 δ μ b = 0
  | 0, _, μ, _, hμ, _ => absurd (Subsingleton.elim μ 0) hμ
  | n + 1, δ, μ, b, hμ, hk => by
    rw [w585299]
    by_cases ht : μ.tail = 0
    · rw [ht, w712371]
      have h0 : μ 0 ≠ 0 := by
        intro h
        apply hμ
        rw [← Finsupp.cons_tail μ, ht, h, Finsupp.cons_zero_zero]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hj, Function.iterate_succ_apply, hk 0, w594260]
    · rw [w559505 (fun j => δ j.succ) μ.tail b ht (fun k => hk k.succ), w594260]

end w731238

variable {l : ℂ} (Λ : v885827 l) {m : ℕ}

def w389865 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) : w704041 →+* MvPowerSeries (Fin m) ℂ :=
  w832008 (fun j => Λ.w269440 (u j)) (MvPolynomial.aeval (Λ.v034202 w)).toRingHom

theorem w753318 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : w704041) :
    w389865 Λ u w b = w254189 Λ u w b := rfl

theorem w843770 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : w704041) (μ : Fin m →₀ ℕ) :
    coeff μ (w389865 Λ u w b) =
      MvPolynomial.aeval (Λ.v034202 w) (w793548 (fun j => Λ.w269440 (u j)) μ b) :=
  w720475 _ _ _ _

theorem w232743 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (c : ℂ) (b : w704041) :
    w389865 Λ u w (c • b) = c • w389865 Λ u w b := by
  ext μ
  rw [w843770, w985894, map_smul, coeff_smul, w843770, smul_eq_mul]

theorem w661993 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : w704041) :
    constantCoeff (w389865 Λ u w b) = MvPolynomial.aeval (Λ.v034202 w) b := by
  rw [← coeff_zero_eq_constantCoeff_apply, w843770, w793548]
  simp [w712371]

theorem w807811 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : w704041) (k : Fin m) :
    coeff (Finsupp.single k 1) (w389865 Λ u w b) = MvPolynomial.aeval (Λ.v034202 w) (Λ.w269440 (u k) b) := by
  rw [w843770, w793548, w465682]
  have : (∏ j, (((Finsupp.single k 1 : Fin m →₀ ℕ) j).factorial : ℂ)) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  rw [this, inv_one, one_smul]

theorem w620472 (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.w269440 v (w491099 i ^ 2 - Polynomial.aeval (w139685 i) (Λ.w249014 i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, w853439, w813909]
  simp only [smul_eq_mul, nsmul_eq_mul, MvPolynomial.smul_eq_C_mul]
  push_cast
  ring

theorem w980972 (w : Fin 4 → ℂ) (i : Fin 4) (hw : w i ∉ (Λ.w683382 i).lattice) :
    MvPolynomial.aeval (Λ.v034202 w) (w491099 i ^ 2 - Polynomial.aeval (w139685 i) (Λ.w249014 i)) = 0 := by
  rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
  simp only [w491099, w139685, MvPolynomial.aeval_X, w832023, w125841, Polynomial.coe_aeval_eq_eval]
  rw [v885827.w249014, v885827.v617636, v885827.v325544, w239129 _ _ _ hw, sub_self]

theorem w330278 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4)
    (hw : w i ∉ (Λ.w683382 i).lattice) :
    w389865 Λ u w (w491099 i ^ 2 - Polynomial.aeval (w139685 i) (Λ.w249014 i)) = 0 := by
  ext μ
  rw [w843770, map_zero]
  by_cases hμ : μ = 0
  · subst hμ
    simp only [w793548, w712371, Finsupp.coe_zero, Pi.zero_apply, Nat.factorial_zero,
      Nat.cast_one, Finset.prod_const_one, inv_one, one_smul]
    exact w980972 Λ w i hw
  · rw [w793548, w559505 _ μ _ hμ (fun k => w620472 Λ _ i), smul_zero, map_zero]

theorem w045451 (L : PeriodPair) (z : ℂ) (h : 2 * z ∉ L.lattice) : z ∉ L.lattice := by
  intro hz
  apply h
  have : (2 : ℂ) * z = z + z := two_mul z
  rw [this]
  exact L.lattice.add_mem hz hz

theorem w688123 (hinj : w364085) (L : PeriodPair) (z : ℂ) (h : 2 * z ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L z ≠ 0 := by
  intro h0
  have hz := w045451 L z h
  have hz' : -z ∉ L.lattice := fun h' => hz (by simpa using L.lattice.neg_mem h')
  have := hinj L z (-z) hz hz' (PeriodPair.weierstrassP_neg L z).symm
    (by rw [PeriodPair.derivWeierstrassP_neg, h0, neg_zero])
  apply h
  rwa [sub_neg_eq_add, ← two_mul] at this

theorem w107941 (hinj : w364085) (J : Finset (Fin 4)) (p1 γ γ' : Fin 4 → ℂ)
    (hγ : γ ∈ v799669 J) (hγ' : γ' ∈ v799669 J)
    (hoff : ∀ i ∈ J, p1 i + γ i ∉ (Λ.w683382 i).lattice)
    (w325487 : ∀ i ∈ J, p1 i + γ' i ∉ (Λ.w683382 i).lattice)
    (hdist : γ - γ' ∈ w736387 Λ J → γ = γ') (w713276 : γ ≠ γ') :
    ∃ i ∈ J, Λ.v617636 i (p1 i + γ i) ≠ Λ.v617636 i (p1 i + γ' i) ∨
      Λ.v325544 i (p1 i + γ i) ≠ Λ.v325544 i (p1 i + γ' i) := by
  by_contra w264725
  push Not at w264725
  apply w713276
  apply hdist
  refine ⟨?_, ?_⟩
  · intro i _
    show (γ - γ') i ∈ (Λ.w683382 i).lattice
    by_cases hi : i ∈ J
    · obtain ⟨hx, hy⟩ := w264725 i hi
      have hx' : PeriodPair.weierstrassP (Λ.w683382 i) (p1 i + γ i) =
          PeriodPair.weierstrassP (Λ.w683382 i) (p1 i + γ' i) := by
        simpa [v885827.v617636] using hx
      have hy' : PeriodPair.derivWeierstrassP (Λ.w683382 i) (p1 i + γ i) =
          PeriodPair.derivWeierstrassP (Λ.w683382 i) (p1 i + γ' i) := by
        simpa [v885827.v325544] using hy
      have := hinj _ _ _ (hoff i hi) (w325487 i hi) hx' hy'
      simpa [Pi.sub_apply] using this
    · rw [Pi.sub_apply, hγ i hi, hγ' i hi, sub_zero]
      exact (Λ.w683382 i).lattice.zero_mem
  · intro i hi
    show (γ - γ') i = 0
    rw [Pi.sub_apply, hγ i hi, hγ' i hi, sub_zero]

end

end w733392.w556726.w047935

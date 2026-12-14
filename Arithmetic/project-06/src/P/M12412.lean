module
public import P.M72557

@[expose] public section

noncomputable section
namespace w439130.v875870.w753611
open w351061 NumberField Height Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328 w439130.V.w052580 w667230
open MvPolynomial

variable {k : Type} [Field k] [NumberField k] {V : w667230 k} {q s : ℕ}

private theorem w814784 {σ : Type} {g g' : ℕ} {Q : MvPolynomial σ ℤ} (h : g ≤ g')
    (hQ : v992012 g Q) : v992012 g' Q :=
  ⟨hQ.1.trans h, hQ.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w077248 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w814784 h hb, hz⟩

private theorem w354289 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    w854558 g y (1 : K) := by
  classical
  have w713276 : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  have hs : (X none - 1 : MvPolynomial (Option τ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
    refine (support_sub _ _ _).trans ?_
    rw [support_X, support_one]
    intro a ha
    simp only [Finset.mem_union, Finset.mem_singleton] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have hc1 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff (Finsupp.single none 1) = 1 := by
    rw [coeff_sub, coeff_X_same, coeff_one, ite_eq_right w713276.symm, sub_zero]
  have hc0 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff 0 = -1 := by
    rw [coeff_sub, coeff_zero_X, coeff_one, ite_eq_left rfl, zero_sub]
  refine ⟨X none - 1, fun h => by simp [h] at hc1, ⟨?_, ?_⟩, by simp⟩
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    omega
  · rw [Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha]; rfl,
      Finset.sum_pair w713276, hc1, hc0]
    calc (1 : ℤ).natAbs + (-1 : ℤ).natAbs = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg

private theorem w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

def w300384 (𝒜 : V.v420879 q s) (w107538 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) : Pair where
  K := V.K
  M := s
  x := Fin.cons 1 (𝒜.t 0)
  x_zero := rfl
  x_ne := Fin.cases one_ne_zero (𝒜.ne_zero 0)
  w501751 := by
    refine eq_top_iff.2 (le_trans (le_of_eq 𝒜.w891976.symm) (IntermediateField.adjoin.mono _ _ _ ?_))
    rintro _ ⟨j, rfl⟩
    exact ⟨j.succ, rfl⟩
  n := V.dim
  w107538 := w107538
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => MvPolynomial.isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def w247776 (𝒜 : V.v420879 q s) : Fin V.dim → Fin (s + 1) := fun i => (𝒜.base i).succ

theorem w205476 (𝒜 : V.v420879 q s) (w107538 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) :
    (w300384 𝒜 w107538).x ∘ w247776 𝒜 = 𝒜.τ := by
  funext i
  rfl

theorem w413701 {𝒜 : V.v420879 q s} {g g' : ℕ} (h : 𝒜.v074912 g) (hg : g + 1 ≤ g')
    (w107538 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) : w260337 g' (w300384 𝒜 w107538) (w247776 𝒜) := by
  obtain ⟨hqs, ht⟩ := h
  refine ⟨?_, 𝒜.independent, fun b => ?_, fun _ => w002415 g'⟩
  · change s + 1 ≤ g'
    omega
  · change w854558 g' 𝒜.τ ((Fin.cons 1 (𝒜.t 0) : Fin (s + 1) → V.K) b)
    refine Fin.cases ?_ (fun j => ?_) b
    · exact w354289 _ (by omega)
    · exact w077248 (by omega) (ht 0 j)

theorem w401419 (𝒜 : V.v420879 q s) (w107538 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (w197245 : ∀ a b, w107538 b (𝒜.τ a) = if a = b then 1 else 0) : w798481.w360299 (w300384 𝒜 w107538) (w247776 𝒜) := by
  intro i j
  exact w197245 i j

end w439130.v875870.w753611

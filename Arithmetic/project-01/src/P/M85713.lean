module
public import P.M51912
public import P.M35996
public import P.M81379
public import P.M23340

@[expose] public section

noncomputable section
namespace w439130.V.w618655
open MvPolynomial

namespace w448835

open w439130.w966260.w930355 (w526300 w748342 w856059 w192587 w423254 w289370 w775602)

section w991617

variable {σ : Type}

theorem w586498 {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (h : v992012 g P) : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem w231464 (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) := by simp [v992012]

theorem w002415 (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change w526300 (1 : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [w775602]
  exact Nat.one_le_two_pow

theorem w721313 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  change w526300 (monomial (Finsupp.single i 1) (1 : ℤ)) ≤ 2 ^ 1
  rw [w289370]
  norm_num

theorem w480969 {g : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) : v992012 g (-P) := by
  refine ⟨by rw [totalDegree_neg]; exact h.1, ?_⟩
  change w526300 (-P) ≤ 2 ^ g
  rw [w423254]
  exact h.2

theorem w509983 {g : ℕ} {P : MvPolynomial σ ℤ} (u : ℤˣ) (h : v992012 g P) : v992012 g (u • P) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simpa using w480969 h

theorem w248387 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g' Q) :
    v992012 (g + g') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (w748342 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem w524220 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {g : ℕ}
    (h : ∀ i ∈ s, v992012 g (f i)) : v992012 (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, (w192587 s f).trans ?_⟩
  · calc ∑ i ∈ s, (f i).totalDegree ≤ ∑ _i ∈ s, g := Finset.sum_le_sum fun i hi => (h i hi).1
      _ = s.card * g := by simp
  · calc ∏ i ∈ s, w526300 (f i) ≤ ∏ _i ∈ s, 2 ^ g := Finset.prod_le_prod fun i hi => (h i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

theorem w954167 {g : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) (i : σ) :
    v992012 (2 * g) (pderiv i P) := by
  refine ⟨(w439130.w966260.w930355.w251779.w585398 i P).trans (h.1.trans (by omega)), ?_⟩
  calc w526300 (pderiv i P) ≤ P.totalDegree * w526300 P := w439130.w966260.w930355.w251779.w312832 i P
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (h.1.trans Nat.lt_two_pow_self.le) h.2
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

theorem w975226 {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial σ ℤ)) {g : ℕ}
    (h : ∀ i j, v992012 g (M i j)) : v992012 (Fintype.card ι * (g + Fintype.card ι)) M.det := by
  have w220495 : ∀ π : Equiv.Perm ι, v992012 (Fintype.card ι * g) (Equiv.Perm.sign π • ∏ i, M (π i) i) :=
    fun π => w509983 _ (by simpa using w524220 Finset.univ _ fun i _ => h (π i) i)
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => (w220495 π).1.trans ?_), ?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  calc w526300 (∑ π : Equiv.Perm ι, Equiv.Perm.sign π • ∏ i, M (π i) i)
      ≤ ∑ π : Equiv.Perm ι, w526300 (Equiv.Perm.sign π • ∏ i, M (π i) i) := w856059 _ _
    _ ≤ ∑ w423293 : Equiv.Perm ι, 2 ^ (Fintype.card ι * g) := Finset.sum_le_sum fun π _ => (w220495 π).2
    _ = (Fintype.card ι).factorial * 2 ^ (Fintype.card ι * g) := by simp [Fintype.card_perm]
    _ ≤ 2 ^ (Fintype.card ι * Fintype.card ι) * 2 ^ (Fintype.card ι * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (Fintype.card ι * (g + Fintype.card ι)) := by rw [← pow_add]; ring_nf

end w991617

section w199437

open Matrix

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

def v882934 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ) :=
  Matrix.of fun i j => pderiv (.inr j) (ρ i)

def w463397 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) (j : ν) : MvPolynomial (σ ⊕ ν) ℤ :=
  (Matrix.of fun i k => if k = j then pderiv (.inl s) (ρ i) else pderiv (.inr k) (ρ i)).det

def w374670 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) : σ ⊕ ν → MvPolynomial (σ ⊕ ν) ℤ
  | .inl t => if s = t then (v882934 ρ).det else 0
  | .inr j => -w463397 ρ s j

omit [Fintype σ] [DecidableEq σ] in
theorem w865932 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) :
    aeval x (v882934 ρ).det = (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det := by
  rw [AlgHom.map_det]
  congr 1

theorem w240339 {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hT : v732650 ρ x v) (s : σ) (l : σ ⊕ ν) : aeval x (v882934 ρ).det * v s l = aeval x (w374670 ρ s l) := by
  rcases l with t | j
  · rw [hT.2.2.1 s t]
    by_cases hst : s = t <;> simp [w374670, hst]
  · set A : Matrix ν ν F := Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) with hA
    set c : ν → F := fun i => aeval x (pderiv (.inl s) (ρ i)) with hc
    have hw : A *ᵥ (fun j => v s (.inr j)) = -c := by
      funext i
      have h := hT.2.2.2 s i
      rw [Fintype.sum_sum_type] at h
      simp only [hT.2.2.1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
      simp only [Matrix.mulVec, dotProduct, hA, hc, Matrix.of_apply, Pi.neg_apply]
      rw [eq_neg_iff_add_eq_zero, add_comm]
      simpa [mul_comm] using h
    have w652731 : A.det • (fun j => v s (.inr j)) = -A.cramer c := by
      rw [← map_neg, Matrix.cramer_eq_adjugate_mulVec, ← hw, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have h := congrFun w652731 j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Matrix.cramer_apply] at h
    rw [w865932, h]
    simp only [w374670, w463397, map_neg, AlgHom.map_det]
    congr 2
    ext i k
    by_cases hk : k = j <;> simp [AlgHom.mapMatrix_apply, hk, hA, hc]

end w199437

section Quotients

open Matrix

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

omit [Fintype σ] [DecidableEq σ] in
theorem w926416 {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, v992012 g (ρ i)) :
    v992012 (Fintype.card ν * (2 * g + Fintype.card ν)) (v882934 ρ).det :=
  w975226 _ fun i _ => w954167 (hρ i) _

omit [Fintype σ] in
theorem w716749 {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, v992012 g (ρ i)) (s : σ)
    (l : σ ⊕ ν) : v992012 (Fintype.card ν * (2 * g + Fintype.card ν)) (w374670 ρ s l) := by
  rcases l with t | j
  · by_cases hst : s = t
    · simpa [w374670, hst] using w926416 hρ
    · simpa [w374670, hst] using w231464 (σ := σ ⊕ ν) (Fintype.card ν * (2 * g + Fintype.card ν))
  · refine w480969 (w975226 _ fun i k => ?_)
    simp only [Matrix.of_apply]
    split_ifs <;> exact w954167 (hρ i) _

theorem w592032 {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hT : v732650 ρ x v) (I : σ → σ ⊕ ν) (hx : ∀ t, x (I t) ≠ 0) :
    aeval x (∏ t, (v882934 ρ).det * X (I t)) * w015344 x v I =
      aeval x (Matrix.of fun s t => w374670 ρ s (I t)).det := by
  have hD : aeval x (v882934 ρ).det ≠ 0 := by rw [w865932]; exact hT.2.1
  have w841431 : (Matrix.of fun s t => v s (I t) / x (I t)) = Matrix.of fun s t =>
      (aeval x (v882934 ρ).det * x (I t))⁻¹ * aeval x (w374670 ρ s (I t)) := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, ← w240339 hT, div_eq_mul_inv, mul_inv]
    field_simp
  have w908846 := Matrix.det_mul_row (fun t => (aeval x (v882934 ρ).det * x (I t))⁻¹)
    (Matrix.of fun s t => aeval x (w374670 ρ s (I t)))
  simp only [Matrix.of_apply] at w908846
  rw [w015344, w841431, w908846, map_prod, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [map_mul, aeval_X]
  rw [Finset.prod_eq_one fun t _ => mul_inv_cancel₀ (mul_ne_zero hD (hx t)), one_mul, AlgHom.map_det]
  congr 1

theorem w933571 (g : ℕ) : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · calc 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ 4 * g ^ 3 + 4 * g ^ 2 + 4 * g + (g ^ 4 + 4 * g ^ 3 + 20 * g ^ 2 + 28 * g + 16) :=
          Nat.le_add_right _ _
      _ = (g + 2) ^ 4 := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

end Quotients

end w448835

open w448835 in
theorem w899681 : w448835 := by
  intro G G' hG g σ ν F _ _ _ _ _ ρ x v hcard hρ hT
  have hD : aeval x (v882934 ρ).det ≠ 0 := by rw [w865932]; exact hT.2.1
  rw [Fintype.card_sum] at hcard
  have h1 : G g ≤ G^[99] g := by simpa using hG.1.w324033 (i := 1) (j := 99) (b := g) (by norm_num) le_rfl
  have hB : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := ((w933571 g).trans (hG.1.2 g)).trans (h1.trans (hG.2 g))
  have hh : Fintype.card ν * (2 * g + Fintype.card ν) ≤ 3 * g ^ 2 := by
    calc Fintype.card ν * (2 * g + Fintype.card ν) ≤ g * (3 * g) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * g ^ 2 := by ring
  have w659220 : Fintype.card ν * (2 * g + Fintype.card ν) ≤ G' g := by
    refine hh.trans (le_trans ?_ hB)
    calc 3 * g ^ 2 ≤ 3 * g ^ 2 + (4 * g ^ 3 + g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
  refine ⟨fun v' hT' => ?_, fun s l => ⟨_, _, w586498 w659220 (w716749 hρ s l),
    w586498 w659220 (w926416 hρ), hD, w240339 hT s l⟩, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD ((w240339 hT' s l).trans (w240339 hT s l).symm)
  by_cases hz : ∃ t, x (I t) = 0
  · obtain ⟨t, ht⟩ := hz
    refine ⟨0, 1, w231464 _, w002415 _, by simp, ?_⟩
    rw [map_one, map_zero, one_mul, w015344]
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]
  push Not at hz
  refine ⟨_, _, w586498 ?_ (w975226 _ fun s t => w716749 hρ s (I t)),
    w586498 ?_ (w524220 Finset.univ _ fun t _ => w248387 (w926416 hρ) (w721313 (I t))),
    ?_, w592032 hT I hz⟩
  · calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + Fintype.card σ) ≤ g * (3 * g ^ 2 + g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + g) + (g ^ 3 + 3 * g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · rw [Finset.card_univ]
    calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + 1) ≤ g * (3 * g ^ 2 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + 1) + (g ^ 3 + 4 * g ^ 2 + 3 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · simp only [map_prod, map_mul, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun t _ => mul_ne_zero hD (hz t)

end w439130.V.w618655

module

public import P.M66684
import P.M87874
import P.M50206

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace w272062
open v746865 v747052.Sub Matrix
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

section Sums
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w079186 (S T : M.Sub ι) :
    w919496.v560712 (v747052.Sub.v361912 fun _ : J => S : M.Sub (ι × J)) (v747052.Sub.v361912 fun _ : J => T) =
      Fintype.card J * w919496.v560712 S T := by
  simp only [w919496.v560712, w322504.w230914, ← w875400, ← w110780, w322504.w476142, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_sub]

theorem w121337 (S T : M.Sub κ) :
    w919496.v560712 ((⊤ : M.Sub ι).w530411 S : M.Sub (ι ⊕ κ)) ((⊤ : M.Sub ι).w530411 T) = w919496.v560712 S T := by
  simp only [w919496.v560712, w322504.w230914, ← w264073, w353628, w322504.w008455, sup_idem, inf_idem,
    add_sub_add_left_eq_sub]
end Sums

def w630835 (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 2 * w894435 (m + n)

variable {A : v746865} (d : v622112 A) {I : Nat.Primes → Type}

structure w324360 (S : A.M.Sub ι) (X : ∀ P, I P → (A.res P).M.Sub ι) (ε : Nat.Primes → ℝ) (β : ℝ) : Prop where
  word : A.v968609 S
  nonneg : ∀ P, 0 ≤ ε P
  w319290 : ∀ s : Finset Nat.Primes, ∑ P ∈ s, ε P * Real.log P - d.deg S ≤ β
  w305471 : ∀ P i, w919496.v560712 (A.red P S) (X P i) ≤ 2 * ε P

theorem w532175 {S : A.M.Sub ι} (hS : A.v968609 S) (t : Matrix κ ι ℤ) {N : ℝ} (hN : 1 ≤ N)
    (ht : w027489 (w837720 ℚ t) N) (s : Finset Nat.Primes) :
    d.deg S + ∑ P ∈ s, A.w884184 P t S * Real.log P - w630835 (Fintype.card ι) (Fintype.card κ) N ≤
      d.deg (w373349 t S) + d.deg (v569334 t S) := by
  have w907786 := d.w001528 (v001272.triv A) t hS s (Finset.disjoint_empty_right _)
  have law := d.w843038 hS (zero_lt_one.trans_le hN) ht
  have rank : w322504.w553964 (w373349 t S) ≤ Fintype.card κ :=
    (w322504.w168669 le_top).trans_eq (by rw [w322504.w038050, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)
  simp only [d.w772610, mul_comm (Real.log _) (A.w884184 _ _ _)] at w907786
  rw [d.w830389 hS] at law
  rw [w630835]
  linarith

namespace w324360
variable {d} {S : A.M.Sub ι} {X : ∀ P, I P → (A.res P).M.Sub ι} {ε : Nat.Primes → ℝ} {β β' : ℝ}

theorem mono (h : w324360 d S X ε β) (le : β ≤ β') : w324360 d S X ε β' :=
  ⟨h.word, h.nonneg, fun s => (h.w319290 s).trans le, h.w305471⟩

theorem congr {X' : ∀ P, I P → (A.res P).M.Sub ι} (h : w324360 d S X ε β) (eq : ∀ P i, X' P i = X P i) :
    w324360 d S X' ε β :=
  ⟨h.word, h.nonneg, h.w319290, fun P i => eq P i ▸ h.w305471 P i⟩

theorem w572946 (h : w324360 d S X ε β) : -d.deg S ≤ β := by simpa using h.w319290 ∅

theorem v812981 (h : w324360 d S X ε β) (s : Finset Nat.Primes) : ∑ P ∈ s, ε P * Real.log P ≤ β := by
  linarith [h.w319290 s, d.nonpos S h.word]

theorem w427422 (h : w324360 d S X ε β) (J : Type) [Fintype J] :
    w324360 d (v747052.Sub.v361912 fun _ : J => S : A.M.Sub (ι × J)) (fun P i => v747052.Sub.v361912 fun _ : J => X P i)
      (fun P => Fintype.card J * ε P) (Fintype.card J * β) where
  word := w929122 fun _ => h.word
  nonneg P := mul_nonneg (Nat.cast_nonneg _) (h.nonneg P)
  w319290 s := by
    simp only [d.w195057 fun _ : J => h.word, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc,
      ← Finset.mul_sum, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (h.w319290 s) (Nat.cast_nonneg _)
  w305471 P i := by
    rw [w923937, w079186, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.w305471 P i) (Nat.cast_nonneg _)

theorem w986475 (h : w324360 d S X ε β) (κ : Type) [Fintype κ] :
    w324360 d (w550236 (⊤ : A.M.Sub κ) S) (fun P i => (⊤ : (A.res P).M.Sub κ).w530411 (X P i)) ε β where
  word := w999643 w515103 h.word
  nonneg := h.nonneg
  w319290 s := by
    rw [d.w530411 _ _ w515103 h.word, d.w379882, zero_add]
    exact h.w319290 s
  w305471 P i := by
    rw [w550236, A.w099784, w771813, w121337]
    exact h.w305471 P i

variable (t : Matrix κ ι ℤ) {N : ℝ}

theorem w373349 (h : w324360 d S X ε β) (hN : 1 ≤ N) (ht : w027489 (w837720 ℚ t) N) :
    w324360 d (w373349 t S) (fun P i => (X P i).map (w837720 _ t)) (fun P => ε P + A.w884184 P t S)
      (β + w630835 (Fintype.card ι) (Fintype.card κ) N) where
  word := w807091 _ h.word
  nonneg P := add_nonneg (h.nonneg P) ENNReal.toReal_nonneg
  w319290 s := by
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.w319290 s, w532175 d h.word t hN ht s, d.nonpos _ (w943417 t h.word)]
  w305471 P i := by
    linarith [w180512 P t S (X P i) (w892656 P (d.summable t S h.word)), h.w305471 P i,
      w919496.w678893 (A.red P (v569334 t S)) (X P i ⊓ v663963 (w837720 _ t) ⊥)]

theorem v569334 (h : w324360 d S X ε β) (hN : 1 ≤ N) (ht : w027489 (w837720 ℚ t) N) :
    w324360 d (v569334 t S) (fun P i => X P i ⊓ v663963 (w837720 _ t) ⊥) (fun P => ε P + A.w884184 P t S)
      (β + w630835 (Fintype.card ι) (Fintype.card κ) N) where
  word := w943417 t h.word
  nonneg P := add_nonneg (h.nonneg P) ENNReal.toReal_nonneg
  w319290 s := by
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.w319290 s, w532175 d h.word t hN ht s, d.nonpos _ (w807091 (w837720 ℚ t) h.word)]
  w305471 P i := by
    linarith [w180512 P t S (X P i) (w892656 P (d.summable t S h.word)), h.w305471 P i,
      w919496.w678893 (A.red P (v746865.w373349 t S)) ((X P i).map (w837720 _ t) : (A.res P).M.Sub κ)]

theorem v663963 (t : Matrix ι κ ℤ) (h : w324360 d S X ε β) (hN : 1 ≤ N) (ht : w027489 (w837720 ℚ t) N) :
    ∃ ε', w324360 d (S.v663963 (w837720 ℚ t) : A.M.Sub κ) (fun P i => (X P i).v663963 (w837720 _ t)) ε'
      (β + w630835 (Fintype.card κ + Fintype.card ι) (Fintype.card ι) N +
        w630835 (Fintype.card κ + Fintype.card ι) (Fintype.card κ) 1) := by
  classical
  have gate : w027489 (w837720 ℚ (w982506.v388986 t)) N := by
    rintro k (i | j)
    · simpa [w982506.v388986] using ht k i
    · by_cases h : k = j
      · simpa [w982506.v388986, h] using hN
      · simpa [w982506.v388986, h] using zero_le_one.trans hN
  have cast : ∀ (R : Type) [CommRing R],
      w837720 R (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ)) = fromCols 1 0 := fun R _ => by
    ext i (j | j) <;> simp [one_apply]
  have proj : w027489 (w837720 ℚ (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ))) 1 := by
    rintro k (i | j)
    · by_cases h : k = i <;> simp [h]
    · simp
  have w286316 := ((h.w986475 κ).v569334 (w982506.v388986 t) hN gate).w373349 _ le_rfl proj
  simp only [v746865.w373349, w982506.w660821, cast, w982506.w464356, w982506.w718283, Fintype.card_sum] at w286316
  exact ⟨_, w286316⟩

end w324360
end w272062
end w357961

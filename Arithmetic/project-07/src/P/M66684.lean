module

public import P.M45441
public import P.M60539
import P.M22145
import P.M87874

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace w982506
open v746865 v747052.Sub Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def v388986 {R : Type} [CommRing R] (t : Matrix κ ι R) : Matrix κ (ι ⊕ κ) R := fromCols t (-1)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem w464356 (R : Type) [CommRing R] (t : Matrix κ ι ℤ) : w837720 R (v388986 t) = v388986 (w837720 R t) := by
  ext k (i | j) <;> simp [v388986, one_apply]

section Graph
variable {K : Type} [Field K] {M : w322504.{0} K} (t : Matrix κ ι K) (Λ : M.Sub κ)

abbrev v076777 : M.Sub (ι ⊕ κ) := (⊤ : M.Sub ι).w530411 Λ ⊓ v663963 (v388986 t) ⊥

omit [DecidableEq ι] in
theorem v714250 {x : ι ⊕ κ → M.W} : x ∈ (v076777 t Λ).1 ↔
    (fun k => x (.inr k)) ∈ Λ.1 ∧ v089970 M.W t (fun i => x (.inl i)) = fun k => x (.inr k) := by
  simp only [v695908, w509559, v900321, true_and, v205885, v860310, v388986, w015096, w680580, v834731,
    add_neg_eq_zero]

theorem w718283 : (v076777 t Λ).map (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) = Λ.v663963 t := by
  refine w998530 fun y => ?_
  simp only [v501117, v714250, v205885, w015096, v834731, w237600, add_zero]
  constructor
  · rintro ⟨x, ⟨hx, e⟩, rfl⟩
    exact e ▸ hx
  · exact fun hy => ⟨Sum.elim y (v089970 M.W t y), ⟨hy, rfl⟩, rfl⟩

theorem w277051 : v076777 t Λ ⊓ v663963 (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) ⊥ = ⊥ := by
  refine le_bot_iff.1 fun x hx => v860310.2 ?_
  obtain ⟨hx, h₀⟩ := v695908.1 hx
  rw [v205885, v860310, w015096, v834731, w237600, add_zero] at h₀
  have h₁ := ((v714250 t Λ).1 hx).2
  rw [h₀, map_zero] at h₁
  funext j
  cases j with
  | inl i => exact congrFun h₀ i
  | inr k => exact (congrFun h₁ k).symm

theorem w923097 : w322504.w553964 (v076777 t Λ) = w322504.w553964 (M := M) (Λ.v663963 t) := by
  rw [w322504.w361357 (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)), w718283, w277051, w322504.w629957, add_zero]

omit [DecidableEq ι] in
theorem w030946 (h : (⊤ : M.Sub ι).map t = ⊤) : ((⊤ : M.Sub ι).w530411 Λ).map (v388986 t) = ⊤ := by
  rw [v388986, w182493, h, top_sup_eq]
end Graph

variable {A : v746865} (t : Matrix κ ι ℤ) {Λ : A.M.Sub κ}

omit [DecidableEq ι] in
theorem w660821 (Λ : A.M.Sub κ) : v569334 (v388986 t) (w550236 ⊤ Λ) = v076777 (w837720 ℚ t) Λ := by
  rw [v569334, w464356]

theorem w869948 (d : v622112 A) (hΛ : A.v968609 Λ) (P : Nat.Primes) :
    w322504.w553964 (M := (A.res P).M) ((A.red P Λ).v663963 (w837720 _ t)) - w322504.w553964 (M := A.M) (Λ.v663963 (w837720 ℚ t)) ≤
      A.w884184 P (v388986 t) (w550236 ⊤ Λ) := by
  obtain ⟨hle, hrel⟩ := A.w738573 P (v388986 t) (w550236 ⊤ Λ)
  have image := ENNReal.toReal_mono (w892656 P (d.summable (v388986 t) _ (w999643 w515103 hΛ))) hrel
  have below := w322504.w361357 (w837720 ℚ (v388986 t)) (w550236 (⊤ : A.M.Sub ι) Λ)
  have above := w322504.w361357 (w837720 (w637941 P) (v388986 t)) (A.red P (w550236 (⊤ : A.M.Sub ι) Λ))
  rw [w322504.w462199 hle, A.w884336, ← w868590] at image
  rw [A.w884336] at above
  rw [← w923097, ← w923097, v076777, v076777, ← w464356, ← w464356, ← w771813 P, ← A.w099784]
  linarith

variable (d : v622112 A) (ν : v001272 A)

theorem w476109 (hΛ : A.v968609 Λ) : d.w733565 ν (v569334 (v388986 t) (w550236 ⊤ Λ)) ≤
    d.w733565 ν (Λ.v663963 (w837720 ℚ t) : A.M.Sub ι) + w894435 (Fintype.card ι + Fintype.card κ) := by
  have hK := w943417 (v388986 t) (w999643 w515103 hΛ)
  have cast : w837720 ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
    ext i (j | j) <;> simp [one_apply]
  have w907786 := d.w001528 ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅ (Finset.disjoint_empty_left _)
  have cut := d.w638775 hK
  rw [← cast, d.w830389 hK] at cut
  rw [w660821] at w907786 cut ⊢
  rw [v569334, w373349, cast, w277051, w718283, d.w000748, Finset.sum_empty] at w907786
  linarith

def w194281 (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 3 * w894435 (m + 2 * n)

theorem w800544 (hΛ : A.v968609 Λ) {N : ℝ} (hN : 1 ≤ N) (ht : w027489 (w837720 ℚ t) N) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp) :
    d.w733565 ν Λ - d.w733565 ν (w373349 (v388986 t) (w550236 ⊤ Λ)) + ∑ ℓ ∈ s, Real.log ℓ * A.w884184 ℓ (v388986 t) (w550236 ⊤ Λ) -
      w194281 (Fintype.card ι) (Fintype.card κ) N ≤ d.w733565 ν (Λ.v663963 (w837720 ℚ t) : A.M.Sub ι) := by
  have hS : A.v968609 (w550236 (⊤ : A.M.Sub ι) Λ) := w999643 w515103 hΛ
  have norm : w027489 (w837720 ℚ (v388986 t)) N := by
    rintro k (i | j)
    · simpa [v388986] using ht k i
    · by_cases h : k = j
      · simpa [v388986, h] using hN
      · simpa [v388986, h] using zero_le_one.trans hN
  have w907786 := d.w001528 ν (v388986 t) hS s hs
  have law := d.w843038 hS (zero_lt_one.trans_le hN) norm
  have cut := w476109 t d ν hΛ
  have rank : w322504.w553964 (w373349 (v388986 t) (w550236 ⊤ Λ)) ≤ Fintype.card κ :=
    (w322504.w168669 le_top).trans_eq (by rw [w322504.w038050, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)
  have mono : w894435 (Fintype.card ι + Fintype.card κ) ≤ w894435 (Fintype.card ι + 2 * Fintype.card κ) := w818903 (by omega)
  rw [d.w830389 hS, Fintype.card_sum, add_assoc, ← two_mul] at law
  rw [d.w582360 ν w515103 hΛ, d.w780555, zero_add] at w907786
  rw [w194281]
  linarith

end w982506
end w357961

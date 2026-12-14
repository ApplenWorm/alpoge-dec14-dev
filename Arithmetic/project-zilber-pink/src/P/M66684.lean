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
  ext k (i | k')
  · simp [v388986]
  · by_cases h : k = k' <;> simp [v388986, h]

section Graph
variable {K : Type} [Field K] {M : w322504.{0} K} (t : Matrix κ ι K) (Λ : M.Sub κ)

abbrev v076777 : M.Sub (ι ⊕ κ) := (⊤ : M.Sub ι).w530411 Λ ⊓ v663963 (v388986 t) ⊥

omit [DecidableEq ι] in
theorem v714250 {x : ι ⊕ κ → M.W} : x ∈ (v076777 t Λ).1 ↔
    (fun k => x (.inr k)) ∈ Λ.1 ∧ v089970 M.W t (fun i => x (.inl i)) = fun k => x (.inr k) := by
  simp only [v747052.Sub.v105341, Submodule.mem_inf, v747052.Sub.w509559, v747052.Sub.v909321, Submodule.mem_top,
    true_and, v747052.Sub.v205885, v747052.Sub.v254729, Submodule.mem_bot, v388986, w015096, w680580,
    v834731, add_neg_eq_zero]

theorem w718283 : (v076777 t Λ).map (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) = Λ.v663963 t := by
  refine v747052.Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h₁, h₂⟩ := (v714250 t Λ).1 hx
    rwa [v747052.Sub.v205885, w015096, v834731, w237600, add_zero, h₂]
  · refine ⟨Sum.elim y (v089970 M.W t y), (v714250 t Λ).2 ⟨hy, rfl⟩, ?_⟩
    rw [w015096, v834731, w237600, add_zero]; rfl

theorem w277051 : v076777 t Λ ⊓ v663963 (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) ⊥ = ⊥ := by
  refine eq_bot_iff.2 fun x ⟨hg, hp⟩ => ?_
  have h0 : (fun i => x (.inl i)) = 0 := by simpa [v747052.Sub.v205885, w015096] using hp
  have hx := h0 ▸ (v714250 t Λ).1 hg
  ext (i | k)
  exacts [congrFun h0 i, by simpa using (congrFun hx.2 k).symm]

theorem w923097 : w322504.w553964 (v076777 t Λ) = w322504.w553964 (M := M) (Λ.v663963 t) := by
  rw [w322504.w361357 (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)), w718283, w277051, w322504.w629957,
    add_zero]

omit [DecidableEq ι] in
theorem w030946 (h : (⊤ : M.Sub ι).map t = ⊤) : ((⊤ : M.Sub ι).w530411 Λ).map (v388986 t) = ⊤ := by
  rw [v388986, v747052.Sub.w182493, h, top_sup_eq]
end Graph

variable {A : v746865} (t : Matrix κ ι ℤ) {Λ : A.M.Sub κ}

omit [DecidableEq ι] in
theorem w660821 (Λ : A.M.Sub κ) : v569334 (v388986 t) (w550236 ⊤ Λ) = v076777 (w837720 ℚ t) Λ := by
  rw [v746865.v569334, w464356]

theorem w869948 (d : v622112 A) (hΛ : A.v968609 Λ) (P : Nat.Primes) :
    w322504.w553964 (M := (A.res P).M) ((A.red P Λ).v663963 (w837720 _ t)) - w322504.w553964 (M := A.M) (Λ.v663963 (w837720 ℚ t)) ≤
      A.w884184 P (v388986 t) (w550236 ⊤ Λ) := by
  set S : A.M.Sub (ι ⊕ κ) := w550236 ⊤ Λ with hS
  have hQ := w322504.w361357 (w837720 ℚ (v388986 t)) S
  rw [show S ⊓ v663963 (w837720 ℚ (v388986 t)) ⊥ = v569334 (v388986 t) S from rfl, hS, w660821, w923097, ← hS] at hQ
  have w418967 : A.red P S = (⊤ : (A.res P).M.Sub ι).w530411 (A.red P Λ) := by
    rw [hS, w550236, A.w099784, v746865.w771813]
  have hK := w322504.w361357 (w837720 _ (v388986 t)) (A.red P S)
  rw [w464356, w418967, w923097, ← w418967, ← w464356, A.w884336] at hK
  have hr := ENNReal.toReal_mono (v746865.w892656 P
    (d.summable _ _ (v746865.w999643 v746865.w515103 hΛ))) (A.w738573 P (v388986 t) S).2
  rw [w322504.w462199 (A.w738573 P (v388986 t) S).1, A.w884336] at hr
  rw [v746865.w868590]; linarith

variable (d : v622112 A) (ν : v001272 A)

theorem w476109 (hΛ : A.v968609 Λ) : d.w733565 ν (v569334 (v388986 t) (w550236 ⊤ Λ)) ≤
    d.w733565 ν (Λ.v663963 (w837720 ℚ t) : A.M.Sub ι) + w894435 (Fintype.card ι + Fintype.card κ) := by
  have hG := v746865.w943417 (v388986 t) (v746865.w999643 v746865.w515103 hΛ)
  set p := fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)
  have hp : w837720 ℚ p = fromCols 1 0 := by ext i (j | j) <;> simp [p, Matrix.one_apply]
  have h := d.w001528 ν p hG ∅ (Finset.disjoint_empty_left _)
  have w573381 := d.w638775 hG
  rw [← d.w830389 hG, hp] at h
  rw [w660821] at h w573381 ⊢
  rw [v746865.v569334, v746865.w373349, hp, w277051, w718283, d.w000748] at h
  simp only [Finset.sum_empty, add_zero, sub_zero] at h
  linarith

def w194281 (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 3 * w894435 (m + 2 * n)

theorem w800544 (hΛ : A.v968609 Λ) {N : ℝ} (hN : 1 ≤ N) (ht : w027489 (w837720 ℚ t) N) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp) :
    d.w733565 ν Λ - d.w733565 ν (w373349 (v388986 t) (w550236 ⊤ Λ)) + ∑ ℓ ∈ s, Real.log ℓ * A.w884184 ℓ (v388986 t) (w550236 ⊤ Λ) -
      w194281 (Fintype.card ι) (Fintype.card κ) N ≤ d.w733565 ν (Λ.v663963 (w837720 ℚ t) : A.M.Sub ι) := by
  have hS := v746865.w999643 (v746865.w515103 (ι := ι)) hΛ
  have h := d.w001528 ν (v388986 t) hS s hs
  have hk := w476109 t d ν hΛ
  have hn : w027489 (w837720 ℚ (v388986 t)) N := by
    rw [w464356]; rintro k (i | k')
    · simpa [v388986] using ht k i
    · by_cases e : k = k' <;> simp [v388986, e, hN, zero_le_one.trans hN]
  have w573381 := d.w843038 hS (by linarith) hn
  rw [d.w830389 hS, Fintype.card_sum, add_assoc, ← two_mul] at w573381
  have hl := w322504.w168669 (M := A.M) (le_top : (w550236 ⊤ Λ).map (w837720 ℚ (v388986 t)) ≤ ⊤)
  rw [w322504.w038050, A.mass, mul_one] at hl
  have := mul_le_mul_of_nonneg_right hl (Real.log_nonneg hN)
  have hm : w894435 (Fintype.card ι + Fintype.card κ) ≤ w894435 (Fintype.card ι + 2 * Fintype.card κ) :=
    w818903 (by omega)
  rw [d.w582360 ν v746865.w515103 hΛ, d.w780555, zero_add] at h
  unfold w194281
  linarith

end w982506
end w357961

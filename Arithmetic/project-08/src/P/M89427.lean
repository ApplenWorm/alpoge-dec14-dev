module

public import P.M50779
public import P.M26162
public import P.M88711

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w167928
open v746865

section w406757
variable {ι ι' : Type} (e : Option ι' ≃ ι)

open Classical in
def w996387 : Matrix ι ι' ℤ := fun k j => if k = e (some j) then 1 else 0
def w252865 (v : ι' → ℤ) : ι → ℤ := fun k => (e.symm k).elim 1 v
open Classical in
def w737665 : Matrix Unit ι ℤ := fun _ k => if k = e none then 1 else 0

theorem w541886 (v : ι' → ℤ) : w252865 e v (e none) = 1 := by simp [w252865]
theorem w964723 (v : ι' → ℤ) (j : ι') : w252865 e v (e (some j)) = v j := by simp [w252865]

variable [Fintype ι']
theorem w115550 (u : ι' → ℤ) : (w996387 e).mulVec u (e none) = 0 := by
  simp [w996387, Matrix.mulVec, dotProduct]
theorem w937404 (u : ι' → ℤ) (j : ι') : (w996387 e).mulVec u (e (some j)) = u j := by
  classical
  simp [w996387, Matrix.mulVec, dotProduct]

def w974751 {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ) : Matrix ι (Fin (n + 1)) ℤ :=
  fun k => Fin.cons (w252865 e v k) fun i => (w996387 e).mulVec (fun j => w j i) k

variable {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ)
theorem w089046 (k : ι) : w974751 e v w k 0 = w252865 e v k := rfl
theorem w131746 (k : ι) (i : Fin n) :
    w974751 e v w k i.succ = (w996387 e).mulVec (fun j => w j i) k := rfl

theorem w845504 : w537560 (w974751 e v w) (e none) = 1 := by
  simp [w537560, Fin.sum_univ_succ, w089046, w131746, w541886, w115550]
theorem w815640 (j : ι') :
    w537560 (w974751 e v w) (e (some j)) = (if v j = 0 then 0 else 1) + w537560 w j := by
  simp [w537560, Fin.sum_univ_succ, w089046, w131746, w964723, w937404]

theorem w511748 [Fintype ι] (f : ι → ℝ) : ∑ k, f k = f (e none) + ∑ j, f (e (some j)) := by
  rw [← e.sum_comp, Fintype.sum_option]

end w406757

variable {A : v746865} {ι κ : Type} [Fintype ι] [Fintype κ]

def index (ℓ : Nat.Primes) (S' S : A.M.Sub ι) (v : ι → ℤ) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.w199037 ℓ S') (A.w199037 ℓ S ⊔ v747052.Sub.v345744 v (A.pl ℓ).T.o)

theorem w818011 (ℓ : Nat.Primes) (S : A.M.Sub ι) : A.w199037 ℓ S ≤ (A.pl ℓ).T.o.pow ι := (A.w087250 ℓ S).1.2.1

theorem w373948 (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) (T : A.M.Sub κ) :
    A.w199037 ℓ (T.v663963 (w837720 ℚ s)) = (A.pl ℓ).T.o.pow ι ⊓ (A.w199037 ℓ T).v663963 s := by
  have := A.w373948 ℓ s ⊤ T
  rwa [top_inf_eq, w557385] at this

section Step
variable [DecidableEq ι] [DecidableEq κ] {s : Matrix κ ι ℤ} {r : Matrix ι κ ℤ} {c : ι → ℤ} {d : Matrix Unit ι ℤ}
  (h : v265048 s r c d)
include h

theorem v265048.w394779 (ℓ : Nat.Primes) (S : A.M.Sub ι) :
    index ℓ ((w373349 s S).v663963 (w837720 ℚ s)) S c = A.w546686 ℓ s S := by
  rw [index, w373948, ← h.v466605 _ (w818011 ℓ S)]
  exact h.w966431 _ _ (w818011 ℓ _) _

theorem v265048.v994119 (ℓ : Nat.Primes) (T' T : A.M.Sub κ) (u : κ → ℤ) :
    index ℓ (T'.v663963 (w837720 ℚ s)) (T.v663963 (w837720 ℚ s)) (r.mulVec u) = index ℓ T' T u := by
  rw [index, w373948, w373948, ← h.w616772]
  exact h.w966431 _ _ (w818011 ℓ _) _

theorem v265048.w959968 (S : A.M.Sub ι) :
    (w373349 s S).v663963 (w837720 ℚ s) = S ⊔ v747052.Sub.v345744 (fun k => (c k : ℚ)) ⊤ := by
  have := (h.v508012 (Int.castRingHom ℚ)).v466605 ⊤ (Z := S) (le_top.trans v668818.ge)
  rwa [v668818, top_inf_eq] at this

theorem v265048.w920525 (T : A.M.Sub κ) (u : κ → ℤ) :
    (T ⊔ v747052.Sub.v345744 (fun j => (u j : ℚ)) ⊤).v663963 (w837720 ℚ s) =
      T.v663963 (w837720 ℚ s) ⊔ v747052.Sub.v345744 (fun k => (r.mulVec u k : ℚ)) ⊤ := by
  have := (h.v508012 (Int.castRingHom ℚ)).w616772 ⊤ T fun j => (u j : ℚ)
  rw [v668818, top_inf_eq, top_inf_eq] at this
  have hcast : (fun k => (r.mulVec u k : ℚ)) = (r.map (Int.castRingHom ℚ)).mulVec fun j => (u j : ℚ) := by
    funext k
    simp [Matrix.mulVec, dotProduct]
  rw [hcast]
  exact this

theorem v265048.w878902 (hc : Fintype.card ι = Fintype.card κ + 1) (T : A.M.Sub κ) :
    w322504.w553964 (M := A.M) (T.v663963 (w837720 ℚ s)) = w322504.w553964 T + 1 := by
  rw [← A.mass]
  exact (h.v508012 (Int.castRingHom ℚ)).w114372 A.M hc T

end Step

structure w167986 (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) {n : ℕ} (v : Matrix ι (Fin n) ℤ)
    (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ) : Prop where
  first : T 0 = S
  next : ∀ i : Fin n, T (i + 1) = T i ⊔ v747052.Sub.v345744 (fun j => (v j i : ℚ)) ⊤
  last : T n = ⊤
  w250974 : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j
  ind : X = ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
    ∑ i : Fin n, index ℓ (T (i + 1)) (T i) fun j => v j i
  score : y = ∑ j, a j - ∑ i : Fin n, lam i * (w322504.w553964 (T (i + 1)) - w322504.w553964 (T i)) -
    ∑ j, Real.log (c j + w537560 v j : ℕ)

omit [Fintype ι] in
theorem w373873 [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' :=
  w208474 fun x => by
    rw [Subsingleton.elim x 0]
    exact iff_of_true S.1.zero_mem S'.1.zero_mem

theorem w167986.v509967 [IsEmpty ι] (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) :
    w167986 S a c 0 0 (n := 0) 0 (fun _ => S) 0 where
  first := rfl
  next i := i.elim0
  last := w373873 _ _
  w250974 _ i := i.elim0
  ind := by simp
  score := by simp

theorem w167986.v189870 [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) {u : κ → ℤ} {s : Matrix κ ι ℤ}
    (hs : v265048 s (w996387 e) (w252865 e u) (w737665 e)) {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
    {X : ℝ≥0∞} {y : ℝ} (hu : ∀ j, u j ≠ 0 → Real.log |(u j : ℝ)| ≤ a (e none) - a (e (some j)))
    {n : ℕ} {v : Matrix κ (Fin n) ℤ} {T : ℕ → A.M.Sub κ} {lam : Fin n → ℝ}
    (h : w167986 (w373349 s S) (fun j => a (e (some j))) (fun j => c (e (some j)) + if u j = 0 then 0 else 1)
      X y v T lam) :
    w167986 S a c (A.w752167 s S + X) (y + a (e none) * (w322504.w553964 S - w322504.w553964 (w373349 s S)) - Real.log (1 + c (e none)))
      (w974751 e u v) (fun i => i.rec S fun i _ => (T i).v663963 (w837720 ℚ s)) (Fin.cons (a (e none)) lam) := by
  have hcard : Fintype.card ι = Fintype.card κ + 1 := by rw [← Fintype.card_congr e, Fintype.card_option]
  refine ⟨rfl, fun i => ?_, ?_, fun k i => ?_, ?_, ?_⟩
  · refine i.cases ?_ fun i => ?_
    · change (T 0).v663963 (w837720 ℚ s) = _
      rw [h.first]
      exact hs.w959968 S
    · change (T (i + 1)).v663963 (w837720 ℚ s) = _
      rw [h.next i]
      exact hs.w920525 _ _
  · change (T n).v663963 (w837720 ℚ s) = ⊤
    rw [h.last]
    exact v726718 _
  · obtain ⟨k, rfl⟩ := e.surjective k
    refine i.cases ?_ fun i => ?_ <;> cases k with
    | none => simp [w089046, w131746, w541886, w115550]
    | some j =>
      simp only [w089046, w131746, w964723, w937404, Fin.cons_zero, Fin.cons_succ]
      first | exact hu j | exact h.w250974 j i
  · rw [h.ind, w752167, ← ENNReal.tsum_add]
    refine tsum_congr fun ℓ => ?_
    rw [← mul_add, Fin.sum_univ_succ, ← hs.w394779 ℓ S, ← h.first]
    congr 2
    exact Finset.sum_congr rfl fun i _ => (hs.v994119 ℓ _ _ _).symm
  · rw [h.score, w511748 e, w511748 e, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, hs.w878902 hcard, h.first,
      w845504, w815640, add_assoc, add_sub_add_right_eq_sub, Nat.rec_zero]
    rw [Nat.cast_add (c (e none)), Nat.cast_one, add_comm (c (e none) : ℝ)]
    ring

theorem w167986.w044907 {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.v160903) {a : ι → ℝ} {c : ι → ℕ} {X : ℝ≥0∞}
    {y : ℝ} {n : ℕ} {v : Matrix ι (Fin n) ℤ} {T : ℕ → A.M.Sub ι} {lam : Fin n → ℝ}
    (h : w167986 (w904492.w264436 U) a c X y v T lam) :
    X ≠ ∞ ∧ X.toReal + y ≤ ∑ j, (a j * w322504.w553964 (U j) + Real.binEntropy (w322504.w553964 (U j))) := by
  classical
  obtain ⟨w, hw, hle⟩ := A.w626813 n U v T hU h.first h.next h.last
  have hX : X ≤ ENNReal.ofReal (w082968 (Matrix.fromCols (1 : Matrix ι ι ℤ) v) w) := h.ind.le.trans hle
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX, ?_⟩
  have h1 := ENNReal.toReal_le_of_le_ofReal (w575105 hw) hX
  have h2 := w640246 hw h.w250974 c
  rw [h.score]
  linarith

end w167928
end w357961

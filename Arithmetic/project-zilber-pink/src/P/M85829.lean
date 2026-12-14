module
public import P.M89238
public import P.M60539
public import P.M26432

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w081155
open v747052.Sub w322504
universe u

variable {K : Type} [Field K] {M : w322504.{u} K} {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

theorem w847496 (A : M.Sub ρ) : 0 ≤ w553964 A := ENNReal.toReal_nonneg
theorem w168669 {A B : M.Sub ρ} (h : A ≤ B) : w553964 A ≤ w553964 B := w919496.w472769 h

theorem w112482 (t : Matrix ρ' ρ K) (A B : M.Sub ρ) :
    w919496.rel (L := M.Sub ρ') (A.map t) (B.map t) ≤ w919496.rel A B := by
  rw [← w322504.w377411, ← w322504.w377411]
  exact ENNReal.toReal_mono (w322504.w306537 _ _) (M.w112482 t A B)

theorem w386273 (t : Matrix ρ' ρ K) {A B : M.Sub ρ} (h : B ≤ A) :
    w553964 (M := M) (A.map t) - w553964 (M := M) (B.map t) ≤ w553964 A - w553964 B := by
  have e := w112482 (M := M) t A B
  simp only [w919496.rel, w322504.w230914, inf_eq_right.2 h, inf_eq_right.2 (v747052.Sub.v146988 t h)] at e
  exact e

theorem w300050 (t : Matrix ρ' ρ K) (A : M.Sub ρ) : w553964 (M := M) (A.map t) ≤ w553964 A := w322504.w300050 t A

theorem w323175 [DecidableEq ρ] {t : Matrix ρ' ρ K} {s : Matrix ρ ρ' K} (h : s * t = 1) (A : M.Sub ρ) :
    w553964 (M := M) (A.map t) = w553964 A := by
  rw [w322504.w361357 t A, v747052.Sub.v751309 h, inf_bot_eq, w322504.w629957, add_zero]

section
omit [Fintype κ] [Fintype κ']
theorem w844134 (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) (i : κ) :
    v345744 (fun j => (v j i : K)) (U i) ≤ w104239 v U :=
  le_iSup (fun i => v747052.Sub.v345744 (fun j => (v j i : K)) (U i)) i

theorem w100862 {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit} {S : M.Sub ρ}
    (h : ∀ i, v345744 (fun j => (v j i : K)) (U i) ≤ S) : w104239 v U ≤ S := iSup_le h

theorem w646740 (v : Matrix ρ κ ℤ) : Monotone (w104239 (M := M) v) := fun _ _ h =>
  w100862 fun i => (v747052.Sub.w766337 _ (h i)).trans (w844134 v _ i)

theorem w160644 (v : Matrix ρ κ ℤ) : w104239 (M := M) v ⊥ = ⊥ :=
  le_bot_iff.1 (w100862 fun _ => (v747052.Sub.v985778 _).le)

theorem w785837 [DecidableEq ρ] {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit}
    (h : ∀ j, ∃ i, U i = ⊤ ∧ ∀ j', v j' i = if j' = j then 1 else 0) : w104239 v U = ⊤ := by
  choose f hf using h
  refine top_unique (le_trans (v747052.Sub.w432579.2 fun x _ => ?_) (iSup_le fun j => w844134 v U (f j)))
  rw [w322504.v958654]
  have e : x = ∑ j, fun j' => ((v j' (f j) : ℤ) : K) • x j := by
    funext j'
    simp [Finset.sum_apply, hf]
  rw [e]
  exact Submodule.sum_mem_iSup fun j => v747052.Sub.w972515.2 ⟨x j, by rw [(hf j).1]; exact v747052.Sub.v900321 _, rfl⟩

theorem w581486 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (w573381 : w803745 v) : w104239 (M := M) v ⊤ = ⊤ :=
  w785837 fun j => (w573381 j).imp fun _ hi => ⟨rfl, hi⟩

theorem w859312 (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    (w104239 v U).map (w837720 K p) = w104239 (p * v) U := by
  simp only [w104239, w322504.v818941, v747052.Sub.w818639]
  congr 1
  funext i
  congr 1
  funext j
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem w198511 (v : Matrix ρ κ ℤ) (v' : Matrix ρ κ' ℤ) (U : κ ⊕ κ' → M.Sub Unit) :
    w104239 (Matrix.fromCols v v') U = w104239 v (fun i => U (.inl i)) ⊔ w104239 v' fun i => U (.inr i) := by
  simp only [w104239, iSup_sum, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]

theorem w978926 (U : κ → M.Sub Unit) : w104239 (0 : Matrix ρ κ ℤ) U = ⊥ :=
  le_bot_iff.1 <| w100862 fun i => by
    show (U i).map _ ≤ ⊥
    convert (v747052.Sub.w679744 (U i)).le using 2
    ext
    simp

theorem w842269 {q : K} (hq : q ≠ 0) (w : ρ → K) (U : M.Sub Unit) : v345744 (fun j => q * w j) U = v345744 w U := by
  have e : (Matrix.of fun j (_ : Unit) => q * w j) = q • Matrix.of fun j (_ : Unit) => w j := by ext; simp
  simp only [v747052.Sub.v345744]
  rw [e, v747052.Sub.w583701 (IsUnit.mk0 q hq)]
end

private theorem w595475 (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    w104239 v U = (v747052.Sub.v361912 U).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 : K)) :=
  w322504.w191203 (w837720 K v) U

theorem w942679 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    w919496.rel (w104239 v U) (w104239 v V) ≤ ∑ i, w919496.rel (U i) (V i) := by
  rw [w595475, w595475]
  refine (w112482 _ _ _).trans ?_
  rw [← w322504.w377411, M.w867298, ENNReal.toReal_sum fun _ _ => w322504.w306537 _ _]
  exact (Finset.sum_congr rfl fun i _ => w322504.w377411 _ _).le

theorem w665935 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    w553964 (w104239 v U) - w553964 (w104239 v V) ≤ ∑ i, w919496.rel (U i) (V i) := by
  have e := w942679 v U V
  simp only [w919496.rel, w322504.w230914] at e ⊢
  linarith [w168669 (M := M) (inf_le_right : w104239 v U ⊓ w104239 v V ≤ w104239 v V)]

theorem w225972 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) (h : V ≤ U) :
    w553964 (w104239 v U) - w553964 (w104239 v V) ≤ ∑ i, (w553964 (U i) - w553964 (V i)) :=
  (w665935 v U V).trans_eq <| Finset.sum_congr rfl fun i _ => by
    rw [w919496.rel, inf_eq_right.2 (h i)]; rfl

theorem w788181 [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    w553964 (w104239 (1 : Matrix ρ ρ ℤ) U) = ∑ j, w553964 (U j) := by
  rw [w595475, w323175 (s := Matrix.of fun (p : Unit × ρ) k => ((1 : Matrix ρ ρ ℤ) k p.2 : K)),
    w322504.w476142]
  ext ⟨⟨⟩, j⟩ ⟨⟨⟩, j'⟩
  simp [Matrix.mul_apply, Matrix.one_apply, @eq_comm _ j']

omit [Fintype κ'] in
theorem w545366 (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ) {U : κ → M.Sub Unit} {U' : κ' → M.Sub Unit}
    (h : ∀ i i', q i i' ≠ 0 → U' i' ≤ U i) : w104239 (v * q) U' ≤ w104239 v U :=
  w100862 fun i' => v747052.Sub.w432579.2 fun x hx => by
    obtain ⟨y, hy, hxy⟩ := v747052.Sub.w972515.1 hx
    have e : x = ∑ i, fun j => (v j i : K) • ((q i i' : K) • y) := by
      rw [hxy]
      funext j
      simp [Matrix.mul_apply, Finset.sum_apply, Finset.sum_smul, mul_smul]
    rw [e]
    refine (w104239 v U).1.sum_mem fun i _ => ?_
    by_cases hq : q i i' = 0
    · convert (w104239 v U).1.zero_mem using 1; funext j; simp [hq]
    · exact v747052.Sub.w432579.1 (w844134 v U i) _ (v747052.Sub.w972515.2
        ⟨_, v747052.Sub.w432579.1 (h i i' hq) _ ((U' i').1.smul_mem (q i i' : K) hy), rfl⟩)

section Blocks
omit [Fintype κ] [Fintype κ']
variable [DecidableEq ρ] [DecidableEq ρ'] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
  (U : κ ⊕ κ' → M.Sub Unit)

omit [DecidableEq ρ'] in
private theorem w241833 (V : κ → M.Sub Unit) :
    w553964 (w104239 (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) V) = w553964 (w104239 v V) := by
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    rw [Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  rw [e, ← w859312, w323175 (s := w837720 K (Matrix.fromCols (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ ρ' ℤ)))]
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem w651768 : w553964 (w104239 v fun i => U (.inl i)) + w553964 (w104239 v' fun i => U (.inr i)) ≤
    w553964 (w104239 (Matrix.fromBlocks v w 0 v') U) := by
  set X := w104239 (Matrix.fromBlocks v w 0 v') U
  let P : Matrix ρ' (ρ ⊕ ρ') ℤ := Matrix.fromCols 0 1
  have hP : P * Matrix.fromBlocks v w 0 v' = Matrix.fromCols 0 v' := by
    ext i (j | j) <;> simp [P, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hP0 : P * Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = 0 := by
    ext i j
    simp [P, Matrix.mul_apply, Fintype.sum_sum_type]
  have w428092 : X.map (w837720 K P) = w104239 v' fun i => U (.inr i) := by
    rw [w859312, hP, w198511, w978926, bot_sup_eq]
  have w441061 : w104239 (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) (fun i => U (.inl i)) ≤
      X ⊓ v747052.Sub.v663963 (w837720 K P) ⊥ := by
    refine le_inf (w100862 fun i => ?_) (v747052.Sub.w122697.1 (by rw [w859312, hP0, w978926]))
    have e : (fun j => ((Matrix.fromRows v (0 : Matrix ρ' κ ℤ) j i : ℤ) : K)) =
        fun j => ((Matrix.fromBlocks v w 0 v' j (.inl i) : ℤ) : K) := by
      funext j; cases j <;> simp
    rw [e]; exact w844134 _ U (.inl i)
  have := w322504.w361357 (w837720 K P) X
  rw [w428092] at this
  linarith [w168669 w441061, w241833 (ρ' := ρ') v fun i => U (.inl i)]

theorem w486678 : w553964 (w104239 (Matrix.fromBlocks v 0 0 v') U) =
    w553964 (w104239 v fun i => U (.inl i)) + w553964 (w104239 v' fun i => U (.inr i)) := by
  refine le_antisymm ((w168669 (w100862 ?_)).trans (w322504.w008455 _ _).le) (w651768 v 0 v' U)
  intro i
  refine v747052.Sub.w432579.2 fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := v747052.Sub.w972515.1 hx
  subst hxy
  refine v747052.Sub.w509559.2 ⟨?_, ?_⟩ <;> rcases i with i | i
  · exact v747052.Sub.w432579.1 (w844134 v _ i) _ (v747052.Sub.w972515.2 ⟨y, hy, by funext j; simp⟩)
  · convert (w104239 v fun i => U (.inl i)).1.zero_mem using 1; funext j; simp
  · convert (w104239 v' fun i => U (.inr i)).1.zero_mem using 1; funext j; simp
  · exact v747052.Sub.w432579.1 (w844134 v' _ i) _ (v747052.Sub.w972515.2 ⟨y, hy, by funext j; simp⟩)
end Blocks

end w357961.w081155

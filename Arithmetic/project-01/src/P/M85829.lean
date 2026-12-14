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

theorem w847496 (A : M.Sub ρ) : 0 ≤ w553964 A := w694147.w919790 A
theorem w168669 {A B : M.Sub ρ} (h : A ≤ B) : w553964 A ≤ w553964 B := w367611.monotone h

theorem w386273 (t : Matrix ρ' ρ K) {A B : M.Sub ρ} (h : B ≤ A) :
    w553964 (M := M) (A.map t) - w553964 (M := M) (B.map t) ≤ w553964 A - w553964 B := by
  have := w168669 (inf_le_inf_right (v663963 t ⊥) h)
  linarith [w361357 t A, w361357 t B]

theorem w300050 (t : Matrix ρ' ρ K) (A : M.Sub ρ) : w553964 (M := M) (A.map t) ≤ w553964 A := by
  simpa only [v747052.Sub.v985778, w629957, sub_zero] using w386273 t (bot_le : ⊥ ≤ A)

theorem w323175 [DecidableEq ρ] {t : Matrix ρ' ρ K} {s : Matrix ρ ρ' K} (h : s * t = 1) (A : M.Sub ρ) :
    w553964 (M := M) (A.map t) = w553964 A := by
  rw [w361357 t A, v751309 h, inf_bot_eq, w629957, add_zero]

theorem w112482 (t : Matrix ρ' ρ K) (A B : M.Sub ρ) :
    w919496.rel (L := M.Sub ρ') (A.map t) (B.map t) ≤ w919496.rel A B :=
  (sub_le_sub_left (w168669 (v101918 t A B)) _).trans (w386273 t inf_le_left)

section
omit [Fintype κ] [Fintype κ']
theorem w844134 (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) (i : κ) :
    v345744 (fun j => (v j i : K)) (U i) ≤ w104239 v U := le_iSup (fun i => v345744 (fun j => (v j i : K)) (U i)) i

theorem w100862 {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit} {S : M.Sub ρ}
    (h : ∀ i, v345744 (fun j => (v j i : K)) (U i) ≤ S) : w104239 v U ≤ S := iSup_le h

theorem w646740 (v : Matrix ρ κ ℤ) : Monotone (w104239 (M := M) v) :=
  fun _ _ h => iSup_mono fun i => w766337 _ (h i)

theorem w160644 (v : Matrix ρ κ ℤ) : w104239 (M := M) v ⊥ = ⊥ :=
  le_bot_iff.1 (w100862 fun _ => (v747052.Sub.v985778 _).le)

theorem w785837 [DecidableEq ρ] {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit}
    (h : ∀ j, ∃ i, U i = ⊤ ∧ ∀ j', v j' i = if j' = j then 1 else 0) : w104239 v U = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  rw [← Finset.univ_sum_single x]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨i, hU, w573381⟩ := h j
  refine w844134 v U i (w972515.2 ⟨x j, hU ▸ v900321 _, funext fun j' => ?_⟩)
  by_cases e : j' = j <;> simp [w573381, e]

theorem w581486 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (w573381 : w803745 v) : w104239 (M := M) v ⊤ = ⊤ :=
  w785837 fun j => (w573381 j).imp fun _ h => ⟨rfl, h⟩

theorem w859312 (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    (w104239 v U).map (w837720 K p) = w104239 (p * v) U := by
  refine ((v144200 (w837720 K p)).l_iSup (f := fun i => v345744 (fun j => (v j i : K)) (U i))).trans
    (iSup_congr fun i => ?_)
  rw [w818639]
  congr 1
  funext j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem w198511 (v : Matrix ρ κ ℤ) (v' : Matrix ρ κ' ℤ) (U : κ ⊕ κ' → M.Sub Unit) :
    w104239 (Matrix.fromCols v v') U = w104239 v (fun i => U (.inl i)) ⊔ w104239 v' fun i => U (.inr i) :=
  iSup_sum

theorem w978926 (U : κ → M.Sub Unit) : w104239 (0 : Matrix ρ κ ℤ) U = ⊥ :=
  le_bot_iff.1 (w100862 fun i => by
    rintro x hx
    obtain ⟨w, -, rfl⟩ := w972515.1 hx
    exact v860310.2 (by funext j; simp))

theorem w842269 {q : K} (hq : q ≠ 0) (w : ρ → K) (U : M.Sub Unit) : v345744 (fun j => q * w j) U = v345744 w U :=
  w583701 hq.isUnit (Matrix.of fun j (_ : Unit) => w j) U
end

theorem w942679 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    w919496.rel (w104239 v U) (w104239 v V) ≤ ∑ i, w919496.rel (U i) (V i) := by
  rw [w104239, ← Finset.sup_univ_eq_iSup]
  exact (w919496.w573233 _ _ _).trans (Finset.sum_le_sum fun i _ =>
    (w919496.w895721 _ (w844134 v V i)).trans (w112482 _ _ _))

theorem w665935 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    w553964 (w104239 v U) - w553964 (w104239 v V) ≤ ∑ i, w919496.rel (U i) (V i) :=
  (sub_le_sub_left (w168669 inf_le_right) _).trans (w942679 v U V)

theorem w225972 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) (h : V ≤ U) :
    w553964 (w104239 v U) - w553964 (w104239 v V) ≤ ∑ i, (w553964 (U i) - w553964 (V i)) := by
  refine (w665935 v U V).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [w919496.rel, inf_eq_right.2 (h i)]
  rfl

theorem w788181 [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    w553964 (w104239 (1 : Matrix ρ ρ ℤ) U) = ∑ j, w553964 (U j) := by
  have up := w225972 (1 : Matrix ρ ρ ℤ) U ⊥ bot_le
  have low := w225972 (1 : Matrix ρ ρ ℤ) ⊤ U le_top
  rw [w581486 fun j => ⟨j, fun j' => Matrix.one_apply⟩, w038050] at low
  simp only [w160644, Pi.bot_apply, w629957, sub_zero] at up
  simp only [Pi.top_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  rw [w322504.v296260] at low
  linarith

omit [Fintype κ'] in
theorem w545366 (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ) {U : κ → M.Sub Unit} {U' : κ' → M.Sub Unit}
    (h : ∀ i i', q i i' ≠ 0 → U' i' ≤ U i) : w104239 (v * q) U' ≤ w104239 v U := by
  refine w100862 fun i' x hx => ?_
  obtain ⟨w, hw, rfl⟩ := w972515.1 hx
  have e : (fun j => (((v * q) j i' : ℤ) : K) • w) = ∑ i, (q i i' : K) • fun j => (v j i : K) • w := by
    funext j
    simp [Matrix.mul_apply, Finset.sum_smul, smul_smul, mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases eq_or_ne (q i i') 0 with h₀ | h₀
  · simp [h₀]
  · exact Submodule.smul_mem _ _ (w844134 v U i (w972515.2 ⟨w, h i i' h₀ hw, rfl⟩))

section Blocks
omit [Fintype κ] [Fintype κ']
variable [DecidableEq ρ] [DecidableEq ρ'] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
  (U : κ ⊕ κ' → M.Sub Unit)

omit [DecidableEq ρ'] in
private theorem w241833 (V : κ → M.Sub Unit) :
    w553964 (w104239 (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) V) = w553964 (w104239 v V) := by
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    simp [Matrix.fromRows_mul]
  rw [e, ← w859312]
  refine w323175 (s := Matrix.fromCols 1 0) ?_ _
  ext j j'
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem w651768 : w553964 (w104239 v fun i => U (.inl i)) + w553964 (w104239 v' fun i => U (.inr i)) ≤
    w553964 (w104239 (Matrix.fromBlocks v w 0 v') U) := by
  let p : Matrix ρ' (ρ ⊕ ρ') ℤ := Matrix.fromCols 0 1
  have image : (w104239 (Matrix.fromBlocks v w 0 v') U).map (w837720 K p) = w104239 v' fun i => U (.inr i) := by
    rw [w859312, Matrix.fromCols_mul_fromBlocks, w198511]
    simp [w978926]
  have ker : w104239 (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) (fun i => U (.inl i)) ≤
      w104239 (Matrix.fromBlocks v w 0 v') U ⊓ v663963 (w837720 K p) ⊥ := by
    refine le_inf ?_ (w122697.1 ?_)
    · rw [← Matrix.fromCols_fromRows_eq_fromBlocks, w198511]
      exact le_sup_left
    · rw [w859312, Matrix.fromCols_mul_fromRows]
      simp [w978926]
  rw [w361357 (w837720 K p) (w104239 (Matrix.fromBlocks v w 0 v') U), image, add_comm,
    ← w241833 (ρ' := ρ') v]
  exact add_le_add le_rfl (w168669 ker)

theorem w486678 : w553964 (w104239 (Matrix.fromBlocks v 0 0 v') U) =
    w553964 (w104239 v fun i => U (.inl i)) + w553964 (w104239 v' fun i => U (.inr i)) := by
  refine le_antisymm ?_ (w651768 v 0 v' U)
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    simp [Matrix.fromRows_mul]
  have e' : Matrix.fromRows (0 : Matrix ρ κ' ℤ) v' =
      Matrix.fromRows (0 : Matrix ρ ρ' ℤ) (1 : Matrix ρ' ρ' ℤ) * v' := by simp [Matrix.fromRows_mul]
  rw [← Matrix.fromCols_fromRows_eq_fromBlocks, w198511, e, e', ← w859312, ← w859312]
  refine le_trans (le_add_of_nonneg_right (w847496 _)) ((w863387 _ _).trans_le ?_)
  exact add_le_add (w300050 _ _) (w300050 _ _)
end Blocks

end w357961.w081155

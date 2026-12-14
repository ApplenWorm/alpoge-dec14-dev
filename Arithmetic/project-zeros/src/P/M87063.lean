module

public import P.M33392
public import P.M47759

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace v746865
open v747052.Sub
variable {A : v746865} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem w536719 (e : ι ≃ κ) (y : ι → A.M.W) :
    w357961.v089970 A.M.W (w223589 ℚ e) y = fun k => y (e.symm k) :=
  w216599 _ _ (fun k => by simp [w223589]) (fun k i hi => by
    simp only [w223589, ite_eq_right_iff, one_ne_zero]; rintro rfl; simp at hi) y
private theorem w830084 (x : κ → A.M.W) :
    w357961.v089970 A.M.W (w837720 ℚ (w788089 ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j; cases j <;> simp [w830422, w788089]
private theorem w655294 (z : ι ⊕ κ → A.M.W) :
    w357961.v089970 A.M.W (w837720 ℚ (w179921 ι κ)) z = fun i => z (.inl i) := by
  classical
  funext i; simp [w830422, w179921]
private theorem w805911 {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (v639631 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  rw [show v639631 e S = v747052.Sub.map (w223589 ℚ e) S from rfl, v747052.Sub.v501117]
  refine ⟨fun ⟨y, hy, h⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩ <;> simp only [w536719] at * <;> subst_vars
  · simpa using hy
  · simp
private theorem w799330 {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} :
    x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [← w830084]; rfl
private theorem w113936 {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} :
    x ∈ (w771921 S).1 ↔ ∃ z ∈ S.1, (fun i => z (.inl i)) = x := by
  exact v747052.Sub.v501117.trans (by simp only [w655294])

private def w818758 [DecidableEq ι] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) ι ℤ := Matrix.fromRows t 1
private def w060668 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) (ι ⊕ κ) ℤ :=
  Matrix.fromBlocks t (-1) 1 0

omit [Fintype κ] in
private theorem w286600 [DecidableEq ι] (t : Matrix κ ι ℤ) :
    Function.Injective (w818758 t).mulVec := by
  intro v w h
  funext i
  simpa [w818758, Matrix.fromRows_mulVec] using congrFun h (.inr i)
private theorem w557050 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) :
    Function.Injective (w060668 t).mulVec := by
  intro v w h
  have h1 : ∀ i, v (.inl i) = w (.inl i) := fun i => by
    simpa [w060668, Matrix.fromBlocks_mulVec] using congrFun h (.inr i)
  have e : v ∘ Sum.inl = w ∘ Sum.inl := funext h1
  funext j
  cases j with
  | inl i => exact h1 i
  | inr k => simpa [w060668, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, e] using congrFun h (.inl k)
omit [Fintype ι] in
private theorem w672750 [DecidableEq ι] : w837720 ℚ (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; simp [Matrix.one_apply]
omit [Fintype κ] in
private theorem w272664 [DecidableEq ι] (t : Matrix κ ι ℤ) (x : ι → A.M.W) :
    w357961.v089970 A.M.W (w837720 ℚ (w818758 t)) x = Sum.elim (w357961.v089970 A.M.W (w837720 ℚ t) x) x := by
  funext j; cases j <;> simp [w830422, w818758, Matrix.one_apply]
private theorem w943454 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (x : ι ⊕ κ → A.M.W) :
    w357961.v089970 A.M.W (w837720 ℚ (w060668 t)) x =
      Sum.elim (w357961.v089970 A.M.W (w837720 ℚ t) (fun i => x (.inl i)) - fun k => x (.inr k))
        fun i => x (.inl i) := by
  funext j
  cases j <;> simp [w830422, w060668, Fintype.sum_sum_type, Matrix.one_apply, sub_eq_add_neg]
private theorem w861597 [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    w771921 (w373349 (w818758 t) S) = w373349 t S := by
  exact w998530 fun x => by simp [w272664, w655294]
private theorem w306170 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (S' : A.M.Sub κ) :
    flat (w373349 (w060668 t) (w550236 S S')) = S ⊓ v747052.Sub.v663963 (w837720 ℚ t) S' := by
  refine w998530 fun x => ?_
  simp only [w830084, v747052.Sub.v501117, w943454, v747052.Sub.v695908, v747052.Sub.v205885,
    v747052.Sub.w509559]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, e⟩
    obtain ⟨e1, rfl⟩ := Sum.elim_eq_iff.1 e
    exact ⟨h1, by rwa [sub_eq_zero.1 e1]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Sum.elim x (w357961.v089970 A.M.W (w837720 ℚ t) x), ⟨h1, h2⟩, by simp⟩
private theorem w133181 [DecidableEq ι] (S S' : A.M.Sub ι) :
    w373349 (Matrix.fromCols 1 1) (w550236 S S') = S ⊔ S' := by
  have h (z : ι ⊕ ι → A.M.W) : w357961.v089970 A.M.W (w837720 ℚ (Matrix.fromCols 1 1)) z =
      (fun i => z (.inl i)) + fun i => z (.inr i) := by
    funext i; simp [w830422, Fintype.sum_sum_type, Matrix.one_apply]
  refine w998530 fun x => ?_
  simp only [v747052.Sub.v501117, v747052.Sub.w509559, v747052.Sub.v041526, h]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩; exact ⟨_, h1, _, h2, rfl⟩
  · rintro ⟨y, hy, w, hw, rfl⟩; exact ⟨Sum.elim y w, ⟨hy, hw⟩, rfl⟩
private theorem w782199 (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • w837720 ℚ t' := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : κ × ι => t p.1 p.2
  choose t' ht' using fun p => RingHom.mem_rangeS.1 (hb p)
  have w055743 : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
  refine ⟨((b : ℤ) : ℚ)⁻¹, fun k i => t' (k, i), isUnit_iff_ne_zero.2 (inv_ne_zero w055743), ?_⟩
  ext k i
  have h := ht' (k, i)
  simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at h
  show t k i = _ * ((t' (k, i) : ℤ) : ℚ)
  rw [h, inv_mul_cancel_left₀ w055743]

structure w940222 (Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop) : Prop where
  top : Q Unit ⊤
  sum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {S' : A.M.Sub κ}, Q ι S → Q κ S' →
    Q (ι ⊕ κ) (w550236 S S')
  perm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {S : A.M.Sub ι}, Q ι S → Q κ (v639631 e S)
  w373349 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : A.M.Sub ι},
    Function.Injective g.mulVec → Q ι S → Q κ (w373349 g S)
  flat : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q κ (flat S)
  w771921 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q ι (w771921 S)

namespace w940222
variable {Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop} (hQ : w940222 Q)
include hQ

theorem v943495 [IsEmpty κ] (S : A.M.Sub κ) : Q κ S := by
  convert hQ.flat (hQ.perm (Equiv.sumEmpty Unit κ).symm hQ.top)
  exact v747052.Sub.w791961 _ _
theorem v510895 (ι : Type) [Fintype ι] : Q ι ⊥ := by
  convert hQ.w373349 (0 : Matrix ι Empty ℤ) (fun _ _ _ => Subsingleton.elim _ _) (hQ.v943495 ⊥)
  exact (v747052.Sub.v985778 _).symm
theorem w240504 (e : ι ≃ κ) (h : Q ι ⊤) : Q κ ⊤ := by
  convert hQ.perm e h
  exact w998530 fun x => iff_of_true (v747052.Sub.v900321 x) (w805911.2 (v747052.Sub.v900321 _))
theorem v857113 (ι : Type) [Fintype ι] : Q ι ⊤ := by
  refine hQ.w240504 (Fintype.equivFin ι).symm ?_
  generalize Fintype.card ι = n
  induction n with
  | zero => exact hQ.v943495 ⊤
  | succ n ih =>
    refine hQ.w240504 finSumFinEquiv ?_
    simpa [v746865.w550236] using hQ.sum ih (hQ.w240504 (Equiv.ofUnique Unit (Fin 1)) hQ.top)
theorem w158359 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : Q ι S) : Q κ (v746865.w373349 t S) := by
  classical
  rw [← w861597]
  exact hQ.w771921 (hQ.w373349 _ (w286600 t) h)
theorem w911396 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Q ι S)
    (h' : Q κ S') :
    Q ι (S ⊓ v747052.Sub.v663963 (w837720 ℚ t) S') := by
  classical
  rw [← w306170]
  exact hQ.flat (hQ.w373349 _ (w557050 t) (hQ.sum h h'))
theorem v526259 {𝒰 : Set (A.M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Q Unit U) {S : A.M.Sub ι}
    (h : v747052.v968609 𝒰 ι S) :
    Q ι S := by
  classical
  induction h with
  | gen hU => exact h𝒰 _ hU
  | bot ι => exact hQ.v510895 ι
  | inf _ _ a b => simpa [w672750] using hQ.w911396 1 a b
  | sup _ _ a b => rw [← w133181]; exact hQ.w158359 _ (hQ.sum a b)
  | map t _ a =>
    obtain ⟨c, t', hc, rfl⟩ := w782199 t
    rw [v747052.Sub.w583701 hc]; exact hQ.w158359 t' a
  | comap t _ b =>
    obtain ⟨c, t', hc, rfl⟩ := w782199 t
    simpa [v747052.Sub.w956577 hc] using hQ.w911396 t' (hQ.v857113 _) b
end w940222

end v746865
end w357961

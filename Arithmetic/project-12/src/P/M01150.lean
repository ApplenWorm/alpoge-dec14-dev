module

public import P.M22145
public import P.M57646
public import P.M78848
import P.M53674
import P.M17767
import P.M48381

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace w339620
open v746865 v747052.Sub Matrix
variable {A : v746865} (d : v622112 A) {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]
  [DecidableEq J]

omit [Fintype ι] [Fintype κ] [Fintype J] in
theorem w295614 (t : J → Matrix κ ι ℤ) :
    w837720 ℚ (blockDiagonal t) = blockDiagonal fun j => w837720 ℚ (t j) := blockDiagonal_map t _ Int.cast_zero

theorem w938682 {S : J → A.M.Sub ι} (hS : ∀ j, A.v968609 (S j)) (t : J → Matrix κ ι ℤ) :
    d.w907786 (v747052.Sub.v361912 S) (blockDiagonal t) = ∑ j, d.w907786 (S j) (t j) := by
  have w102701 : w373349 (blockDiagonal t) (v747052.Sub.v361912 S) = v747052.Sub.v361912 fun j => w373349 (t j) (S j) := by
    rw [w373349, w295614, w029927]
  have w441061 : v569334 (blockDiagonal t) (v747052.Sub.v361912 S) = v747052.Sub.v361912 fun j => v569334 (t j) (S j) := by
    rw [v569334, w295614, ← w843876, w953800, ← w110780]
  have w884184 : ∀ ℓ, A.w884184 ℓ (blockDiagonal t) (v747052.Sub.v361912 S) = ∑ j, A.w884184 ℓ (t j) (S j) := fun ℓ => by
    rw [v746865.w884184, show v747052.Sub.map _ _ = _ from w102701, w359457, w359457, w029927, w924590.w867298]
    exact ENNReal.toReal_sum fun j _ => w892656 ℓ (d.summable _ _ (hS j))
  have tau : A.v918804 (blockDiagonal t) (v747052.Sub.v361912 S) = ∑ j, A.v918804 (t j) (S j) := by
    simp only [v746865.v918804, w884184, Finset.mul_sum]
    exact Summable.tsum_finsetSum fun j _ => w337974 (d.summable _ _ (hS j))
  rw [v622112.w907786, w102701, w441061, tau, d.w195057 hS, d.w195057 fun j => w943417 _ (hS j),
    d.w195057 fun j => w807091 _ (hS j)]
  simp only [v622112.w907786, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem w290115 {S : J → A.M.Sub ι} (hS : ∀ j, A.v968609 (S j)) (t : J → Matrix κ ι ℚ) :
    d.w921249 (v747052.Sub.v361912 S) (blockDiagonal t) = ∑ j, d.w921249 (S j) (t j) := by
  let N : ℤ := w997575 (blockDiagonal t)
  have hN₀ : N ≠ 0 := Int.natCast_ne_zero.2 (w270838 _).ne'
  let t' : J → Matrix κ ι ℤ := fun j => of fun k i => w394675 (blockDiagonal t) (k, j) (i, j)
  have cast : ∀ j, w837720 ℚ (t' j) = (N : ℚ) • t j := fun j => by
    ext k i
    simpa [N, t'] using congrFun (congrFun (w841073 (blockDiagonal t)) (k, j)) (i, j)
  rw [d.w776750 (w929122 hS) hN₀ (t' := blockDiagonal t')
    (by rw [w295614, ← blockDiagonal_smul]; exact congrArg _ (funext cast)), w938682 d hS,
    w029927, w322504.w476142, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (d.w776750 (hS j) hN₀ (cast j)).symm

variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem w065541 (h₀ : A.v968609 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : A.M.Sub Unit} (hU : A.v968609 U)
    {c q : ℚ} (hc : 0 < c) (hq : 0 < q) (hn : w027489 t (q / c : ℚ)) :
    d.w921249 (w550236 S₀ U) (fromCols (c • t) (q • 1)) ≤ (1 - w322504.w553964 U) * Real.log c + w322504.w553964 U * Real.log q +
      d.w921249 S₀ t - d.w592511 S₀ t U + 3 * w894435 (2 * Fintype.card ι + 1) := by
  have e : fromCols (c • t) (q • (1 : Matrix Unit Unit ℚ)) = c • fromCols t ((q / c) • 1) := by
    ext k (i | i) <;> simp [mul_div_cancel₀ _ hc.ne']
  have top : (w550236 S₀ U).map (fromCols t ((q / c) • (1 : Matrix Unit Unit ℚ))) = ⊤ := by
    rw [w182493, ht, top_sup_eq]
  have h := (abs_le.1 (d.w760739 h₀ ht hU (div_pos hq hc) hn)).2
  have hc' : (0 : ℝ) < c := Rat.cast_pos.2 hc
  rw [Rat.cast_div, Real.log_div (Rat.cast_pos.2 hq).ne' hc'.ne'] at h
  rw [e, d.w372065 (w999643 h₀ hU) _ hc.ne', top, show w322504.w553964 (⊤ : A.M.Sub Unit) = 1 from A.mass,
    abs_of_pos hc']
  linarith

theorem w331178 {Γ : A.M.Sub ι'} (hΓ : A.v968609 Γ) (h₀ : A.v968609 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤)
    {U : J → A.M.Sub Unit} (hU : ∀ j, A.v968609 (U j)) {r : Matrix J ι' ℚ} {g : J → Matrix ι ι' ℚ} {c : J → ℚ} {q : ℚ}
    (hc : ∀ j, c j ≠ 0) (hg : ∀ j, w027489 (g j) 1) (w428092 : ∀ j, (Γ.map (g j) : A.M.Sub ι) ≤ S₀)
    (hr : ∀ j i, r j i = c j * (t * g j) () i)
    (top : ((w550236 Γ (w904492.w264436 U)).map (fromCols r (q • 1)) : A.M.Sub J) = ⊤) :
    d.w921249 (w550236 Γ (w904492.w264436 U)) (fromCols r (q • 1)) ≤ ∑ j, d.w921249 (w550236 S₀ (U j)) (fromCols (c j • t) (q • 1)) +
      3 * w894435 ((Fintype.card ι + 1) * Fintype.card J + (Fintype.card ι' + Fintype.card J)) := by
  have hS := w999643 hΓ (w739496 hU)
  let B : J → Matrix (ι ⊕ Unit) (ι' ⊕ J) ℚ := fun j => fromBlocks (g j) 0 0 (w051120 ℚ fun _ => j)
  let G : Matrix ((ι ⊕ Unit) × J) (ι' ⊕ J) ℚ := of fun p => B p.2 p.1
  let T : J → Matrix Unit (ι ⊕ Unit) ℚ := fun j => fromCols (c j • t) (q • 1)
  have w581994 : blockDiagonal T * G = w051120 ℚ (Prod.snd : Unit × J → J) * fromCols r (q • 1) := by
    ext ⟨k, j⟩ i
    have : (blockDiagonal T * G) (k, j) i = (T j * B j) k i := by
      simp [mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, G]
    rw [this, w079189, fromCols_mul_fromBlocks]
    cases i <;> simp [hr, w051120, one_apply, eq_comm]
  have norm : w027489 G 1 := fun p => w529903.w984254 (hg p.2) w529903.w615834 w529903.w615834
    (fun k i => by rw [w051120]; split_ifs <;> simp) p.1
  have le : (w550236 Γ (w904492.w264436 U)).map G ≤ v747052.Sub.v361912 fun j => w550236 S₀ (U j) := by
    rintro _ ⟨x, hx, rfl⟩
    refine v089462.2 fun j => ?_
    change v089970 A.M.W (B j) x ∈ _
    rw [w458368, w237600, w237600, add_zero, zero_add, w120907]
    exact ⟨w428092 j ⟨_, hx.1, rfl⟩, w529903.w380618.1 hx.2 j⟩
  have top' : (v747052.Sub.v361912 fun j => w550236 S₀ (U j)).map (blockDiagonal T) = ⊤ := by
    rw [w029927, ← w003661]
    congr 1
    funext j
    rw [w182493, w583701 (hc j).isUnit, ht, top_sup_eq]
  have snd : Function.Injective (Prod.snd : Unit × J → J) := Prod.snd_injective
  have mon := d.v454453 (w929122 fun j => w999643 h₀ (hU j)) hS (t := blockDiagonal T) (t' := blockDiagonal T * G)
    one_pos norm le (by rw [sub_self, v306500]; exact le_top)
    (by rw [top', w581994, ← v747052.Sub.v708928, top, v747052.Sub.v554012 (w619555 snd)])
  have perm := d.w135930 (Equiv.refl _) (Equiv.uniqueProd J Unit).symm hS (fromCols r (q • 1))
  rw [w901829.w096767] at perm
  rw [w290115 d fun j => w999643 h₀ (hU j), w581994, w079189, Real.log_one, mul_zero, add_zero, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_unit] at mon
  exact perm.ge.trans mon

omit [DecidableEq J] in
theorem w130503 (t : Matrix Unit ι ℚ) {c : J → ℚ} (hc : ∀ j, 0 < c j) :
    ∃ q : ℚ, 0 < q ∧ ∀ j, w027489 t (q / c j : ℚ) := by
  obtain ⟨q, hq⟩ := Finite.exists_le fun p : J × ι => |t () p.2| * c p.1
  refine ⟨max q 1, lt_max_of_lt_right one_pos, fun j k i => ?_⟩
  rw [← Rat.cast_abs, Rat.cast_le, le_div_iff₀ (hc j)]
  exact le_max_of_le_left (hq (j, i))

end w339620
end w357961

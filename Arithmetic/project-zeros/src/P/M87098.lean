module

public import P.M34014
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305
public import P.M00706
public import P.M28661

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755
open w920300.w296662 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w091798

variable {p : ℕ} [Fact p.Prime]

theorem w514767 {Γ : Type} (a b : w354531) (Z : w131897 → Γ) : w205776 (a * b) Z = w205776 a (w205776 b Z) :=
  rfl

theorem w745889 {m : ℕ} (v : w844553 p) : w988010 (1 : w234091 p m) v = v := by
  have one : (((1 : ZMod (p ^ (m + 1))).val : ℕ) : v608917 p) = 1 := by
    have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one, Nat.cast_one]
  unfold w988010
  conv_rhs => rw [← Finsupp.sum_single v]
  refine Finsupp.sum_congr fun l _ => ?_
  ext k
  simp [w018176, v663444, Finsupp.single_apply, -ZMod.natCast_val, one]

theorem w088090 {A : Type} [Fintype A] (r : A → v608917 p) : w102906 r 0 = 0 := by
  simp [w102906, Finsupp.finsetSum_apply, w585325]

theorem w735014 {A : Type} [Fintype A] (r : A → v608917 p) (k : A) : w102906 r (w585325 A k) = r k := by
  simp only [w102906, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right ((w585325 A).injective.ne hb)) (by simp), ite_eq_left rfl]

theorem w235187 {A : Type} [Fintype A] (r : A → v608917 p) (l : ℕ) (h : w102906 r l ≠ 0) :
    ∃ k, w585325 A k = l := by
  by_contra hl
  push Not at hl
  apply h
  simp [w102906, Finsupp.finsetSum_apply, hl]

theorem w823212 {A σ : Type} [Fintype A] {w : Matrix σ A (v608917 p)} (hw : w012146 w) (α : σ) :
    (w102906 (w α)).v522967 := by
  have w713276 : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ : ∃ l, (w α l).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact w713276 (funext h)
  exact ⟨w585325 A l, by rw [w735014]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end w091798

open w091798 in
theorem w856879 : w091798 := by
  intro hC hM p _ _ W _ D S U lam m hU hUI w112801 R A σ _ _ _ Z w a g w512847 hw
  have hZ' : w369767 (fun ω α => w205776 g (fun ω α => Z α ω) ω α) := w512847.w205776 g
  have line : ∀ α (j : Fin (m + 1)), (g * v735729 m Z) • w169362 R.hφ (R.Λ.line (w102906 (w α)) ((j : ℕ) + 1)) =
      v735729 m (fun α => w205776 g (Z α)) • w169362 R.hφ (R.Λ.line (w102906 (w α)) ((j : ℕ) + 1)) := by
    intro α j
    have key := hM p W D S U lam m hU hUI w112801 R (v735729 m fun α => w205776 g (Z α)) (g * v735729 m Z) 1 (w102906 (w α))
      ((j : ℕ) + 1) (w088090 _) (w823212 hw α) (by omega) rfl (w129485 _) (by
        intro l hl
        obtain ⟨k, rfl⟩ := w235187 _ l hl
        rw [w514767, hC p m Z w512847 k]
        exact (hC p m (fun α => w205776 g (Z α)) hZ' k).symm)
    rwa [w745889] at key
  unfold w575309
  rw [smul_smul, w080701.w093033, w080701.w093033]
  congr 1
  funext α
  rw [w080701.w093033, w080701.w093033]
  congr 1
  funext j
  rw [smul_comm (g * v735729 m Z), smul_comm (v735729 m _), line α j]

end w920300.w296662.w565755

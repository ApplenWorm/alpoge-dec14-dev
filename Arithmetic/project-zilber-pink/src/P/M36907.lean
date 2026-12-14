import P.M61894
import P.M86798
import P.M28226

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

namespace w750358

section Cut
variable {A : v746865} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]

private theorem w778471 (X : A.M.Sub ((ι ⊕ κ) × n)) :
    v747052.Sub.v663963 (w837720 ℚ (w499643 n (w788089 ι κ))) X = v746865.flat (v746865.v639631 (Equiv.sumProdDistrib ι κ n) X) := by
  refine v747052.Sub.w998530 fun y => ?_
  simp only [v747052.Sub.v205885, w835620.w750341, w748890.w830084, w748890.w805911]
  refine Iff.of_eq (congrArg (fun z => z ∈ X.1) ?_)
  funext p
  rcases p with ⟨i | k, c⟩ <;> rfl

private theorem w558903 (X : A.M.Sub ((ι ⊕ κ) × n)) :
    v746865.w373349 (w499643 n (w179921 ι κ)) X = v746865.w771921 (v746865.v639631 (Equiv.sumProdDistrib ι κ n) X) := by
  refine v747052.Sub.w998530 fun y => ?_
  dsimp only [v746865.w373349]
  rw [v747052.Sub.v501117, v747052.Sub.v501117]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun q => x ((Equiv.sumProdDistrib ι κ n).symm q), w748890.w805911.2 (by simpa using hx), ?_⟩
    funext ⟨i, c⟩
    simp [w835620.w750341, w748890.w655294]
  · rintro ⟨x, hx, rfl⟩
    rw [w748890.w805911] at hx
    refine ⟨_, hx, ?_⟩
    funext ⟨i, c⟩
    simp [w835620.w750341, w748890.w655294]
end Cut

variable {A : v746865} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : w585747 A F} (w721986 : w419459 (ω := ω) B) (e : Basis (w209440 F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

private theorem w490842 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.v918804 (w499643 (w209440 F) t) (w842399 w721986 e S) = 2 * finrank ℚ F * B.v918804 t S := by
  simp only [v746865.v918804, v746865.w868590, w224111, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, w585747.v918804, ← tsum_mul_left]
  congr 1
  funext ℓ
  ring

def w911095 (d : v622112 A) (he : w814285 e) : w122334 d B where
  deg S := d.deg (w842399 w721986 e S) / (2 * finrank ℚ F)
  summable t S hS := w835620.w537740 w721986 d t S hS
  nonpos S hS := div_nonpos_of_nonpos_of_nonneg (d.nonpos _ (w405565 w721986 e hS)) (by positivity)
  w530411 S S' hS hS' := by
    rw [w825851, d.reindex _ _ (v746865.w999643 (w405565 w721986 e hS) (w405565 w721986 e hS')),
      d.w530411 _ _ (w405565 w721986 e hS) (w405565 w721986 e hS'), add_div]
  reindex f S hS := by
    rw [w586194, d.reindex _ _ (w405565 w721986 e hS)]
  act g := fun S hS => by
    rw [w446116, d.act _ _ (w405565 w721986 e hS)]
  w373349 g S hS hg := by
    have hD := w835620.w042385 (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have : Nonempty (w209440 F) := ⟨Sum.inl ⟨0, Module.finrank_pos⟩⟩
    have h := d.w373349 (w499643 (w209440 F) g) (w842399 w721986 e S) (w405565 w721986 e hS)
      (w835620.w950796 hg)
    rw [← w420649, w835620.w147137, w835620.w749799,
      w490842, w388026, Fintype.card_sum, Fintype.card_fin] at h
    push_cast at h
    rw [div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  cut S hS := by
    have hD := w835620.w042385 (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have hX := w405565 w721986 e hS
    have h := d.cut _ (v746865.w807091 (w223589 ℚ (Equiv.sumProdDistrib _ _ (w209440 F))) hX)
    rw [d.reindex _ _ hX, w835620.w470952, w490842, ← w778471,
      ← w558903, ← w110228, ← w420649] at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] at h ⊢
    rw [← add_div, div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  w120347 g S c hS hg hc := w125611 w721986 e d he g S c hS hg hc
  w625635 U hU := by
    rw [w940531, w748890.w195057 d _ _ fun _ => hU]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    have hD := w835620.w042385 (𝔽 := F)
    push_cast
    field_simp
    ring

theorem w665183 (d : v622112 A) (he : w814285 e) (S : B.M.Sub ι) :
    (w911095 w721986 e d he).deg S = d.deg (w842399 w721986 e S) / (2 * finrank ℚ F) :=
  rfl

end w750358

end w439130.w906888

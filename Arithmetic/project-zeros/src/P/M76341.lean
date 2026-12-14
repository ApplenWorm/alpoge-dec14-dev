module
public import P.M74262
import P.M45105

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
namespace w043232
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w895724 {z : M.F} {R : ℕ} (h : w327685 z R) (S : M.Sub Unit) {n : ℕ} (hn : 2 * R ≤ n) :
    w530770 (w560912.v777704 S) z + (n - R) * w322504.w553964 S = ∑ i ∈ Finset.range n, w322504.w553964 (M := M) (S ⊓ z.step (R - i)) := by
  have top : ∀ i ∈ Finset.Ico (2 * R) n, w322504.w553964 (M := M) (S ⊓ z.step (R - i)) = w322504.w553964 S := fun i hi => by
    have hi : (2 * R : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.1 hi).1
    have le := z.anti (show (R : ℝ) - i ≤ -R by linarith)
    rw [h.2.1] at le
    rw [top_unique le, inf_top_eq]
  rw [← Finset.sum_range_add_sum_Ico _ hn, Finset.sum_congr rfl top, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, ← h.w649972 S, Nat.cast_sub hn]
  push_cast; ring

theorem w184628 (a : ℕ → ℝ) (n : ℕ) :
    ∑ e ∈ Finset.range n, ∑ j ∈ Finset.range (e + 1), a j = ∑ j ∈ Finset.range n, (n - j : ℝ) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm, add_mul, one_mul,
      Finset.sum_add_distrib]
    ring

theorem w859788 (𝔟 : w657597 M) : 𝔟 ≤ w657597.const ⊤ :=
  w657597.v186788.2 fun _ => by simp [w657597.w951173]
theorem w995346 (𝔟 : w657597 M) : w657597.const ⊥ ≤ 𝔟 :=
  w657597.v186788.2 fun _ => by simp [w657597.w068711]
private theorem w466124 (r : ℝ) : (fun a : ℝ => if a ≤ 0 then r else 0) =ᵐ[volume] fun a => if a < 0 then r else 0 := by
  filter_upwards [show ∀ᵐ a : ℝ, a ≠ 0 by rw [ae_iff]; simp] with a ha
  simp only [le_iff_lt_or_eq, ha, or_false]

theorem w855786 (c : w569116 M) (χ : w657597 M → ℝ) (h₀ : χ (w657597.const ⊥) = 0) {r : ℝ}
    (h₁ : χ (w657597.const ⊤) = r) : Integrable fun a => χ (c.step a) - if a < 0 then r else 0 := by
  obtain ⟨⟨lo, hlo⟩, ⟨hi, hhi⟩⟩ := And.intro c.low c.high
  have int := w053885 c.anti c.fin (lo := lo) (hi := hi)
    (fun a ha => le_antisymm (w859788 _) (hlo ▸ c.anti ha))
    (fun a ha => le_antisymm (hhi ▸ c.anti ha) (w995346 _)) χ h₀
  exact h₁ ▸ int.congr (EventuallyEq.rfl.sub (w466124 _))

theorem w447700 {L : Type*} [w694147 L] (x y : w560912 L) :
    Integrable (fun a => w530770 (w560912.v777704 (x.step a)) y - if a < 0 then y.v463997 else 0) ∧
      w530770 x y = ∫ a, (w530770 (w560912.v777704 (x.step a)) y - if a < 0 then y.v463997 else 0) := by
  have e := EventuallyEq.rfl.sub (w466124 y.v463997) (f := fun a => w530770 (w560912.v777704 (x.step a)) y)
  exact ⟨(w560912.w527455 x y).congr e, (w560912.w447700 x y).trans (integral_congr_ae e)⟩

theorem w968896 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : w327685 z R)
    (S : M.Sub Unit) : (w657597.const S).w625229 g z R = w530770 (w560912.v777704 S) z := by
  rw [w657597.w625229, w657597.w494597 S hg, w022620, w139815, w918782, w657597.w729159,
    Fin.sum_univ_eq_sum_range (fun i => w322504.w553964 (M := M) (S ⊓ z.step (R - i)))]
  linarith [hz.w649972 S]

theorem w357090 (c c' : w569116 M) : c.w545985 c' = c'.w545985 c := by
  simp only [w569116.w545985, w044525]

theorem w029662 {x C : ℝ} (hC : 0 ≤ C) (h : x ≤ C * √x) : √x ≤ C := by
  by_contra! hlt
  nlinarith [Real.mul_self_sqrt (Real.sqrt_pos.1 (hC.trans_lt hlt)).le]

end w043232
end w904492
end w357961

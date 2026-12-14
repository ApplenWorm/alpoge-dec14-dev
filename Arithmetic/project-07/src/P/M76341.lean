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
  induction n, hn using Nat.le_induction with
  | base =>
    rw [← h.w649972]
    push_cast
    ring
  | succ n hn ih =>
    have hn' : (2 * R : ℝ) ≤ n := by exact_mod_cast hn
    have top : z.step (R - n) = ⊤ := top_unique (h.2.1.ge.trans (z.anti (by linarith)))
    rw [Finset.sum_range_succ, ← ih, top, inf_top_eq]
    push_cast
    ring

theorem w184628 (a : ℕ → ℝ) (n : ℕ) :
    ∑ e ∈ Finset.range n, ∑ j ∈ Finset.range (e + 1), a j = ∑ j ∈ Finset.range n, (n - j : ℝ) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ fun j => ((n + 1 : ℕ) - j : ℝ) * a j,
      Finset.sum_range_succ a, ← add_assoc, ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem w859788 (𝔟 : w657597 M) : 𝔟 ≤ w657597.const ⊤ := w657597.v186788.2 fun e => le_top.trans (w657597.w951173 e).ge
theorem w995346 (𝔟 : w657597 M) : w657597.const ⊥ ≤ 𝔟 := w657597.v186788.2 fun e => (w657597.w068711 e).le.trans bot_le

private theorem w466124 (r : ℝ) : (fun a : ℝ => if a ≤ 0 then r else 0) =ᵐ[volume] fun a => if a < 0 then r else 0 := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [le_iff_lt_or_eq, show a ≠ 0 from ha, or_false]

theorem w855786 (c : w569116 M) (χ : w657597 M → ℝ) (h₀ : χ (w657597.const ⊥) = 0) {r : ℝ}
    (h₁ : χ (w657597.const ⊤) = r) : Integrable fun a => χ (c.step a) - if a < 0 then r else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have := w053885 c.anti c.fin (fun a ha => (w859788 _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha : c.step a ≤ _).antisymm (w995346 _)) χ h₀
  exact this.congr (EventuallyEq.rfl.sub (h₁ ▸ w466124 _))

theorem w447700 {L : Type*} [w694147 L] (x y : w560912 L) :
    Integrable (fun a => w530770 (w560912.v777704 (x.step a)) y - if a < 0 then y.v463997 else 0) ∧
      w530770 x y = ∫ a, (w530770 (w560912.v777704 (x.step a)) y - if a < 0 then y.v463997 else 0) :=
  ⟨(x.w527455 y).congr (EventuallyEq.rfl.sub (w466124 _)),
    (x.w447700 y).trans (integral_congr_ae (EventuallyEq.rfl.sub (w466124 _)))⟩

theorem w968896 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : w327685 z R)
    (S : M.Sub Unit) : (w657597.const S).w625229 g z R = w530770 (w560912.v777704 S) z := by
  rw [← w657597.w588048 hg _ hz, w657597.w058401 hg]

theorem w357090 (c c' : w569116 M) : c.w545985 c' = c'.w545985 c := by simp only [w569116.w545985, w044525]

theorem w029662 {x C : ℝ} (hC : 0 ≤ C) (h : x ≤ C * √x) : √x ≤ C := by
  by_contra! lt
  have pos : 0 < √x := hC.trans_lt lt
  nlinarith [Real.mul_self_sqrt (Real.sqrt_pos.1 pos).le]

end w043232
end w904492
end w357961

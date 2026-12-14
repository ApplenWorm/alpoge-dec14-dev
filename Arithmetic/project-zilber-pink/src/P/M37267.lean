module
public import P.M44762
public import P.M51577
import P.M58996
import P.M01645
import P.M44968
import P.M67268
import P.M74183
import P.M17797
import P.M01722
import P.M26108
import P.M94947
import P.M10674
import P.M08252

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (w886607 : w357961.w560388.w911996 D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem w388810 {X : Type*} [MetricSpace X] [v767560 X] (x : X) {r : ℝ} (hr : 0 ≤ r) :
    v767560.w248633 (Metric.closedBall x r) := by
  refine ⟨Metric.isClosed_closedBall, ?_, ⟨x, Metric.mem_closedBall_self hr⟩⟩
  intro y hy z hz t ht
  rw [Metric.mem_closedBall] at hy hz ⊢
  have h := v767560.w773463 y z x ht
  have hy2 : dist x y ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hy 2
  have hz2 : dist x z ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hz 2
  have w846707 : 0 ≤ t := ht.1
  have w038255 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hm : 0 ≤ t * (1 - t) * dist y z ^ 2 := mul_nonneg (mul_nonneg w846707 w038255) (sq_nonneg _)
  have hsq : dist x (v767560.w281695 y z t) ^ 2 ≤ r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hy2 w038255, mul_le_mul_of_nonneg_left hz2 w846707]
  rw [dist_comm]
  exact (pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero).1 hsq

private theorem w244441 {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, w849085 n (A α)) {ϱ : ℝ≥0}
    (w041845 : ∀ α i μ, A α i μ ≤ ϱ) {F F' : w131897 → σ → ZMod (p ^ n)} (hF : w369767 F) (hF' : w369767 F') {τ'' : ℝ}
    (hτ : ∀ α, v780494 (fun o => F o α ≠ F' o α) ≤ τ'') :
    dist (Cone.v896483 w886607 n A F) (Cone.v896483 w886607 n A F') ≤
      4 * ϱ * Fintype.card σ * w001460 τ'' (n * Real.log p) := by
  have hu := (w834876 (E := fun α o => F o α)).1 hF
  have hu' := (w834876 (E := fun α o => F' o α)).1 hF'
  have w220495 : ∀ α, dist (w255659 w886607 n (A α) fun o => F o α) (w255659 w886607 n (A α) fun o => F' o α) ≤
      4 * ϱ * w001460 τ'' (n * Real.log p) := by
    intro α
    have hm := Cone.w575372 (S := w886607) (hA α) (ϱ := ϱ) (fun μ _ => w041845 α 0 μ) (hu.1 α) (hu'.1 α)
    refine hm.trans ?_
    gcongr
    have hloc : Loc fun o => F o α - F' o α :=
      ((hu.1 α).1.v908891 (hu'.1 α).1).comp fun x : ZMod (p ^ n) × ZMod (p ^ n) => x.1 - x.2
    have hH := w304879 hloc 0
    have hpr : (v780494 fun o => F o α - F' o α ≠ 0) = v780494 fun o => F o α ≠ F' o α :=
      w063112.w262259 fun o => sub_ne_zero
    rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hH
    have h0 := w063112.w814336 (fun o => F o α ≠ F' o α)
    have h1 := w063112.w019106 (fun o => F o α ≠ F' o α)
    have hb := w423174 h0 h1
    have hr : (v780494 fun o => F o α ≠ F' o α) ^ ((3 : ℝ) / 4) ≤ τ'' ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow h0 (hτ α) (by norm_num)
    have hl : 0 ≤ (n : ℝ) * Real.log p :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg _)
    rw [w001460]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_right (hτ α) hl]
  calc dist (Cone.v896483 w886607 n A F) (Cone.v896483 w886607 n A F')
      ≤ ∑ α ∈ Finset.univ, dist (w255659 w886607 n (A α) fun o => F o α) (w255659 w886607 n (A α) fun o => F' o α) :=
        w121177 _ _ _
    _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), 4 * ϱ * w001460 τ'' (n * Real.log p) :=
        Finset.sum_le_sum fun α _ => w220495 α
    _ = 4 * ϱ * Fintype.card σ * w001460 τ'' (n * Real.log p) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem w560535 {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, w849085 n (A α)) {ϱ : ℝ≥0}
    (w041845 : ∀ α i μ, A α i μ ≤ ϱ) {F : w131897 → σ → ZMod (p ^ n)} (hF : w369767 F) {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z)
    {f : σ → Γ → ZMod (p ^ n)} {τ' : ℝ} (w242663 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4)
    (hf : ∀ α, v780494 (fun o => F o α ≠ f α (Z o)) ≤ τ') :
    dist (Cone.v896483 w886607 n A F) (w831599 Z (Cone.v896483 w886607 n A F)) ≤
      4 * ϱ * Fintype.card σ * w001460 (2 * τ') (n * Real.log p) := by
  have hu := (w834876 (E := fun α o => F o α)).1 hF
  have w458178 : 0 ≤ 4 * (ϱ : ℝ) * Fintype.card σ * w001460 (2 * τ') (n * Real.log p) :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have w399197 : ∀ g : w328301, w205776 g Z = Z → ∀ α, v780494 (fun o => F o α ≠ w205776 g F o α) ≤ 2 * τ' := by
    intro g hg α
    have hZ' : ∀ o, Z (g.1.symm o) = Z o := fun o => congrFun hg o
    have hloc : Loc (fun o => F o α ≠ f α (Z o)) :=
      v724198.w863886 (hu.1 α).1 w512847 (fun x y => x ≠ f α y)
    have hC : v780494 (fun o => w205776 g F o α ≠ f α (Z o)) = v780494 (fun o => F o α ≠ f α (Z o)) := by
      rw [← w428642 g hloc]
      congr 1
      funext o
      simp only [w205776, Function.comp_apply, hZ']
    calc v780494 (fun o => F o α ≠ w205776 g F o α)
        ≤ v780494 (fun o => F o α ≠ f α (Z o)) + v780494 (fun o => w205776 g F o α ≠ f α (Z o)) :=
          v724198.w268309 fun o h1 h2 h3 => h3 ((not_not.1 h1).trans (not_not.1 h2).symm)
      _ ≤ 2 * τ' := by rw [hC]; linarith [hf α]
  obtain ⟨I, hI⟩ := w512847
  obtain ⟨J, w513829⟩ := hF.1
  have w418463 : DependsOn F ((I ∪ J : Finset v642603) : Set v642603) :=
    w513829.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have w522437 : DependsOn Z ((I ∪ J : Finset v642603) : Set v642603) :=
    hI.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have w372514 : w964890 (I ∪ J) (Cone.v896483 w886607 n A F) := (Cone.w320221 w886607 hA hF).w658189 w418463
  have hmem := w894829.w485007 (I₀ := ∅) (Finset.disjoint_empty_right _) w522437 w372514
    (w388810 (Cone.v896483 w886607 n A F) w458178) (fun g _ hg _ _ => by
      rw [Metric.mem_closedBall, (Cone.w339247 w886607 hA).eqv g F hF, dist_comm]
      exact w244441 w886607 hA w041845 hF (hF.w205776 g) (w399197 g hg))
  rw [Metric.mem_closedBall] at hmem
  rw [dist_comm]
  exact hmem

end w883580

module

public import P.M10269
import P.M34025

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure w461013 (r : w879198 E E) : Prop where
  w017790 : r.w633124
  w580398 : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E)
    (m : Matrix κ (Option ι) ℚ)
    (ξ w005195 : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N b (fun o => o.elim ⟨(1 - θ) • ξ + θ • w005195, (1 - θ) * β + θ * β'⟩ a) m : ℝ) ≤
      (r.N b (fun o => o.elim ⟨ξ, β⟩ a) m : ℝ) ^ (1 - θ) *
        (r.N b (fun o => o.elim ⟨w005195, β'⟩ a) m : ℝ) ^ θ
  w740602 : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E)
    (m : Matrix (Option κ) ι ℚ)
    (ζ ζ' : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N (fun o => o.elim ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * β + θ * β'⟩ b) a m : ℝ) ≤
      (r.N (fun o => o.elim ⟨ζ, β⟩ b) a m : ℝ) ^ (1 - θ) *
        (r.N (fun o => o.elim ⟨ζ', β'⟩ b) a m : ℝ) ^ θ
  pair : ∀ ξ ζ, r.v122109 ⟨ζ, 0⟩ ⟨ξ, 0⟩ = Real.exp (‖ξ - ζ‖ ^ 2 / 2)

private theorem w465973 {w y z x θ : ℝ} (h : w ≤ y ^ (1 - θ) * z ^ θ) (hx : 0 ≤ x)
    (hy : y = x) (hz : z = x) : w ≤ x := by
  rwa [hy, hz, ← Real.rpow_add' hx (by norm_num), sub_add_cancel, Real.rpow_one] at h

namespace w461013
variable {r : w879198 E E} (h : w461013 r) (ρ : w256928 r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem v388146 : w461013 r.v388146 := by
  have e : ∀ {ι : Type} (t : Tag E) (a : ι → Tag E),
      Tag.v480196 ∘ (fun o : Option ι => o.elim t a) = fun o => o.elim t.v480196 (Tag.v480196 ∘ a) :=
    fun _ _ => funext fun o => by cases o <;> rfl
  refine ⟨h.w017790.v388146, fun b a M ξ w005195 β β' θ hθ => ?_, fun b a M ζ ζ' β β' θ hθ => ?_,
    fun ξ ζ => ?_⟩
  · simpa only [w141786.w703749, e, Tag.v480196, mul_neg, neg_add] using
      h.w740602 (Tag.v480196 ∘ a) (Tag.v480196 ∘ b) M.transpose ξ w005195 (-β) (-β') θ hθ
  · simpa only [w141786.w703749, e, Tag.v480196, mul_neg, neg_add] using
      h.w580398 (Tag.v480196 ∘ a) (Tag.v480196 ∘ b) M.transpose ζ ζ' (-β) (-β') θ hθ
  · simpa only [w141786.v122109, w141786.w703749, Function.comp_def, Tag.v480196, neg_zero,
      Matrix.transpose_one, norm_sub_rev] using h.pair ζ ξ

theorem v433296 (ξ ζ : E) (c d : ℝ) :
    r.v122109 ⟨ζ, d⟩ ⟨ξ, c⟩ = Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2) := by
  have z : ∀ (x : E) (t : ℝ), (fun _ : Unit => (⟨x, t⟩ : Tag E)) = Tag.up t ∘ fun _ => ⟨x, 0⟩ :=
    fun x t => funext fun _ => Tag.ext rfl (zero_add t).symm
  have hp := h.pair ξ ζ
  rw [w141786.v122109] at hp
  rw [w141786.v122109, z ξ c, h.w017790.col, z ζ d, h.w017790.row, hp, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  ring

theorem w538604 (ξ w005195 : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    ρ.U ⟨(1 - θ) • ξ + θ • w005195, (1 - θ) * c + θ * c'⟩ ≤ ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨w005195, c'⟩ ⊔ ρ.low b := by
  have hx := w465973 (h.w580398 b ![(⟨ξ, c⟩ : Tag E), ⟨w005195, c'⟩] (fun _ _ => 1) ξ w005195 c c' θ hθ)
    (w054954.w788036 r b _) (w054954.w415056 ρ b ![⟨ξ, c⟩, ⟨w005195, c'⟩] 0)
    (w054954.w415056 ρ b ![⟨ξ, c⟩, ⟨w005195, c'⟩] 1)
  rw [← w054954.w095483]
  refine (w054954.w860676 ρ.M).w634501 ?_ ?_
  · show ρ.M.rel _ _ ≤ ρ.M.rel _ _
    rw [← w054954.w478191, ρ.w022303, ρ.w022303]
    exact ENNReal.ofReal_le_ofReal hx
  · show ρ.M.rel _ _ ≠ ⊤
    rw [ρ.w022303]
    exact ENNReal.ofReal_ne_top

theorem w931522 (ζ ζ' : E) (d d' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (a : ι → Tag E) :
    ρ.K ⟨ζ, d⟩ ⊓ ρ.K ⟨ζ', d'⟩ ⊓ ρ.high a ≤
      ρ.K ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * d + θ * d'⟩ := by
  have hx := w465973 (h.w740602 ![(⟨ζ, d⟩ : Tag E), ⟨ζ', d'⟩] a (fun _ _ => 1) ζ ζ' d d' θ hθ)
    (w054954.w788036 r _ a) (w054954.w664901 ρ ![⟨ζ, d⟩, ⟨ζ', d'⟩] a 0)
    (w054954.w664901 ρ ![⟨ζ, d⟩, ⟨ζ', d'⟩] a 1)
  rw [← w054954.w906531]
  show OrderDual.toDual _ ≤
    OrderDual.toDual (ρ.low ![(⟨ζ, d⟩ : Tag E), ⟨ζ', d'⟩]) ⊔ OrderDual.toDual (ρ.high a)
  refine (w054954.w860676 ρ.M).v757872.w634501 ?_ ?_ <;>
    dsimp only [w054954.w974924.v757872, w054954.w860676, _root_.ofDual_sup,
      OrderDual.ofDual_toDual]
  · rw [← w054954.w043277, ρ.w022303, ρ.w022303]
    exact ENNReal.ofReal_le_ofReal hx
  · rw [ρ.w022303]
    exact ENNReal.ofReal_ne_top

private def w497346 : w054954.w496063 E (ρ.Sub Unit) where
  __ := w054954.w860676 ρ.M
  U := ρ.U
  K := ρ.K
  w994005 := ρ.w994005
  w438100 := ρ.w438100
  pair ξ ζ c d := (ρ.w955926 _ _).trans (by rw [h.v433296])
  w538604 ξ w005195 c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact h.w538604 ρ ξ w005195 c c' hθ b
  w931522 ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    exact h.w931522 ρ ζ ζ' d d' hθ a
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := w054954.w030880 h.w017790 ρ c (fun _ : Unit => u) b
    simp only [w256928.high, univ_unique, sup_singleton, Function.comp_apply] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c :=
    w054954.w401905 (w054954.w988724 h.w017790 c) ρ
      (ρ.pull (w054954.w804732 E c) (w054954.w804732 E c)) u₀ u₁ u k b i hi

private def w629630 : w054954.w496063 E (ρ.Sub Unit)ᵒᵈ where
  __ := (w054954.w860676 ρ.M).v757872
  U t := OrderDual.toDual (ρ.K t.v480196)
  K t := OrderDual.toDual (ρ.U t.v480196)
  w994005 _ _ h := ρ.w438100 ⟨h.1.symm, neg_le_neg h.2⟩
  w438100 _ _ h := ρ.w994005 ⟨h.1.symm, neg_le_neg h.2⟩
  pair ξ ζ c d := (ρ.w955926 _ _).trans
    (by rw [Tag.v480196, Tag.v480196, h.v433296, norm_sub_rev]; congr 2; ring)
  w538604 ξ w005195 c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact (h.w931522 ρ ξ w005195 (-c) (-c') hθ (Tag.v480196 ∘ b)).trans
      (ρ.w438100 ⟨rfl, by simp only [Tag.v480196]; linarith⟩)
  w931522 ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    have := h.w538604 ρ ζ ζ' (-d) (-d') hθ (Tag.v480196 ∘ a)
    rw [(by ring : (1 - θ) * -d + θ * -d' = -((1 - θ) * d + θ * d'))] at this
    exact this
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := w054954.w481776 h.w017790 ρ (-c) (Tag.v480196 ∘ b) (fun _ : Unit => u.v480196)
    simp only [w256928.low, univ_unique, inf_singleton, Function.comp_apply, neg_neg,
      ← w054954.w183256] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c := by
    have := w054954.w624548 (w054954.w988724 h.w017790 (-c)) ρ
      (ρ.pull (w054954.w804732 E (-c)) (w054954.w804732 E (-c)))
      u₀.v480196 u₁.v480196 u.v480196 k.v480196 (Tag.v480196 ∘ b) i ⟨hi.1.symm, neg_le_neg hi.2⟩
    simp only [Function.comp_def, w054954.w183256]
    exact this

theorem w066721 (ξ w005195 : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    Tendsto (fun R : ℝ => ρ.M.rel ((ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨w005195, c'⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓
        (ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨w005195, c'⟩))
      (ρ.U ⟨(1 - θ) • ξ + θ • w005195, (1 - θ) * c + θ * c'⟩ ⊔ ρ.low b)) atTop (𝓝 0) :=
  (w497346 h ρ).w130744 ξ w005195 c c' hθ ⟨κ, inferInstance, b, rfl⟩

theorem w069329 (ξ e : E) (c β : ℝ) (b : κ → Tag E) :
    ρ.U ⟨ξ, c⟩ ≤ (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ + e, c - β⟩ ⊔ ρ.low b) ⊔
      (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ - e, c + β⟩ ⊔ ρ.low b) :=
  (w497346 h ρ).split ξ e c β ⟨κ, inferInstance, b, rfl⟩

theorem w076802 (ζ e : E) (d β : ℝ) (a : ι → Tag E) :
    (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩ ⊔ ρ.K ⟨ζ, d⟩) ⊓ (ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ ρ.K ⟨ζ, d⟩) ≤
      ρ.K ⟨ζ, d⟩ := by
  have hn : ∀ t : Tag E, t.v480196.v480196 = t := fun t => Tag.ext rfl (neg_neg t.h)
  have H := (w629630 h ρ).split ζ e (-d) (-β) (B := OrderDual.toDual (ρ.high a))
    ⟨ι, inferInstance, Tag.v480196 ∘ a, by
      show univ.inf (OrderDual.toDual ∘ ρ.U ∘ a) = _
      exact Finset.inf_congr rfl fun i _ =>
        congrArg (fun t => OrderDual.toDual (ρ.U t)) (hn (a i)).symm⟩
  simp only [w629630, Tag.v480196, neg_neg, sub_neg_eq_add, neg_add', ← _root_.toDual_inf,
    ← _root_.toDual_sup, OrderDual.toDual_le_toDual] at H
  rw [sup_comm (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩),
    sup_inf_assoc_of_le _ (le_sup_right : ρ.K ⟨ζ, d⟩ ≤ ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ _)]
  refine sup_le le_rfl (le_trans (le_inf (inf_le_left.trans (le_sup_of_le_right (inf_comm _ _).le))
    ((le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans ?_)) H)
  exact (sup_inf_assoc_of_le _ inf_le_left).le.trans
    (sup_le (le_sup_of_le_right (inf_comm _ _).le) le_sup_left)

end w461013
end w357961.v174784

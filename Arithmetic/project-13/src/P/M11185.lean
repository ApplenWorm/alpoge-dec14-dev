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
  w580398 : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E) (m : Matrix κ (Option ι) ℚ)
    (ξ w005195 : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N b (fun o => o.elim ⟨(1 - θ) • ξ + θ • w005195, (1 - θ) * β + θ * β'⟩ a) m : ℝ) ≤
      (r.N b (fun o => o.elim ⟨ξ, β⟩ a) m : ℝ) ^ (1 - θ) * (r.N b (fun o => o.elim ⟨w005195, β'⟩ a) m : ℝ) ^ θ
  w740602 : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E) (m : Matrix (Option κ) ι ℚ)
    (ζ ζ' : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N (fun o => o.elim ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * β + θ * β'⟩ b) a m : ℝ) ≤
      (r.N (fun o => o.elim ⟨ζ, β⟩ b) a m : ℝ) ^ (1 - θ) * (r.N (fun o => o.elim ⟨ζ', β'⟩ b) a m : ℝ) ^ θ
  pair : ∀ ξ ζ, r.v122109 ⟨ζ, 0⟩ ⟨ξ, 0⟩ = Real.exp (‖ξ - ζ‖ ^ 2 / 2)

namespace w461013
variable {r : w879198 E E} (h : w461013 r) (ρ : w256928 r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem v388146 : w461013 r.v388146 where
  w017790 := h.w017790.v388146
  w580398 b a m ξ w005195 β β' θ hθ := by
    have e : ∀ t : Tag E, (Tag.v480196 ∘ fun o => o.elim t a) = fun o : Option _ => o.elim t.v480196 (Tag.v480196 ∘ a) :=
      fun t => funext fun o => by cases o <;> rfl
    have := h.w740602 (Tag.v480196 ∘ a) (Tag.v480196 ∘ b) m.transpose ξ w005195 (-β) (-β') θ hθ
    rw [(by ring : (1 - θ) * -β + θ * -β' = -((1 - θ) * β + θ * β'))] at this
    simp only [w141786.w703749, e]
    exact this
  w740602 b a m ξ w005195 β β' θ hθ := by
    have e : ∀ t : Tag E, (Tag.v480196 ∘ fun o => o.elim t b) = fun o : Option _ => o.elim t.v480196 (Tag.v480196 ∘ b) :=
      fun t => funext fun o => by cases o <;> rfl
    have := h.w580398 (Tag.v480196 ∘ a) (Tag.v480196 ∘ b) m.transpose ξ w005195 (-β) (-β') θ hθ
    rw [(by ring : (1 - θ) * -β + θ * -β' = -((1 - θ) * β + θ * β'))] at this
    simp only [w141786.w703749, e]
    exact this
  pair ξ ζ := by
    rw [norm_sub_rev, ← h.pair, w141786.v122109, w141786.w703749, Matrix.transpose_one]
    simp only [w141786.v122109, Function.comp_def, Tag.v480196, neg_zero]

theorem v433296 (ξ ζ : E) (c d : ℝ) : r.v122109 ⟨ζ, d⟩ ⟨ξ, c⟩ = Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2) := by
  have hc := h.w017790.col (fun _ : Unit => (⟨ζ, d⟩ : Tag E)) (fun _ : Unit => (⟨ξ, 0⟩ : Tag E)) 1 c
  have hr := h.w017790.row (fun _ : Unit => (⟨ζ, 0⟩ : Tag E)) (fun _ : Unit => (⟨ξ, 0⟩ : Tag E)) 1 d
  simp only [Function.comp_def, Tag.up, zero_add] at hc hr
  rw [w141786.v122109, hc, hr, sub_eq_add_neg, Real.exp_add, Real.exp_add, ← h.pair, mul_assoc]
  rfl

theorem w538604 (ξ w005195 : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    ρ.U ⟨(1 - θ) • ξ + θ • w005195, (1 - θ) * c + θ * c'⟩ ≤ ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨w005195, c'⟩ ⊔ ρ.low b := by
  let a : Fin 2 → Tag E := ![⟨ξ, c⟩, ⟨w005195, c'⟩]
  have hN : r.v832052 b (fun o : Option (Fin 2) => o.elim _ a) ≤
      r.v832052 b (fun o : Option (Fin 2) => o.elim (a 0) a) ^ (1 - θ) *
        r.v832052 b (fun o : Option (Fin 2) => o.elim (a 1) a) ^ θ := h.w580398 b a (fun _ _ => 1) ξ w005195 c c' θ hθ
  rw [w054954.w415056 ρ, w054954.w415056 ρ, ← Real.rpow_add' (w054954.w788036 r b a) (by simp), sub_add_cancel,
    Real.rpow_one] at hN
  have hrel := ENNReal.ofReal_le_ofReal hN
  rw [← ρ.w022303, ← ρ.w022303, w054954.w478191] at hrel
  rw [← w054954.w095483]
  exact (w054954.w860676 ρ.M).w634501 hrel ((ρ.w022303 _ _).trans_ne ENNReal.ofReal_ne_top)

theorem w931522 (ζ ζ' : E) (d d' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (a : ι → Tag E) :
    ρ.K ⟨ζ, d⟩ ⊓ ρ.K ⟨ζ', d'⟩ ⊓ ρ.high a ≤ ρ.K ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * d + θ * d'⟩ := by
  let b : Fin 2 → Tag E := ![⟨ζ, d⟩, ⟨ζ', d'⟩]
  have hN : r.v832052 (fun o : Option (Fin 2) => o.elim _ b) a ≤
      r.v832052 (fun o : Option (Fin 2) => o.elim (b 0) b) a ^ (1 - θ) *
        r.v832052 (fun o : Option (Fin 2) => o.elim (b 1) b) a ^ θ := h.w740602 b a (fun _ _ => 1) ζ ζ' d d' θ hθ
  rw [w054954.w664901 ρ, w054954.w664901 ρ, ← Real.rpow_add' (w054954.w788036 r b a) (by simp), sub_add_cancel,
    Real.rpow_one] at hN
  have hrel := ENNReal.ofReal_le_ofReal hN
  rw [← ρ.w022303, ← ρ.w022303, w054954.w043277] at hrel
  rw [← w054954.w906531]
  exact (w054954.w860676 ρ.M).v757872.w634501 (A := OrderDual.toDual _) (B := OrderDual.toDual (ρ.low b))
    (C := OrderDual.toDual (ρ.high a)) hrel ((ρ.w022303 a b).trans_ne ENNReal.ofReal_ne_top)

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
    w054954.w401905 (w054954.w988724 h.w017790 c) ρ (ρ.pull (w054954.w804732 E c) (w054954.w804732 E c)) u₀ u₁ u k b i hi

private def w629630 : w054954.w496063 E (ρ.Sub Unit)ᵒᵈ where
  __ := (w054954.w860676 ρ.M).v757872
  U t := OrderDual.toDual (ρ.K t.v480196)
  K t := OrderDual.toDual (ρ.U t.v480196)
  w994005 _ _ h := ρ.w438100 ⟨h.1.symm, neg_le_neg h.2⟩
  w438100 _ _ h := ρ.w994005 ⟨h.1.symm, neg_le_neg h.2⟩
  pair ξ ζ c d := (ρ.w955926 _ _).trans (by rw [Tag.v480196, Tag.v480196, h.v433296, norm_sub_rev]; congr 2; ring)
  w538604 ξ w005195 c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact (h.w931522 ρ ξ w005195 (-c) (-c') hθ (Tag.v480196 ∘ b)).trans (ρ.w438100 ⟨rfl, by simp only [Tag.v480196]; linarith⟩)
  w931522 ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    have := h.w538604 ρ ζ ζ' (-d) (-d') hθ (Tag.v480196 ∘ a)
    rw [(by ring : (1 - θ) * -d + θ * -d' = -((1 - θ) * d + θ * d'))] at this
    exact this
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := w054954.w481776 h.w017790 ρ (-c) (Tag.v480196 ∘ b) (fun _ : Unit => u.v480196)
    simp only [w256928.low, univ_unique, inf_singleton, Function.comp_apply, neg_neg, ← w054954.w183256] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c := by
    have := w054954.w624548 (w054954.w988724 h.w017790 (-c)) ρ (ρ.pull (w054954.w804732 E (-c)) (w054954.w804732 E (-c)))
      u₀.v480196 u₁.v480196 u.v480196 k.v480196 (Tag.v480196 ∘ b) i ⟨hi.1.symm, neg_le_neg hi.2⟩
    simp only [Function.comp_def, w054954.w183256]
    exact this

theorem w066721 (ξ w005195 : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    Tendsto (fun R : ℝ => ρ.M.rel ((ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨w005195, c'⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓
        (ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨w005195, c'⟩))
      (ρ.U ⟨(1 - θ) • ξ + θ • w005195, (1 - θ) * c + θ * c'⟩ ⊔ ρ.low b)) atTop (𝓝 0) :=
  (h.w497346 ρ).w130744 ξ w005195 c c' hθ ⟨_, _, b, rfl⟩

theorem w069329 (ξ e : E) (c β : ℝ) (b : κ → Tag E) :
    ρ.U ⟨ξ, c⟩ ≤ (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ + e, c - β⟩ ⊔ ρ.low b) ⊔
      (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ - e, c + β⟩ ⊔ ρ.low b) :=
  (h.w497346 ρ).split ξ e c β ⟨_, _, b, rfl⟩

theorem w076802 (ζ e : E) (d β : ℝ) (a : ι → Tag E) :
    (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩ ⊔ ρ.K ⟨ζ, d⟩) ⊓ (ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ ρ.K ⟨ζ, d⟩) ≤ ρ.K ⟨ζ, d⟩ := by
  have hS : w054954.w623600 (h.w629630 ρ).K (OrderDual.toDual (ρ.high a)) :=
    ⟨_, _, Tag.v480196 ∘ a, congrArg (fun a => OrderDual.toDual (ρ.high a)) (funext fun i => Tag.ext rfl (neg_neg _).symm)⟩
  have key : (ρ.K ⟨ζ, - -d⟩ ⊓ ρ.high a ⊔ ρ.K ⟨ζ + e, -(-d - -β)⟩ ⊓ ρ.high a) ⊓
      (ρ.K ⟨ζ, - -d⟩ ⊓ ρ.high a ⊔ ρ.K ⟨ζ - e, -(-d + -β)⟩ ⊓ ρ.high a) ≤ ρ.K ⟨ζ, - -d⟩ :=
    (h.w629630 ρ).split ζ e (-d) (-β) hS
  rw [neg_neg, (by ring : -(-d - -β) = d - β), (by ring : -(-d + -β) = d + β)] at key
  rw [sup_comm (_ ⊓ ρ.K ⟨ζ + e, d - β⟩), sup_inf_assoc_of_le _ le_sup_right]
  refine sup_le le_rfl (le_trans (le_inf ?_ ?_) key)
  · exact inf_le_left.trans (le_sup_of_le_right (inf_comm _ _).le)
  · rw [sup_comm (ρ.K ⟨ζ, d⟩ ⊓ _), inf_comm (ρ.K ⟨ζ - e, d + β⟩), ← sup_inf_assoc_of_le _ inf_le_left]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_left)

end w461013
end w357961.v174784

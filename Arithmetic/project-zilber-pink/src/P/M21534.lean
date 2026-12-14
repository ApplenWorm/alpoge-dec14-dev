module
public import P.M44659

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u
open v747052 v747052.Sub w903466

namespace w322504
section Classes
variable {R : Type} [CommRing R] {M : w322504.{u} R} {𝒲 w611393 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

def w840016 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (y : M.F) : Prop := ∀ a, y.step a ∈ 𝒲 Unit

private theorem w409241 (y : M.F) : (0 : ℝ≥0) • y = 0 := by
  rw [w560912.v050755, w560912.w276333, w560912.v974325]

theorem w840016.v665726 (c : v747052.v556251 𝒲) : w840016 𝒲 0 := fun a => by
  rw [w560912.w767154]
  split_ifs
  exacts [c.v857113 Unit, c.bot Unit]
theorem w840016.smul (c : v747052.v556251 𝒲) {y : M.F} (hy : w840016 𝒲 y) (t : ℝ≥0) : w840016 𝒲 (t • y) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [w409241]
    exact w840016.v665726 c
  · intro a
    rw [w560912.w927538 ht]
    exact hy _
theorem w840016.v156606 (C : M.w392143) (c : Fin C.n → ℝ) {y : M.F} (hy : w840016 𝒲 y) :
    w840016 (C.w326279 𝒲) (C.v156606 c y) :=
  fun a => ⟨_, fun _ => hy _, C.w849955 c y a⟩
theorem w840016.w267956 (C : M.w392143) {y : M.F} (hy : w840016 𝒲 y) : w840016 (C.w554327 𝒲) (C.w267956 y) :=
  fun a => ⟨_, hy a, C.w258788 y a⟩

def w392143.w788159 (C : M.w392143) (z : M.F) : Prop := ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a
theorem w392143.w788159.v509008 {C : M.w392143} {z : M.F} (hC : C.w788159 z) (c : v747052.v556251 𝒲) (hz : w840016 𝒲 z) (j) :
    C.c j ∈ 𝒲 Unit := by
  rcases hC j with e | e | ⟨a, e⟩ <;> rw [e]
  exacts [c.v857113 Unit, c.bot Unit, hz a]
theorem w253375 (T : M.F) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ (C : M.w392143) (c : Fin C.n → ℝ), C.w788159 T ∧ w225675 (C.v156606 c (ϱ • T)) ≤ η := by
  obtain ⟨C, c, hC, hn⟩ := w404502 (ϱ • T) hη
  refine ⟨C, c, fun j => ?_, hn⟩
  rcases hC j with e | e | ⟨a, e⟩
  · exact .inl e
  · exact .inr (.inl e)
  rcases eq_or_ne ϱ 0 with rfl | w041845
  · rw [e, w409241, w560912.w767154]
    split_ifs
    exacts [.inl rfl, .inr (.inl rfl)]
  · exact .inr (.inr ⟨a / ϱ, by rw [e, w560912.w927538 w041845]⟩)

variable (h : M.Indep 𝒲 w611393) (c : v747052.v556251 𝒲) (c' : v747052.v556251 w611393)
include h c c'
theorem Indep.w184614 {x y z : M.F} (hx : w840016 𝒲 x) (hy : w840016 𝒲 y) (hz : w840016 w611393 z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine w560912.w523642 fun s d t => le_of_eq ?_
  suffices key : (s.sup fun a => x.step a ⊓ y.step (d - a)) ∈ 𝒲 Unit ∧
      (s.sup fun a => x.step a ⊓ y.step (d - a)) ⊓ z.step t = s.sup fun a => x.step a ⊓ y.step (d - a) ⊓ z.step t from
    key.2
  induction s using Finset.induction_on with
  | empty => exact ⟨c.bot Unit, by simp⟩
  | insert b s _ ih =>
    have hb := c.inf _ (hx b) _ (hy (d - b))
    have e := h.w811358 c c' hb ih.1 (hz t)
    simp only [v747052.Sub.w972527] at e
    simp only [Finset.sup_insert]
    exact ⟨c.sup _ hb _ ih.1, by rw [e, ih.2]⟩

variable {C : M.w392143} (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include hC
theorem w392143.w204436 (l : Fin C.n → ℝ) {y z : M.F} (hy : w840016 𝒲 y) (hz : w840016 w611393 z) :
    C.v156606 l (y ⊞₂ z) = C.v156606 l y ⊞₂ C.w267956 z := by
  have e := C.w048162 l 0 fun j a b => w392143.w543681 h c c' hC j (hy a) (hz b)
  rw [add_zero, w392143.w842307] at e
  exact e.symm
theorem w392143.w864588 {y z : M.F} (hy : w840016 w611393 y) (hz : w840016 w611393 z) :
    C.w267956 (y ⊞₂ z) = C.w267956 y ⊞₂ C.w267956 z := by
  refine (w560912.w044329 (fun a b => ?_) ?_).symm
  · rw [w392143.w258788, w392143.w258788, w392143.w258788,
      ← w392143.w217610 h c c' hC (hy a) (hz b)]
    exact (C.w911254 Unit).mono (w560912.w570824 y z a b)
  · rw [w392143.w963426, w392143.w963426, w392143.w963426, w560912.w115079]
end Classes

section Degree
variable {K : Type} [Field K] {M : w322504.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
  {v : Matrix ρ κ ℤ} (hm : M.v296260 = 1) (w573381 : w803745 v) (C : M.w392143) (l : Fin C.n → ℝ)
include hm

theorem w392143.w476303 {V : M.F} (hV : V.v463997 = 0) : |C.v538031 l| ≤ w225675 (C.v156606 l V) := by
  have e := w560912.w446041 (L := C.w779923.Sub Unit) (C.w432600.trans hm) (C.v156606 l V)
  rwa [C.w235658, hV, zero_sub, abs_neg] at e

include w573381
theorem w392143.w721994 (y : κ → M.F) (β : κ → ℝ) :
    w083718 v (fun i => C.v156606 l (y i)) β = w083718 v (fun i => C.w267956 (y i)) β - Fintype.card ρ * C.v538031 l := by
  have hg : C.w779923.v296260 = 1 := C.w432600.trans hm
  have e₁ : ∀ i, C.v156606 l 0 ⊞₂ C.w267956 (y i) = C.v156606 l (y i) := fun i => by
    rw [← C.w842307, C.w769417, add_zero]
  have e₂ : ∀ i, C.v156606 (-l) 0 ⊞₂ C.v156606 l (y i) = C.w267956 (y i) := fun i => by
    rw [C.w769417, neg_add_cancel, C.w842307]
  have m₁ : (C.v156606 l 0).v463997 = -C.v538031 l := by rw [C.w235658, w560912.w745794, zero_sub]
  have m₂ : (C.v156606 (-l) 0).v463997 = C.v538031 l := by
    rw [C.w235658, w560912.w745794, zero_sub, w392143.v538031, w392143.v538031]
    simp [Finset.sum_neg_distrib]
  have u₁ := w237225 hg w573381 (C.v156606 l 0) (fun i => C.w267956 (y i)) β
  have w188269 := w237225 hg w573381 (C.v156606 (-l) 0) (fun i => C.v156606 l (y i)) β
  simp only [e₁, e₂, m₁, m₂] at u₁ w188269
  linarith

variable {η : ℝ} (hη : |C.v538031 l| ≤ η)
include hη
theorem w392143.w748043 (y : κ → M.F) (β : κ → ℝ) :
    w083718 v (fun i => C.v156606 l (y i)) β ≤ w083718 v y β + Fintype.card ρ * η := by
  rw [w392143.w721994 hm w573381 C l y β]
  have e₁ : w083718 v (fun i => C.w267956 (y i)) β ≤ w083718 v y β := w715094 hm w573381 C.w954380 y β
  have e₂ := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hη)
    (Nat.cast_nonneg (Fintype.card ρ) : (0 : ℝ) ≤ _)
  rw [mul_neg] at e₂
  linarith
theorem w392143.w853040 {T : M.F} (hT : T.v463997 = 0) (w173738 : ∀ a, T.v008408 {a} = 0) (hC : C.w788159 T) (y : κ → M.F)
    (β : κ → ℝ) {L : ℝ} (hL : ∀ τ : ℝ≥0, L ≤ w083718 v (fun i => τ • T ⊞₂ y i) β) :
    L - Fintype.card ρ * η ≤ w083718 v (fun i => C.v156606 l (y i)) β := by
  have e₁ : L ≤ w083718 v (fun i => C.w267956 (y i)) β := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨τ, hτ⟩ := (w763052 hm w573381 hT w173738 C hC y β ε hε).exists
    exact (hL τ).trans hτ
  have e₂ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hη)
    (Nat.cast_nonneg (Fintype.card ρ) : (0 : ℝ) ≤ _)
  rw [w392143.w721994 hm w573381 C l y β]
  linarith
end Degree

variable {K : Type} [Field K] {M : w322504.{u} K} {𝒲 w611393 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

structure w392780 (𝒲 w611393 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (T T' : M.F) (ϱ : ℝ≥0) (η : ℝ) where
  N : w322504.{u} K
  mass : N.v296260 = 1
  𝒱 : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  w218542 : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  closed : v747052.v556251 𝒱
  closed' : v747052.v556251 w218542
  indep : N.Indep 𝒱 w218542
  G : M.F → N.F
  G' : M.F → N.F
  steps : ∀ y, w840016 𝒲 y → w840016 𝒱 (G y)
  steps' : ∀ y, w840016 w611393 y → w840016 w218542 (G' y)
  small : w225675 (G (ϱ • T)) ≤ η
  w582571 : w225675 (G' (ϱ • T')) ≤ η
  upper : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, w803745 v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, w840016 𝒲 (y i)) → (∀ i, w840016 w611393 (y' i)) →
      w083718 v (fun i => G (y i) ⊞₂ G' (y' i)) β ≤ w083718 v (fun i => y i ⊞₂ y' i) β + 2 * (Fintype.card ρ * η)
  lower : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, w803745 v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, w840016 𝒲 (y i)) → (∀ i, w840016 w611393 (y' i)) →
      (∀ (σ : ℝ≥0) i, w840016 w611393 (σ • T' ⊞₂ y' i)) → ∀ L : ℝ,
      (∀ τ σ : ℝ≥0, L ≤ w083718 v (fun i => (τ • T ⊞₂ y i) ⊞₂ (σ • T' ⊞₂ y' i)) β) →
      L - 2 * (Fintype.card ρ * η) ≤ w083718 v (fun i => G (y i) ⊞₂ G' (y' i)) β

theorem w683562 (hm : M.v296260 = 1) (h : M.Indep 𝒲 w611393) (c : v747052.v556251 𝒲) (c' : v747052.v556251 w611393) {T T' : M.F}
    (hT : w840016 𝒲 T) (hT' : w840016 w611393 T') (m₀ : T.v463997 = 0) (m₀' : T'.v463997 = 0) (w173738 : ∀ a, T.v008408 {a} = 0)
    (na' : ∀ a, T'.v008408 {a} = 0) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) : Nonempty (w392780 𝒲 w611393 T T' ϱ η) := by
  obtain ⟨C, l, hC, hn⟩ := w253375 T ϱ hη
  have w524708 := hC.v509008 c hT
  have hg : C.w779923.v296260 = 1 := C.w432600.trans hm
  have cc := w392143.w861760 c w524708
  have cg := w392143.w717206 h c c' w524708
  have w802658 : C.w779923.Indep (C.w326279 𝒲) (C.w554327 w611393) := w392143.w820440 h c w524708
  have hi : C.w779923.Indep (C.w554327 w611393) (C.w326279 𝒲) := w802658.symm
  have hl : |C.v538031 l| ≤ η :=
    (w392143.w476303 hm C l (by rw [w560912.w064075, m₀, mul_zero])).trans hn
  obtain ⟨D, l', hD, hn'⟩ := w253375 (C.w267956 T') ϱ hη
  have w188873 := hD.v509008 cg (hT'.w267956 C)
  have hl' : |D.v538031 l'| ≤ η :=
    (w392143.w476303 hg D l' (by rw [w560912.w064075, w392143.w963426, m₀', mul_zero])).trans hn'
  have hf : ∀ {y y' : M.F}, w840016 𝒲 y → w840016 w611393 y' →
      D.w267956 (C.v156606 l y) ⊞₂ D.v156606 l' (C.w267956 y') = D.v156606 l' (C.v156606 l (y ⊞₂ y')) := fun hy hy' => by
    rw [w392143.w204436 h c c' w524708 l hy hy', w661912 (C.v156606 l _),
      w392143.w204436 hi cg cc w188873 l' (hy'.w267956 C) (hy.v156606 C l), w661912]
  have hj : D.w779923.Indep (D.w326279 (C.w554327 w611393)) (D.w554327 (C.w326279 𝒲)) := w392143.w820440 hi cg w188873
  refine ⟨⟨D.w779923, (w392143.w432600 D).trans hg, D.w554327 (C.w326279 𝒲), D.w326279 (C.w554327 w611393),
    w392143.w717206 hi cg cc w188873, w392143.w861760 cg w188873, hj.symm,
    fun y => D.w267956 (C.v156606 l y), fun y => D.v156606 l' (C.w267956 y), fun y hy => (hy.v156606 C l).w267956 D,
    fun y hy => (hy.w267956 C).v156606 D l', (w392143.w134376 D _).trans_le hn, ?_, ?_, ?_⟩⟩
  · show w225675 (D.v156606 l' (C.w267956 (ϱ • T'))) ≤ η
    rwa [w392143.w802236]
  · intro ρ κ _ _ _ v w573381 y y' β hy hy'
    show w083718 v (fun i => D.w267956 (C.v156606 l (y i)) ⊞₂ D.v156606 l' (C.w267956 (y' i))) β ≤ _
    simp only [hf (hy _) (hy' _)]
    have e₁ := w392143.w748043 hg w573381 D l' hl' (fun i => C.v156606 l (y i ⊞₂ y' i)) β
    have e₂ := w392143.w748043 hm w573381 C l hl (fun i => y i ⊞₂ y' i) β
    linarith
  · intro ρ κ _ _ _ v w573381 y y' β hy hy' hσ L hL
    show L - _ ≤ w083718 v (fun i => D.w267956 (C.v156606 l (y i)) ⊞₂ D.v156606 l' (C.w267956 (y' i))) β
    simp only [hf (hy _) (hy' _)]
    have s₁ : ∀ σ : ℝ≥0, L - Fintype.card ρ * η ≤
        w083718 v (fun i => σ • C.w267956 T' ⊞₂ C.v156606 l (y i ⊞₂ y' i)) β := fun σ => by
      have hw : ∀ i, σ • C.w267956 T' ⊞₂ C.v156606 l (y i ⊞₂ y' i) = C.v156606 l (y i ⊞₂ (σ • T' ⊞₂ y' i)) :=
          fun i => by
        rw [w392143.w204436 h c c' w524708 l (hy i) (hy' i),
          w392143.w204436 h c c' w524708 l (hy i) (hσ σ i),
          w392143.w864588 h c c' w524708 (hT'.smul c' σ) (hy' i), w392143.w802236,
          w661912 (C.v156606 l (y i)),
          ← hi.w184614 cg cc ((hT'.w267956 C).smul cg σ) ((hy' i).w267956 C) ((hy i).v156606 C l),
          w661912 (C.v156606 l (y i))]
      simp only [hw]
      refine w392143.w853040 hm w573381 C l hl m₀ w173738 hC _ β fun τ => ?_
      have e : ∀ i, τ • T ⊞₂ (y i ⊞₂ (σ • T' ⊞₂ y' i)) = τ • T ⊞₂ y i ⊞₂ (σ • T' ⊞₂ y' i) :=
        fun i => (h.w184614 c c' (hT.smul c τ) (hy i) (hσ σ i)).symm
      simp only [e]
      exact hL τ σ
    have e₁ := w392143.w853040 hg w573381 D l' hl' (by rw [w392143.w963426, m₀'])
      (fun a => by rw [w392143.w187959, na']) hD (fun i => C.v156606 l (y i ⊞₂ y' i)) β s₁
    linarith

end w322504
end w357961

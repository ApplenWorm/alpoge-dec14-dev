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

theorem w840016.v665726 (c : v747052.v556251 𝒲) : w840016 𝒲 0 := fun a => by
  rw [w560912.w767154]
  split_ifs
  exacts [c.v857113 Unit, c.bot Unit]
theorem w840016.smul (c : v747052.v556251 𝒲) {y : M.F} (hy : w840016 𝒲 y) (t : ℝ≥0) : w840016 𝒲 (t • y) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [w903466.v720974]; exact w840016.v665726 c
  · exact fun a => w560912.w927538 ht y a ▸ hy _
theorem w840016.v156606 (C : M.w392143) (c : Fin C.n → ℝ) {y : M.F} (hy : w840016 𝒲 y) :
    w840016 (C.w326279 𝒲) (C.v156606 c y) := fun _ => ⟨_, fun _ => hy _, rfl⟩
theorem w840016.w267956 (C : M.w392143) {y : M.F} (hy : w840016 𝒲 y) : w840016 (C.w554327 𝒲) (C.w267956 y) :=
  fun _ => ⟨_, hy _, rfl⟩

def w392143.w788159 (C : M.w392143) (z : M.F) : Prop := ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a
theorem w392143.w788159.v509008 {C : M.w392143} {z : M.F} (hC : C.w788159 z) (c : v747052.v556251 𝒲) (hz : w840016 𝒲 z) (j) :
    C.c j ∈ 𝒲 Unit := by
  rcases hC j with e | e | ⟨a, e⟩ <;> rw [e]
  exacts [c.v857113 Unit, c.bot Unit, hz a]
theorem w253375 (T : M.F) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ (C : M.w392143) (c : Fin C.n → ℝ), C.w788159 T ∧ w225675 (C.v156606 c (ϱ • T)) ≤ η := by
  obtain ⟨C, c, hC, hc⟩ := w404502 (ϱ • T) hη
  refine ⟨C, c, fun j => ?_, hc⟩
  rcases hC j with e | e | ⟨a, e⟩
  exacts [.inl e, .inr (.inl e), by
    rcases eq_or_ne ϱ 0 with rfl | h
    · rw [e, w903466.v720974, w560912.w767154]
      split_ifs <;> simp
    · exact .inr (.inr ⟨_, e.trans (w560912.w927538 h T a)⟩)]

variable (h : M.Indep 𝒲 w611393) (c : v747052.v556251 𝒲) (c' : v747052.v556251 w611393)
include h c c'
theorem Indep.w184614 {x y z : M.F} (hx : w840016 𝒲 x) (hy : w840016 𝒲 y) (hz : w840016 w611393 z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine w560912.w523642 fun s a t => ?_
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s hb ih =>
    have mem : (s.sup fun b => x.step b ⊓ y.step (a - b)) ∈ 𝒲 Unit :=
      Finset.sup_induction (c.bot Unit) c.sup fun _ _ => c.inf _ (hx _) _ (hy _)
    have e := h.w811358 c c' (c.inf _ (hx b) _ (hy (a - b))) mem (hz t)
    rw [w972527] at e
    rw [Finset.sup_cons, Finset.sup_cons, e]
    exact sup_le_sup_left ih _

variable {C : M.w392143} (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include hC
theorem w392143.w204436 (l : Fin C.n → ℝ) {y z : M.F} (hy : w840016 𝒲 y) (hz : w840016 w611393 z) :
    C.v156606 l (y ⊞₂ z) = C.v156606 l y ⊞₂ C.w267956 z := by
  rw [← C.w842307, C.w048162 l 0 fun j a b => w392143.w543681 h c c' hC j (hy a) (hz b), add_zero]
theorem w392143.w864588 {y z : M.F} (hy : w840016 w611393 y) (hz : w840016 w611393 z) :
    C.w267956 (y ⊞₂ z) = C.w267956 y ⊞₂ C.w267956 z := by
  refine (w560912.w044329 (fun a b => ?_) (by simp only [C.w963426, w560912.w115079, le_refl])).symm
  rw [C.w258788, C.w258788, C.w258788, ← w392143.w217610 h c c' hC (hy a) (hz b)]
  exact (C.w911254 Unit).monotone (w560912.w570824 y z a b)
end Classes

section Degree
variable {K : Type} [Field K] {M : w322504.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
  {v : Matrix ρ κ ℤ} (hm : M.v296260 = 1) (w573381 : w803745 v) (C : M.w392143) (l : Fin C.n → ℝ)
include hm

theorem w392143.w476303 {V : M.F} (hV : V.v463997 = 0) : |C.v538031 l| ≤ w225675 (C.v156606 l V) := by
  have := w560912.w446041 (L := C.w779923.Sub Unit) (C.w432600.trans hm) (C.v156606 l V)
  rwa [C.w235658, hV, zero_sub, abs_neg] at this

include w573381
theorem w392143.w721994 (y : κ → M.F) (β : κ → ℝ) :
    w083718 v (fun i => C.v156606 l (y i)) β = w083718 v (fun i => C.w267956 (y i)) β - Fintype.card ρ * C.v538031 l := by
  have h₁ := w237225 (C.w432600.trans hm) w573381 (C.v156606 l 0) (fun i => C.v156606 0 (y i)) β
  have h₂ := w237225 (C.w432600.trans hm) w573381 (C.v156606 (-l) 0) (fun i => C.v156606 l (y i)) β
  have e : C.v538031 (-l) = -C.v538031 l := by simp [w392143.v538031]
  simp only [C.w769417, add_zero, neg_add_cancel, C.w235658, w560912.w745794, e] at h₁ h₂
  simp only [C.w842307] at h₁ h₂
  linarith

variable {η : ℝ} (hη : |C.v538031 l| ≤ η)
include hη
theorem w392143.w748043 (y : κ → M.F) (β : κ → ℝ) :
    w083718 v (fun i => C.v156606 l (y i)) β ≤ w083718 v y β + Fintype.card ρ * η := by
  have h₁ : w083718 v (fun i => C.w267956 (y i)) β ≤ w083718 v y β := w715094 hm w573381 C.w187784 y β
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).1 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.w721994 hm w573381]
  linarith
theorem w392143.w853040 {T : M.F} (hT : T.v463997 = 0) (w173738 : ∀ a, T.v008408 {a} = 0) (hC : C.w788159 T) (y : κ → M.F)
    (β : κ → ℝ) {L : ℝ} (hL : ∀ τ : ℝ≥0, L ≤ w083718 v (fun i => τ • T ⊞₂ y i) β) :
    L - Fintype.card ρ * η ≤ w083718 v (fun i => C.v156606 l (y i)) β := by
  have h₁ : L ≤ w083718 v (fun i => C.w267956 (y i)) β := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨τ, hτ⟩ := (w763052 hm w573381 hT w173738 C hC y β ε hε).exists
    exact (hL τ).trans hτ
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).2 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.w721994 hm w573381]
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
  obtain ⟨C, l, hC, hl⟩ := w253375 T ϱ hη
  obtain ⟨C', l', hC', hl'⟩ := w253375 (C.w267956 T') ϱ hη
  have w922812 := hC.v509008 c hT
  have hm₁ := C.w432600.trans hm
  have h₁ : C.w779923.Indep (C.w554327 w611393) (C.w326279 𝒲) := Indep.symm (w392143.w820440 h c w922812)
  have c₁ := w392143.w861760 c w922812
  have c₁' := w392143.w717206 h c c' w922812
  have w077904 := hC'.v509008 c₁' (hT'.w267956 C)
  have w499190 : |C.v538031 l| ≤ η := (C.w476303 hm l (by rw [w560912.w064075, m₀, mul_zero])).trans hl
  have w777676 : |C'.v538031 l'| ≤ η :=
    (C'.w476303 hm₁ l' (by rw [w560912.w064075, C.w963426, m₀', mul_zero])).trans hl'
  have split : ∀ {y y' : M.F}, w840016 𝒲 y → w840016 w611393 y' →
      C'.w267956 (C.v156606 l y) ⊞₂ C'.v156606 l' (C.w267956 y') = C'.v156606 l' (C.v156606 l (y ⊞₂ y')) := fun hy hy' => by
    rw [w392143.w204436 h c c' w922812 l hy hy', w661912 (C.v156606 l _),
      w392143.w204436 h₁ c₁' c₁ w077904 l' (hy'.w267956 C) (hy.v156606 C l), w661912]
  refine ⟨{
    N := C'.w779923
    mass := C'.w432600.trans hm₁
    𝒱 := C'.w554327 (C.w326279 𝒲)
    w218542 := C'.w326279 (C.w554327 w611393)
    closed := w392143.w717206 h₁ c₁' c₁ w077904
    closed' := w392143.w861760 c₁' w077904
    indep := Indep.symm (w392143.w820440 h₁ c₁' w077904)
    G y := C'.w267956 (C.v156606 l y)
    G' y := C'.v156606 l' (C.w267956 y)
    steps y hy := (hy.v156606 C l).w267956 C'
    steps' y hy := (hy.w267956 C).v156606 C' l'
    small := (C'.w134376 _).trans_le hl
    w582571 := by rwa [C.w802236]
    upper := fun w573381 y y' β hy hy' => ?_
    lower := fun w573381 y y' β hy hy' hs L hL => ?_ }⟩
  · simp only [fun i => split (hy i) (hy' i)]
    linarith [C'.w748043 hm₁ w573381 l' w777676 (fun i => C.v156606 l (y i ⊞₂ y' i)) β,
      C.w748043 hm w573381 l w499190 (fun i => y i ⊞₂ y' i) β]
  · simp only [fun i => split (hy i) (hy' i)]
    rw [two_mul, ← sub_sub]
    refine C'.w853040 hm₁ w573381 l' w777676 ((C.w963426 T').trans m₀') (fun a => by rw [C.w187959, na']) hC' _ β
      fun σ => ?_
    have e : ∀ i, σ • C.w267956 T' ⊞₂ C.v156606 l (y i ⊞₂ y' i) = C.v156606 l (y i ⊞₂ (σ • T' ⊞₂ y' i)) := fun i => by
      rw [w392143.w204436 h c c' w922812 l (hy i) (hy' i), w392143.w204436 h c c' w922812 l (hy i) (hs σ i),
        w392143.w864588 h c c' w922812 (hT'.smul c' σ) (hy' i), C.w802236, w661912 (C.v156606 l _),
        w661912 (C.v156606 l _),
        h₁.w184614 c₁' c₁ ((hT'.w267956 C).smul c₁' σ) ((hy' i).w267956 C) ((hy i).v156606 C l)]
    simp only [e]
    refine C.w853040 hm w573381 l w499190 m₀ w173738 hC _ β fun τ => ?_
    simp only [fun i => (h.w184614 c c' (hT.smul c τ) (hy i) (hs σ i)).symm]
    exact hL τ σ

end w322504
end w357961

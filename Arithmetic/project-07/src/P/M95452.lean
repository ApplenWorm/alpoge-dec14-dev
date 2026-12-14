import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867 w548518)

namespace v235887
variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 d n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : v235887 K dep τ}

theorem w566885 (ops : w899548) (hN : K.w306008) (hS : v088177 K dep τ) {T : A.M.Sub Unit} {U : w077784 A n (w536022 dep)}
    {ϱ w457498 : ℝ} {c c' : ℕ} (h : a.w059462 T U ϱ c) (w041845 : ϱ ≤ w457498) (hc : c ≤ c') : a.w059462 T U w457498 c' :=
  (ops a hN hS T T U U ϱ w457498 c c' h).1 w041845 hc

theorem w925162 (ops : w899548) (hN : K.w306008) (hS : v088177 K dep τ) {α : Type} (f : α → A.M.Sub Unit)
    (U : α → w077784 A n (w536022 dep)) (ϱ : ℝ) (c : ℕ) (x : w689164 α) (hx : x.v783589 fun i => a.w059462 (f i) (U i) ϱ c)
    (hc : w756867 x * (c + 1) ≤ K.Q ^ 9) :
    a.w059462 (x.eval f) (fun P E => x.eval fun i => U i P E)
      (w756867 x * ϱ + ((w756867 x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (w756867 x * (c + 1) - 1) := by
  induction x with
  | atom i => exact w566885 ops hN hS hx (by simp [w756867]) (by simp [w756867])
  | sup x y ihx ihy =>
    have hw : w756867 (w689164.sup x y) = w756867 x + w756867 y := rfl
    have hpx : 0 < w756867 x * (c + 1) := Nat.mul_pos (w548518 x) c.succ_pos
    have hpy : 0 < w756867 y * (c + 1) := Nat.mul_pos (w548518 y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine w566885 ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).1 (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
  | inf x y ihx ihy =>
    have hw : w756867 (w689164.inf x y) = w756867 x + w756867 y := rfl
    have hpx : 0 < w756867 x * (c + 1) := Nat.mul_pos (w548518 x) c.succ_pos
    have hpy : 0 < w756867 y * (c + 1) := Nat.mul_pos (w548518 y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine w566885 ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).2 (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega

theorem w758422 (w763812 : w682959) (hR : w920055) (hF : w447936) (ops : w899548) (hN : K.w306008)
    (hS : v088177 K dep τ) {T T' : A.M.Sub Unit} {U : w077784 A n (w536022 dep)} {ϱ w457498 : ℝ} {c c' : ℕ}
    (hT : a.w059462 T U ϱ c) (hT' : a.w059462 T' U w457498 c') (hcc : c + c' ≤ K.Q ^ 9) :
    w919496.v560712 T T' ≤ 2 * (ϱ + w457498 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨hsup, hinf⟩ := (ops a hN hS T T' U U ϱ w457498 c c' hT).2 hT' hcc
  obtain ⟨-, -, B₁, hB₁, h₁⟩ := hsup
  obtain ⟨-, -, B₂, hB₂, h₂⟩ := hinf
  obtain ⟨B₃, w028606, h₃⟩ :=
    (hF K hN a.F a.F a.w975828 1 a.w024166 (fun α => (a.size α).2) (hR K dep τ hN hS).card.2.2).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmono, -⟩ := w763812.var
  have hμ : 0 ≤ K.μ := hN.w456622.1.trans hN.w456622.2.1
  have w194699 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have w715732 := hN.w695891 (i := 9) (j := 60) (by norm_num)
    have h1 := hN.w078410 9
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, w755951, w982678⟩ : ∃ P ∈ K.S.W, P ∉ B₁ ∪ B₂ ∪ B₃ := by
    by_contra w713276
    push_neg at w713276
    have hsub : K.S.W.card ≤ (B₁ ∪ B₂ ∪ B₃).card := Finset.card_le_card fun P hP => w713276 P hP
    have hu₁ := Finset.card_union_le (B₁ ∪ B₂) B₃
    have hu₂ := Finset.card_union_le B₁ B₂
    have hcard : (K.S.W.card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      exact_mod_cast (by omega : K.S.W.card ≤ B₁.card + B₂.card + B₃.card)
    have hm := mul_le_mul_of_nonneg_right w194699 hμ
    linarith [hN.w654594]
  have hP₁ := h₁ P w755951 fun h => w982678 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hP₂ := h₂ P w755951 fun h => w982678 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  obtain ⟨E, hE⟩ := h₃ P w755951 fun h => w982678 (Finset.mem_union_right _ h)
  have w745764 := hmono ((P : ℕ) ^ n) a.F E (10 * K.π) (90 * K.π) hE (by linarith [hN.w987722.1])
  have hd₁ := hP₁.2 E w745764
  have hd₂ := hP₂.2 E w745764
  simp only [sup_idem] at hd₁
  simp only [inf_idem] at hd₂
  have v₁ := w919496.w318761 (A.red P (T ⊔ T')) (U P E)
  have v₂ := w919496.w318761 (A.red P (T ⊓ T')) (U P E)
  have r₁ : w919496.val (A.red P (T ⊔ T')) = w919496.val (T ⊔ T') := A.w884336 P _
  have r₂ : w919496.val (A.red P (T ⊓ T')) = w919496.val (T ⊓ T') := A.w884336 P _
  rw [r₁, abs_le] at v₁
  rw [r₂, abs_le] at v₂
  show w919496.val (T ⊔ T') - w919496.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

end v235887

theorem w381620 : w960131 := by
  intro w763812 hR hF ops A d n ι _ _ K dep τ a hN hS
  refine ⟨fun f U ϱ c x hx hc => ?_, fun T T' U ϱ w457498 c c' hT hT' hcc =>
    v235887.w758422 w763812 hR hF ops hN hS hT hT' hcc⟩
  have he : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  refine v235887.w566885 ops hN hS (v235887.w925162 ops hN hS f U ϱ c x hx hc) ?_ (Nat.sub_le _ _)
  have hw : (1 : ℝ) ≤ w756867 x := by exact_mod_cast w548518 x
  nlinarith

end w439130.E.w816080

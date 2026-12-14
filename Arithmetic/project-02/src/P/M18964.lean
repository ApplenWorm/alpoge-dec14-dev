import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (w395727)
open w439130.G (w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867 w548518)

namespace w977764
variable {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : v235887 K dep τ}

theorem w566885 (ops : w899548) (hN : K.w306008) (hS : v088177 K dep τ) {T : A.M.Sub Unit}
    {U : w077784 K dep} {ϱ w457498 : ℝ} {c c' : ℕ} (h : a.w059462 T U ϱ c) (w041845 : ϱ ≤ w457498) (hc : c ≤ c') :
    a.w059462 T U w457498 c' :=
  (ops a hN hS T T U U ϱ w457498 c c' h).1 w041845 hc

theorem w925162 (ops : w899548) (hN : K.w306008) (hS : v088177 K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → w077784 K dep) (ϱ : ℝ) (c : ℕ) (x : w689164 α)
    (hx : x.v783589 fun i => a.w059462 (f i) (U i) ϱ c) (hc : w756867 x * (c + 1) ≤ K.Q ^ 9) :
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
    refine w566885 ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).1
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
  | inf x y ihx ihy =>
    have hw : w756867 (w689164.inf x y) = w756867 x + w756867 y := rfl
    have hpx : 0 < w756867 x * (c + 1) := Nat.mul_pos (w548518 x) c.succ_pos
    have hpy : 0 < w756867 y * (c + 1) := Nat.mul_pos (w548518 y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine w566885 ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).2
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega

theorem w758422 (w072617 : w669826) (hR : w920055) (box : w346647) (ops : w899548)
    (hN : K.w306008) (hS : v088177 K dep τ) {T T' : A.M.Sub Unit} {U : w077784 K dep} {ϱ w457498 : ℝ}
    {c c' : ℕ} (hT : a.w059462 T U ϱ c) (hT' : a.w059462 T' U w457498 c') (hcc : c + c' ≤ K.Q ^ 9) :
    w919496.v560712 T T' ≤ 2 * (ϱ + w457498 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨hsup, hinf⟩ := (ops a hN hS T T' U U ϱ w457498 c c' hT).2 hT' hcc
  obtain ⟨-, -, h₁⟩ := hsup
  obtain ⟨-, -, h₂⟩ := hinf
  have w887369 : K.S.w889322 a.F ((90 : ℕ) * K.π) :=
    ((box K hN).2 a.F a.w975828 a.w024166 (hR K dep τ hN hS).card.2.2).1 (fun α => (a.size α).2) 90
      (by norm_num)
  have hμ : 0 ≤ K.μ := (mul_nonneg (by positivity) hN.w456622.1).trans hN.w456622.2.1
  have w194699 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have w004267 : K.Q ^ 9 * 4 ≤ K.Q ^ 60 := by
      calc K.Q ^ 9 * 4 ≤ K.Q ^ 9 * K.Q ^ 51 :=
            Nat.mul_le_mul_left _ (le_trans (by have := hN.w118401; omega)
              (Nat.le_self_pow (by norm_num) _))
        _ = K.Q ^ 60 := by rw [← pow_add]
    have h1 : 1 ≤ K.Q ^ 9 := Nat.one_le_pow _ _ (by have := hN.w118401; omega)
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, w755951, hP₁, hP₂⟩ := (w072617 K.S).w701285 ((w072617 K.S).and h₁ h₂) (by
    have hm := mul_le_mul_of_nonneg_right w194699 hμ
    push_cast at hm ⊢
    linarith [hN.w654594])
  obtain ⟨E, hE⟩ := w887369 P w755951
  have w745764 : w395727 ((P.1 : ℕ) ^ n) a.F E (90 * K.π) := by exact_mod_cast hE
  have hd₁ := hP₁ E w745764
  have hd₂ := hP₂ E w745764
  simp only [sup_idem] at hd₁
  simp only [inf_idem] at hd₂
  have v₁ := w919496.w318761 (A.v040221 P (T ⊔ T')) (U P E)
  have v₂ := w919496.w318761 (A.v040221 P (T ⊓ T')) (U P E)
  have r₁ : w919496.val (A.v040221 P (T ⊔ T')) = w919496.val (T ⊔ T') := A.w884336 P _
  have r₂ : w919496.val (A.v040221 P (T ⊓ T')) = w919496.val (T ⊓ T') := A.w884336 P _
  rw [r₁, abs_le] at v₁
  rw [r₂, abs_le] at v₂
  change w919496.val (T ⊔ T') - w919496.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

end w977764

theorem w381620 : w960131 := by
  intro w072617 hR box ops A n ι _ _ K dep τ a hN hS
  refine ⟨fun f U ϱ c x hx hc => ?_, fun T T' U ϱ w457498 c c' hT hT' hcc =>
    w977764.w758422 w072617 hR box ops hN hS hT hT' hcc⟩
  have he : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  refine w977764.w566885 ops hN hS (w977764.w925162 ops hN hS f U ϱ c x hx hc) ?_
    (Nat.sub_le _ _)
  have hw : (1 : ℝ) ≤ w756867 x := by exact_mod_cast w548518 x
  nlinarith

end w439130.w906888.w682013.v992012

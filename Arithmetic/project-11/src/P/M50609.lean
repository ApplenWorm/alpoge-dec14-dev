import Mathlib.Computability.Partrec
import P.M36443
import P.M67740
import Mathlib.Order.CompletePartialOrder

section

namespace w403962.w179356.v534810
open w702762 _root_.NumberField Module

theorem w043436 : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem w298215 {C : ℕ → ℕ} (h : Computable C) : Computable (w289005 C) :=
  h.comp (w043436.comp Primrec.succ (Primrec.const 3)).to_comp

theorem w980719 {C : ℕ → ℕ} (h : Computable C) : Computable (w026530 C) :=
  Primrec.nat_mul.to_comp.comp
    (w043436.comp Primrec.succ (Primrec.nat_add.comp Primrec.id (Primrec.const 3))).to_comp
    (h.comp (w043436.comp Primrec.id (Primrec.const 2)).to_comp)

theorem w426947 (d l : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ g : ℕ, d ≤ g ∧ l ≤ g ∧
    (1 / (g + 1) : ℝ) ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨d + l + n, by omega, by omega,
      le_trans (one_div_le_one_div_of_le (by positivity) ?_) hn.le⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) l]

theorem w750208 (C : ℕ) {x s t : ℝ} (hx : 1 ≤ x) (h : s ≤ t) : C * x ^ s ≤ C * x ^ t :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx h) (Nat.cast_nonneg C)

theorem w972735 {C : ℕ → ℕ} (h : w848634 C) : w364324 :=
  fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := w426947 d 0 hε
  exact ⟨C g, fun m hm => w179356.v534810.w431476 (h g d hd m hm) subset_rfl
      (w750208 _ (by exact_mod_cast hm) hg)⟩

theorem w375065 {C : ℕ → ℕ} (h : w687192 C) :
    w839030 := fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := w426947 d 0 hε
  exact ⟨C g, fun D hD => w179356.v534810.w431476 (h g d hd D hD) subset_rfl
      (w750208 _ (by exact_mod_cast hD) hg)⟩

theorem w579585 {C : ℕ → ℕ} (h : w156827 C) : w472830 := fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := w426947 d 0 hε
  exact ⟨C g,
      fun X hX => w179356.v534810.w431476 (h g d hd X hX) subset_rfl
          (w750208 _ hX (by linarith))⟩

theorem w658209 {C : ℕ → ℕ} (h : w921125 C) : w424840 := fun d a ha _ hε => by
  obtain ⟨g, hd, -, hg⟩ := w426947 d 0 hε
  exact ⟨C g, fun X hX => w179356.v534810.w431476 (h g d a hd ha X hX) subset_rfl
      (w750208 _ hX (by linarith))⟩

theorem w335846 {C : ℕ → ℕ} (h : w547393 C) : w956116 :=
  fun d l hl _ hε => by
  obtain ⟨g, hd, hlg, hg⟩ := w426947 d l hε
  refine ⟨C g, fun K _ _ hK => (h g l hl hlg K (hK.le.trans hd)).trans (w750208 _ ?_ hg)⟩
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

end w403962.w179356.v534810

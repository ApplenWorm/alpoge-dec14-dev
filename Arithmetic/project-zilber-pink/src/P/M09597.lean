module
public import P.M90789
public import P.M49789

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w207951
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def w108591 (n : ℕ) (t : ZMod p) (r : ZMod (p ^ n)) : ZMod (p ^ (n + 1)) :=
  (t.val : ZMod (p ^ (n + 1))) + up p n r

theorem w545532 (t : ZMod p) (r : ZMod (p ^ n)) : w117678 p 0 (w108591 n t r) = t := by
  unfold w108591
  rw [(w202074 n _ r).2]
  have ht : t.val < p ^ (n + 1) :=
    (ZMod.val_lt t).trans_le (Nat.le_self_pow (Nat.succ_ne_zero n) p)
  unfold w117678
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]

theorem w533023 (t : ZMod p) (r : ZMod (p ^ n)) : w467582 p n (w108591 n t r) = r := by
  unfold w108591
  rw [(w202074 n _ r).1]
  have ht : t.val < p ^ (n + 1) :=
    (ZMod.val_lt t).trans_le (Nat.le_self_pow (Nat.succ_ne_zero n) p)
  unfold w467582
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht, Nat.div_eq_of_lt (ZMod.val_lt t), Nat.cast_zero, zero_add]

theorem w152819 (y : ZMod (p ^ (n + 1))) : (p : ZMod (p ^ (n + 1))) * y = up p n (v040221 p n y) :=
  (w364590 n y).symm

theorem w361925 (β : (ZMod (p ^ (n + 1)))ˣ) : w117678 p 0 (β : ZMod (p ^ (n + 1))) ≠ 0 :=
  (w791363 _).1 β.isUnit

theorem w859807 (y : ZMod (p ^ (n + 1))) : y.val = (v040221 p n y).val + p ^ n * (w117678 p n y).val := by
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hlt : y.val / p ^ n < p := by
    rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ']
    exact ZMod.val_lt y
  unfold v040221 w117678
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_add_div]

theorem w174778 {y y' : ZMod (p ^ (n + 1))} (h : v040221 p n y = v040221 p n y') (h' : w117678 p n y = w117678 p n y') :
    y = y' := by
  apply ZMod.val_injective
  rw [w859807 y, w859807 y', h, h']

variable {E₁ E₂ : w131897 → ZMod (p ^ (n + 1))}

theorem w764151 (hE : w369767 (v908891 E₁ E₂)) :
    w369767 (v908891 E₁ fun ω => w108591 n (w117678 p n (E₂ ω)) (v040221 p n (E₂ ω))) := by
  refine w369767.w461396 hE fun ω ω' => ?_
  simp only [v908891, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, w174778 ?_ ?_⟩
    · simpa [w533023] using congrArg (w467582 p n) h2
    · simpa [w545532] using congrArg (w117678 p 0) h2

theorem w432124 (hE : w369767 (v908891 E₁ E₂)) : w369767 (v908891 (v908891 E₁ (v040221 p n ∘ E₂)) (w117678 p n ∘ E₂)) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) =>
      ((x.1, v040221 p n x.2), w117678 p n x.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.1 (w174778 h.1.2 h.2)
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  exact w063112.w523873 hE (Equiv.ofBijective _ hb)

theorem w731769 (hE : w369767 (v908891 E₁ E₂)) (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    w369767 (v908891 (v908891 (fun ω => (β : ZMod (p ^ (n + 1))) * E₁ ω +
      (κ : ZMod (p ^ (n + 1))) * w108591 n (w117678 p n (E₂ ω)) (v040221 p n (E₂ ω))) (w117678 p n ∘ E₂)) (v040221 p n ∘ E₂)) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) =>
      (((β : ZMod (p ^ (n + 1))) * x.1 + (κ : ZMod (p ^ (n + 1))) * w108591 n (w117678 p n x.2) (v040221 p n x.2),
        w117678 p n x.2), v040221 p n x.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
    · simp only [Prod.mk.injEq] at h
      have h2 : x.2 = y.2 := w174778 h.2 h.1.2
      rw [h2, add_left_inj] at h
      exact Prod.ext ((Units.mul_right_inj β).1 h.1.1) h2
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  exact w063112.w523873 hE (Equiv.ofBijective _ hb)

theorem w737878 (β κ : ZMod (p ^ (n + 1))) :
    w704569 (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) (v908891 E₁ (v040221 p n ∘ E₂)) := by
  have hk : ∀ y : ZMod (p ^ (n + 1)), (p : ZMod (p ^ (n + 1))) * κ * y = κ * up p n (v040221 p n y) := fun y => by
    rw [← w152819]
    ring
  intro ω ω' h
  simp only [v908891, Prod.mk.injEq, Function.comp_apply] at h
  simp only [hk, h.1, h.2]

end w883580.w207951

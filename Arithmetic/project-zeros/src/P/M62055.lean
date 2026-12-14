module
public import P.M09698
public import P.M52190
public import P.M12812

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w586047

open w357961 w357961.w080701 w357961.w080701.w063112

def split (n k : ℕ) (x : ZMod (2 ^ k)) : ZMod (2 ^ n) × ZMod (2 ^ (k - n)) :=
  ((x.val : ZMod (2 ^ n)), ((x.val / 2 ^ n : ℕ) : ZMod (2 ^ (k - n))))

theorem w064388 {n k : ℕ} (hn : n ≤ k) : Function.Bijective (split n k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => ?_, ?_⟩
  · simp only [split, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : x.val % 2 ^ n = y.val % 2 ^ n := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
    have e2 : x.val / 2 ^ n = y.val / 2 ^ n := by
      have h3 := congrArg ZMod.val h2
      rwa [ZMod.val_natCast_of_lt (w883580.w448912 hn x), ZMod.val_natCast_of_lt (w883580.w448912 hn y)]
        at h3
    apply ZMod.val_injective
    rw [← Nat.div_add_mod x.val (2 ^ n), ← Nat.div_add_mod y.val (2 ^ n), e1, e2]
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_add, Nat.add_sub_cancel' hn]

theorem w263571 {n k : ℕ} (hn : n ≤ k) {B : w131897 → ZMod (2 ^ k)} (hB : w369767 B) :
    w369767 (v908891 (fun o => ((B o).val : ZMod (2 ^ n))) fun o => (((B o).val / 2 ^ n : ℕ) : ZMod (2 ^ (k - n)))) :=
  w352282.w879404 hB (w064388 hn)

theorem w632034 {K : Type} [Field K] (W : w058570 K) {n k : ℕ} (hn : n ≤ k) (B : w131897 → ZMod (2 ^ k)) :
    w851296 W (v908891 (fun o => ((B o).val : ZMod (2 ^ n))) fun o => (((B o).val / 2 ^ n : ℕ) : ZMod (2 ^ (k - n)))) =
      w851296 W B := by
  refine w715882 (fun ω ω' h => ?_) (fun ω ω' h => (w064388 hn).1 h)
  show split n k (B ω) = split n k (B ω')
  rw [h]

end w920300.Filter.w586047

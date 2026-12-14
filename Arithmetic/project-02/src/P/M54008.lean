import P.M82881
import Mathlib.RingTheory.WittVector.TeichmullerSeries

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044)

namespace w803675

variable {p : ℕ} [Fact p.Prime]

theorem w649713 (j : ℕ) (s : w702044 p) : (frobeniusEquiv (w702044 p) p).symm^[j] (s ^ p ^ j) = s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, ih, ← frobenius_def, frobeniusEquiv_symm_apply_frobenius]

theorem w686955 (k j : ℕ) (x : v608917 p) :
    ((WittVector.frobenius : v608917 p →+* v608917 p)^[k] x).coeff j = x.coeff j ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, ← pow_succ]

theorem w100945 {m D j : ℕ} (hj : j ≤ m) {x z : v608917 p}
    (hx : (WittVector.frobenius : v608917 p →+* v608917 p)^[D + m] x = z) :
    w945090 D ((frobeniusEquiv (w702044 p) p).symm^[j] (z.coeff j)) = x.coeff j ^ p ^ (m - j) := by
  rw [w945090, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hx,
    w686955, ← pow_mul, ← pow_add,
    show D + m = m - j + D + j by omega, pow_add, pow_mul, w649713]

theorem w606020 {n j : ℕ} (hj : j < n) : (((p : ZMod (p ^ n)) ^ j).val : v608917 p) = (p : v608917 p) ^ j := by
  rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hj),
    Nat.cast_pow]

theorem w176953 [NeZero p] (y : v608917 p) : w012146 (w306335 y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h0 := congrFun h false
  simp [w306335] at h0

variable [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ξ : w672285 W n} {V : Bool → w131897 → ZMod (p ^ n)}
  {L : ZMod (p ^ n) → w816164 W.M}

theorem w707292 (hU : w682720 ξ V L) (a : Unit × Fin n → ℝ≥0) (l : List (ZMod (p ^ n) × w702044 p)) (y : v608917 p) :
    ∃ c : ℝ, ∀ᶠ D in atTop, w623087 (w287216 (l.map fun q => w506758 L D q.1 (w945090 D q.2)).prod • ξ V (w306335 y) a)
      (ξ V (w306335 (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : v608917 p)).sum)) a) (c / (p : ℝ) ^ D) := by
  induction l generalizing y with
  | nil => exact ⟨0, .of_forall fun D => by simpa using w623087.v419109 _ le_rfl⟩
  | cons q l ih =>
    obtain ⟨c₁, h₁⟩ := ih y
    obtain ⟨c₂, h₂⟩ := hU q.1 q.2 (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : v608917 p)).sum) a
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h₁, h₂] with D w731726 w027689
    rw [List.map_cons, List.prod_cons, map_mul, mul_smul, List.map_cons, List.sum_cons, add_div,
      show ∀ u v : v608917 p, y + (u + v) = y + v + u from fun u v => by ring]
    exact (w731726.smul _).trans w027689

end w803675

open w803675 in
theorem w250003 : w803675 := by
  intro p _ _ W m ζ ξ V L hT hV hU z y a
  set t : ℕ → w702044 p := fun j => (frobeniusEquiv (w702044 p) p).symm^[j] (z.coeff j) with ht
  obtain ⟨c, hc⟩ := w707292 hU a (List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)) y
  have sum_eq : ((List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)).map
      fun q => WittVector.teichmuller p q.2 * (q.1.val : v608917 p)).sum =
      ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : v608917 p) ^ i := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    rw [Finset.sum_congr rfl fun (j : Fin (m + 1)) _ => by rw [w606020 j.2],
      Fin.sum_univ_eq_sum_range (fun i => WittVector.teichmuller p (t i) * (p : v608917 p) ^ i)]
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  have w614366 : ξ V (w306335 (y + z)) a = ξ V (w306335 (y + ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : v608917 p) ^ i)) a := by
    refine hT.congr V _ _ a hV (w176953 _) fun _ b => ?_
    cases b
    · simp [w306335]
    · simpa [w306335, ht] using WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff z m
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  rw [w614366, ← sum_eq]
  convert hD using 3
  rw [w472139, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, ht, w100945 (Nat.lt_succ_iff.1 j.2) hx, Nat.add_sub_cancel]

end w439130.w906888.w565755

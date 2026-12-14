module
public import P.M58192
public import P.M28963

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w621177.w018645

theorem w387005 {n m : ℕ} [NeZero n] (h : m ∣ n) (a : ZMod n) :
    ((a.val : ℕ) : ZMod m) = ZMod.castHom h (ZMod m) a := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem w327433 (E : w541013 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) : E.P ^ r ∣ E.top :=
  pow_dvd_pow _ hr

theorem w613630 (E : w541013 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) : E.top = E.P ^ r * E.w430760 r := by
  unfold w541013.top w541013.w430760
  rw [← pow_add, Nat.add_sub_cancel' hr]

theorem w068412 (E : w541013 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {w388578 w989692 : ι → ℕ} [∀ i, NeZero (w388578 i)] (X : ∀ i, w131897 → w778835 E.w.D (w388578 i)) (D : ∀ i, w131897 → w778835 E.w.D (w989692 i))
    (H : ι → w131897 → w778835 E.w.D (E.w430760 r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊) (hX : ∀ i, E.P ^ r ∣ w388578 i) (i : ι) :
    E.v163401 r (w453209 E G (w073079 E G r D H) (fun l => w042137 (X l) (D l)) i) = E.w943211 G r X i := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  funext o j
  rw [w338991.w662881, w387005 (w327433 E hr)]
  simp only [w453209, w073079, w042137, map_add, map_sum, map_mul, map_intCast, Nat.cast_add, Nat.cast_mul]
  simp only [map_natCast, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  have hx : ∀ l, ((((X l o j - (((D l o j).val : ℕ) : ZMod (w388578 l))).val : ℕ) : ZMod (E.P ^ r))) =
      E.v163401 r (X l) o j - E.v163401 r (D l) o j := by
    intro l
    rw [w387005 (hX l), map_sub, map_natCast, w338991.w662881, w338991.w662881,
      w387005 (hX l)]
  simp only [hx, w541013.w943211, Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end w621177.w018645

end w920300.w541013

end

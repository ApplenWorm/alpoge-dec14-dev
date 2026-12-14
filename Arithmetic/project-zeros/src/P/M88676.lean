module
public import P.M91504
public import P.M59972

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w134786
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w597114 {E : w541013 L} {m r e : ℕ} (h0 : E.v886155 m r (E.P ^ e))
    (h4 : E.v886155 m r (E.P ^ e * E.Υ ^ 4)) : E.v886155 m r (E.P ^ e * E.Υ ^ 2) := by
  obtain ⟨a1, a2, -⟩ := h0
  obtain ⟨-, -, a3⟩ := h4
  have w053036 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hle : E.P ^ e ≤ E.P ^ e * E.Υ ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos w053036 2)
  refine ⟨a1.trans (by exact_mod_cast hle), a2.trans hle, Or.inl ?_⟩
  have h23 : E.P ^ e * E.Υ ^ 2 * E.Υ ≤ E.P ^ e * E.Υ ^ 4 := by
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right w053036 (by norm_num))
  rcases a3 with a3 | a3
  · exact h23.trans ((Nat.le_mul_of_pos_right _ w053036).trans a3)
  · exact h23.trans a3.le

theorem w246448 {E : w541013 L} {m q q' : ℕ} {a b : w354910 L} (ha : E.w323743 m a q) (hb : E.w323743 m b q') :
    E.w323743 m a q' :=
  ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, hb.2.2.2.2⟩

theorem w662881 (E : w541013 L) (r : ℕ) {q : ℕ} (X : w131897 → w778835 E.w.D q) (o : w131897) (j : E.w.D) :
    E.v163401 r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  simp only [w541013.v163401, w909024, w577046]
  push_cast
  rfl

theorem w387005 {n q : ℕ} [NeZero q] (h : n ∣ q) (x : ZMod q) :
    ((x.val : ℕ) : ZMod n) = ZMod.castHom h (ZMod n) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem w516373 (E : w541013 L) (r : ℕ) {q : ℕ} [NeZero q] (d : E.P ^ r ∣ q) (X : w131897 → w778835 E.w.D q)
    (o : w131897) (j : E.w.D) : E.v163401 r X o j = ZMod.castHom d (ZMod (E.P ^ r)) (X o j) := by
  rw [w662881, w387005 d]

theorem w919391 (E : w541013 L) {r e : ℕ} (hr : r ≤ e) {q₂ w979212 q₀ w626589 : ℕ} [NeZero q₂] [NeZero w979212]
    (h₂ : E.P ^ e ∣ q₂) (h₄ : E.P ^ e ∣ w979212)
    (X : w131897 → w778835 E.w.D q₂) (Y : w131897 → w778835 E.w.D q₀) (H' : w131897 → w778835 E.w.D w626589) :
    E.v163401 r (E.w947723 (E.w302592 r (fun ω j => -X ω j) H' w979212) (E.w947723 X Y)) = E.v163401 r Y := by
  have w895930 : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hr
  have d₂ : E.P ^ r ∣ q₂ := w895930.trans h₂
  have w451989 : E.P ^ r ∣ w979212 := w895930.trans h₄
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  funext o j
  rw [w516373 E r w451989, w662881]
  simp only [w541013.w947723, w541013.w302592, map_add, map_natCast]
  rw [w387005 d₂, map_add, map_natCast, w516373 E r d₂, map_neg]
  push_cast
  have hz : ((E.P : ZMod (E.P ^ r))) ^ r = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [ZMod.natCast_zmod_val, hz, zero_mul, add_zero]
  abel

end w920300.w541013.w134786

end

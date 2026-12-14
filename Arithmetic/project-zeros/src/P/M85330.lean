module
public import P.M80458
public import P.M29121
public import P.M59972

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w185903
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w490656 (E : w541013 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) (Ê : w131897 → w778835 E.w.D (E.P ^ r))
    (H : w131897 → w778835 E.w.D (E.w430760 r)) (h : w369767 fun ω => (Ê ω, H ω)) :
    w369767 (fun ω => w909024 (E.w.v072991 1) E.top (E.w.w623945 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.w623945 1 H ω)) ∧
      ∀ ω, E.w.w623945 1 (fun ω => w909024 (E.w.v072991 1) E.top
          (E.w.w623945 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.w623945 1 H ω)) ω =
        E.w.w623945 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.w623945 1 H ω := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hm : E.P ^ r * E.w430760 r = E.top := by
    simp only [w541013.w430760, w541013.top, ← pow_add, Nat.add_sub_cancel' hr]
  have hrep : ∀ ω j, (E.w.v072991 1).repr (w136914 (E.w.v072991 1) (Ê ω) + ((E.P ^ r : ℕ) : 𝓞 L) * w136914 (E.w.v072991 1) (H ω)) j =
      (((Ê ω j).val + E.P ^ r * (H ω j).val : ℕ) : ℤ) := by
    intro ω j
    rw [map_add, Finsupp.add_apply, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, w577046, w577046]
    push_cast
    simp [nsmul_eq_mul]
  have w036682 : ∀ ω, w909024 (E.w.v072991 1) E.top (w136914 (E.w.v072991 1) (Ê ω) + ((E.P ^ r : ℕ) : 𝓞 L) * w136914 (E.w.v072991 1) (H ω)) =
      w215969.w242101 (E.P ^ r) (E.w430760 r) E.top hm (Ê ω, H ω) := by
    intro ω
    funext j
    rw [w215969.w832339]
    simp only [w909024, hrep ω j, Int.cast_natCast]
  refine ⟨?_, fun ω => ?_⟩
  · have hU := w063112.w523873 h (w215969.w242101 (E.P ^ r) (E.w430760 r) E.top hm)
    convert hU using 1
    funext ω
    exact w036682 ω
  · show w136914 (E.w.v072991 1) (w909024 (E.w.v072991 1) E.top (w136914 (E.w.v072991 1) (Ê ω) +
        ((E.P ^ r : ℕ) : 𝓞 L) * w136914 (E.w.v072991 1) (H ω))) =
      w136914 (E.w.v072991 1) (Ê ω) + ((E.P ^ r : ℕ) : 𝓞 L) * w136914 (E.w.v072991 1) (H ω)
    apply (E.w.v072991 1).repr.injective
    ext j
    rw [w577046]
    simp only [w909024]
    rw [hrep ω j, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt]
    have h1 := ZMod.val_lt (Ê ω j)
    have h2 := ZMod.val_lt (H ω j)
    rw [← hm]
    calc (Ê ω j).val + E.P ^ r * (H ω j).val < E.P ^ r + E.P ^ r * (H ω j).val := Nat.add_lt_add_right h1 _
      _ = E.P ^ r * ((H ω j).val + 1) := by ring
      _ ≤ E.P ^ r * E.w430760 r := Nat.mul_le_mul_left _ h2

end w920300.w185903

end

module
public import P.M45971

@[expose] public section

noncomputable section
open scoped NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w883580.Field

namespace w385169

def v122109 {M : ℕ} (M₀ : ℕ) (p : ZMod M × ZMod M₀) : ZMod M₀ :=
  if p.1.val < M₀ then (p.1.val : ZMod M₀) else p.2

def map {D : Type} {M : ℕ} (M₀ : ℕ) (p : w778835 D M × w778835 D M₀) : w778835 D M₀ :=
  fun j => v122109 M₀ (p.1 j, p.2 j)

def w350433 {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) (c : ZMod M₀) :
    {p : ZMod M × ZMod M₀ // v122109 M₀ p = c} ≃ ZMod M where
  toFun p := if p.1.1.val < M₀ then (p.1.2.val : ZMod M) else p.1.1
  invFun z := if hz : z.val < M₀ then
      ⟨((c.val : ZMod M), (z.val : ZMod M₀)), by
        have hc : (c.val : ZMod M).val = c.val := ZMod.val_cast_of_lt ((ZMod.val_lt c).trans_le h)
        simp only [v122109, hc, ZMod.val_lt c, if_true, ZMod.natCast_zmod_val]⟩
    else ⟨(z, c), by simp only [v122109, hz, if_false]⟩
  left_inv p := by
    rcases p with ⟨⟨x, y⟩, hp⟩
    simp only [v122109] at hp
    by_cases hx : x.val < M₀
    · rw [if_pos hx] at hp
      have hy : (y.val : ZMod M).val = y.val := ZMod.val_cast_of_lt ((ZMod.val_lt y).trans_le h)
      have hcx : c.val = x.val := by rw [← hp, ZMod.val_cast_of_lt hx]
      simp only [hx, if_true, hy, ZMod.val_lt y, dif_pos, hcx, ZMod.natCast_zmod_val]
    · rw [if_neg hx] at hp
      simp only [hx, if_false, dif_neg, not_false_eq_true, hp]
  right_inv z := by
    by_cases hz : z.val < M₀
    · have hc : (c.val : ZMod M).val = c.val := ZMod.val_cast_of_lt ((ZMod.val_lt c).trans_le h)
      have hz' : ((z.val : ZMod M₀)).val = z.val := ZMod.val_cast_of_lt hz
      simp only [hz, dif_pos, hc, ZMod.val_lt c, if_true, hz', ZMod.natCast_zmod_val]
    · simp only [hz, dif_neg, not_false_eq_true, if_false]

def w340270 {D : Type} {M M₀ : ℕ} (c : w778835 D M₀) :
    {p : w778835 D M × w778835 D M₀ // map M₀ p = c} ≃ ∀ j, {p : ZMod M × ZMod M₀ // v122109 M₀ p = c j} where
  toFun p j := ⟨(p.1.1 j, p.1.2 j), congrFun p.2 j⟩
  invFun f := ⟨(fun j => (f j).1.1, fun j => (f j).1.2), funext fun j => (f j).2⟩
  left_inv p := rfl
  right_inv f := rfl

theorem w392615 {D : Type} [Fintype D] [DecidableEq D] {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) :
    v527728 (map (D := D) (M := M) M₀) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (w340270 c), Fintype.card_pi,
    Finset.prod_congr rfl fun j _ => Fintype.card_congr (w350433 h (c j))]
  simp [Fintype.card_prod, Fintype.card_fun, ZMod.card, Finset.prod_const]

theorem w800244 {M M₀ : ℕ} [NeZero M] (h : M₀ ≤ M) :
    (Finset.univ.filter fun z : ZMod M => M₀ ≤ z.val).card = M - M₀ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  have h1 : (Finset.univ.filter fun z : Fin (n + 1) => (z : ℕ) < M₀).card = M₀ := by
    rw [Fin.card_filter_val_lt]
    omega
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
    (fun z : Fin (n + 1) => (z : ℕ) < M₀)
  simp only [Finset.card_univ, Fintype.card_fin, not_lt] at h2
  show (Finset.univ.filter fun z : Fin (n + 1) => M₀ ≤ (z : ℕ)).card = _
  omega

theorem w671765 {M M₀ : ℕ} [NeZero M] (h : M₀ ≤ M) [DecidablePred fun z : ZMod M => M₀ ≤ z.val] :
    (Finset.univ.filter fun z : ZMod M => M₀ ≤ z.val).card = M - M₀ := by
  convert w800244 h

end w385169

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

theorem w074155 (b : Module.Basis D ℤ (𝓞 L)) {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) (X : w131897 → w778835 D M)
    (hX : w369767 X) :
    ∃ X' : w131897 → w778835 D M₀, w369767 X' ∧
      v780494 (fun o => w136914 b (X o) ≠ w136914 b (X' o)) ≤ (Fintype.card D : ℝ) * ((M : ℝ) - M₀) / M := by
  classical
  obtain ⟨Y, hY, hYX⟩ := w357961.w080701.w264918 (w778835 D M₀) hX.1
  have hP : w369767 (v908891 X Y) := w357961.w080701.w250976.2 ⟨hX, hY, hYX.symm⟩
  have hU : w369767 (fun o => w385169.map M₀ (X o, Y o)) := w369767.comp hP (w385169.w392615 h)
  refine ⟨fun o => w385169.map M₀ (X o, Y o), hU, ?_⟩
  have hsub : ∀ o, w136914 b (X o) ≠ w136914 b (w385169.map M₀ (X o, Y o)) → ∃ j ∈ (Finset.univ : Finset D),
      M₀ ≤ (X o j).val := by
    intro o w713276
    by_contra w264725
    push_neg at w264725
    apply w713276
    unfold w883580.Field.w136914
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := w264725 j (Finset.mem_univ j)
    simp only [w385169.map, w385169.v122109, if_pos hj, ZMod.val_cast_of_lt hj]
  have w721131 : ∀ j, v780494 (fun o => M₀ ≤ (X o j).val) = ((M : ℝ) - M₀) / M := by
    intro j
    have w404303 : w369767 (fun o => X o j) :=
      w369767.comp hX (w904530 (Pi.evalAddMonoidHom (fun _ : D => ZMod M) j) fun z => ⟨fun _ => z, rfl⟩)
    rw [w357961.w080701.v724198.w445639 w404303 (fun z : ZMod M => M₀ ≤ z.val), Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, ZMod.card]
    congr 1
    have hs : (∑ i : ZMod M, if M₀ ≤ i.val then (1 : ℝ) else 0) = (M : ℝ) - M₀ := by
      rw [Finset.sum_boole, w385169.w671765 h, Nat.cast_sub h]
    convert hs
  calc v780494 (fun o => w136914 b (X o) ≠ w136914 b (w385169.map M₀ (X o, Y o)))
      ≤ v780494 (fun o => ∃ j ∈ (Finset.univ : Finset D), M₀ ≤ (X o j).val) := w357961.w080701.v724198.w344807 hsub
    _ ≤ ∑ j ∈ (Finset.univ : Finset D), v780494 (fun o => M₀ ≤ (X o j).val) := by
        unfold w357961.w080701.v780494
        have w181343 : {ω : w131897 | ∃ j ∈ (Finset.univ : Finset D), M₀ ≤ (X ω j).val} =
            ⋃ j ∈ (Finset.univ : Finset D), {ω | M₀ ≤ (X ω j).val} := by
          ext ω
          simp
        rw [w181343]
        exact MeasureTheory.measureReal_biUnion_finset_le _ _
    _ = (Fintype.card D : ℝ) * ((M : ℝ) - M₀) / M := by
        simp only [w721131, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end w883580.Field.v690086

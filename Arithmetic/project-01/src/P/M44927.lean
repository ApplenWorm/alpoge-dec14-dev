import P.M68290
import P.M01178

noncomputable section

open MvPolynomial w341306 w675311.w124916 w740347.w196953.J

namespace w675311.G

namespace w108747

variable {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {x : Fin N → R} {O : ValuationSubring R} {a : R}

theorem v164908 (h : a ∈ v349236 K x O) : x ≠ 0 := by
  obtain ⟨-, -, -, l, -, -, n, -⟩ := h
  exact Function.ne_iff.2 ⟨l, n⟩

theorem v807956 (w446746 : w454377) (o : Over K O) (h : a ∈ v349236 K x O) : a ∈ O := by
  obtain ⟨B, e, d, -⟩ := w446746 N K R x O (v164908 h) o
  rw [← e] at h
  exact (d a h).1

theorem w357546 {z : Fin n → R} {D : Fin n → Derivation K R R} (fg : (⊤ : IntermediateField K R).FG)
    (tb : IsTranscendenceBasis K z) (du : (Matrix.of fun i j => D i (z j)) = 1) : w803620.w387038 z D :=
  ⟨fg, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩

end w108747

open w844658 w108747 in
theorem w926377 : w369354 → w454377 → w549447 → w194591 := by
  intro o w446746 w032096 N n K R _ _ _ _ x z D O v f w628036 N' r x' ψ u u' ⟨z', D', m, tb, du, m0, w510753, ge⟩ ch hu
  have f' := w357546 f.fg tb du
  have e := ((o.w676138 K R f.fg (Fin n) z' tb).2 z D f).2 D' f'
  obtain ⟨⟨u₀, c₀, h₀⟩, -⟩ := w032096 N n K R x z' D' O v f' w628036
  obtain ⟨i, hi⟩ := ge O w628036
  have k : O.valuation (w707046 D' u') ^ m ≤ O.valuation (w707046 D' u₀) ^ m := (hi u' hu).trans
    (((w269440 (pow_ne_zero m c₀.2.1)).1 (v807956 w446746 w628036 (h₀ m _ (w510753 i)))).trans_eq (map_pow _ _ _))
  refine le_trans ?_ (ch.2.2 u₀ c₀.1)
  rw [e u', e u₀, map_mul, map_mul]
  exact mul_le_mul' le_rfl (v485831 m0 k)

end w675311.G

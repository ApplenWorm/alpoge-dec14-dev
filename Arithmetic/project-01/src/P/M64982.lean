import P.M07768
import P.M25974

noncomputable section

open MvPolynomial w341306 w675311.w785506 w675311.w335229 w675311.w124916 w740347.w196953.J

namespace w675311.G

theorem w413285 : w369354 → w454377 → w310076 := by
  intro o w446746 N n d K _ _ I h
  refine ⟨h.1, h.2.1, fun R _ _ x w511031 => ?_⟩
  obtain ⟨r, ψ, ⟨z, D, m, tb, du, m0, w510753, ge⟩, w942729⟩ := h.2.2 R x w511031
  have fg := w740591.v704198 w511031.2
  have f := w108747.w357546 fg tb du
  have w628036 : Over K (⊤ : ValuationSubring R) := fun _ => trivial
  have al : x ≠ 0 → ∀ a, a ∈ v349236 K x ⊤ := fun x0 a => by
    obtain ⟨B, e, w293545, -, k⟩ := w446746 N K R x ⊤ x0 w628036
    rw [← e]
    exact w570648.all w511031.2 B (fun a m => (w293545 a m).2) (fun l w702372 => (k l w702372).1 fun _ => trivial) a
  obtain ⟨i, hi⟩ := ge ⊤ w628036
  have i0 : ψ i ≠ 0 := by
    have := hi z fun j => al (w570648.v164908 w511031.2 (tb.1.transcendental j)) _
    rw [du, Matrix.det_one, map_one, one_pow] at this
    exact (Valuation.pos_iff _).1 (zero_lt_one.trans_le this)
  obtain ⟨B, e, -, -, k⟩ := w446746 r K R ψ ⊤ (Function.ne_iff.2 ⟨i, i0⟩) w628036
  have x0 : x ≠ 0 := w108747.v164908 (K := K) (O := ⊤) (a := 1) (by rw [w942729 ⊤ w628036, ← e]; exact B.one_mem)
  obtain ⟨z', w995763, hz⟩ := w570648.v072991 tb (s := Set.range fun j => ψ j / ψ i) fun a => by
    have m := al x0 a
    rw [w942729 ⊤ w628036, ← e] at m
    exact (k i i0).2 (IntermediateField.adjoin K (Set.range fun j => ψ j / ψ i)).toSubalgebra
      (fun a m => ⟨trivial, fun _ => (IntermediateField.adjoin K (Set.range fun j => ψ j / ψ i)).inv_mem m⟩)
      (fun j => IntermediateField.subset_adjoin K _ ⟨j, rfl⟩) m
  obtain ⟨⟨D', f', -⟩, q⟩ := o.w676138 K R fg (Fin n) z' w995763
  obtain ⟨w271445, e'⟩ := q z D f
  have w308122 : ∀ j, GT.v703907 D' m (ψ j / w707046 D z' ^ m) := fun j O a b => by
    obtain ⟨c, u, s⟩ := w510753 j O a b
    exact ⟨c, u, w570648.w683317 w271445 (s.trans (congrArg (fun t => (c : R) * t ^ m) (e' D' f' fun j => u j)))⟩
  refine ⟨fg, n, z', D', m, ψ i / w707046 D z' ^ m, w995763, Matrix.ext fun a b => (f'.dual a b).trans Matrix.one_apply.symm, m0,
    div_ne_zero i0 (pow_ne_zero _ w271445), w308122 i, fun a => ?_⟩
  obtain ⟨j, s⟩ := hz a
  have s' : ψ i / w707046 D z' ^ m * z' a = ψ j / w707046 D z' ^ m := by
    rw [← show ψ j / ψ i = z' a from s, div_mul_eq_mul_div, mul_div_cancel₀ _ i0]
  rw [s']
  exact w308122 j

end w675311.G

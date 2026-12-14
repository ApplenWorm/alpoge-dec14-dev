import P.M11232
import P.M69013

namespace w675311.K
open Matrix IntermediateField Set w803620 w740347.w196953.J
open w848704 (w687479)

theorem w391934.mono {k K : Type} [Field k] [Field K] [Algebra k K] {O : ValuationSubring K} {Z Z' : Set K} (h : Z ⊆ Z') {p m : ℕ}
    {τ : Fin p → K} {π : (Fin m → Fin p) → K} (f : w410675 k O Z τ π) : w410675 k O Z' τ π := by
  obtain ⟨q, z, t, a, b⟩ := f
  exact ⟨q, z, t, fun i => ⟨(a i).1, h (a i).2⟩, b⟩

theorem w654370 : w914356 → w126824 → w277772 → w831098 → w115538 → w071642 → w867291 := by
  intro o w601501 tb w557745 w246440 lc K _ _ p m c A _ τ π fg w413524 ind w837908 fr
  obtain ⟨E, τ, π, q, y, rfl, rfl, bas, top, ty, w978985⟩ :=
    w391934.v929462 τ π ind (lc w687479 K p m τ π fg ind fun O hO => w391934.mono (subset_univ _) (fr O hO))
  obtain ⟨r, hr⟩ := w391934.w766166 fg E
  have hp : Algebra.trdeg w687479 E = p := by rw [← bas.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have w099591 : v021549 w687479 E := (congrArg IntermediateField.FG top).mp (fg_adjoin_of_finite (finite_range y))
  obtain ⟨D, F⟩ := (o.w676138 w687479 E w099591 (Fin p) τ bas).1.exists
  choose ℬ w296653 w517334 w236842 using fun ν => w246440 w687479 E K fg p r hp hr q τ D y (A ν) F (w413524 ν)
  obtain ⟨μ, w059429, tm, w444202⟩ := w557745 w687479 E K fg p r hp hr m q τ π y (⋃ ν, ℬ ν) bas top ty w978985 (finite_iUnion w296653)
    (fun O hO => by obtain ⟨ν, h⟩ := mem_iUnion.1 hO; exact (w517334 ν O h).2)
    (fun O hO => w391934.mono (fun z hz h => by obtain ⟨ν, h⟩ := mem_iUnion.1 h; exact hz ⟨ν, (w517334 ν O h).1⟩) (fr O hO))
  have alg := bas.isAlgebraic_field
  obtain ⟨M, M0, g, w586492, hg⟩ := w601501 w687479 E p q τ D y μ F w059429 p τ alg
    (tb w687479 E p q τ D y μ F w059429 p m τ π w391934.w120872 alg (fun e => w837908 (by rw [e]; funext I; exact map_zero _)) tm) p τ
  have one : ∀ i, w341306.v122109 (algebraMap E K ∘ τ) i = algebraMap E K (w341306.v122109 τ i) ∧ w341306.v122109 τ i ∈ insert 1 (range τ) ∧ w341306.v122109 τ i ≠ 0 :=
    fun i => Fin.cases ⟨(map_one _).symm, Or.inl rfl, one_ne_zero⟩ (fun j => ⟨rfl, Or.inr ⟨j, rfl⟩, bas.1.ne_zero j⟩) i
  refine ⟨M, algebraMap E K g, M0, (map_ne_zero _).2 w586492, fun O hO => ?_, fun ν δ hδ i => ?_⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (w341306.v122109 (algebraMap E K ∘ τ) i)
    have s0 := mul_ne_zero w586492 (one i).2.2
    obtain ⟨l, e, h, w228463, -, hs⟩ := o.w679297 w687479 E w099591 (Fin p) τ D F M M0 _ s0 (hg _ (one i).2.1).2 (O.comap (algebraMap E K))
      fun a => hO a
    have h0 : ∏ c, h c ≠ 0 := fun z => s0 (by rw [hs, z, div_zero, zero_pow M0.ne', mul_zero])
    refine ⟨algebraMap E K ∘ h, of fun b a => algebraMap E K (D a (h b)) / algebraMap E K (h b), fun b =>
      ⟨(map_ne_zero _).2 (Finset.prod_ne_zero_iff.1 h0 b (Finset.mem_univ b)), fun θ => ?_⟩, fun j => ?_⟩
    · have ch : θ (algebraMap E K (h b)) = ∑ a, θ (algebraMap E K (τ a)) * algebraMap E K (D a (h b)) := v113546 F.dual E.val θ (h b)
      simp only [Function.comp_apply, of_apply]
      rw [ch, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by ring
    · have d : (of fun b a => algebraMap E K (D a (h b)) / algebraMap E K (h b)).det = algebraMap E K (w707046 D h / ∏ c, h c) :=
        w391934.w541933 (algebraMap E K) (fun a b => D a (h b)) h
      have e1 : algebraMap E K (∏ j, e j) ∈ O := prod_mem (S := O.comap (algebraMap E K)) fun j _ => w228463 j
      rw [d, map_mul]
      refine (mul_le_mul_right (hi j) _).trans ?_
      rw [← map_mul, (one i).1, ← map_mul, hs, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 e1)
  · rw [(one i).1, ← map_mul]
    exact w236842 ν μ M _ δ w059429 (fun O h => w444202 O (mem_iUnion_of_mem ν h)) (hg _ (one i).2.1).1 hδ
end w675311.K

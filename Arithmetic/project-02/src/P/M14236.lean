import P.M55303

namespace w439130.w285463.v296206
open CategoryTheory AlgebraicGeometry v861911 w919280

theorem w501488.v449027 (b : w997902) {X : Scheme.{0}} [IsIntegral X] {W : X.Opens} (hW : IsAffineOpen W)
    (w327204 : genericPoint X ∈ W) {s g : X.functionField} (s0 : s ≠ 0)
    (h : ∀ z ∈ W, s ∈ w461946 z ∧ (w784698 z s → g ∈ w461946 z)) : ∃ n, ∀ z ∈ W, s ^ n * g ∈ w461946 z := by
  have S := fun U h => (b.sections' ℤ X (specZIsTerminal.from X) U h).2.1
  have l := (b.w546907 X).2.2 W w327204
  obtain ⟨_, σ, rfl⟩ := (S W w327204 s).2 fun z hz => (h z hz).1
  have w620125 : genericPoint X ∈ X.basicOpen σ := (X.mem_basicOpen σ _ w327204).2 (Ne.isUnit (G₀ := X.functionField) s0)
  obtain ⟨_, τ, rfl⟩ := (S _ w620125 g).2 fun z hz => (h z (X.basicOpen_le σ hz)).2 ((l σ z (X.basicOpen_le σ hz)).2.2 hz)
  have := hW.isLocalization_basicOpen σ
  obtain ⟨n, r, e⟩ := IsLocalization.Away.surj σ τ
  have k : ∀ a, X.presheaf.germ _ _ w620125 (algebraMap Γ(X, W) Γ(X, X.basicOpen σ) a) = X.presheaf.germ W _ w327204 a :=
    fun a => X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le σ)) _ w620125 a
  have e' := congrArg (X.presheaf.germ _ _ w620125) e
  rw [map_mul, map_pow, k, k, mul_comm] at e'
  exact ⟨n, fun z hz => e'.symm.subst (motive := (· ∈ w461946 z)) (l r z hz).1⟩

theorem w501488 : w484789 := by
  intro b X _ U c f s g hU hc hf h
  by_cases s0 : s = 0
  · exact ⟨1, one_pos, fun z _ => by simp [s0]⟩
  have : ∀ y : U, ∃ n, ∀ᶠ z in nhds y.1, (s / c z) ^ n * (g / f z) ∈ w461946 z := fun y => by
    obtain ⟨O, h1, h2, h3⟩ := eventually_nhds_iff.1 (((hc y).and (hf y)).and (U.2.mem_nhds y.2))
    obtain ⟨W, hW, m, le⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨O, h2⟩) h3
    have c0 : ∀ z, c z ≠ 0 := fun z => (div_ne_zero_iff.1 (hc z).self_of_nhds.1).1
    have w085608 : ∀ z, f z ≠ 0 := fun z => (div_ne_zero_iff.1 (hf z).self_of_nhds.1).1
    obtain ⟨n, hn⟩ := w501488.v449027 b hW ((genericPoint_specializes y.1).mem_open W.2 m) (g := g / f y)
      (div_ne_zero s0 (c0 y)) fun z hz => by
        obtain ⟨⟨u, v⟩, w⟩ := h1 z (le hz)
        refine ⟨?_, fun e => ?_⟩
        · have := mul_mem (h z w).1 u.2.2
          rwa [inv_div, div_mul_div_cancel₀ (c0 z)] at this
        · have := mul_mem e.2.2 u.2.2
          rw [← mul_inv, div_mul_div_cancel₀ (c0 y)] at this
          have := mul_mem ((h z w).2 ⟨div_ne_zero s0 (c0 z), (h z w).1, this⟩) v.2.2
          rwa [inv_div, div_mul_div_cancel₀ (w085608 z)] at this
    refine ⟨n, Filter.mem_of_superset (W.2.mem_nhds m) fun z hz => ?_⟩
    have := mul_mem (hn z hz) (mul_mem (pow_mem (h1 z (le hz)).1.1.2.1 n) (h1 z (le hz)).1.2.2.1)
    rwa [mul_mul_mul_comm, ← mul_pow, div_mul_div_cancel₀ (c0 y), div_mul_div_cancel₀ (w085608 y)] at this
  choose n hn using this
  obtain ⟨t, ht⟩ := hU.elim_nhds_subcover' _ fun y hy => hn ⟨y, hy⟩
  refine ⟨t.sup n + 1, Nat.succ_pos _, fun z hz => ?_⟩
  obtain ⟨y, hy, e⟩ := Set.mem_iUnion₂.1 (ht hz)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ((Finset.le_sup (f := n) hy).trans (Nat.le_succ _))
  rw [show t.sup n + 1 = k + n y from hk, pow_add, mul_assoc]
  exact mul_mem (pow_mem (h z hz).1 k) e

end w439130.w285463.v296206

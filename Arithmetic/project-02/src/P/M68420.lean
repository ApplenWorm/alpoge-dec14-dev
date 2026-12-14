import P.M67462

namespace w439130.v240138.w692647
open w563048.V WithZero

namespace w158042
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L]

theorem w034299 (h : w090445) {x y y' : v921748 K L} (a : y ≠ x) (a' : y' ≠ x) (n : y ≠ y') :
    ∃ k : ℕ, ∃ z ∈ w169090 (k • v749107 x), y.ev z ≠ y'.ev z := by
  classical
  obtain ⟨z, m, e⟩ := (h K L).2 ((2 * w236986 K L + 1) • v749107 x) ((2 * w236986 K L + 1) • v749107 x - v749107 y - v749107 y')
    (by
      rw [sub_sub]
      exact sub_le_self _ (add_nonneg (Finsupp.single_nonneg.2 zero_le_one) (Finsupp.single_nonneg.2 zero_le_one)))
    (by simp only [map_sub, map_nsmul, Finsupp.degree_single, nsmul_eq_mul]; push_cast; omega) (Pi.single y 1)
    fun P => by
      by_cases p : P = y
      · subst p; simp [a.symm]
      · simp [p]
  have l : exp (-1 : ℤ) < 1 := by rw [← exp_zero, exp_lt_exp]; omega
  have e1 : y.1 (1 - z) ≤ exp (-1 : ℤ) := by simpa [Finsupp.single_apply, a.symm, n.symm] using e y
  have e2 : y'.1 z ≤ exp (-1 : ℤ) := by simpa [Finsupp.single_apply, a'.symm, n, n.symm] using e y'
  refine ⟨_, z, m, ?_⟩
  rw [y.w362701 (a := 1) (by rw [map_one, y.1.map_sub_swap]; exact e1.trans_lt l),
    y'.w362701 (a := 0) (by rw [map_zero, sub_zero]; exact e2.trans_lt l)]
  exact one_ne_zero

end w158042
open w158042

theorem w056387 (h : w270446) : w692647.v819083 := by
  intro K L _ _ _ _ _ _ F _ _ _ _ A ψ m x y τ R ap
  classical
  have ne : ∀ j, y j ≠ x := fun j e => ap.1 ⟨j, e⟩
  obtain ⟨s, hs⟩ := R.finite.out
  refine ⟨(Finset.univ ×ˢ s).image fun p => (y p.1).ev (ψ p.2), fun E _ _ σ hσ => ?_⟩
  have H : ∀ j, ∃ χ : A →ₐ[F] E, ∀ a, σ (χ a) = (y j).ev (ψ a) := fun j => by
    obtain ⟨φ, hφ⟩ := (y j).w465004
    obtain ⟨χ, hχ⟩ := v768555 (F := F) (φ.comp (ψ.codRestrict (y j).1.valuationSubring fun a => R.reg a _ (ne j)))
      (σ : E →+* K) σ.injective (fun c => by
        refine (hφ _).trans (Eq.trans ?_ (σ.commutes c).symm)
        exact (congrArg (y j).ev (R.const c)).trans (w046667 _ _)) hs fun a m => by
        obtain ⟨b, e⟩ := hσ (Finset.mem_coe.2 (Finset.mem_image.2
          ⟨(j, a), Finset.mem_product.2 ⟨Finset.mem_univ _, m⟩, rfl⟩))
        exact ⟨b, e.trans (hφ ⟨ψ a, R.reg a _ (ne j)⟩).symm⟩
    exact ⟨χ, fun a => (hχ a).trans (hφ _)⟩
  choose χ hχ using H
  refine ⟨χ, fun j j' e => by_contra fun n => ?_, hχ⟩
  obtain ⟨k, z, w646542, d⟩ := w034299 h.w515110 (ne j) (ne j') (ap.2.ne n)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (R.span k w646542)
  refine d ?_
  rw [Finsupp.sum, (w799733 (y j) ψ (fun a => R.reg a _ (ne j)) _ _).2,
    (w799733 (y j') ψ (fun a => R.reg a _ (ne j')) _ _).2]
  exact Finset.sum_congr rfl fun a _ => by rw [← hχ, ← hχ, e]

end w439130.v240138.w692647

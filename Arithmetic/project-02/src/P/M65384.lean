module
public import P.M46962

@[expose] public section

namespace w439130.w250134.w453766

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module K E]

private lemma w613020.w873317 (N : w613020 K E) (w : InfinitePlace K) (s : E) :
    0 ≤ N.toFun w s := by
  have h0 : N.toFun w 0 = 0 := by simpa using N.smul w 0 0
  have h1 : w (-1) = 1 := by rw [← InfinitePlace.norm_embedding_eq]; simp
  have hneg : N.toFun w (-s) = N.toFun w s := by simpa [h1] using N.smul w (-1) s
  have := N.add_le w s (-s)
  rw [add_neg_cancel, h0, hneg] at this
  linarith

private lemma w427870 {x : K} (hx : IsIntegral ℤ x) (hx0 : x ≠ 0) :
    ∃ w : InfinitePlace K, 1 ≤ w x := by
  by_contra! h
  have h0 : (⟨x, hx⟩ : 𝓞 K) ≠ 0 := fun h ↦ hx0 (congrArg RingOfIntegers.val h)
  let w₀ := Classical.arbitrary (InfinitePlace K)
  exact (h w₀).not_ge (InfinitePlace.one_le_of_lt_one h0 fun z _ ↦ h z)

theorem w689250 : w681784 := by
  intro hden K _ _ E _ _ _ _ _ N M hM w477261 _
  set b := Module.finBasis K E
  obtain ⟨n, hn, hint⟩ := hden K E M b hM
  choose B hB using fun (a : Fin (finrank K E)) w ↦ N.bounded (b.coord a) w
  set C : ℝ := 1 + ∑ a, ∑ w, |B a w|
  have hC : 0 < C := by positivity
  have w721131 (a w s) : w (b.repr s a) ≤ C * N.toFun w s := by
    have hBC : B a w ≤ C :=
      calc B a w ≤ |B a w| := le_abs_self _
        _ ≤ ∑ w, |B a w| := Finset.single_le_sum (f := fun w ↦ |B a w|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ w)
        _ ≤ ∑ a, ∑ w, |B a w| := Finset.single_le_sum (f := fun a ↦ ∑ w, |B a w|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
        _ ≤ C := by linarith
    simpa using (hB a w s).trans (mul_le_mul_of_nonneg_right hBC (N.w873317 w s))
  have w800715 (s) (hs : s ∈ M) (hs0 : s ≠ 0) : ∃ w, 1 / (n * C) ≤ N.toFun w s := by
    obtain ⟨a, ha⟩ : ∃ a, b.repr s a ≠ 0 := by
      by_contra! h
      exact hs0 (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
    have w143865 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    obtain ⟨w, hw⟩ := w427870 (hint s hs a) (mul_ne_zero w143865 ha)
    refine ⟨w, ?_⟩
    rw [map_mul, InfinitePlace.map_natCast] at hw
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    nlinarith [w721131 a w s]
  let w543114 (s : E) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w ↦ N.toFun w s
  set S := w543114 '' {s | s ∈ M ∧ s ≠ 0}
  have hS : S.Nonempty := by
    by_contra h
    have hbot : Submodule.span K (M : Set E) = ⊥ :=
      Submodule.span_eq_bot.2 fun s hs ↦ by
        by_contra hs0
        exact h ⟨_, s, ⟨hs, hs0⟩, rfl⟩
    exact bot_ne_top (hbot.symm.trans w477261)
  have hbdd : ∀ y ∈ S, 1 / (n * C) ≤ y := by
    rintro _ ⟨s, ⟨hs, hs0⟩, rfl⟩
    obtain ⟨w, hw⟩ := w800715 s hs hs0
    exact hw.trans (Finset.le_sup' (fun w ↦ N.toFun w s) (Finset.mem_univ w))
  have w952903 : 1 / (n * C) ≤ sInf S := le_csInf hS hbdd
  have w929843 : 0 < 1 / ((n : ℝ) * C) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  obtain ⟨_, ⟨f, ⟨hfM, w029106⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hS
    (by linarith : sInf S < 2 * sInf S)
  refine ⟨f, hfM, w029106, w543114 f, w929843.trans_le (hbdd _ ⟨f, ⟨hfM, w029106⟩, rfl⟩),
    fun w ↦ Finset.le_sup' (fun w ↦ N.toFun w f) (Finset.mem_univ w), fun s hs hs0 ↦ ?_⟩
  have hle : sInf S ≤ w543114 s := csInf_le ⟨_, hbdd⟩ ⟨s, ⟨hs, hs0⟩, rfl⟩
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun w ↦ N.toFun w s
  refine ⟨w, ?_⟩
  have : w543114 s = N.toFun w s := hw
  linarith

end w439130.w250134.w453766

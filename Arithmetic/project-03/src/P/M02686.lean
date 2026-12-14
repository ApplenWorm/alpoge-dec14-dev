module

public import P.M61491

@[expose] public section

noncomputable section

namespace w387988.w623502

open NumberField Module Real MvPolynomial w351061 w387988.w113691

private def w926225 (N k d t : ℕ) (I : Ideal (MvPolynomial (Fin N) ℚ)) (n C : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d → ∀ e : Fin N → L, w757361 e →
    w922406 I e → ∃ G : MvPolynomial (Fin k) L, G ≠ 0 ∧ G.totalDegree ≤ n ∧ ∀ x : Fin k → L,
      (∀ i a, x i ≠ e a) → eval x G ≠ 0 →
        ∑ i, w063121 (w393548 e (x i)) ≤ v882743 e x +
          1 / ((t : ℝ) + 1) * w063121 (w652857 e x) + (log |(discr L : ℝ)| / d + C)

private lemma w926225.mono {N k d t : ℕ} {I : Ideal (MvPolynomial (Fin N) ℚ)} {n C n' C' : ℕ}
    (h : w926225 N k d t I n C) (hn : n ≤ n') (hC : C ≤ C') : w926225 N k d t I n' C' := by
  intro L _ _ hd e he hz
  obtain ⟨G, w736210, w875819, hG⟩ := h L hd e he hz
  refine ⟨G, w736210, w875819.trans hn, fun x hx w860779 => (hG x hx w860779).trans ?_⟩
  gcongr

private lemma w932166 {N k d t : ℕ} {I : Ideal (MvPolynomial (Fin N) ℚ)}
    (h : ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L), w757361 e → ¬ w922406 I e) :
    w926225 N k d t I 0 0 :=
  fun L _ _ _ e he hz => (h L e he hz).elim

private lemma w608941 {N : ℕ} {L : Type} [Field L] [CharZero L]
    {I : Ideal (MvPolynomial (Fin N) ℚ)} {f : MvPolynomial (Fin N) ℚ} {e : Fin N → L}
    (hI : w922406 I e) (hf : aeval e f = 0) : w922406 (I ⊔ Ideal.span {f}) e := by
  have hle : I ⊔ Ideal.span {f} ≤ RingHom.ker (aeval e : MvPolynomial (Fin N) ℚ →ₐ[ℚ] L) :=
    sup_le (fun p hp => RingHom.mem_ker.2 (hI p hp))
      ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hf))
  exact fun p hp => RingHom.mem_ker.1 (hle hp)

private lemma w122415 {N : ℕ} {I : Ideal (MvPolynomial (Fin N) ℚ)}
    {f : MvPolynomial (Fin N) ℚ} (hf : f ∉ I) : I < I ⊔ Ideal.span {f} :=
  lt_of_le_of_ne le_sup_left fun h =>
    hf (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))

private lemma w525611 (hPL : w659881 w782069) {N k d t : ℕ}
    {I : Ideal (MvPolynomial (Fin N) ℚ)} (hI : w339699 I)
    (ih : ∀ J, I < J → ∃ n C : ℕ, w926225 N k d t J n C) :
    ∃ n C : ℕ, w926225 N k d t I n C := by
  obtain ⟨G, C₀, ⟨μ, hμ⟩, hG⟩ := hPL N k d I hI (1 / ((t : ℝ) + 1)) (by positivity)
  obtain ⟨n, C, w513829⟩ := ih _ (w122415 hμ)
  refine ⟨max n G.totalDegree, max C ⌈C₀⌉₊, fun L _ _ hd e he hz => ?_⟩
  by_cases hc : aeval e (G.coeff μ) = 0
  · exact (w513829.mono (le_max_left _ _) (le_max_left _ _)) L hd e he (w608941 hz hc)
  set φ := (aeval e : MvPolynomial (Fin N) ℚ →ₐ[ℚ] L).toRingHom
  refine ⟨map φ G, fun h => hc ?_, (Finset.sup_mono (support_map_subset _ _)).trans
    (le_max_right _ _), fun x hx w860779 => ?_⟩
  · simpa [coeff_map, φ] using congrArg (fun p => p.coeff μ) h
  have hle := hG L hd e x hz he hx (by rwa [w021680, ← eval_map])
  have hC : C₀ ≤ (max C ⌈C₀⌉₊ : ℕ) :=
    (Nat.le_ceil C₀).trans (by exact_mod_cast le_max_right C ⌈C₀⌉₊)
  simp only [w782069] at hle
  linarith

private lemma w454506 (hPL : w659881 w782069) (N k d t : ℕ)
    (I : Ideal (MvPolynomial (Fin N) ℚ)) : ∃ n C : ℕ, w926225 N k d t I n C := by
  induction I using WellFoundedGT.induction with
  | _ I ih =>
  by_cases hI : w339699 I
  · exact w525611 hPL hI ih
  by_cases hfg : ∃ f g, f * g ∈ I ∧ f ∉ I ∧ g ∉ I
  · obtain ⟨f, g, hfg, hf, hg⟩ := hfg
    obtain ⟨n, C, hF⟩ := ih _ (w122415 hf)
    obtain ⟨n', C', hG⟩ := ih _ (w122415 hg)
    refine ⟨max n n', max C C', fun L _ _ hd e he hz => ?_⟩
    have h0 : aeval e f * aeval e g = 0 := by simpa using hz _ hfg
    rcases mul_eq_zero.1 h0 with h | h
    · exact hF.mono (le_max_left _ _) (le_max_left _ _) L hd e he (w608941 hz h)
    · exact hG.mono (le_max_right _ _) (le_max_right _ _) L hd e he (w608941 hz h)
  refine ⟨0, 0, w932166 fun L _ _ e he hz => hI ⟨?_, fun a ha => ?_,
    fun a b hab h => ?_⟩⟩
  · refine Ideal.isPrime_iff.2 ⟨fun htop => ?_, fun {f g} h => ?_⟩
    · simpa using hz 1 (htop ▸ Submodule.mem_top)
    · by_contra! w713276
      exact hfg ⟨f, g, h, w713276⟩
  · exact he.2 a (by simpa using hz _ ha)
  · exact he.1.ne hab (sub_eq_zero.1 (by simpa using hz _ h))

theorem w883948 : w409372 := by
  intro hPL N k d t
  obtain ⟨n, C, h⟩ := w454506 hPL N k d t ⊥
  exact ⟨n, C, fun L _ _ hd e he => h L hd e he fun p hp => by simp [Ideal.mem_bot.1 hp]⟩

end w387988.w623502

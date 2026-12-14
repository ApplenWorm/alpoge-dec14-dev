import P.M04453

noncomputable section

namespace w439130.w902588.w281130

open scoped Classical

open w916601 in
theorem w305917 : w915651 := by
  intro _ _ w962639 hSM L Ω F _ _ _ _ _ _ t hB X b S M hM T D sp p hT _ w257393
  have w472461 : ∀ (f : F) (γ γ' : S.w931005), γ = γ' → γ.2.v121985 (M.red γ.1 f) = γ'.2.v121985 (M.red γ'.1 f) := by
    rintro f _ _ rfl; rfl
  have w356534 : ∀ β : D.v801653.w931005, (S.w224517 (S.w341588 T β)).1 ∈ T → S.val (S.w224517 (S.w341588 T β)).1 ≤ 2 := by
    intro β hj
    have := (hT.small _ hj).2
    omega
  refine ⟨fun β a c c' h1 h2 => ?_, fun w hw => ?_⟩
  · have hs : S.w341588 T (D.w224517 β) = S.next T (S.w341588 T β) := D.spec β
    have h2' : M.v (S.w341588 T (D.w224517 β)).1 (c' • a) = 1 := h2
    by_cases hj : (S.w224517 (S.w341588 T β)).1 ∈ T
    · have hf : S.w341588 T (D.w224517 β) = S.w278090 (S.w341588 T β) := hs.trans (w001166 hj)
      rw [hf] at h2'
      have hsum : (∑ᶠ (x) (_ : (M.v809484 D sp p).Over x β), x.v121985 a) =
          ∑ᶠ (x) (_ : M.v895175 (S.w224517 (S.w341588 T β)).1 x), x.v121985 a :=
        finsum_congr fun x => by rw [propext ((w257393 β x).trans (iff_of_eq (if_pos hj)))]
      have hn : β ∈ D.v801653.v259673 ↔ S.w278090 (S.w341588 T β) ≠ S.w341588 T β := by
        rw [D.v801653.w842525]
        constructor
        · intro h e; apply h; apply w982521; exact hf.trans e
        · intro h e; apply h; rw [← hf]; exact congrArg (S.w341588 T) e
      rw [hsum, w962639 L Ω F t hB X b S M hM _ (w360343 (η := S.w341588 T β) β.1.2 hj) (w356534 β hj) a c c' h1 h2']
      refine congrArg₂ (· + ·) rfl ?_
      by_cases hb : β ∈ D.v801653.v259673
      · rw [if_pos hb, if_pos (hn.mp hb)]
        exact (w472461 _ _ _ hf).symm
      · rw [if_neg hb, if_neg fun h => hb (hn.mpr h)]
    · have hf : S.w341588 T (D.w224517 β) = S.w224517 (S.w341588 T β) := hs.trans (w089558 hj)
      rw [hf] at h2'
      have hsum : (∑ᶠ (x) (_ : (M.v809484 D sp p).Over x β), x.v121985 a) =
          ∑ᶠ (x) (_ : M.Over x (S.w341588 T β)), x.v121985 a :=
        finsum_congr fun x => by rw [propext ((w257393 β x).trans (iff_of_eq (if_neg hj)))]
      have hn : β ∈ D.v801653.v259673 ↔ S.w341588 T β ∈ S.v259673 := by
        rw [D.v801653.w842525, S.w842525]
        constructor
        · intro h e; apply h; apply w982521; exact hf.trans e
        · intro h e; apply h; rw [← hf]; exact congrArg (S.w341588 T) e
      rw [hsum, hM.slope (S.w341588 T β) a c c' h1 h2']
      refine congrArg₂ (· + ·) rfl ?_
      by_cases hb : β ∈ D.v801653.v259673
      · rw [if_pos hb, if_pos (hn.mp hb)]
        exact (w472461 _ _ _ hf).symm
      · rw [if_neg hb, if_neg fun h => hb (hn.mpr h)]
  · obtain ⟨γ, hγ⟩ := hM.centre w hw
    have w191938 : ∀ w331914 : S.w931005, w331914.1 ∈ T → M.v129527 w331914 = M.v129527 γ → ∃ β, ∀ a ∈ (M.v809484 D sp p).v129527 β, w a ≤ 1 := by
      intro w331914 h0 hO
      obtain ⟨δ, hδ, w522544⟩ := w505798 hT h0
      have w903400 : δ.1 ∈ T := by rw [w522544]; exact h0
      refine ⟨w368210 (γ := S.w224517 δ) (hT.w560302 δ hδ w903400), fun a ha => ?_⟩
      obtain ⟨w350689, w158765, w773225⟩ := ha
      have hj : (S.w224517 (S.w224517 δ)).1 ∈ T := by rw [S.w460929]; exact w903400
      have hj' : (S.w224517 (S.w341588 T (w368210 (γ := S.w224517 δ) (hT.w560302 δ hδ w903400)))).1 ∈ T := hj
      have hf : S.w341588 T (D.w224517 (w368210 (γ := S.w224517 δ) (hT.w560302 δ hδ w903400))) = S.w278090 (S.w224517 δ) :=
        (D.spec _).trans (w001166 hj')
      have w677075 : M.v (S.w278090 (S.w224517 δ)).1 a ≤ 1 := by
        have := w773225
        change M.v (S.w341588 T (D.w224517 (w368210 (γ := S.w224517 δ) (hT.w560302 δ hδ w903400)))).1 a ≤ 1 at this
        rwa [hf] at this
      have w254445 : ∀ x, M.v895175 (S.w224517 (S.w224517 δ)).1 x → x.v494659 0 a := fun x hx =>
        w350689 x (((w257393 _ x).trans (iff_of_eq (if_pos hj'))).mpr hx)
      have hmem := hSM L Ω F t hB X b S M hM (S.w224517 δ) (S.w093545.mpr hδ) (w356534 _ hj') a w254445 w158765 w677075 w331914
        (by rw [S.w460929, w522544])
      rw [hO] at hmem
      exact hγ a hmem
    by_cases h1 : γ.1 ∈ T
    · exact w191938 γ h1 rfl
    by_cases h2 : (S.w224517 γ).1 ∈ T
    · exact w191938 (S.w224517 γ) h2 (M.w873980 γ)
    refine ⟨w368210 (γ := γ) h1, fun a ha => ?_⟩
    obtain ⟨w350689, w158765, w773225⟩ := ha
    have h2' : (S.w224517 (S.w341588 T (w368210 (γ := γ) h1))).1 ∉ T := h2
    have hf : S.w341588 T (D.w224517 (w368210 (γ := γ) h1)) = S.w224517 γ := (D.spec _).trans (w089558 h2')
    have w677075 : M.v (S.w224517 γ).1 a ≤ 1 := by
      have := w773225
      change M.v (S.w341588 T (D.w224517 (w368210 (γ := γ) h1))).1 a ≤ 1 at this
      rwa [hf] at this
    exact hγ a ⟨fun x hx => w350689 x (((w257393 _ x).trans (iff_of_eq (if_neg h2'))).mpr hx), w158765, w677075⟩

end w439130.w902588.w281130

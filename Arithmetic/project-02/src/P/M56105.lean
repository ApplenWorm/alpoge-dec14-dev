import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M40294

noncomputable section

namespace w439130.w705092.w374723

open MvPolynomial Module w439130.V w439130.V.w618655
open MvPolynomial Module w439130.V w439130.V.w618655

namespace w384804

theorem w968506 {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K}
    {x : K} (h : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem w590140 {d : ℕ} (X : w931289 d) {g g' : ℕ} (hg : g ≤ g') {N : ℕ} {e : Fin N → X.K}
    (h : X.w889322 g e) : X.w889322 g' e :=
  ⟨h.1.trans hg, fun i => w968506 hg (h.2 i)⟩

theorem v257294 {K : Type} [Field K] [CharZero K] {N : ℕ} {e : Fin N → K} {f : K}
    (hf : f ∈ v814383 e) (h0 : f ≠ 0) : ∃ l, e l ≠ 0 := by
  by_contra w713276
  push Not at w713276
  apply h0
  have : v814383 e = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨l, rfl⟩
    exact w713276 l
  rw [this] at hf
  exact (Submodule.mem_bot ℚ).mp hf

theorem rec {G : ℕ → ℕ} (hG : w767388 G) (hS : v155653 G) (s d L m j : ℕ) (X : w931289 d)
    (hy : X.w889322 s X.y) (hL : 0 < L) (hs : L + m + j ≤ s) :
    ∀ (N k : ℕ) (e : Fin N → X.K), k + N ≤ s → X.w889322 (G^[k] s) e →
      ∀ f ∈ v814383 e, f ≠ 0 →
      (∀ a, X.w232148 m (X.y a ^ j * f)) →
        ∃ b ∈ v814383 e, b ≠ 0 ∧ w854558 (G^[s] s) X.τ b ∧ X.w181039 L m j b := by
  intro N
  induction N with
  | zero =>
    intro k e _ _ f hf h0 _
    obtain ⟨l, _⟩ := v257294 hf h0
    exact l.elim0
  | succ N ih =>
    intro k e hk he f hf h0 w365541
    by_cases hA : ∃ l, ¬ X.w181039 L m j (e l)
    · have hst : s ≤ G^[k] s := hG.w016201 k s
      obtain ⟨e', w681963, hsub, w477261⟩ :=
        hS (G^[k] s) d L m j N X e (w590140 X hst hy) he hL (hs.trans hst) hA
      have he'' : X.w889322 (G^[k + 1] s) e' := by
        rwa [Function.iterate_succ_apply']
      obtain ⟨b, hb, w055743, hbs, hba⟩ :=
        ih (k + 1) e' (by omega) he'' f (w477261 f hf w365541) h0 w365541
      refine ⟨b, ?_, w055743, hbs, hba⟩
      have hle : v814383 e' ≤ v814383 e :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hsub)
      exact hle hb
    · push Not at hA
      obtain ⟨l, hl⟩ := v257294 hf h0
      exact ⟨e l, Submodule.subset_span ⟨l, rfl⟩, hl,
        w968506 (hG.w324033 (by omega) le_rfl) (he.2 l), hA l⟩

end w384804

theorem w384804 : w833459 := by
  intro G G' w513829 hS s d L m j N X e hy he hL hs f hf h0 w365541
  obtain ⟨b, hb, w055743, hbs, hba⟩ :=
    w384804.rec w513829.1 hS s d L m j X hy hL hs N 0 e (by simpa using he.1)
      (by simpa using he) f hf h0 w365541
  refine ⟨b, hb, w055743, w384804.w968506 ?_ hbs, hba⟩
  have h1 : s ≤ G^[99] s := w513829.1.w016201 99 s
  exact (w513829.1.w324033 h1 le_rfl).trans (w513829.2 s)

end w439130.w705092.w374723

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

namespace w007423

theorem w968506 {g g' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {x : K}
    (h : w854558 g y x) (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem w363277 {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : v452669 s τ O) (hs : s ≤ s') : v452669 s' τ O := by
  obtain ⟨z, hz, hs', hP⟩ := h
  exact ⟨z, hz, fun i => w968506 (hs' i) hs, hP⟩

theorem w590140 {d s s' N : ℕ} {X : w931289 d} {e : Fin N → X.K} (h : X.w889322 s e) (hs : s ≤ s') :
    X.w889322 s' e :=
  ⟨h.1.trans hs, fun i => w968506 (h.2 i) hs⟩

theorem w970607 {d m : ℕ} {X : w931289 d} {f : X.K} (h : X.w232148 m f) : X.w611105 m f :=
  fun O hO => (h O hO).imp fun _ hu => hu.2

theorem w438820 {K : Type} [Field K] [CharZero K] {N : ℕ} (e : Fin N → K) (c f : K)
    (hf : f ∈ v814383 e) : c * f ∈ v814383 (fun i => c * e i) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
  obtain ⟨q, rfl⟩ := hf
  exact ⟨q, by rw [Finset.mul_sum]; simp⟩

theorem w390551 {K : Type} [Field K] [CharZero K] {N : ℕ} (e : Fin N → K) (a : ℤ)
    (i : Fin N) : (a : K) * e i ∈ v814383 e := by
  have : (a : K) * e i = (a : ℚ) • e i := by rw [Rat.smul_def, Rat.cast_intCast]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

abbrev w328027 {d : ℕ} (X : w931289 d) : w198150 :=
  { K := X.K, τ := Fin X.n, y := X.τ, indep := X.basis.1 }

end w007423

open w007423 in
theorem w007423 : w946554 := by
  intro G G' w922230 hS w094007 w676101 w511750 s d L m j N X e hy he w262360 hs hex
  obtain ⟨l, hl⟩ := hex
  have hG := w922230.1
  have w571516 := hS.1
  have w890316 := hS.2.1
  have up : ∀ {x i k : ℕ}, x ≤ G^[i] s → i ≤ k → x ≤ G^[k] s := fun hx hik => hG.up hx hik
  have hs0 : s ≤ G^[0] s := le_rfl
  obtain ⟨c, O, l', hc, hO, hl', hout, w660186⟩ : ∃ (c : X.K) (O : ValuationSubring X.K) (l' : X.K),
      w854558 (G^[3] s) X.τ c ∧ v452669 (G^[3] s) X.τ O ∧ w854558 (G^[3] s) X.τ l' ∧
      c * e l * l' ∉ O ∧ ∀ f ∈ v814383 e, (∀ a, X.w232148 m (X.y a ^ j * f)) → c * f * l' ∈ O := by
    by_cases w463900 : ∀ a, X.w611105 m (X.y a ^ j * e l)
    · have w373821 : ∃ O, X.w767388 O ∧ ¬ X.w678504 O L m (e l) := by
        by_contra h
        push Not at h
        exact hl ⟨w463900, h⟩
      obtain ⟨O, w926297, hreg⟩ := w373821
      rcases w511750 s d L m X (e l) O hy w262360 (by omega) (by omega) (he.2 l) w926297 with h | h
      · exact absurd h hreg
      obtain ⟨O', l', w387345, hl', hout, w660186⟩ := h
      have h1 : w854558 (G s) X.τ ((1 : ℤ) : X.K) :=
        ((w571516 (w328027 X) s (e l) (e l) (he.2 l) (he.2 l)).2.2.2.2.2 1
          (by simpa using Nat.one_le_two_pow))
      have w391614 : G s ≤ G^[3] s := up (hG.v073861 hs0) (by norm_num)
      refine ⟨1, O', l', ?_, w363277 w387345 w391614, w968506 hl' w391614, by simpa using hout, ?_⟩
      · simpa using w968506 h1 w391614
      · intro f _ hf
        have := w660186 f (by simpa [X.one] using hf 1)
        simpa using this
    · push Not at w463900
      obtain ⟨a, ha⟩ := w463900
      have hq : w913216 s X.y (X.y a ^ j) := by
        refine ⟨MvPolynomial.X a ^ j, 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp, by simp⟩
        · rw [totalDegree_X_pow]; omega
        · rw [X_pow_eq_monomial, support_monomial]; simpa using Nat.one_le_two_pow
        · simp
        · simpa [support_one] using Nat.one_le_two_pow
      have hc : w854558 (G s) X.τ (X.y a ^ j) := (w890316 (w328027 X) s (Fin (d + 2))).1 X.y _
        (fun i => hy.2 i) hq
      have hc1 : w854558 (G^[1] s) X.τ (X.y a ^ j) := hc
      have he1 : ∀ i, w854558 (G^[2] s) X.τ (X.y a ^ j * e i) := fun i =>
        w968506 ((w571516 (w328027 X) (G^[1] s) _ _ hc1
          (w968506 (he.2 i) (up hs0 (by norm_num)))).2.1) (hG.v073861 le_rfl)
      have hF := w676101 (G^[2] s) d m (N + 1) X (fun i => X.y a ^ j * e i) (X.y a ^ j * e l)
        (w590140 hy (up hs0 (by norm_num)))
        ⟨he.1.trans (up hs0 (by norm_num)), he1⟩
        (by have := up hs0 (k := 2) (by norm_num); omega) ha
      obtain ⟨O', l', w387345, hl', hout, w660186⟩ := hF
      have h3 : G (G^[2] s) ≤ G^[3] s := hG.v073861 le_rfl
      refine ⟨X.y a ^ j, O', l', w968506 hc1 (up le_rfl (by norm_num)),
        w363277 w387345 h3, w968506 hl' h3, hout, ?_⟩
      intro f hf w694793
      exact w660186 _ ⟨w438820 e _ f hf, w970607 (w694793 a)⟩
  have hφ : ∀ i, w854558 (G^[5] s) X.τ (c * e i * l') := fun i => by
    have h4 : w854558 (G^[4] s) X.τ (c * e i) :=
      (w571516 (w328027 X) (G^[3] s) _ _ hc (w968506 (he.2 i) (up hs0 (by norm_num)))).2.1
    exact (w571516 (w328027 X) (G^[4] s) _ _ h4 (w968506 hl' (up le_rfl (by norm_num)))).2.1
  obtain ⟨A, w671926, w914168, w315184⟩ := w094007 (G^[5] s) d (N + 1) X (fun i => c * e i * l') O
    (w590140 hy (up hs0 (by norm_num))) ⟨he.1.trans (up hs0 (by norm_num)), hφ⟩
    (w363277 hO (up le_rfl (by norm_num))) ⟨l, hout⟩
  obtain ⟨i0, w802658⟩ := Function.ne_iff.mp w671926
  have w069362 : A i0 ≠ 0 := w802658
  have hAK : ∀ i, w854558 (G^[7] s) X.τ ((A i : ℤ) : X.K) := fun i =>
    (w571516 (w328027 X) (G^[6] s) (e l) (e l) (w968506 (he.2 l) (up hs0 (by norm_num)))
      (w968506 (he.2 l) (up hs0 (by norm_num)))).2.2.2.2.2 (A i)
      ((w914168 i).trans (Nat.pow_le_pow_right (by norm_num) (hG.v073861 le_rfl)))
  refine ⟨fun k => (A i0 : X.K) * e (i0.succAbove k) - (A (i0.succAbove k) : X.K) * e i0,
    ⟨(Nat.le_succ N).trans (he.1.trans (w922230.le hs0 (by norm_num))), fun k => ?_⟩,
    fun k => sub_mem (w390551 e _ _) (w390551 e _ _), ?_⟩
  · have hp : ∀ (i i' : Fin (N + 1)), w854558 (G^[8] s) X.τ ((A i : X.K) * e i') := fun i i' =>
      (w571516 (w328027 X) (G^[7] s) _ _ (hAK i) (w968506 (he.2 i') (up hs0 (by norm_num)))).2.1
    have hn : w854558 (G^[9] s) X.τ (-((A (i0.succAbove k) : X.K) * e i0)) :=
      (w571516 (w328027 X) (G^[8] s) _ _ (hp (i0.succAbove k) i0) (hp (i0.succAbove k) i0)).2.2.1
    have hsum := (w571516 (w328027 X) (G^[9] s) _ _
      (w968506 (hp i0 (i0.succAbove k)) (up le_rfl (by norm_num))) hn).1
    rw [← sub_eq_add_neg] at hsum
    exact w968506 hsum (w922230.le (hG.v073861 (i := 9) le_rfl) (by norm_num))
  · intro f hf w694793
    have w439759 := w660186 f hf w694793
    rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
    obtain ⟨q, rfl⟩ := hf
    have hmem : ∑ i, q i • (c * e i * l') ∈ O := by
      convert w439759 using 1
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Rat.smul_def, Rat.smul_def]; ring
    have hq := w315184 q hmem
    have hK : ∑ i, (q i : X.K) * (A i : X.K) = 0 := by
      have := congrArg (Rat.cast : ℚ → X.K) hq
      push_cast at this
      exact this
    have hA : (A i0 : X.K) ≠ 0 := Int.cast_ne_zero.mpr w069362
    rw [Fin.sum_univ_succAbove _ i0] at hK
    refine ⟨fun k => q (i0.succAbove k) / A i0, ?_⟩
    rw [Fin.sum_univ_succAbove _ i0]
    simp only [Rat.smul_def]
    push_cast
    have hrel : ∑ k, (q (i0.succAbove k) : X.K) * (A (i0.succAbove k) : X.K) =
        -((q i0 : X.K) * (A i0 : X.K)) := by linear_combination hK
    calc ∑ k, (q (i0.succAbove k) : X.K) / (A i0 : X.K) *
          ((A i0 : X.K) * e (i0.succAbove k) - (A (i0.succAbove k) : X.K) * e i0)
        = ∑ k, (q (i0.succAbove k) : X.K) * e (i0.succAbove k) -
          (∑ k, (q (i0.succAbove k) : X.K) * (A (i0.succAbove k) : X.K)) / (A i0 : X.K) * e i0 := by
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp
      _ = (q i0 : X.K) * e i0 + ∑ k, (q (i0.succAbove k) : X.K) * e (i0.succAbove k) := by
          rw [hrel]
          field_simp
          ring

end w439130.w705092.w374723

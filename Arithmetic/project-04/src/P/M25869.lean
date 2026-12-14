import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M53115

noncomputable section

namespace w439130.w705092.Cone

open MvPolynomial Module w439130.V w439130.V.w618655 w374723
open MvPolynomial Module w439130.V w439130.V.w618655 w374723

namespace w801613

theorem w968506 {g g' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {x : K}
    (h : w854558 g y x) (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem w363277 {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : v452669 s τ O) (hs : s ≤ s') : v452669 s' τ O := by
  obtain ⟨z, hz, hs', hP⟩ := h
  exact ⟨z, hz, fun i => w968506 (hs' i) hs, hP⟩

theorem w590140 {n r s s' : ℕ} {X : w523590 n} {e : Fin r → X.K} (h : X.w889322 s e) (hs : s ≤ s') :
    X.w889322 s' e :=
  ⟨h.1.trans hs, fun i => w968506 (h.2 i) hs⟩

theorem w462990 {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K}
    (h : w678714 g z) (hg : g ≤ g') : w678714 g' z := by
  obtain ⟨hi, hn, s', hs', w, hw, hgen⟩ := h
  exact ⟨hi, hn.trans hg, s', hs'.trans hg, w, fun l => w968506 (hw l) hg, hgen⟩

theorem w390551 {K : Type} [Field K] [CharZero K] {N : ℕ} (e : Fin N → K) (a : ℤ)
    (i : Fin N) : (a : K) * e i ∈ v814383 e := by
  have : (a : K) * e i = (a : ℚ) • e i := by rw [Rat.smul_def, Rat.cast_intCast]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

abbrev w328027 {n : ℕ} (X : w523590 n) : w198150 :=
  { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }

theorem w377596 {n N : ℕ} {B : w523590 n} (C : w289150 B) (y : B.K) (e : Fin N → B.K)
    (q : Fin N → ℚ) (c : C.Y.K) :
    C.a * C.ι (y * ∑ j, q j • e j) * c = ∑ j, q j • (C.a * C.ι (y * e j) * c) := by
  simp only [Rat.smul_def, Finset.mul_sum, map_sum, map_mul, map_ratCast, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem w501866 {n N : ℕ} {B : w523590 n} (C : w289150 B) (y : B.K) (e : Fin N → B.K)
    (f : B.K) (hf : f ∈ v814383 e) : C.a * C.ι (y * f) ∈ v814383 (fun j => C.a * C.ι (y * e j)) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
  obtain ⟨q, rfl⟩ := hf
  exact ⟨q, by simpa using (w377596 C y e q 1).symm⟩

theorem v818318 {G : ℕ → ℕ} (hG : w767388 G) (hML : w524718) (hS : v074912.v602443 G) {s n N : ℕ}
    {P : v894449 n} {e : Fin N → P.B.K} (hP : P.v074912 s) (he : P.B.w889322 s e) :
    ∀ C ∈ P.log, ∀ i j, w854558 (G^[2] s) C.Y.τ (C.a * C.ι (P.y i * e j)) := by
  intro C hC i j
  have hs : s ≤ G s := (hG.v269580 s).le
  have h1 : w854558 (G s) P.B.τ (P.y i * e j) :=
    (hS.1 (w328027 P.B) s _ _ (hP.2.1.2 i) (he.2 j)).2.1
  have h2 : w854558 (G s) C.Y.τ (C.ι (P.y i * e j)) :=
    (((hML n C.Y).1 P.B C.ι C.map).2.2.1 (G s) _).2 h1
  exact (hS.1 (w328027 C.Y) (G s) _ _ (w968506 (hP.2.2.2 C hC).2.2 hs) h2).2.1

theorem w611696 {G : ℕ → ℕ} (hG : w767388 G) (hML : w524718) (hS : v074912.v602443 G)
    (w147088 : w538548 G) (hRS : w089976 G) {s n L N : ℕ} {P : v894449 n}
    {e : Fin N → P.B.K} (hP : P.v074912 s) (he : P.B.w889322 s e) (hL : L ≤ s) {l : Fin N}
    (hl : ¬ P.w181039 L (e l)) :
    ∃ C ∈ P.log, ∃ (i : Fin P.N) (O : ValuationSubring C.Y.K) (l' : C.Y.K),
      v452669 (G^[3] s) C.Y.τ O ∧ w854558 (G^[3] s) C.Y.τ l' ∧
      C.a * C.ι (P.y i * e l) * l' ∉ O ∧
      ∀ f ∈ v814383 e, (∀ k, P.w869807 1 (P.y k * f)) → C.a * C.ι (P.y i * f) * l' ∈ O := by
  have hs0 : s ≤ G^[0] s := le_rfl
  have h2 : s ≤ G^[2] s := hG.up hs0 (by norm_num)
  have h3 : G (G^[2] s) ≤ G^[3] s := hG.v073861 le_rfl
  have hw := v818318 hG hML hS hP he
  obtain ⟨i, hi⟩ := not_forall.mp hl
  by_cases w463900 : ∀ C ∈ P.log, C.Y.w611105 C.t P.m (C.a * C.ι (P.y i * e l))
  · have w373821 : ∃ C ∈ P.reg, ∃ O, w032380 O C.t ∧
        ¬ C.Y.w678504 O L P.m (C.a * C.ι (P.y i * e l)) := by
      by_contra h
      push Not at h
      exact hi ⟨w463900, h⟩
    obtain ⟨C, hC, O, hO, hnot⟩ := w373821
    have hCs := hP.2.2.2 C (P.sub hC)
    rcases hRS (G^[2] s) n L P.m C.r C.Y C.t _ O (w462990 hCs.1 h2) (w590140 hCs.2.1 h2)
      (hL.trans h2) (hP.2.2.1.trans h2) (hw C (P.sub hC) i l) hO with h | h
    · exact absurd h hnot
    obtain ⟨O', l', w387345, hl', hout, w660186⟩ := h
    refine ⟨C, P.sub hC, i, O', l', w363277 w387345 h3, w968506 hl' h3, hout, ?_⟩
    intro f _ w050337
    exact w660186 _ (by simpa using (w050337 i).2 C hC)
  · push Not at w463900
    obtain ⟨C, hC, hnot⟩ := w463900
    have hCs := hP.2.2.2 C hC
    obtain ⟨O', l', w387345, hl', hout, w660186⟩ := w147088 (G^[2] s) n P.m N C.r C.Y
      (fun j => C.a * C.ι (P.y i * e j)) C.t _ (w462990 hCs.1 h2)
      ⟨he.1.trans h2, fun j => hw C hC i j⟩ (w590140 hCs.2.1 h2) (hP.2.2.1.trans h2) hnot
    refine ⟨C, hC, i, O', l', w363277 w387345 h3, w968506 hl' h3, hout, ?_⟩
    intro f hf w050337
    exact w660186 _ ⟨w501866 C _ e f hf, by simpa using (w050337 i).1 C hC⟩

end w801613

open w801613 in
theorem w801613 : w046173 := by
  intro hML G G' w922230 hS w482950 w147088 hRS s n L N P e hP he hL hex
  obtain ⟨l, hl⟩ := hex
  have hG := w922230.1
  have w571516 := hS.1
  have up : ∀ {x i k : ℕ}, x ≤ G^[i] s → i ≤ k → x ≤ G^[k] s := fun hx hik => hG.up hx hik
  have hs0 : s ≤ G^[0] s := le_rfl
  obtain ⟨C, hC, i, O, l', hO, hl', hout, w660186⟩ := w611696 hG hML hS w147088 hRS hP he hL hl
  have hCs := hP.2.2.2 C hC
  have hw := v818318 hG hML hS hP he C hC i
  have hφ : ∀ j, w854558 (G^[4] s) C.Y.τ (C.a * C.ι (P.y i * e j) * l') := fun j =>
    (w571516 (w328027 C.Y) (G^[3] s) _ _ (w968506 (hw j) (up le_rfl (by norm_num))) hl').2.1
  obtain ⟨A, w671926, w914168, w315184⟩ := ((w482950 (G^[4] s) n C.Y
    (w462990 hCs.1 (up hs0 (by norm_num)))).2.2 (N + 1)
    (fun j => C.a * C.ι (P.y i * e j) * l') O
    ⟨he.1.trans (up hs0 (by norm_num)), hφ⟩).2
    (w363277 hO (up le_rfl (by norm_num))) ⟨l, hout⟩
  obtain ⟨i0, w802658⟩ := Function.ne_iff.mp w671926
  have w069362 : A i0 ≠ 0 := w802658
  have hAK : ∀ j, w854558 (G^[7] s) P.B.τ ((A j : ℤ) : P.B.K) := fun j =>
    (w571516 (w328027 P.B) (G^[6] s) (e l) (e l) (w968506 (he.2 l) (up hs0 (by norm_num)))
      (w968506 (he.2 l) (up hs0 (by norm_num)))).2.2.2.2.2 (A j)
      ((w914168 j).trans (Nat.pow_le_pow_right (by norm_num)
        (hG.v073861 (up le_rfl (by norm_num) : G^[4] s ≤ G^[5] s))))
  refine ⟨fun k => (A i0 : P.B.K) * e (i0.succAbove k) - (A (i0.succAbove k) : P.B.K) * e i0,
    ⟨(Nat.le_succ N).trans (he.1.trans (w922230.le hs0 (by norm_num))), fun k => ?_⟩,
    fun k => sub_mem (w390551 e _ _) (w390551 e _ _), ?_⟩
  · have hp : ∀ (j j' : Fin (N + 1)), w854558 (G^[8] s) P.B.τ ((A j : P.B.K) * e j') :=
      fun j j' => (w571516 (w328027 P.B) (G^[7] s) _ _ (hAK j)
        (w968506 (he.2 j') (up hs0 (by norm_num)))).2.1
    have hn : w854558 (G^[9] s) P.B.τ (-((A (i0.succAbove k) : P.B.K) * e i0)) :=
      (w571516 (w328027 P.B) (G^[8] s) _ _ (hp (i0.succAbove k) i0) (hp (i0.succAbove k) i0)).2.2.1
    have hsum := (w571516 (w328027 P.B) (G^[9] s) _ _
      (w968506 (hp i0 (i0.succAbove k)) (up le_rfl (by norm_num))) hn).1
    rw [← sub_eq_add_neg] at hsum
    exact w968506 hsum (w922230.le (hG.v073861 (i := 9) le_rfl) (by norm_num))
  · intro f hf w694793
    have w439759 := w660186 f hf w694793
    rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
    obtain ⟨q, rfl⟩ := hf
    have hmem : ∑ j, q j • (C.a * C.ι (P.y i * e j) * l') ∈ O := by
      rw [← w377596]; exact w439759
    have hq := w315184 q hmem
    have hK : ∑ j, (q j : P.B.K) * (A j : P.B.K) = 0 := by
      have := congrArg (Rat.cast : ℚ → P.B.K) hq
      push_cast at this
      exact this
    have hA : (A i0 : P.B.K) ≠ 0 := Int.cast_ne_zero.mpr w069362
    rw [Fin.sum_univ_succAbove _ i0] at hK
    refine ⟨fun k => q (i0.succAbove k) / A i0, ?_⟩
    rw [Fin.sum_univ_succAbove _ i0]
    simp only [Rat.smul_def]
    push_cast
    have hrel : ∑ k, (q (i0.succAbove k) : P.B.K) * (A (i0.succAbove k) : P.B.K) =
        -((q i0 : P.B.K) * (A i0 : P.B.K)) := by linear_combination hK
    calc ∑ k, (q (i0.succAbove k) : P.B.K) / (A i0 : P.B.K) *
          ((A i0 : P.B.K) * e (i0.succAbove k) - (A (i0.succAbove k) : P.B.K) * e i0)
        = ∑ k, (q (i0.succAbove k) : P.B.K) * e (i0.succAbove k) -
          (∑ k, (q (i0.succAbove k) : P.B.K) * (A (i0.succAbove k) : P.B.K)) /
            (A i0 : P.B.K) * e i0 := by
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp
      _ = (q i0 : P.B.K) * e i0 + ∑ k, (q (i0.succAbove k) : P.B.K) * e (i0.succAbove k) := by
          rw [hrel]
          field_simp
          ring

end w439130.w705092.Cone

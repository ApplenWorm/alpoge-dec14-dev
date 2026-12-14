import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

namespace w706717

variable {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K] (hC : w325526) (P : w877358 k K)
include hC

theorem w701831 (e : ℕ) {y : K} (hy : P.v494659 e y) : P.v494659 0 (y / P.v901826 ^ e) := by
  have p0 := P.w211839 hC.w477299
  by_cases w253539 : y = 0
  · subst w253539
    simpa using P.w919951 0
  · have h := (P.w428718 w253539).mp hy
    refine Or.inr ?_
    rw [P.w620740 hC.w633397 w253539 (pow_ne_zero _ p0), P.v182947 hC.w633397 p0, P.w768506 hC.w477299]
    linarith

theorem w099698 (e : ℕ) {y : K} (hy : P.v494659 e y) :
    (y ≠ 0 ∧ P.v121985 y = e) ↔ P.val (y / P.v901826 ^ e) ≠ 0 := by
  have p0 := P.w211839 hC.w477299
  by_cases w253539 : y = 0
  · subst w253539
    simp only [ne_eq, not_true_eq_false, false_and, zero_div, false_iff, not_not]
    exact (P.v089108 hC (P.w919951 0)).mpr (P.w919951 1)
  · have z0 : y / P.v901826 ^ e ≠ 0 := div_ne_zero w253539 (pow_ne_zero _ p0)
    rw [P.v385516 hC z0 (w701831 hC P e hy), P.w620740 hC.w633397 w253539 (pow_ne_zero _ p0),
      P.v182947 hC.w633397 p0, P.w768506 hC.w477299]
    constructor
    · rintro ⟨-, h⟩
      rw [h]
      ring
    · intro h
      exact ⟨w253539, by linarith⟩

theorem v082918 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, P.v494659 0 (f i)) :
    P.val (∑ i ∈ s, f i) = ∑ i ∈ s, P.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (P.v089108 hC (P.w919951 0)).mpr (P.w919951 1)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      P.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (h j (Finset.mem_insert_self j s))
        (P.w479887 hC.w252861 s 0 f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem w290216 (n : ℤ) (c : k) {y : K} (hy : P.v494659 n y) : P.v494659 n (algebraMap k K c * y) := by
  simpa using P.w058150 hC.w633397 (P.w133803 hC.w041664 c) hy

theorem w388116 (c : k) {y : K} (hy : P.v494659 0 y) : P.val (algebraMap k K c * y) = c * P.val y := by
  rw [P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (P.w133803 hC.w041664 c) hy,
    P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]

end w706717

open w706717 in
theorem w065153 : w706717 := by
  intro T hAv hb _ hW hL L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS Z w512847
  have hC := T.w537204.w482450
  have := hB.v951725
  have wr := hW L Ω F t hB X b S M hM.pre
  have li := hL L Ω F t hB hg X b S M hM hS 7
  have ex : ∀ γ : Z, ∃ w ∈ w374760 X b.1, w564828 γ.1 (v951689 X M 15 γ.1 w) ∧
      ∀ β ∈ S.v259673, β ≠ γ.1 → β.2.v494659 2 (v951689 X M 15 β w) := by
    rintro ⟨γ, hγ⟩
    obtain ⟨a, ha, w573381⟩ := li.1 (by norm_num) γ
    obtain ⟨a', ha', h1, h2⟩ := li.2.2 (by norm_num) γ (w512847 γ hγ)
    exact ⟨_, ⟨a, ha, a', ha', rfl⟩, (wr.2 a ha a' ha' γ).1 w573381 h1,
      fun β hβ w713276 => (wr.2 a ha a' ha' β).2 hβ (h2 β hβ w713276)⟩
  choose w hw hs hn using ex
  have w848893 : ∀ i β, w i * M.gen X β ^ 15 ∈ M.v129527 β := fun i β =>
    ((hb L Ω F t hB X b S M hM.pre 15).1 (w i)).mp (wr.1 _ (w173369 (hw i))).1 β
  let e : S.w931005 → ℕ := fun j => if j ∈ S.v259673 then 1 else 0
  have w737990 : ∀ i j : Z, j.1.2.v494659 (e j.1) (v951689 X M 15 j.1 (w i)) := by
    intro i j
    by_cases hj : j.1 ∈ S.v259673
    · simp only [e, hj, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        have h := (hs i).2
        simp only [hj, ↓reduceIte] at h
        exact Or.inr (by rw [h]; rfl)
      · exact w877358.w826404 _ (by norm_num) (hn i j.1 hj fun h => hij (Subtype.ext h.symm))
    · simp only [e, hj, ↓reduceIte]
      exact (hM.value j.1 _ (w848893 i j.1)).1
  have sh : ∀ (j : Z) (y : S.K j.1.1), j.1.2.v494659 (e j.1) y →
      (w564828 j.1 y ↔ j.1.2.val (y / j.1.2.v901826 ^ e j.1) ≠ 0) := by
    intro j y hy
    rw [← w099698 hC _ _ hy]
    unfold w564828
    by_cases hj : j.1 ∈ S.v259673 <;> simp [e, hj]
  let m : Z → Z → L := fun i j => j.1.2.val (v951689 X M 15 j.1 (w i) / j.1.2.v901826 ^ e j.1)
  obtain ⟨l, hl⟩ := hAv L Z m fun i => (sh i _ (w737990 i i)).mp (hs i)
  have w648733 : ∀ β : S.w931005, v951689 X M 15 β (∑ i, algebraMap L Ω (l i) • w i) =
      ∑ i, algebraMap L (S.K β.1) (l i) * v951689 X M 15 β (w i) := by
    intro β
    have w573381 : ∀ i, M.v β.1 (w i * M.gen X β ^ 15) ≤ 1 := fun i => (w848893 i β).2.1
    unfold v951689
    rw [Finset.sum_mul, (hM.w503447 _ _ fun i _ => ?_).1]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, hM.w867490 (b.v179990 _) (w573381 i)]
    · rw [smul_mul_assoc, hM.w098248]
      exact mul_le_one' (b.v179990 _) (w573381 i)
  refine ⟨∑ i, algebraMap L Ω (l i) • w i,
    w656315 _ _ fun i _ => w872667 (b.v179990 _) (w173369 (hw i)), fun γ hγ => ?_, fun β hβ w073504 => ?_⟩
  · let j : Z := ⟨γ, hγ⟩
    have hy : ∀ i, γ.2.v494659 (e γ) (algebraMap L (S.K γ.1) (l i) * v951689 X M 15 γ (w i)) := fun i =>
      w290216 hC _ _ _ (w737990 i j)
    rw [w648733]
    refine (sh j _ (γ.2.w479887 hC.w252861 _ _ _ fun i _ => hy i)).mpr ?_
    rw [Finset.sum_div, v082918 hC _ _ _ fun i _ => w701831 hC _ _ (hy i)]
    simp_rw [mul_div_assoc]
    rw [Finset.sum_congr rfl fun i _ => w388116 hC _ (l i) (w701831 hC _ _ (w737990 i j))]
    exact hl j
  · rw [w648733]
    refine β.2.w479887 hC.w252861 _ _ _ fun i _ => w290216 hC _ _ _ (hn i β hβ fun h => w073504 ?_)
    rw [h]
    exact i.2

end w439130.w893729.Loc

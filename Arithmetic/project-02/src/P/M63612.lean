import P.M36406

noncomputable section

namespace w439130.w893729.Inter

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace v719381

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : w753444 L}

theorem v891008 {g : F → ℝ} (h : w687055 g) {e : Ω} {z u : F} (k : ℤ) (m : Ω →₀ ℤ) (he : e ≠ 0) (hz : z ≠ 0)
    (hm : ∀ ξ ∈ m.support, z - algebraMap Ω F ξ ≠ 0) (hu : u ≠ 0) :
    g (e • (z ^ k * m.prod (fun ξ j => (z - algebraMap Ω F ξ) ^ j) * u)) =
      g (algebraMap Ω F e) + k * g z + ∑ ξ ∈ m.support, m ξ * g (z - algebraMap Ω F ξ) + g u := by
  have h1 : ∀ ξ ∈ m.support, (z - algebraMap Ω F ξ) ^ m ξ ≠ 0 := fun ξ hξ => zpow_ne_zero _ (hm ξ hξ)
  have h2 : m.prod (fun ξ j => (z - algebraMap Ω F ξ) ^ j) ≠ 0 := Finset.prod_ne_zero_iff.2 h1
  have h3 := mul_ne_zero (zpow_ne_zero k hz) h2
  rw [Algebra.smul_def, h _ _ ((map_ne_zero _).2 he) (mul_ne_zero h3 hu), h _ _ h3 hu, h _ _ (zpow_ne_zero k hz) h2,
    h.v802288 hz, Finsupp.prod, h.v227210 _ _ h1, Finset.sum_congr rfl fun ξ hξ => h.v802288 (hm ξ hξ) (m ξ)]
  ring

theorem transfer {R : Type} [CommRing R] (M : w289150 Ω F S) (β : S.w931005) (m : Ω →₀ ℤ) (o : w877358 Ω F → ℤ)
    (g : w877358 Ω F → R) (g' : Ω → R) (hm : ∀ ξ ∈ m.support, ∃! x, M.Over x β ∧ x.val (M.par β) = ξ)
    (ho : ∀ x, M.Over x β → o x = m (x.val (M.par β)))
    (hg : ∀ x, M.Over x β → o x ≠ 0 → g x = g' (x.val (M.par β))) :
    ∑ᶠ (x) (_ : M.Over x β), (o x : R) * g x = ∑ ξ ∈ m.support, (m ξ : R) * g' ξ := by
  choose pt w167635 huniq using hm
  rw [finsum_cond_eq_sum_of_cond_iff (fun x => (o x : R) * g x) (p := fun x => M.Over x β)
    (t := m.support.attach.image fun ξ => pt ξ.1 ξ.2), Finset.sum_image,
    ← Finset.sum_attach m.support]
  · refine Finset.sum_congr rfl fun ξ _ => ?_
    obtain ⟨h1, h2⟩ := w167635 ξ.1 ξ.2
    have h3 := ho _ h1
    rw [h2] at h3
    rw [hg _ h1 (h3 ▸ Finsupp.mem_support_iff.1 ξ.2), h2, h3]
  · intro ξ _ w005195 _ h
    exact Subtype.ext ((w167635 ξ.1 ξ.2).2.symm.trans ((congrArg (fun x => w877358.val x (M.par β)) h).trans
      (w167635 w005195.1 w005195.2).2))
  · intro x hx
    constructor
    · intro h
      have h0 : x.val (M.par β) ∈ m.support := by
        rw [Finsupp.mem_support_iff, ← ho x h]
        rintro h0
        simp [h0] at hx
      exact Finset.mem_image.2 ⟨⟨_, h0⟩, Finset.mem_attach _ _, (huniq _ h0 x ⟨h, rfl⟩).symm⟩
    · intro h
      obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 h
      exact (w167635 ξ.1 ξ.2).1

variable [w030724 Ω F] {t : Ω}

theorem v319415 (k : w032377) (ht : v696127 L t) (X : Frame Ω F) {b : w267866 L t} {M : w289150 Ω F S} (hM : w690427 b.1 M)
    (β : S.w931005) {f : F} (hf : f ≠ 0) : ∃ (ε : ℝ) (j : ℤ) (m : Ω →₀ ℤ), (β ∉ S.v259673 → j = 0) ∧
      (∀ ξ ∈ m.support, ∃! x, M.Over x β ∧ x.val (M.par β) = ξ) ∧
      (∀ x, M.Over x β → x.v121985 f = m (x.val (M.par β))) ∧ w553964 (M.v β.1 f) = ε ∧
      (M.v276258 Ω β f : ℝ) = j + ∑ ξ ∈ m.support, (m ξ : ℝ) ∧
      (β ∈ S.v259673 → w553964 (M.v (S.w224517 β).1 f) = ε + j * M.v725453 β + ∑ ξ ∈ m.support, m ξ * w553964 (b.1 ξ) ∧
        (M.v276258 Ω (S.w224517 β) f : ℝ) = -j) ∧
      ∀ x, M.Over x β → x.v121985 f = 0 → w553964 (b.1 (x.val f)) =
        ε + j * w553964 (b.1 (x.val (M.par β))) + ∑ ξ ∈ m.support, m ξ * w553964 (b.1 (x.val (M.par β) - ξ)) := by
  have hC := k.w482450
  have hV := k.v508934 ht hM
  obtain ⟨e, j, m, u, he, hj, hm, hu, rfl, ho⟩ := k.loc.factor L Ω F t ht X b S M hM β f hf
  obtain ⟨-, c2, w915672, -⟩ := k.loc.coord L Ω F t ht X b S M hM β
  obtain ⟨d1, d2, -⟩ := k.loc.clear L Ω F t ht X b S M hM β
  have hz : M.par β ≠ 0 := fun h => by simp [h] at w915672
  have hξ : ∀ ξ ∈ m.support, M.par β - algebraMap Ω F ξ ≠ 0 := fun ξ hξ h => by
    have := (d1 ξ (hm ξ hξ)).1
    simp [h] at this
  have hu1 := hu.2 β (by simp)
  have w721173 : w687055 fun a => (M.v276258 Ω β a : ℝ) := fun a a' ha ha' => by simp [hV.w681958 β a a' ha ha']
  have s1 : ∀ a, M.v β.1 a = 1 → M.v276258 Ω β a = β.2.v121985 (M.red β.1 a) := fun a ha => by
    simpa using hV.w697669 β a 1 (by simpa using ha)
  have e1 := v891008 w721173 j m he hz hξ hu.v915263
  simp only [hV.w461952 β e he, s1 _ w915672, (hM.par β).2.1, s1 _ hu1.1,
    β.2.w990165 hC hu1.2] at e1
  rw [Finset.sum_congr rfl (g := fun ξ => (m ξ : ℝ)) fun ξ hξ => by
    rw [s1 _ (d1 ξ (hm ξ hξ)).1, (d1 ξ (hm ξ hξ)).2.1, (hM.par β).2.1]; simp] at e1
  refine ⟨w553964 (b.1 e), j, m, hj, fun ξ hξ => c2 ξ (hm ξ hξ), ho, ?_, by simpa using e1, fun hβ => ⟨?_, ?_⟩, ?_⟩
  · have := v891008 (w822511 (M.v β.1)) j m he hz hξ hu.v915263
    rw [Finset.sum_eq_zero fun ξ hξ => by rw [(d1 ξ (hm ξ hξ)).1, w094607, mul_zero]] at this
    simpa [hM.ext, w915672, hu1.1, w094607] using this
  · have := v891008 (w822511 (M.v (S.w224517 β).1)) j m he hz hξ hu.v915263
    rw [Finset.sum_congr rfl (g := fun ξ => (m ξ : ℝ) * w553964 (b.1 ξ)) fun ξ hξ => by
      rw [(d1 ξ (hm ξ hξ)).2.2 hβ]] at this
    simpa [hM.ext, hu.w218358, w094607, w289150.v725453] using this
  · have h1 := k.v739766 ht hM β hf
    have h2 := transfer (R := ℤ) M β m _ (fun _ => 1) (fun _ => 1) (fun ξ hξ => c2 ξ (hm ξ hξ)) ho fun _ _ _ => rfl
    simp only [Int.cast_id, mul_one] at h2
    rw [h2, if_pos hβ] at h1
    have h3 := congrArg (Int.cast : ℤ → ℝ) h1
    push_cast at h3 e1
    linarith
  · intro x hx h0
    have hp : x.v494659 0 (M.par β) := (hM.par β).1.1 x hx
    rw [← w418042 b.1 h0, v891008 (w902728 hC b.1 x) j m he hz hξ hu.v915263,
      w418042 b.1 (hC.w041664 Ω F x e he), x.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526,
      w418042 b.1 (hu.1 x hx).1, v619529.w737106 b.1 (hu.1 x hx).2, w094607, add_zero]
    congr 1
    · congr 1
      by_cases hβ : β ∈ S.v259673
      · rw [w418042 b.1 (d2 hβ x hx)]
      · simp [hj hβ]
    · refine Finset.sum_congr rfl fun ξ h => ?_
      have w573381 : x.val (M.par β - algebraMap Ω F ξ) = x.val (M.par β) - ξ := by
        rw [x.v701206 hC hp (x.w133803 hC.w041664 ξ), x.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]
      have w713276 : x.val (M.par β) - ξ ≠ 0 := fun h' => Finsupp.mem_support_iff.1 h (by
        rw [← sub_eq_zero.1 h', ← ho x hx, h0])
      rw [w418042 b.1 ((x.v385516 hC (hξ ξ h)
        (x.w305260 hC.w633397 hC.w252861 hp (x.w133803 hC.w041664 ξ))).1 (w573381 ▸ w713276)), w573381]

end v719381

theorem w587450 : w336304 := by
  intro k L Ω F _ _ _ _ _ _ t ht X b S M hM β f f' hf hf' hd
  obtain ⟨ε, j, m, a1, a2, a3, w560602, w531508, w142267, a7⟩ := v719381.v319415 k ht X hM β hf
  obtain ⟨ε', j', m', w747348, w583709, w462446, w810668, w623347, w355749, w331617⟩ := v719381.v319415 k ht X hM β hf'
  have hs : ∑ ξ ∈ m.support, (m ξ : ℝ) * ∑ w005195 ∈ m'.support, m' w005195 * w553964 (b.1 (ξ - w005195)) =
      ∑ w005195 ∈ m'.support, (m' w005195 : ℝ) * ∑ ξ ∈ m.support, m ξ * w553964 (b.1 (w005195 - ξ)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w005195 _ => Finset.sum_congr rfl fun ξ _ => ?_
    rw [b.1.map_sub_swap]
    ring
  unfold w748775
  rw [v719381.transfer M β m _ _ (fun ξ => ε' + j' * w553964 (b.1 ξ) + ∑ w005195 ∈ m'.support, m' w005195 * w553964 (b.1 (ξ - w005195))) a2 a3
      fun x hx h => w331617 x hx ((hd x hx).resolve_left h),
    v719381.transfer M β m' _ _ (fun ξ => ε + j * w553964 (b.1 ξ) + ∑ w005195 ∈ m.support, m w005195 * w553964 (b.1 (ξ - w005195))) w583709 w462446
      fun x hx h => a7 x hx ((hd x hx).resolve_right h), w560602, w810668, w531508, w623347]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_left_comm _ (j : ℝ), mul_left_comm _ (j' : ℝ),
    ← Finset.mul_sum, hs]
  by_cases hβ : β ∈ S.v259673
  · rw [if_pos hβ, if_pos hβ, (w142267 hβ).1, (w142267 hβ).2, (w355749 hβ).1, (w355749 hβ).2]
    ring
  · rw [if_neg hβ, if_neg hβ, a1 hβ, w747348 hβ]
    push_cast
    ring

end w439130.w893729.Inter

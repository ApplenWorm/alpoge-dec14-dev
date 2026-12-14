import P.M11548
import P.M51342
import P.M51928

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879 w481257
open scoped NNReal Classical Matrix

theorem w469570 : w371878 := by
  intro k w265582 w744769 w228464 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA
  set X := E.X with hX
  have hC := k.w482450
  have hM : w887255 X b.1 M := hP.model
  have hpre := hM.pre
  have hF : w872074 X b.1 M := v075138 k hB X b M hM
  have hsub : P ⊆ S.v259673 := hP.sub
  have := hB.char
  have hb2 : b.1 2 = 1 := by
    have h := b.v328374 (a := (2 : L)) two_ne_zero
    rwa [map_ofNat] at h
  have w579418 : ∀ y, X.v163401 y 0 = 0 := fun y => by simpa using (hC.w848692 Ω F X y 0 0 0).2
  have := hC.w807625 Ω F
  choose! Y Y' w569949 w373938 w033136 w327811 w121443 w242385 using
    fun β (hβ : β ∈ P) => w744769 L Ω F t hB X b S M hpre β (hsub hβ) _ (hA.width β hβ)
  obtain ⟨D, w547519, hinj, hD⟩ := w228464 L Ω F t hB hg X b S M hM
  have hx0 : X.x ≠ 0 := fun h => by
    have := X.hD
    rw [h, map_zero] at this
    exact zero_ne_one this
  set w715144 := (hC.w907986 Ω F X.x hx0).toFinset with w268958
  have w502788 : ∀ y j, y ∉ w715144 → E.v674267 y.R j = 0 := by
    intro y j hy
    have h0 : y.v121985 X.x = 0 := by simpa [w715144] using hy
    have hmem : X.x ∈ y.R := (hC.w130204 Ω F y X.x).2 (Or.inr h0.ge)
    exact ite_eq_left hmem
  set w100351 := P.biUnion fun β => ({Y β, Y' β} : Finset (w877358 Ω F)) with w619914
  have w039975 : ∀ y, y ∈ w100351 ↔ ∃ β ∈ P, y = Y β ∨ y = Y' β := by
    intro y
    simp [w100351]
  have w301712 : ∀ y, y ∉ w100351 → ∀ β ∈ P, y ≠ Y β ∧ y ≠ Y' β := fun y hy β hβ =>
    ⟨fun e => hy ((w039975 y).2 ⟨β, hβ, Or.inl e⟩), fun e => hy ((w039975 y).2 ⟨β, hβ, Or.inr e⟩)⟩
  have w423175 : ∀ q ∈ X.R 2 0, ∀ y : w877358 Ω F, y.v494659 (-(2 * X.K y)) q := by
    intro q hq y
    have := (hC.w335429 Ω F _ q).1 hq y
    simpa [Frame.R] using this
  have hw0 : ∀ k, w k ≠ 0 := fun k h => by
    have h1 := hA.on.apply k
    simp only [h, inv_zero, zero_smul] at h1
    rw [hA.on.v558892] at h1
    exact zero_ne_one h1
  let ψ : Fin ρ → F →ₗ[Ω] Ω := fun j => ∑ y ∈ w715144, w231981 X hC y (E.v674267 y.R j) -
    ∑ β ∈ P, if j = io β then w231981 X hC (Y β) (w148658 X M β) + w231981 X hC (Y' β) (w148658 X M β) else 0
  have hψ : ∀ j q, ψ j q = ∑ y ∈ w715144, X.v163401 y (E.v674267 y.R j * q) - ∑ β ∈ P,
      if j = io β then X.v163401 (Y β) (w148658 X M β * q) + X.v163401 (Y' β) (w148658 X M β * q) else 0 := by
    intro j q
    simp only [ψ, LinearMap.sub_apply, LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs <;> simp [w472541]
  have w637352 : ∀ j k, ∑ y ∈ w715144, X.v163401 y (E.v674267 y.R j * η k) = if j = k then 1 else 0 := by
    intro j k
    rw [← hE.dual j k, finsum_eq_sum_of_support_subset _ (s := w715144) ?_]
    intro y hy
    by_contra h
    exact (Function.mem_support.1 hy) (by rw [w502788 y j h, zero_mul, w579418])
  have hbound : ∀ j k, b.1 (ψ j (η k)) ≤ b.1 (w k) := by
    intro j k
    rw [hψ, w637352]
    by_cases hj : ∃ β ∈ P, io β = j
    · obtain ⟨β, hβ, rfl⟩ := hj
      have hsum : (∑ β' ∈ P, if io β = io β' then X.v163401 (Y β') (w148658 X M β' * η k) +
          X.v163401 (Y' β') (w148658 X M β' * η k) else 0) =
          X.v163401 (Y β) (w148658 X M β * η k) + X.v163401 (Y' β) (w148658 X M β * η k) := by
        rw [Finset.sum_eq_single_of_mem β hβ]
        · exact ite_eq_left rfl
        · intro β' hβ' w713276
          exact ite_eq_right fun e => w713276 (hA.inj hβ' hβ e.symm)
      rw [hsum]
      refine w479437 X M hC hF hb2 (hsub hβ) (hw0 _) (w373938 β hβ) (w033136 β hβ) (w242385 β hβ)
        (fun a ha h => (w121443 β hβ a ha).1 h) (hw0 k) ?_ ?_
      · by_cases hk : io β = k
        · exact Or.inr ⟨by rw [hk], ite_eq_left hk⟩
        · exact Or.inl (ite_eq_right hk)
      · obtain ⟨a, ha, a', ha', he⟩ := hA.value β hβ k
        refine ⟨a, ha, a', ha', ?_⟩
        rw [← he]
        congr 1
        by_cases hk : io β = k
        · simp [hk]
        · simp [hk, Ne.symm hk]
    · simp only [not_exists, not_and] at hj
      have hsum : (∑ β ∈ P, if j = io β then X.v163401 (Y β) (w148658 X M β * η k) +
          X.v163401 (Y' β) (w148658 X M β * η k) else 0) = 0 :=
        Finset.sum_eq_zero fun β hβ => ite_eq_right fun e => hj β hβ e.symm
      rw [hsum, sub_zero]
      by_cases hk : j = k
      · subst hk
        rw [ite_eq_left rfl, hA.one j hj]
      · rw [ite_eq_right hk, map_zero]
        exact zero_le
  have w022619 : ∀ j (q : X.R 2 0), b.1 ((ψ j).domRestrict (X.R 2 0) q) ≤ w460837 X 2 b.1 q.1 := fun j q => by
    rw [LinearMap.domRestrict_apply]
    exact w665908 b.1 _ hA.on (ψ j) (hbound j) (by rw [hE.span]; exact q.2)
  choose cs w521865 hcs using fun j => hD ((ψ j).domRestrict (X.R 2 0)) (w022619 j)
  have w259847 : ∀ y (f g : F), X.v163401 y (f - g) = X.v163401 y f - X.v163401 y g := by
    intro y f g
    have e : f - g = f + algebraMap Ω F (-1) * g := by simp [sub_eq_add_neg]
    rw [e, (hC.w848692 Ω F X y _ _ 0).1, (hC.w848692 Ω F X y _ 0 (-1)).2]
    ring
  have hdisj : (P : Set S.w931005).PairwiseDisjoint fun β => ({Y β, Y' β} : Finset (w877358 Ω F)) := by
    intro β hβ β' hβ' w713276
    refine Finset.disjoint_left.2 fun y hy hy' => ?_
    have ho : M.Over y β := by
      rcases Finset.mem_insert.1 hy with e | e
      · exact e ▸ w373938 β hβ
      · exact (Finset.mem_singleton.1 e) ▸ w033136 β hβ
    have ho' : M.Over y β' := by
      rcases Finset.mem_insert.1 hy' with e | e
      · exact e ▸ w373938 β' hβ'
      · exact (Finset.mem_singleton.1 e) ▸ w033136 β' hβ'
    rcases M.w456593 ho ho' with e | e
    · exact w713276 e.symm
    · exact hA.edge β hβ (e ▸ hβ')
  have w945060 : ∀ y ∈ w100351, M.sp y ∈ S.v259673 := by
    intro y hy
    obtain ⟨β, hβ, e⟩ := (w039975 y).1 hy
    have ho : M.Over y β := by
      rcases e with e | e
      · exact e ▸ w373938 β hβ
      · exact e ▸ w033136 β hβ
    rcases ho with e | e
    · exact e ▸ hsub hβ
    · exact e ▸ S.w093545.2 (hsub hβ)
  have w768792 : Disjoint w100351 D := Finset.disjoint_left.2 fun y hy w492350 => w547519 y w492350 (w945060 y hy)
  set w744042 := w715144 ∪ w100351 ∪ D with w962639
  have w303840 : ∀ j, ∀ q ∈ X.R 2 0,
      ∑ y ∈ w744042, X.v163401 y ((E.v674267 y.R j - w061942 X M P io D cs (M.sp y) j) * q) = 0 := by
    intro j q hq
    have w985840 := w423175 q hq
    simp only [sub_mul, w259847, Finset.sum_sub_distrib]
    have h1 : ∑ y ∈ w744042, X.v163401 y (E.v674267 y.R j * q) = ∑ y ∈ w715144, X.v163401 y (E.v674267 y.R j * q) := by
      refine (Finset.sum_subset (fun y hy => ?_) fun y _ hy => ?_).symm
      · simp [w744042, hy]
      · rw [w502788 y j hy, zero_mul, w579418]
    have h2 : ∑ y ∈ w744042, X.v163401 y (w061942 X M P io D cs (M.sp y) j * q) =
        ∑ y ∈ w100351 ∪ D, X.v163401 y (w061942 X M P io D cs (M.sp y) j * q) := by
      refine (Finset.sum_subset (fun y hy => ?_) fun y _ hy => ?_).symm
      · rcases Finset.mem_union.1 hy with h | h <;> simp [w744042, h]
      · have w328037 : y ∉ w100351 := fun h => hy (Finset.mem_union_left _ h)
        have w492350 : y ∉ D := fun h => hy (Finset.mem_union_right _ h)
        exact hC.w921809 Ω F X y _ (y.w826404 (le_of_eq (by ring)) (y.w058150 hC.w633397
          (w836109 X M hC hF hsub cs w327811 y (w301712 y w328037) w492350 j) (w985840 y)))
    have h3 : ∑ y ∈ D, X.v163401 y (w061942 X M P io D cs (M.sp y) j * q) = ψ j q := by
      have := hcs j ⟨q, hq⟩
      rw [LinearMap.domRestrict_apply] at this
      rw [this]
      exact Finset.sum_congr rfl fun y hy => w162152 X M hC hF hsub w547519 hinj cs hy j (w985840 y)
    have h4 : ∑ y ∈ w100351, X.v163401 y (w061942 X M P io D cs (M.sp y) j * q) = ∑ β ∈ P,
        if j = io β then X.v163401 (Y β) (w148658 X M β * q) + X.v163401 (Y' β) (w148658 X M β * q) else 0 := by
      rw [w619914, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [Finset.sum_pair (w569949 β hβ), w000373 X M hC hF hsub hA.w224517 w547519 cs hβ (w373938 β hβ) j (w985840 _),
        w000373 X M hC hF hsub hA.w224517 w547519 cs hβ (w033136 β hβ) j (w985840 _)]
      split_ifs <;> simp
    rw [h1, h2, Finset.sum_union w768792, h3, h4, hψ]
    ring
  have hR : X.R 1 (-(-X.K)) = X.R 2 0 := by
    simp only [Frame.R, neg_neg, one_smul, two_smul, add_zero]
  have hf : ∀ j, ∃ f : F, ∀ y : w877358 Ω F, y.v494659 (X.K y) (f - (E.v674267 y.R j - w061942 X M P io D cs (M.sp y) j)) := by
    intro j
    obtain ⟨f, w660186, hout⟩ := (hC.w055158 Ω F X (-X.K) w744042
      (fun y => E.v674267 y.R j - w061942 X M P io D cs (M.sp y) j)).2 fun q hq => w303840 j q (hR ▸ hq)
    refine ⟨f, fun y => ?_⟩
    by_cases hy : y ∈ w744042
    · simpa using w660186 y hy
    · have hyx : y ∉ w715144 := fun h => hy (by simp [w744042, h])
      have w328037 : y ∉ w100351 := fun h => hy (by simp [w744042, h])
      have w492350 : y ∉ D := fun h => hy (by simp [w744042, h])
      rw [w502788 y j hyx, zero_sub, sub_neg_eq_add]
      exact hC.w252861 Ω F y _ _ _ (by simpa using hout y hy)
        (w836109 X M hC hF hsub cs w327811 y (w301712 y w328037) w492350 j)
  choose f hf using hf
  refine ⟨f, fun β j => f j + w061942 X M P io D cs β j, ⟨?_, ?_, ?_⟩⟩
  ·
    intro β y hy j
    have hg0 := hF.w704880 β
    have hinv : y.v494659 (-(X.K y)) (M.gen X β)⁻¹ := by
      rw [y.w428718 (inv_ne_zero hg0), y.w926864 hC.w633397 hg0, hF.w083519 β y hy]
    have hsplit : (E.v674267 y.R j - (f j + w061942 X M P io D cs β j)) / M.gen X β =
        -(f j - (E.v674267 y.R j - w061942 X M P io D cs (M.sp y) j)) * (M.gen X β)⁻¹ +
          (w061942 X M P io D cs (M.sp y) j - w061942 X M P io D cs β j) / M.gen X β := by
      field_simp
      ring
    rw [hsplit]
    refine hC.w252861 Ω F y _ _ _ ?_ ?_
    · have := y.w058150 hC.w633397 (y.w621548 hC.w633397 (hf j y)) hinv
      simpa using this
    · rcases M.w456593 hy (M.w827493 y) with e | e
      · rw [e, sub_self, zero_div]
        exact y.w919951 _
      · rw [e, w760752 X M hsub hA.w224517 w547519 cs hF.node β j, add_sub_cancel_left]
        split_ifs with h
        · have w526626 : β ∈ S.v259673 := h.1.elim (fun h => hsub h) fun h => S.w093545.1 (hsub h)
          obtain ⟨-, hx, hy', -⟩ := hF.node β w526626
          have hxy := mul_ne_zero hx hy'
          have e2 : M.gen X β / (M.par β * M.par (S.w224517 β)) / M.gen X β = (M.par β * M.par (S.w224517 β))⁻¹ := by
            field_simp
          rw [e2, y.w428718 (inv_ne_zero hxy), y.w926864 hC.w633397 hxy, hC.w633397 Ω F y _ _ hx hy',
            hF.clear β w526626 y hy, hF.clear _ (S.w093545.2 w526626) y (M.w506214.2 hy)]
          simp
        · rw [zero_div]
          exact y.w919951 _
  ·
    intro β j
    rw [add_sub_cancel_left]
    unfold w061942
    rw [add_div]
    refine (M.v β.1).map_add_le ?_ ?_
    · split_ifs with h
      · have w526626 : β ∈ S.v259673 := h.1.elim (fun h => hsub h) fun h => S.w093545.1 (hsub h)
        obtain ⟨-, hx, -, hxy⟩ := hF.node β w526626
        have e2 : w148658 X M β / M.gen X β = (M.par β * (M.par β - M.par (S.w224517 β)))⁻¹ := by
          unfold w148658
          have := hF.w704880 β
          field_simp
        rw [e2, map_inv₀, map_mul, hF.w019179 β,
          Valuation.map_sub_eq_of_lt_left _ (by rw [hF.w019179 β]; exact hF.w945417 β w526626), hF.w019179 β]
        simp
      · rw [zero_div, map_zero]
        exact zero_le
    · rw [w039897, Finset.sum_div]
      refine (M.v β.1).map_sum_le fun y hy => ?_
      obtain ⟨-, w217862⟩ := Finset.mem_filter.1 hy
      have w330382 : M.Over y β := by
        rw [← w217862]
        exact M.w827493 y
      have hlt : M.v β.1 (algebraMap Ω F (y.val (M.par β))) < M.v β.1 (M.par β) := by
        rw [hF.ext, hF.w019179 β]
        exact hF.mid β y w330382
      have hz : M.v β.1 (M.par β - algebraMap Ω F (y.val (M.par β))) = 1 := by
        rw [Valuation.map_sub_eq_of_lt_left _ hlt, hF.w019179 β]
      have w333658 : M.par β - algebraMap Ω F (y.val (M.par β)) ≠ 0 := fun h => by
        rw [h, map_zero] at hz
        exact zero_ne_one hz
      have e2 : algebraMap Ω F (cs j y) * (M.gen X β / (M.par β - algebraMap Ω F (y.val (M.par β)))) /
          M.gen X β = algebraMap Ω F (cs j y) * (M.par β - algebraMap Ω F (y.val (M.par β)))⁻¹ := by
        have := hF.w704880 β
        field_simp
      rw [e2, map_mul, map_inv₀, hz, inv_one, mul_one, hF.ext]
      exact w521865 j y
  ·
    intro β j
    rw [w760752 X M hsub hA.w224517 w547519 cs hF.node β j]
    ring

end w439130.w893729.v024315

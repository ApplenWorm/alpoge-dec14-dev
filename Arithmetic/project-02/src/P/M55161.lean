import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w687634 : w289284 := by
  intro T w482950 hW w833363 L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS E hE
  have hC := T.w537204.w482450
  have hP := hM.pre
  have sk := T.loc.skel L S
  have w779923 := T.w537204.form.w702814 L Ω F t hB X b S M hP
  have w283160 := (w482950 L Ω F t hB X b S M hP 15).1
  have wr := (hW L Ω F t hB X b S M hP).1
  have en : ∀ {β}, β ∈ S.w076362 ↔ β ∈ S.v259673 ∧ 0 < S.d β.1 := Finset.mem_filter
  have w050901 : ∀ (γ : S.w931005) (y : S.K γ.1), y ≠ 0 → γ.2.v121985 y = 0 → γ.2.val y ≠ 0 := fun γ y h0 h =>
    (γ.2.v385516 hC h0 ((γ.2.w428718 h0).mpr h.ge)).mpr h
  have key : ∀ q ∈ v142819 X b.1 15, ∀ γ : S.w931005, ∃ u : S.K γ.1, u ≠ 0 ∧ γ.2.v121985 u = 0 ∧
      v951689 X M 15 γ q = M.w785338 X ((15 : ℕ) : ℤ) q γ.1 * S.gen γ ^ ((15 : ℕ) : ℤ) * u := by
    intro q hq γ
    obtain ⟨u, u0, u1, -, hu⟩ := (w779923 γ ((15 : ℕ) : ℤ) q).2.2.2
    have e1 := (w779923 γ ((15 : ℕ) : ℤ) q).1
    rw [zpow_natCast] at e1 hu
    exact ⟨u, u0, u1, hu (e1 ▸ ((w283160 q).mp hq γ).2.1)⟩
  have w226146 : ∀ q ∈ v142819 X b.1 15, ∀ γ : S.w931005, v951689 X M 15 γ q ≠ 0 → M.w785338 X ((15 : ℕ) : ℤ) q γ.1 ≠ 0 := by
    intro q hq γ h h0
    obtain ⟨u, -, -, e⟩ := key q hq γ
    exact h (by rw [e, h0, zero_mul, zero_mul])
  let pt : S.ι → S.w931005 := fun i => ⟨i, (S.w883876 hC.w807625 i).nonempty.some⟩
  have w768780 : ∀ i, pt i ∉ S.v259673 := fun i => (S.w883876 hC.w807625 i).nonempty.some_mem
  let Z₁ : Finset S.w931005 := S.w076362 ∪ (Finset.univ.filter fun i => 0 < S.d i).image pt
  have pt₁ : ∀ i, 0 < S.d i → pt i ∈ Z₁ := fun i hi =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem pt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
  have w641926 : ∀ γ ∈ Z₁, 0 < S.d γ.1 := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h | h
    · exact (en.mp h).2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
  obtain ⟨s, hs, hs1, -⟩ := w833363 L Ω F t hB hg X b S M hM hS Z₁ w641926
  have w151058 := (wr s hs).1
  have w632544 : ∀ i, 0 < S.d i → M.w785338 X ((15 : ℕ) : ℤ) s i ≠ 0 := fun i hi =>
    w226146 s w151058 (pt i) (hs1 (pt i) (pt₁ i hi)).1
  let A : ∀ i, Set (w877358 L (S.K i)) := fun i =>
    {P | 0 < S.d i ∧ (P.v121985 (M.w785338 X ((15 : ℕ) : ℤ) s i) ≠ 0 ∨ ((S.X i).K + S.w426872 i) P ≠ 0)}
  have hA : ∀ i, (A i).Finite := by
    intro i
    by_cases hi : 0 < S.d i
    · refine ((hC.w907986 L (S.K i) _ (w632544 i hi)).union
        ((S.X i).K + S.w426872 i).support.finite_toSet).subset ?_
      rintro P ⟨-, h | h⟩
      · exact Or.inl h
      · exact Or.inr (Finsupp.mem_support_iff.mpr h)
    · exact Set.finite_empty.subset fun P hP => hi hP.1
  let w381933 : Set S.w931005 := {γ | γ ∉ S.v259673 ∧ 0 < S.d γ.1 ∧ γ.2.val (v951689 X M 15 γ s) = 0}
  have w796781 : w381933.Finite := by
    refine (Set.finite_iUnion fun i => (hA i).image (Sigma.mk i)).subset ?_
    rintro ⟨i, P⟩ ⟨-, hd, w573381⟩
    refine Set.mem_iUnion.mpr ⟨i, P, ⟨hd, ?_⟩, rfl⟩
    by_contra hc
    push Not at hc
    obtain ⟨u, u0, u1, e⟩ := key s w151058 ⟨i, P⟩
    obtain ⟨w586492, g1⟩ := sk.2.2.1 ⟨i, P⟩
    have w575353 := w632544 i hd
    have h2 : (S.X i).K P + S.w426872 i P = 0 := by simpa using hc.2
    have m0 : M.w785338 X ((15 : ℕ) : ℤ) s i * S.gen ⟨i, P⟩ ^ ((15 : ℕ) : ℤ) ≠ 0 :=
      mul_ne_zero w575353 (zpow_ne_zero _ w586492)
    refine w050901 ⟨i, P⟩ _ ?_ ?_ w573381
    · rw [e]
      exact mul_ne_zero m0 u0
    · rw [e, hC.w633397 _ _ P _ _ m0 u0, hC.w633397 _ _ P _ _ w575353 (zpow_ne_zero _ w586492),
        P.w674486 hC.w633397 w586492]
      simp only at g1
      rw [g1, h2, u1, hc.1]
      simp
  let Z₂ : Finset S.w931005 := (S.w076362 \ E) ∪ w796781.toFinset
  have w369588 : ∀ γ ∈ Z₂, 0 < S.d γ.1 := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h | h
    · exact (en.mp (Finset.mem_sdiff.mp h).1).2
    · exact ((w796781.mem_toFinset).mp h).2.1
  obtain ⟨r, hr, hr1, w367731⟩ := w833363 L Ω F t hB hg X b S M hM hS Z₂ w369588
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < S.d i := by
    by_contra h
    push Not at h
    have h1 := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
    rw [T.loc.degree L Ω F t hB X b S M hP] at h1
    omega
  have s0 : s ≠ 0 := by
    rintro rfl
    apply (hs1 (pt i₀) (pt₁ i₀ hi₀)).1
    simp only [v951689, zero_mul]
    exact hM.tow398337.w239868 _
  have w875373 : ∀ β ∈ S.w076362, ∀ y : S.K β.1, w564828 β y → β.2.v121985 y = 1 := fun β hβ y h => by
    simpa [(en.mp hβ).1] using h.2
  refine ⟨s, hs, r, hr, ⟨⟨w151058, (wr r hr).1, s0⟩, fun β hβ => ⟨(wr s hs).2 β hβ, (wr r hr).2 β hβ⟩,
    fun β hβ => ⟨?_, ?_⟩, fun β hβ w745764 => ⟨?_, ?_⟩, fun β hn hd => ?_⟩⟩
  · exact w875373 β (hE hβ) _ (hs1 β (Finset.mem_union_left _ (hE hβ)))
  · refine w367731 β (en.mp (hE hβ)).1 fun h => ?_
    rcases Finset.mem_union.mp h with h | h
    · exact (Finset.mem_sdiff.mp h).2 hβ
    · exact ((w796781.mem_toFinset).mp h).1 (en.mp (hE hβ)).1
  · exact w875373 β hβ _ (hs1 β (Finset.mem_union_left _ hβ))
  · exact w875373 β hβ _ (hr1 β (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hβ, w745764⟩)))
  · by_cases w573381 : β.2.val (v951689 X M 15 β s) = 0
    · right
      have h := hr1 β (Finset.mem_union_right _ ((w796781.mem_toFinset).mpr ⟨hn, hd, w573381⟩))
      exact w050901 β _ h.1 (by simpa [hn] using h.2)
    · exact Or.inl w573381

end w439130.w893729.Loc

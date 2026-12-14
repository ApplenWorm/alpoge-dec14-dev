import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

open w439130.V.w052580 in
theorem w564796 (w225687 : w189488) {K : Type} [Field K] [Algebra ℂ K]
    {X : v827334 ℂ K} {P : Fin (X.M + 1) → ℂ} (hP : w405265 X P) {r : K} {v v' : ℂ}
    (h : w271602 X r P v) (h' : w271602 X r P v') : v = v' := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  obtain ⟨q, ev, -, w000881⟩ := w225687 ℂ K X P b hP hb
  obtain ⟨m, rfl⟩ := (w000881 r v).1 h
  obtain ⟨m', rfl⟩ := (w000881 r v').1 h'
  rfl

open w439130.V.w052580 in
theorem w920083 (w225687 : w189488) {K : Type} [Field K] [Algebra ℂ K]
    {X : v827334 ℂ K} {P : Fin (X.M + 1) → ℂ} (hP : w405265 X P) {r : K} {v : ℂ} (hr : r ≠ 0)
    (h0 : w271602 X r P 0) (h1 : w271602 X r⁻¹ P v) : False := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  obtain ⟨q, ev, -, w000881⟩ := w225687 ℂ K X P b hP hb
  obtain ⟨m, hm⟩ := (w000881 r 0).1 h0
  obtain ⟨m', hm'⟩ := (w000881 _ v).1 h1
  have e : (⟨r, m⟩ : v807956 q) * ⟨r⁻¹, m'⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hr)
  have := congrArg ev e
  rw [map_mul, map_one, hm, hm', zero_mul] at this
  exact zero_ne_one this

open w439130.V.w052580 in
theorem w812020 (scale : w816080) {K : Type} [Field K] [Algebra ℂ K] {X : v827334 ℂ K}
    {r : K} {P : Fin (X.M + 1) → ℂ} {a v : ℂ} (ha : a ≠ 0) (w573381 : w271602 X r (a⁻¹ • P) v) :
    w271602 X r P v := by
  have := (scale ℂ K X _ a ha).2 r v w573381
  rwa [smul_inv_smul₀ ha] at this

open w439130.V.w052580 in
theorem w677180 {n : ℕ} (f : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (v : Fin n → ℂ)
    (l : Fin n) : f v l = ∑ a, v a * f (Pi.single a 1) l := by
  have e : v = ∑ a, v a • (Pi.single a 1 : Fin n → ℂ) := by
    ext m
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  simp [map_sum, Finset.sum_apply]

open w439130.V.w052580 in
theorem w961779 {K : Type} [Field K] [Algebra ℂ K] (X : v827334 ℂ K) :
    IsClosed (insert 0 {P | w405265 X P}) := by
  have e : insert 0 {P | w405265 X P} = ⋂ (G : MvPolynomial (Fin (X.M + 1)) ℂ) (e : ℕ)
      (_ : G.IsHomogeneous e) (_ : MvPolynomial.aeval X.x G = 0),
        {P | MvPolynomial.eval P G = 0} := by
    ext P
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro (rfl | hP) G e hG hx
      · rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
        by_contra h0
        have he : e = 0 := by simpa [eq_comm] using hG h0
        subst he
        have hC : G = MvPolynomial.C (G.coeff 0) := by
          by_cases w736210 : G = 0
          · subst w736210
            simp
          · exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (hG.totalDegree w736210)
        rw [hC, MvPolynomial.aeval_C] at hx
        exact h0 ((algebraMap ℂ K).injective (by simpa using hx))
      · simpa [MvPolynomial.coe_aeval_eq_eval] using hP.2 G e hG hx
    · intro h
      by_cases h0 : P = 0
      · exact Or.inl h0
      · exact Or.inr ⟨h0, fun G e hG hx => by
          simpa [MvPolynomial.coe_aeval_eq_eval] using h G e hG hx⟩
  rw [e]
  exact isClosed_iInter fun G => isClosed_iInter fun e => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_eq (MvPolynomial.continuous_eval G) continuous_const

open w439130.V.w052580 in
theorem w130126 (w225687 : w189488) (scale : w816080) (w151989 : w815477)
    {K : Type} [Field K] [Algebra ℂ K] {X : v827334 ℂ K} {p t : ℕ} {c : Fin t → K}
    {y : Fin t → Fin p → K} (w592256 : w502629 ℂ K (p + 1)) (hX : v316879 X)
    (hB : v702672 X c y) {P : Fin (X.M + 1) → ℂ} (hP : w405265 X P) :
    ∃ (b : Fin (X.M + 1)) (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K)
      (U : Set (Fin (p + 1) → ℂ)) (W : Set (Fin (X.M + 1) → ℂ))
      (ψ : (Fin (p + 1) → ℂ) → Fin (X.M + 1) → ℂ),
      P b ≠ 0 ∧ w449565 X b D z U W ψ ∧ (P b)⁻¹ • P ∈ W ∧ ∀ w ∈ U,
        (∃ v, w271602 X (v466245 D c y) (ψ w) v) ∧
          ∀ l, ∃ v, w271602 X (w886219 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) (ψ w) v := by
  classical
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  have hb' : ((P b)⁻¹ • P) b = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hb
  have hP' := (scale ℂ K X P (P b)⁻¹ (inv_ne_zero hb)).1 hP
  obtain ⟨q, ev, hq, w000881⟩ := w225687 ℂ K X _ b hP' (by rw [hb']; exact one_ne_zero)
  have val : ∀ r ∈ X.w461946 b q, ∃ v, w271602 X r ((P b)⁻¹ • P) v :=
    fun r hr => ⟨_, (w000881 r _).2 ⟨hr, rfl⟩⟩
  obtain ⟨z, D, hD, hz, hs, hf⟩ := hB b q hq
  obtain ⟨U, W, ψ, hψ, hW, hT⟩ := w151989 K X (p + 1) b _ D z
    (insert (v466245 D c y)
      (Finset.univ.image fun l => w886219 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i))
    w592256 hX hP' hb' hD (fun i => val _ (hz i).1)
    (fun i l => val _ ((hz i).2 _ (w784135 q (w752264 X b l))))
    (by
      intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact val _ hs
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hr
        exact val _ (hf l))
  exact ⟨b, D, z, U, W, ψ, hb, hψ, hW, fun w hw =>
    ⟨hT _ (Finset.mem_insert_self _ _) w hw, fun l => hT _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ l))) w hw⟩⟩

theorem w685623 : w085896 := by
  intro w821576 partition w561428 w225687 scale w437219 w151989 w252018 transition
    w494150 overlap K _ _ X p t c y D w592256 hX hB
  classical
  choose w128421 w026565 w476996 w018871 w521522 w825949 hb hch hW hreg using fun P : {P | w405265 X P} =>
    w130126 w225687 scale w151989 w592256 hX hB P.2
  obtain ⟨r, s, χ, hsum, hχ⟩ := partition (X.M + 1) {P | w405265 X P} w128421 w521522
    (w961779 X) (fun P hP a ha => (scale ℂ K X P a ha).1 hP)
    fun P => ⟨hb P, (hch P).isOpen.2, hW P⟩
  choose C w734784 hC w430986 using fun j => (hχ j).2.2
  have w208364 := fun i j => transition K X (p + 1) (w128421 (s j)) (w128421 (s i)) (w026565 (s j)) (w026565 (s i))
    (w476996 (s j)) (w476996 (s i)) (w018871 (s j)) (w018871 (s i)) (w521522 (s j)) (w521522 (s i)) (w825949 (s j)) (w825949 (s i))
    (hch (s j)) (hch (s i))
  choose T hT using fun i j => (w208364 i j).2
  have pt := fun j => (hch (s j)).point
  have inj : ∀ j, ∀ w ∈ w018871 (s j), ∀ w' ∈ w018871 (s j), w825949 (s j) w = w825949 (s j) w' → w = w' := by
    intro j w hw w' hw' he
    funext l
    refine w564796 w225687 (pt j w hw).1 ((hch (s j)).value w hw l) ?_
    rw [he]
    exact (hch (s j)).value w' hw' l
  obtain ⟨V, hV⟩ : ∃ V : Fin r → Fin r → Set (Fin (p + 1) → ℂ), ∀ i j, V i j =
      {w ∈ w018871 (s j) | w825949 (s j) w (w128421 (s i)) ≠ 0 ∧
        (w825949 (s j) w (w128421 (s i)))⁻¹ • w825949 (s j) w ∈ w521522 (s i)} := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin r → (Fin (p + 1) → ℂ) → ℂ, ∀ j, ∀ w ∈ w018871 (s j),
      w271602 X (v466245 (w026565 (s j)) c y) (w825949 (s j) w) (h j w) :=
    ⟨fun j w => Classical.epsilon (w271602 X (v466245 (w026565 (s j)) c y) (w825949 (s j) w)),
      fun j w hw => Classical.epsilon_spec (hreg (s j) w hw).1⟩
  obtain ⟨w296653, hbf⟩ : ∃ w296653 : Fin r → Fin (p + 1) → (Fin (p + 1) → ℂ) → ℂ, ∀ j l, ∀ w ∈ w018871 (s j),
      w271602 X (w886219 (w026565 (s j)) c y (w476996 (s j) l) * ∏ i ∈ Finset.univ.erase l, w476996 (s j) i)
        (w825949 (s j) w) (w296653 j l w) :=
    ⟨fun j l w => Classical.epsilon (w271602 X
        (w886219 (w026565 (s j)) c y (w476996 (s j) l) * ∏ i ∈ Finset.univ.erase l, w476996 (s j) i) (w825949 (s j) w)),
      fun j l w hw => Classical.epsilon_spec ((hreg (s j) w hw).2 l)⟩
  have w330382 : ∀ i j, ∀ w ∈ V i j, h j w = (fderiv ℂ (T i j) w).det * h i (T i j w) ∧
      ((∀ l, w l ≠ 0 ∧ T i j w l ≠ 0) → ∀ l, ∑ a, w296653 j a w / v926624 a w *
        fderiv ℂ (T i j) w (Pi.single a 1) l =
          (fderiv ℂ (T i j) w).det * (w296653 i l (T i j w) / v926624 l (T i j w))) := by
    intro i j w hw
    rw [hV] at hw
    obtain ⟨w616946, w713276, hmem⟩ := hw
    obtain ⟨hTU, w025198, -, w557112, hA⟩ := hT i j w w616946 w713276 hmem
    have sc : ∀ r v, w271602 X r (w825949 (s i) (T i j w)) v → w271602 X r (w825949 (s j) w) v := by
      intro r v w573381
      refine w812020 scale w713276 ?_
      rw [← w025198]
      exact w573381
    exact overlap K X p t (w825949 (s j) w) (w026565 (s j)) (w026565 (s i)) (w476996 (s j)) (w476996 (s i)) c y w (T i j w)
      (fun l => w296653 j l w) (fun l => w296653 i l (T i j w)) (h j w) (h i (T i j w)) _
      (fun a l => fderiv ℂ (T i j) w (Pi.single a 1) l) (pt j w w616946).1 (hch (s j)).dual
      (hch (s i)).dual (fun l => ⟨(hch (s j)).value w w616946 l, sc _ _ ((hch (s i)).value _ hTU l),
        hbf j l w w616946, sc _ _ (hbf i l _ hTU), fun a => hA a l⟩) (hh j w w616946)
      (sc _ _ (hh i _ hTU)) w557112

  have hA : w731189 (fun j => w018871 (s j)) V T (fun k j w => χ k (w825949 (s j) w)) h w296653 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      refine ⟨(hch (s j)).isOpen.1, ?_, ?_⟩
      · rw [hV]
        exact (w208364 i j).1
      · rw [hV]
        exact Set.sep_subset _ _
    · intro i j w hw
      rw [hV] at hw
      obtain ⟨w616946, w713276, hmem⟩ := hw
      obtain ⟨hTU, w025198, w416322, -, -⟩ := hT i j w w616946 w713276 hmem
      have w167635 := pt j w w616946
      have w456038 : w825949 (s i) (T i j w) (w128421 (s j)) ≠ 0 := by
        rw [w025198, Pi.smul_apply, smul_eq_mul, w167635.2.1]
        simpa using w713276
      have w475049 : (w825949 (s i) (T i j w) (w128421 (s j)))⁻¹ • w825949 (s i) (T i j w) = w825949 (s j) w := by
        rw [w025198, Pi.smul_apply, smul_eq_mul, w167635.2.1, mul_one, inv_inv, smul_inv_smul₀ w713276]
      have w303567 : (w825949 (s i) (T i j w) (w128421 (s j)))⁻¹ • w825949 (s i) (T i j w) ∈ w521522 (s j) := by
        rw [w475049]
        exact w167635.2.2
      refine ⟨?_, ?_, w416322⟩
      · rw [hV]
        exact ⟨hTU, w456038, w303567⟩
      · obtain ⟨w750404, w682219, -⟩ := hT j i (T i j w) hTU w456038 w303567
        exact inj j _ w750404 w w616946 (by rw [w682219, w475049])
    · intro k j
      exact ⟨(hχ k).1.comp ((hch (s j)).smooth.restrict_scalars ℝ)
        (fun w hw => (pt j w hw).1.1), fun w _ => ((hχ k).2.1 _).1⟩
    · intro k i j w hw
      rw [hV] at hw
      obtain ⟨w616946, w713276, hmem⟩ := hw
      obtain ⟨-, w025198, -⟩ := hT i j w w616946 w713276 hmem
      show χ k (w825949 (s i) (T i j w)) = χ k (w825949 (s j) w)
      rw [w025198]
      exact ((hχ k).2.1 _).2 _ (inv_ne_zero w713276)
    · intro i j w hw
      by_contra w713276
      apply hw.2
      obtain ⟨h1, h2⟩ := w430986 i _ w713276
      rw [hV]
      exact ⟨hw.1, h1, w734784 i h2⟩
    · intro j
      refine ⟨{w ∈ w018871 (s j) | w825949 (s j) w ∈ C j}, Set.sep_subset _ _,
        (hch (s j)).compact _ (w734784 j) (hC j), ?_⟩
      intro w hw
      by_contra w713276
      apply hw.2
      obtain ⟨-, h2⟩ := w430986 j _ w713276
      refine ⟨hw.1, ?_⟩
      rwa [(pt j w hw.1).2.1, inv_one, one_smul] at h2
    · intro j w hw
      exact hsum _ (pt j w hw).1
    · intro j
      exact ⟨(w252018 K X (p + 1) _ _ _ _ _ _ (w018871 (s j)) _ (h j) (hch (s j))
        (hch (s j)).isOpen.1 subset_rfl (hh j)).1, fun l => (w252018 K X (p + 1) _ _ _ _ _ _
          (w018871 (s j)) _ (w296653 j l) (hch (s j)) (hch (s j)).isOpen.1 subset_rfl (hbf j l)).1⟩
    · intro j w hw hnz
      exact w494150 K X p t _ _ _ _ _ _ c y (h j w) (w296653 j) (hch (s j)) (hbf j) w hw
        (hh j w hw) hnz
    · intro i j w hw
      exact (w330382 i j w hw).1
    · intro i j w hw hnz
      funext l
      rw [Pi.smul_apply, smul_eq_mul, ← (w330382 i j w hw).2 hnz l, w677180]

  have h0 := w821576 (p + 1) (Fin r) _ _ _ _ _ _ hA
  by_contra hs
  have hsj : ∀ j, v466245 (w026565 (s j)) c y ≠ 0 := by
    intro j hj
    apply hs
    rw [((w561428 ℂ K p t D c y 0).2 (w026565 (s j)) (w476996 (s j)) (hch (s j)).dual).2.2, hj, mul_zero]
  obtain ⟨P0, hP0, w961853⟩ :=
    (w437219 K X).2 (Finset.univ.image fun j => (v466245 (w026565 (s j)) c y)⁻¹)
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hsum P0 hP0]; exact one_ne_zero)
  obtain ⟨w055743, w819175⟩ := w430986 k P0 hk
  have hP1 := (scale ℂ K X P0 _ (inv_ne_zero w055743)).1 hP0
  obtain ⟨w, w616946, w692660⟩ := (hch (s k)).w069986 _ (w734784 k w819175) hP1 (by simp [w055743])
  have w107972 := hh k w w616946
  rw [h0 k w w616946, w692660] at w107972
  obtain ⟨v, w573381⟩ := w961853 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  exact w920083 w225687 hP1 (hsj k) w107972
    ((scale ℂ K X P0 _ (inv_ne_zero w055743)).2 _ _ w573381)


end w439130.w691679

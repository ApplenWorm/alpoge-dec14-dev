import P.M39371
import P.M37035

noncomputable section

namespace w439130.w705092.Cone
open NumberField Module Real w439130.V w439130.V.w618655 w374723

section w991617

private lemma w586498 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w586498 h hb, hz⟩

private lemma w398365 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private lemma w383997 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact w398365 hG _)

private lemma w016343 {G : ℕ → ℕ} (hG : w767388 G) (hL : v074912.v602443 G) {n : ℕ} (Y : w523590 n) {g : ℕ}
    (hn : n ≤ g) {x₀ : Y.K} (hx₀ : w854558 g Y.τ x₀) (u : Fin n → Y.K)
    (hu : ∀ l, w854558 g Y.τ (u l)) :
    w854558 (G^[4] g) Y.τ (w927390 Y.D u) := by
  let B : w198150 := { K := Y.K, τ := Fin n, y := Y.τ, indep := Y.basis.1 }
  obtain ⟨w571516, w890316, -, -, -, -, -, w188932, -⟩ := hL
  have hg1 : g ≤ G g := w398365 hG g
  have hg2 : G g ≤ G (G g) := w398365 hG _
  have hg3 : G (G g) ≤ G (G (G g)) := w398365 hG _
  have w008638 := w571516 B g x₀ x₀ hx₀ hx₀
  have w313712 : w854558 (G g) Y.τ ((1 : ℤ) : Y.K) := w008638.2.2.2.2.2 1 (by simp [Nat.one_le_two_pow])
  have w579418 : w854558 (G g) Y.τ ((0 : ℤ) : Y.K) := w008638.2.2.2.2.2 0 (by simp)
  rw [Int.cast_one] at w313712
  rw [Int.cast_zero] at w579418
  have w887369 : ∀ a, B.w889322 (G g) (fun i => Y.D a (B.y i)) := fun a =>
    ⟨(Fintype.card_fin n).le.trans (hn.trans hg1), (Fintype.card_fin n).le.trans (hn.trans hg1), fun i => by
      show w854558 (G g) Y.τ (Y.D a (Y.τ i))
      rw [Y.dual a i]
      split_ifs
      exacts [w313712, w579418]⟩
  have w023342 : ∀ a i, w854558 (G (G (G g))) Y.τ (Y.D a (u i) / u i) := fun a i => by
    have hd : w854558 (G (G g)) Y.τ (Y.D a (u i)) :=
      w188932 B (G g) (Y.D a) (u i) (w887369 a) (w968506 hg1 (hu i))
    have hinv : w854558 (G (G g)) Y.τ (u i)⁻¹ :=
      w968506 hg2 (w571516 B g (u i) (u i) (hu i) (hu i)).2.2.2.1
    rw [div_eq_mul_inv]
    exact (w571516 B (G (G g)) _ _ hd hinv).2.1
  exact (w890316 B (G (G (G g))) (Fin n)).2 (Matrix.of fun a i => Y.D a (u i) / u i)
    (by simpa using ((hn.trans hg1).trans hg2).trans hg3) (fun a i => w023342 a i)

end w991617

section Restriction
variable {K L E : Type} [Field K] [Field L] [Field E]

private lemma w952853 (z : w267866 K E) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [w267866.val, h]

private lemma w703201 (z : w267866 K E) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [w952853 z (z.A.add_mem hx hy), w952853 z hx, w952853 z hy, ← map_add]
  rfl

private lemma w724125 (z : w267866 K E) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [w952853 z (z.A.mul_mem hx hy), w952853 z hx, w952853 z hy, ← map_mul]
  rfl

private lemma w433254 (z : w267866 K E) {x : K} (hx : x ∈ z.A) : z.val (-x) = -z.val x := by
  rw [w952853 z (z.A.neg_mem hx), w952853 z hx, ← map_neg]
  rfl

private lemma w671822 (z : w267866 K E) : z.val 1 = 1 := by
  rw [w952853 z z.A.one_mem, ← map_one z.φ]
  rfl

private lemma w555006 (z : w267866 K E) : z.val 0 = 0 := by
  rw [w952853 z z.A.zero_mem, ← map_zero z.φ]
  rfl

private def w782473 [CharZero E] (z : w267866 K E) (ι : L →+* K) (M : IntermediateField ℚ E) : w267866 L M where
  A :=
    { carrier := {y | ι y ∈ z.A ∧ z.val (ι y) ∈ M}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at *
        exact ⟨z.A.mul_mem ha.1 hb.1, by rw [w724125 z ha.1 hb.1]; exact M.mul_mem ha.2 hb.2⟩
      one_mem' := by
        simp only [Set.mem_ofPred_eq, map_one]
        exact ⟨z.A.one_mem, by rw [w671822]; exact M.one_mem⟩
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact ⟨z.A.add_mem ha.1 hb.1, by rw [w703201 z ha.1 hb.1]; exact M.add_mem ha.2 hb.2⟩
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero]
        exact ⟨z.A.zero_mem, by rw [w555006]; exact M.zero_mem⟩
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_neg] at *
        exact ⟨z.A.neg_mem ha.1, by rw [w433254 z ha.1]; exact M.neg_mem ha.2⟩ }
  φ :=
    { toFun := fun y => ⟨z.val (ι y), y.2.2⟩
      map_one' := Subtype.ext (by simp [w671822])
      map_mul' := fun a b => Subtype.ext (by
        show z.val (ι (a * b)) = z.val (ι a) * z.val (ι b)
        rw [map_mul, w724125 z a.2.1 b.2.1])
      map_zero' := Subtype.ext (by simp [w555006])
      map_add' := fun a b => Subtype.ext (by
        show z.val (ι (a + b)) = z.val (ι a) + z.val (ι b)
        rw [map_add, w703201 z a.2.1 b.2.1]) }

private lemma w970186 [CharZero E] (z : w267866 K E) (ι : L →+* K) (M : IntermediateField ℚ E) {y : L}
    (hy : ι y ∈ z.A) (hM : z.val (ι y) ∈ M) :
    y ∈ (w782473 z ι M).A ∧ ((w782473 z ι M).val y : E) = z.val (ι y) := by
  have h : y ∈ (w782473 z ι M).A := ⟨hy, hM⟩
  refine ⟨h, ?_⟩
  simp only [w267866.val, h, dite_true]
  rfl

end Restriction

private lemma w479527 {E : Type} [Field E] [NumberField E] (v : FinitePlace E) (N : ℕ) :
    v (N : E) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  simpa using FinitePlace.norm_le_one (K := E) (v := FinitePlace.maximalIdeal v) (N : 𝓞 E)

theorem w208455 : w135956 := by
  intro w419093 w208019 G G' w922230 w080602 w497603 w819823 s n m X b F E _ _ _ _ z v hns hms hgen hfac hreg
  obtain ⟨Y, ι, r, w, b', w531758, hw, w094539, w789555, rfl, hb'⟩ := hreg
  have hG := w922230.1
  have hGG' : ∀ i ≤ 99, G^[i] s ≤ G' s := fun i hi =>
    (w383997 hG hi s).trans (w922230.2 s)
  obtain ⟨-, w858821, w277716, -⟩ := (w419093 n X).1 Y ι w531758
  set g := G^[5] s with hg
  have hsg : s ≤ g := w383997 hG (i := 0) (by norm_num) s
  have w589057 : G s ≤ g := w383997 hG (i := 1) (by norm_num) s
  have w799595 : g ≤ G' s := hGG' 5 (by norm_num)
  have w950232 : G g ≤ G' s := by
    rw [hg, ← Function.iterate_succ_apply' G 5 s]; exact hGG' 6 (by norm_num)
  have w009117 : G s ≤ G' s := w589057.trans w799595
  set T : Set E := Set.range (z.val ∘ ι ∘ w)
  let M : IntermediateField ℚ E :=
    (IntermediateField.adjoin F T).toSubfield.toIntermediateField (fun q => by simp)
  have w344011 : ∀ x, x ∈ M ↔ x ∈ IntermediateField.adjoin F T := fun x => Iff.rfl
  have w464712 : ∀ y : Y.K, ι y ∈ gen (ι ∘ w) := by
    intro y
    have hy : y ∈ gen w := by rw [w094539]; trivial
    have key : (gen w).map ι.toRatAlgHom = gen (ι ∘ w) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
    rw [← key]
    exact ⟨y, hy, rfl⟩
  have w740289 : ∀ y : Y.K, w854558 g Y.τ y → ι y ∈ z.A ∧ z.val (ι y) ∈ M := by
    intro y hy
    have w793224 : w854558 g X.τ (ι y) := (w277716 g y).2 hy
    have w778569 : X.w597018 z (G g) := fun f hf => hgen f (w968506 w950232 hf)
    have w403742 := w497603 g n X E z (hns.trans hsg) w778569
    refine ⟨hgen _ (w968506 w799595 w793224), ?_⟩
    have w005232 := (w403742.2.2 (Fin r) (ι ∘ w)
      (fun i => w968506 hsg ((w277716 s (w i)).2 (hw.2 i)))).2
      (by simpa using hw.1.trans hsg) (ι y) (w464712 y) w793224
    have hle : Subfield.closure (Set.range (z.val ∘ (ι ∘ w))) ≤ (IntermediateField.adjoin F T).toSubfield :=
      Subfield.closure_le.mpr (IntermediateField.subset_adjoin F T)
    exact hle w005232
  set z' := w782473 z ι M
  have w107972 : ∀ y, w854558 g Y.τ y → y ∈ z'.A ∧ (z'.val y : E) = z.val (ι y) := fun y hy =>
    w970186 z ι M (w740289 y hy).1 (w740289 y hy).2
  obtain ⟨w', k, hk, -, w182117⟩ := (w208019 E v).2 M
  obtain ⟨ϖ, w845218, w783453, w250835, -⟩ := (w208019 M w').1
  have w300309 : ∀ x : M, v (x : E) = w' x ^ k := w182117
  have hnorm : ∀ y, w854558 g Y.τ y → v (z.val (ι y)) = w' (z'.val y) ^ k := fun y hy => by
    rw [← w300309, (w107972 y hy).2]
  have w463900 : ∀ y, w854558 g Y.τ y → log (v (z.val (ι y))) = k * log (w' (z'.val y)) := fun y hy => by
    rw [hnorm y hy, Real.log_pow]
  have w168566 : ∀ y, w854558 g Y.τ y → log⁺ (v (z.val (ι y))) = k * log⁺ (w' (z'.val y)) := fun y hy => by
    rw [hnorm y hy, Real.posLog_pow]
  have w936039 : v (((G s).factorial : ℕ) : E) = 1 := by
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial w009117
    have h := hfac
    rw [hq, Nat.cast_mul, map_mul] at h
    have h1 := w479527 v (G s).factorial
    have h2 := w479527 v q
    have h3 : 0 ≤ v (q : E) := apply_nonneg _ _
    have h4 : 0 ≤ v ((G s).factorial : E) := apply_nonneg _ _
    nlinarith
  have w553339 : w' (((G s).factorial : ℕ) : M) = 1 := by
    have h := w300309 ((G s).factorial : M)
    rw [show (((G s).factorial : M) : E) = ((G s).factorial : E) by push_cast; rfl, w936039] at h
    exact (pow_eq_one_iff_of_nonneg (apply_nonneg _ _) hk.ne').mp h.symm
  have hbound : log (w877358.bound (Sum.inr w' : w877358 M) (v038148 (G s))) = 0 := by
    simp [w877358.bound, w877358.norm, v038148, w553339]
  have w977943 : w678714 s Y.τ := ⟨Y.basis.1, hns, r, hw.1, w, hw.2, w094539⟩
  have w953756 : Y.w597018 z' (G s) := fun f hf => (w107972 f (w968506 w589057 hf)).1
  obtain ⟨w055743, hbs, r₂, t, ht, htv, w525770⟩ := hb'
  have w552858 : Y.w588642 Y.w455119 z'.val (.inr w') s m b' := by
    refine ⟨w055743, hbs, r₂, t, ht, fun j => ?_, w525770⟩
    have h1 := htv j
    change v (z.val (ι (t j))) ≤ 1 at h1
    change w' (z'.val (t j)) ≤ 1
    rw [hnorm _ (w968506 hsg (ht.2 j))] at h1
    exact (pow_le_one_iff_of_nonneg (apply_nonneg _ _) hk.ne').mp h1
  obtain ⟨u', ⟨w257406, w343311⟩, hineq⟩ := (w819823 s n m Y b' M z' (.inr w') w977943 hms w953756).2 w552858
  have hbg : w854558 g Y.τ b' := w968506 hsg hbs
  have w854090 : ∀ l, w854558 g Y.τ (u' l) := fun l => w968506 w589057 (w257406 l)
  let B : w198150 := { K := Y.K, τ := Fin n, y := Y.τ, indep := Y.basis.1 }
  have w980622 : ∀ l, w854558 g Y.τ (Y.τ l) := fun l =>
    w968506 w589057 ((w080602.1 B s b' b' hbs hbs).2.2.2.2.1 l)
  have w707154 : w854558 g Y.τ (w927390 Y.D u') := by
    have h := w016343 hG w080602 Y (hns.trans (w398365 hG s))
      (w968506 (w398365 hG s) hbs) u' w257406
    rwa [← Function.iterate_succ_apply G 4 s] at h
  set w367208 := w877358.w625083 (.inr v) (z.val ∘ (ι ∘ u')) with w975292
  set w150149 := w877358.w625083 (.inr w') (z'.val ∘ u') with w985368
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have key : ∀ c : ℝ, w367208 ≤ k * w150149 + c → log (v (z.val (ι b'))) ≤
      m * (X.v535315 z (.inr v) (ι ∘ u') + c) + X.w045661 z (.inr v) m (ι b') / (s + 1) := by
    intro c hc
    have w459056 : X.v535315 z (.inr v) (ι ∘ u') = k * log (w' (z'.val (w927390 Y.D u'))) - w367208 := by
      unfold w523590.v535315
      rw [← w858821]
      change log (v _) - _ = _
      rw [w463900 _ w707154]
    have w188036 : X.w045661 z (.inr v) m (ι b') = k * Y.w045661 z' (.inr w') m b' := by
      unfold w523590.w045661
      change log⁺ (v _) + 2 * m * ∑ l, log⁺ (v (z.val (X.τ l))) =
        k * (log⁺ (w' _) + 2 * m * ∑ l, log⁺ (w' (z'.val (Y.τ l))))
      have hτ : ∀ l, log⁺ (v (z.val (X.τ l))) = k * log⁺ (w' (z'.val (Y.τ l))) := fun l => by
        rw [← w168566 _ (w980622 l), ← congrFun w531758 l]; rfl
      rw [w168566 _ hbg, Finset.sum_congr rfl (fun l _ => hτ l), ← Finset.mul_sum]
      ring
    have w975289 : log (w' (z'.val b')) ≤ m * (log (w' (z'.val (w927390 Y.D u'))) - w150149) +
        Y.w045661 z' (.inr w') m b' / (s + 1) := by
      have h := hineq
      unfold w523590.v535315 at h
      rw [hbound, add_zero] at h
      exact h
    rw [w459056, w188036, w463900 _ hbg, mul_div_assoc]
    have h1 := mul_le_mul_of_nonneg_left w975289 w532320
    have h2 := mul_le_mul_of_nonneg_left hc hm0
    nlinarith
  have hframe : X.w012146 (G' s) (ι ∘ u') :=
    ⟨fun l => (w277716 _ _).2 (w968506 w009117 (w257406 l)), by
      rw [← w858821]; exact (map_ne_zero ι).mpr w343311⟩
  have w401429 : w741585 F v (Set.range (z.val ∘ (ι ∘ u'))) := by
    intro a ha
    refine w789555 a ((IntermediateField.adjoin_le_iff.mpr ?_) ha)
    rintro _ ⟨l, rfl⟩
    exact (w344011 _).1 (w740289 (u' l) (w854090 l)).2
  by_cases w264725 : ∀ l, w' (z'.val (u' l)) = 1
  · have hunit : ∀ l, v (z.val ((ι ∘ u') l)) = 1 := fun l => by
      change v (z.val (ι (u' l))) = 1
      rw [hnorm _ (w854090 l), w264725 l, one_pow]
    have w765931 : w150149 = 0 := by
      have hex : ¬ ∃ i, w877358.norm (Sum.inr w' : w877358 M) ((z'.val ∘ u') i) ≠ 1 :=
        fun ⟨i, hi⟩ => hi (w264725 i)
      simp only [w985368, w877358.w625083, hex, ↓reduceIte]
    have w787821 : w367208 = 0 := by
      have hex : ¬ ∃ i, w877358.norm (Sum.inr v : w877358 E) ((z.val ∘ (ι ∘ u')) i) ≠ 1 :=
        fun ⟨i, hi⟩ => hi (hunit i)
      simp only [w975292, w877358.w625083, hex, ↓reduceIte]
    exact ⟨ι ∘ u', 0, hframe, w401429, Or.inl ⟨rfl, hunit⟩, key 0 (by rw [w765931, w787821]; simp)⟩
  · simp only [not_forall] at w264725
    have w301675 : w150149 = w877358.w370835 (.inr w') := by
      have hex : ∃ i, w877358.norm (Sum.inr w' : w877358 M) ((z'.val ∘ u') i) ≠ 1 := w264725
      simp only [w985368, w877358.w625083, hex, ↓reduceIte]
    have w389330 : 0 ≤ w877358.w370835 (.inr v : w877358 E) := Real.log_natCast_nonneg _
    have w753774 : w367208 ≤ w877358.w370835 (.inr v) := by
      rw [w975292, w877358.w625083]
      split_ifs
      exacts [le_rfl, w389330]
    obtain ⟨a, ha⟩ := w789555 (ϖ : E) ((w344011 _).1 ϖ.2)
    have w512497 : v (ϖ : E) = w' ϖ ^ k := w300309 ϖ
    have w594328 : 0 < w' ϖ := FinitePlace.pos_iff.mpr w845218
    refine ⟨ι ∘ u', w877358.w370835 (.inr v) - k * w877358.w370835 (.inr w'), hframe, w401429, Or.inr ⟨a, ?_, ?_, ?_⟩,
      key _ (by rw [w301675]; linarith)⟩
    · rintro rfl
      rw [map_zero, map_zero, w512497] at ha
      exact (pow_ne_zero _ w594328.ne') ha
    · rw [← ha, w512497]
      exact pow_lt_one₀ w594328.le w783453 hk.ne'
    · rw [← ha, w512497, Real.log_pow, w250835]
      linarith

end w439130.w705092.Cone

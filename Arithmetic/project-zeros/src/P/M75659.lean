module

public import P.M37435
public import P.M00348

@[expose] public section

noncomputable section

namespace w920300.v307400.w551792

open w883580 w357961 w357961.w080701 w903466 w904492 w883580.w642899 w920300.v307400.v001542

private def w252432 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

private theorem w036847 : w837720 ℚ w252432 = w904492.w004295 (OnePoint.infty : OnePoint ℚ) := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp [w252432, w837720, w904492.w004295]

private theorem w016486 (P : Nat.Primes) {a b : ℤ} (h : (a : ZMod P) ≠ (b : ZMod P)) :
    (a : w637941 P) ≠ (b : w637941 P) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  intro hab
  apply h
  apply (algebraMap (ZMod P) (w637941 P)).injective
  simpa [map_intCast] using hab

private def w892694 (P : Nat.Primes) {m : ℕ} (cs : Fin m → ℤ) : Fin (m + 1) → OnePoint (w637941 P) :=
  Fin.snoc (α := fun _ => OnePoint (w637941 P)) (w332670 P cs) OnePoint.infty

private theorem w445854 (P : Nat.Primes) {m : ℕ} {cs : Fin m → ℤ}
    (hinj : Function.Injective (fun v => (cs v : ZMod P))) : Function.Injective (w892694 P cs) := by
  intro a b hab
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => rfl
    | cast b => simp [w892694, w332670] at hab
  | cast a =>
    induction b using Fin.lastCases with
    | last => simp [w892694, w332670] at hab
    | cast b =>
      simp only [w892694, Fin.snoc_castSucc, w332670] at hab
      by_contra w713276
      exact w016486 P (fun h => w713276 (congrArg _ (hinj h))) (OnePoint.coe_injective hab)

open Classical in
private theorem w128260 (P : Nat.Primes) {m : ℕ} (cs : Fin m → ℤ) (t : OnePoint (w637941 P)) :
    t ∈ insert OnePoint.infty (Finset.univ.image (w332670 P cs)) ↔ t ∈ Set.range (w892694 P cs) := by
  constructor
  · intro ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨Fin.last m, by simp [w892694]⟩
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨u.castSucc, by simp [w892694]⟩
  · rintro ⟨u, rfl⟩
    induction u using Fin.lastCases with
    | last => simp [w892694]
    | cast u => simp [w892694]

private theorem w202506 {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (w046789 : Real.log H ≤ T ^ 2) (hR : 1 ≤ R) :
    Real.log (2 * H * R) ≤ T ^ 2 + Real.log (2 * R) := by
  have w740734 : (0 : ℝ) < H := by exact_mod_cast hH
  have w157310 : (0 : ℝ) < R := by exact_mod_cast hR
  rw [show (2 : ℝ) * H * R = H * (2 * R) by ring, Real.log_mul w740734.ne' (by positivity)]
  linarith

private theorem w096931 {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (w046789 : Real.log H ≤ T ^ 2) :
    (R : ℝ) ^ 2 * Real.log (2 * H * R) ≤ (R : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * R)) := by
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (w202506 hH w046789 hpos) (by positivity)

private theorem w337665 (w : w883580.w178017) {m : ℕ} (D : w904492.v999155 w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = w320320 (cs v)) (hgl : D.g (Fin.last m) = w904492.w004295 OnePoint.infty)
    (hfin : ∀ v, w.A.w152852 (D.z v)) {T : ℝ} (w463900 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) :
    ∃ E : v746865.w494126 w.A (m + 1), E.tov999155 = D ∧ (∀ v : Fin m, E.w858857 v.castSucc = !![1, -cs v; 0, 1]) ∧
      E.w858857 (Fin.last m) = w252432 ∧ 1 ≤ E.H ∧ Real.log E.H ≤ T ^ 2 := by
  classical
  let w448691 : ℕ := Finset.univ.sup (fun v => (cs v).natAbs) + 1
  have hH : ∀ v, 1 + (cs v).natAbs ≤ w448691 := by
    intro v
    have w573381 : (cs v).natAbs ≤ Finset.univ.sup (fun v => (cs v).natAbs) :=
      Finset.le_sup (f := fun v => (cs v).natAbs) (Finset.mem_univ v)
    simp only [w448691]
    omega
  have w837062 : v232916 w252432 ≤ w448691 := by
    unfold v232916
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    fin_cases i <;> fin_cases l <;> simp [w252432, w448691]
  let w858857 : Fin (m + 1) → Matrix (Fin 2) (Fin 2) ℤ :=
    Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => !![1, -cs v; 0, 1]) w252432
  refine ⟨v746865.w494126.mk D w858857 ?_ ?_ hfin w448691 ?_, rfl, fun v => by simp [w858857], by simp [w858857], by simp [w448691], ?_⟩
  · intro v
    induction v using Fin.lastCases with
    | last => simp [w858857, hgl, w036847]
    | cast v =>
      rw [hg v]
      ext i l
      fin_cases i <;> fin_cases l <;> simp [w858857, w320320, w837720]
  · intro v
    induction v using Fin.lastCases with
    | last => simp [w858857, w252432, Matrix.det_fin_two]
    | cast v => simp [w858857, Matrix.det_fin_two]
  · intro v
    induction v using Fin.lastCases with
    | last => simpa [w858857] using w837062
    | cast v =>
      unfold v232916
      refine Finset.sup_le fun q _ => ?_
      obtain ⟨i, l⟩ := q
      have := hH v
      fin_cases i <;> fin_cases l <;> simp [w858857] <;> omega
  show Real.log ((Finset.univ.sup (fun v => (cs v).natAbs) + 1 : ℕ) : ℝ) ≤ T ^ 2
  rcases (Finset.univ : Finset (Fin m)).eq_empty_or_nonempty with h0 | w713276
  · rw [h0, Finset.sup_empty]
    simp only [bot_eq_zero', zero_add, Nat.cast_one, Real.log_one]
    positivity
  · obtain ⟨v, -, w573381⟩ := Finset.exists_mem_eq_sup _ w713276 (fun v => (cs v).natAbs)
    rw [w573381]
    have h1 : ((((cs v).natAbs + 1 : ℕ)) : ℝ) = 1 + |(cs v : ℝ)| := by
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [h1]
    exact w463900 v

private theorem w748683 {A : v746865} {m : ℕ} (D : w904492.v999155 A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = w320320 (cs v)) (hgl : D.g (Fin.last m) = w904492.w004295 OnePoint.infty)
    (s : ℤ) (hs : ∀ v, s ≠ cs v) : D.w932892 ((s : ℚ), 1) := by
  refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
  induction v using Fin.lastCases with
  | last =>
    simp [w904492.v999155.v957874, hgl, w904492.w004295]
  | cast v =>
    have h : (s : ℚ) - cs v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs v)
    intro h'
    apply h
    simp only [w904492.v999155.v957874, hg v, w320320] at h'
    simp at h'
    linear_combination h'

open Classical in
theorem w689849 (w : w883580.w178017) (ω : v052466) {m : ℕ} (D : w904492.v999155 w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = w320320 (cs v)) (hgl : D.g (Fin.last m) = w904492.w004295 OnePoint.infty)
    (hfin : ∀ v, w.A.w152852 (D.z v)) {T : ℝ} (hT : 1 ≤ T)
    (w463900 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) {K : ℝ} (hK : 0 < K) :
    ω.w953472 (w922166 w D T / (K * ω.Λ)) fun P =>
      Function.Injective (fun v => (cs v : ZMod P)) → (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) →
      ∀ z : OnePoint (w637941 P) → (w.A.res P).M.F, (∀ v, z (w332670 P cs v) = w.A.w420401 P (D.z v.castSucc)) →
        z OnePoint.infty = w.A.w420401 P (D.z (Fin.last m)) →
        dist (w.A.w420401 P (D.v565840.v892529 ((s : ℚ), 1)))
          (w926984 (P : ℕ) (insert OnePoint.infty (Finset.univ.image (w332670 P cs))) z
            ((s : w637941 P) : OnePoint (w637941 P))) ^ 2 ≤ 4 * D.w492462 * K := by
  classical
  obtain ⟨E, hE, w101753, w996125, w119855, w046789⟩ := w337665 w D cs hg hgl hfin w463900
  subst hE
  obtain ⟨w336717, w182489, hsum, w418967⟩ := w.w727006.goodReduction E
  have hbound : ∑ P ∈ ω.S, w336717 P * Real.log P ≤ w922166 w E.tov999155 T := by
    refine (hsum ω.S).trans ?_
    unfold w922166
    have h2 := w096931 (R := E.w492462) w119855 w046789
    have h3 : 0 ≤ 2 * (E.w492462 : ℝ) * 2000 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    nlinarith [h4]
  have hM := v052466.w965994 ω w336717 w182489 hK hbound
  refine v052466.w953472.mono ω hM le_rfl ?_
  intro P _ hPK hinj hsne z hz hzi
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hnd := w445854 P hinj
  have w908846 : ∀ v, w377981 (E.w858857 v) (w904492.v749107 (w892694 P cs v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [w377981, w996125, w252432, w904492.v749107, w892694]
    | cast v => simp [w377981, w101753 v, w904492.v749107, w892694, w332670]
  obtain ⟨E', w745764⟩ := E.w492455 P (w936940 E P (w892694 P cs) hnd w908846)
  have h1 : w926984 (P : ℕ) (insert OnePoint.infty (Finset.univ.image (w332670 P cs))) z
      ((s : w637941 P) : OnePoint (w637941 P)) = E'.v565840.v892529 (w904492.v749107 ((s : w637941 P) : OnePoint (w637941 P))) := by
    refine w986345 (P : ℕ) (insert OnePoint.infty (Finset.univ.image (w332670 P cs))) z _ E' (w892694 P cs)
      (w128260 P cs) ?_ ?_
    · intro v
      have := w908846 v
      simp only [w377981] at this
      simp only [w904492.v999155.v957874, w745764.1 v, w837720, Matrix.map_apply]
      exact this
    · intro v
      induction v using Fin.lastCases with
      | last => rw [w745764.2.1 (Fin.last m)]; simpa [w892694] using hzi.symm
      | cast v => rw [w745764.2.1 v.castSucc]; simpa [w892694] using (hz v).symm
  have w034466 : ∀ v, s ≠ cs v := fun v h => hsne v (by rw [h])
  have w325487 : E'.w932892 (((s, (1 : ℤ)) : ℤ × ℤ).1, ((s, (1 : ℤ)) : ℤ × ℤ).2) := by
    refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
    induction v using Fin.lastCases with
    | last =>
      simp [w904492.v999155.v957874, w745764.1, w837720, Matrix.map_apply, w996125, w252432]
    | cast v =>
      intro h'
      apply w016486 P (fun h => hsne v h.symm)
      simp only [w904492.v999155.v957874, w745764.1 v.castSucc, w837720, Matrix.map_apply, w101753 v] at h'
      simp at h'
      linear_combination h'
  have hd := (w418967 P E' w745764).2 (s, 1) w325487
  have hq : v385319 (s, 1) = ((s : ℚ), 1) := by simp [v385319]
  rw [hq, ← w904492.v999155.w775319 E.tov999155 (w748683 E.tov999155 cs hg hgl s w034466)] at hd
  have w167635 : w904492.v749107 ((s : w637941 P) : OnePoint (w637941 P)) = ((s : w637941 P), 1) := by simp [w904492.v749107]
  have w515875 : E'.w932892 ((s : w637941 P), 1) := by simpa using w325487
  rw [h1, w167635, w904492.v999155.w775319 E' w515875]
  have hd' : dist (w.A.w420401 P (E.tov999155.v565840.v892529 ((s : ℚ), 1))) (E'.v892529 ((s : w637941 P), 1)) ^ 2 ≤
      4 * E.w492462 * w336717 P := by simpa using hd
  refine hd'.trans ?_
  have := w182489 P
  have w181890 : (0 : ℝ) ≤ 4 * E.w492462 := by positivity
  nlinarith [hPK.le]

theorem w182727 (w : w883580.w178017) {m : ℕ} (D : w904492.v999155 w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = w320320 (cs v)) (hgl : D.g (Fin.last m) = w904492.w004295 OnePoint.infty)
    (hfin : ∀ v, w.A.w152852 (D.z v)) {T : ℝ} (hT : 1 ≤ T)
    (w463900 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (w931515 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2) :
    IsRat w.d ((D.v565840.v892529 ((s : ℚ), 1)).v933416 (-∑ v, (D.z v).v463997)) (2 * (D.w492462 : ℝ)) (w499288 w D T) := by
  obtain ⟨E, hE, -, -, w119855, w046789⟩ := w337665 w D cs hg hgl hfin w463900
  subst hE
  have hoff := w748683 E.tov999155 cs hg hgl s hs
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := hoff.1
  have hm : (E.tov999155.v565840.v892529 ((s : ℚ), 1)).v463997 = ∑ v, (E.tov999155.z v).v463997 := w904492.v999155.w818702 E.tov999155 hp0
  have w833458 := w904492.v999155.w093978 E.tov999155 hp0
  have w749115 : w357961.v296260 (w.A.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact w.A.mass
  refine ⟨(v746865.w696187 E.tov999155 E.fin hp0).v933416 _, ?_, ?_, ?_⟩
  · rw [w357961.w560912.w669734, w749115, hm]; ring
  · have hr := (w357961.w080701.w565168.w165265 w833458).v933416 (-∑ v, (E.tov999155.z v).v463997)
    have hab : |-∑ v, (E.tov999155.z v).v463997| ≤ (E.tov999155.w492462 : ℝ) := by
      rw [abs_neg, ← hm]; exact ((w357961.w080701.w565168.w165265 w833458).w847700 w749115).2
    exact hr.mono (by linarith)
  · have hD1 := w.d.w179796 1 (-∑ v, (E.tov999155.z v).v463997) (E.tov999155.v565840.v892529 ((s : ℚ), 1))
    rw [one_smul, NNReal.coe_one, one_mul] at hD1
    rw [hD1]
    have hfh := w.w727006.w688688 E (s, 1) isCoprime_one_right (by simpa [v385319] using hoff)
    have hq : v385319 (s, 1) = ((s : ℚ), 1) := by simp [v385319]
    rw [hq] at hfh
    rw [w904492.v999155.w775319 E.tov999155 hoff]
    have w774704 : ht (s, 1) ≤ T ^ 2 := by
      unfold ht
      refine le_trans ?_ w931515
      apply Real.log_le_log (by simp)
      simp only [Int.natAbs_one]
      rw [Nat.cast_max]
      refine max_le ?_ ?_
      · rw [Nat.cast_natAbs, Int.cast_abs]; linarith
      · simp
    have h2 := w096931 (R := E.w492462) w119855 w046789
    have h5 : (E.w492462 : ℝ) ^ 2 * ht (s, 1) ≤ (E.w492462 : ℝ) ^ 2 * T ^ 2 :=
      mul_le_mul_of_nonneg_left w774704 (by positivity)
    unfold w499288
    nlinarith [h2, h5]


open Classical in
theorem w132517 (w : w883580.w178017) (ω : v052466) {m : ℕ} (D : w904492.v999155 w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = w320320 (cs v)) (hgl : D.g (Fin.last m) = w904492.w004295 OnePoint.infty)
    (hfin : ∀ v, w.A.w152852 (D.z v)) {T : ℝ} (hT : 1 ≤ T)
    (w463900 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (w931515 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2)
    {y : w.A.M.F} {R B e : ℝ} (hy : w.v090508 y R B e) (hy0 : y.v463997 = 0) {δ S K ε b : ℝ} (hδ : 0 < δ)
    (hS : 2 * (D.w492462 : ℝ) + 2 * δ ≤ S) (hS' : R + 2 * δ ≤ S) (hK : 0 < K)
    (h : ω.w953472 ε fun P => Function.Injective (fun v => (cs v : ZMod P)) ∧ (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (w637941 P) → (w.A.res P).M.F, (∀ v, z (w332670 P cs v) = w.A.w420401 P (D.z v.castSucc)) →
        z OnePoint.infty = w.A.w420401 P (D.z (Fin.last m)) →
        b ≤ w530770 (w926984 (P : ℕ) (insert OnePoint.infty (Finset.univ.image (w332670 P cs))) z
          ((s : w637941 P) : OnePoint (w637941 P))) (w.A.w420401 P y))
    (hε : ε + w922166 w D T / (K * ω.Λ) + (w499288 w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - √(4 * D.w492462 * K) * w225675 y - ((w225675 (D.v565840.v892529 ((s : ℚ), 1)) + w225675 y) * (2 * (e + 4 * δ) + √(8 * S * K)) +
      (2 * (e + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ w530770 (D.v565840.v892529 ((s : ℚ), 1)) y := by
  classical
  set c : ℝ := -∑ v, (D.z v).v463997 with hc
  have w897144 := w182727 w D cs hg hgl hfin hT w463900 s hs w931515
  have hx : w.v090508 ((D.v565840.v892529 ((s : ℚ), 1)).v933416 c) (2 * (D.w492462 : ℝ)) (w499288 w D T) 0 :=
    ⟨_, w897144, (dist_self _).le⟩
  have w752278 := w689849 w ω D cs hg hgl hfin hT w463900 s hK
  have hM := v052466.w953472.v873474 ω h w752278
  have hb : ω.w953472 (ε + w922166 w D T / (K * ω.Λ)) fun P =>
      b - √(4 * D.w492462 * K) * w225675 y ≤ w530770 (w.A.w420401 P ((D.v565840.v892529 ((s : ℚ), 1)).v933416 c)) (w.A.w420401 P y) := by
    refine v052466.w953472.mono ω hM le_rfl ?_
    rintro P - ⟨⟨hinj, hsne, w800715⟩, hnr⟩
    have w418967 : w.A.w420401 P ((D.v565840.v892529 ((s : ℚ), 1)).v933416 c) =
        (w.A.w420401 P (D.v565840.v892529 ((s : ℚ), 1))).v933416 c :=
      w560912.ext (funext fun a => by simp [v746865.w420401])
    rw [w418967, w357961.w560912.w129695, (w194888 P y).1, hy0, mul_zero, add_zero]
    have hnd := w445854 P hinj
    let z : OnePoint (w637941 P) → (w.A.res P).M.F :=
      Function.extend (w892694 P cs) (fun v => w.A.w420401 P (D.z v)) 0
    have hzI : ∀ v, z (w892694 P cs v) = w.A.w420401 P (D.z v) := fun v => hnd.extend_apply _ _ v
    have hz : ∀ v, z (w332670 P cs v) = w.A.w420401 P (D.z v.castSucc) := by
      intro v; simpa [w892694] using hzI v.castSucc
    have hzi : z OnePoint.infty = w.A.w420401 P (D.z (Fin.last m)) := by
      simpa [w892694] using hzI (Fin.last m)
    have h1 := w800715 z hz hzi
    have h2 := hnr hinj hsne z hz hzi
    have hdist := Real.abs_le_sqrt h2
    rw [abs_of_nonneg dist_nonneg] at hdist
    have h3 := w366186 (w.A.w420401 P y) (w.A.w420401 P (D.v565840.v892529 ((s : ℚ), 1)))
      (w926984 (P : ℕ) (insert OnePoint.infty (Finset.univ.image (w332670 P cs))) z ((s : w637941 P) : OnePoint (w637941 P)))
    rw [v746865.w466093, w044525 (w.A.w420401 P y), w044525 (w.A.w420401 P y)] at h3
    have h4 := mul_le_mul_of_nonneg_left hdist (w603083 y)
    have h5 := (abs_le.mp h3).1
    nlinarith [h1, h4, h5]
  have hB0 : 0 ≤ B := by
    obtain ⟨y₀, hy₀, -⟩ := hy
    exact (v622112.w285291 w.d hy₀.fin).trans hy₀.ht
  have hF0 : 0 ≤ w499288 w D T := (v622112.w285291 w.d w897144.fin).trans w897144.ht
  have hS0 : 0 ≤ S := by have := Nat.cast_nonneg (α := ℝ) D.w492462; linarith
  have w007448 : 0 < K * ω.Λ := mul_pos hK ω.w077387
  have w220495 : 0 ≤ (w499288 w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) := by
    apply div_nonneg _ w007448.le
    have : 0 ≤ 2000 * S * (2 * S / δ) := by positivity
    linarith
  have w316566 : ε + w922166 w D T / (K * ω.Λ) < 1 := by linarith
  have hD := w920300.v307400.w501400.w490766 w hx hy hδ hS hS' hK ω hb w316566 hε
  rw [zero_add, w357961.w560912.w129695, hy0, mul_zero, add_zero] at hD
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have hsq : w225675 ((D.v565840.v892529 ((s : ℚ), 1)).v933416 c) ^ 2 ≤ w225675 (D.v565840.v892529 ((s : ℚ), 1)) ^ 2 := by
    rw [← w206583, ← w206583, w357961.w560912.w129695, w897144.mean, mul_zero, add_zero,
      w357961.w560912.w744319, w904492.v999155.w818702 D hp0]
    nlinarith [sq_nonneg c]
  have hnx : w225675 ((D.v565840.v892529 ((s : ℚ), 1)).v933416 c) ≤ w225675 (D.v565840.v892529 ((s : ℚ), 1)) := by
    nlinarith [w603083 ((D.v565840.v892529 ((s : ℚ), 1)).v933416 c), w603083 (D.v565840.v892529 ((s : ℚ), 1))]
  have he0 : 0 ≤ e := by obtain ⟨y₀, -, hy₀⟩ := hy; exact dist_nonneg.trans hy₀
  have w076856 : 0 ≤ 2 * (e + 4 * δ) + √(8 * S * K) := by have := Real.sqrt_nonneg (8 * S * K); nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hnx w076856]

end w920300.v307400.w551792

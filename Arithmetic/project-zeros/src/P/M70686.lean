module

public import P.M37435
public import P.M41890
public import P.M00348
public import P.M98400
public import P.M88122

@[expose] public section

noncomputable section

namespace w920300.w442165

open w883580 w357961 w357961.w080701 w903466 w904492 w883580.w642899 w920300.v307400.v001542

private theorem w954468 (w : w883580.w178017) {m : ℕ} (D : w904492.v999155 w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = w320320 (cs v)) (hfin : ∀ v, w.A.w152852 (D.z v)) {T : ℝ}
    (w463900 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) :
    ∃ E : v746865.w494126 w.A m, E.tov999155 = D ∧ (∀ v, E.w858857 v = !![1, -cs v; 0, 1]) ∧ 1 ≤ E.H ∧
      Real.log E.H ≤ T ^ 2 := by
  classical
  let w858857 : Fin m → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![1, -cs v; 0, 1]
  let w448691 : ℕ := Finset.univ.sup (fun v => (cs v).natAbs) + 1
  refine ⟨v746865.w494126.mk D w858857 ?_ ?_ hfin w448691 ?_, rfl, fun v => rfl, ?_, ?_⟩
  · intro v
    rw [hg v]
    ext i l
    fin_cases i <;> fin_cases l <;> simp [w858857, w320320, w837720]
  · intro v
    simp [w858857, Matrix.det_fin_two]
  · intro v
    unfold v232916
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    have w573381 : (cs v).natAbs ≤ Finset.univ.sup (fun v => (cs v).natAbs) :=
      Finset.le_sup (f := fun v => (cs v).natAbs) (Finset.mem_univ v)
    fin_cases i <;> fin_cases l <;> simp [w858857] <;> omega
  · simp [w448691]
  · show Real.log ((Finset.univ.sup (fun v => (cs v).natAbs) + 1 : ℕ) : ℝ) ≤ T ^ 2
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

private theorem w892685 {A : v746865} {m : ℕ} (D : w904492.v999155 A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = w320320 (cs v)) (s : ℤ) (hs : ∀ v, s ≠ cs v) : D.w932892 ((s : ℚ), 1) := by
  refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
  have h : (s : ℚ) - cs v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs v)
  intro h'
  apply h
  simp only [w904492.v999155.v957874, hg v, w320320] at h'
  simp at h'
  linear_combination h'

private theorem w464127 {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (w046789 : Real.log H ≤ T ^ 2) (hR : 1 ≤ R) :
    Real.log (2 * H * R) ≤ T ^ 2 + Real.log (2 * R) := by
  have w740734 : (0 : ℝ) < H := by exact_mod_cast hH
  have w157310 : (0 : ℝ) < R := by exact_mod_cast hR
  rw [show (2 : ℝ) * H * R = H * (2 * R) by ring, Real.log_mul w740734.ne' (by positivity)]
  linarith

private theorem w240210 {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (w046789 : Real.log H ≤ T ^ 2) :
    (R : ℝ) ^ 2 * Real.log (2 * H * R) ≤ (R : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * R)) := by
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (w464127 hH w046789 hpos) (by positivity)

private theorem w502956 (w : w883580.w178017) {m : ℕ} (D : w904492.v999155 w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = w320320 (cs v)) (hfin : ∀ v, w.A.w152852 (D.z v)) {T : ℝ}
    (w463900 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (w931515 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2) :
    w.A.w152852 (D.v565840.v892529 ((s : ℚ), 1)) ∧ w032032 (D.v565840.v892529 ((s : ℚ), 1)) D.w492462 ∧
      w.d.D (D.v565840.v892529 ((s : ℚ), 1)) ≤ w499288 w D T := by
  obtain ⟨E, hE, w101753, w119855, w046789⟩ := w954468 w D cs hg hfin w463900
  subst hE
  have hoff := w892685 E.tov999155 cs hg s hs
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := hoff.1
  refine ⟨v746865.w696187 E.tov999155 E.fin hp0, ?_, ?_⟩
  · exact w357961.w080701.w565168.w165265 (w904492.v999155.w093978 E.tov999155 hp0)
  · have hfh := w.w727006.w688688 E (s, 1) isCoprime_one_right (by simpa [v385319] using hoff)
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
    have h2 := w240210 (R := E.w492462) w119855 w046789
    have h5 : (E.w492462 : ℝ) ^ 2 * ht (s, 1) ≤ (E.w492462 : ℝ) ^ 2 * T ^ 2 :=
      mul_le_mul_of_nonneg_left w774704 (by positivity)
    unfold w499288
    nlinarith [h2, h5]

private theorem w778582 (P : Nat.Primes) {m : ℕ} {cs : Fin m → ℤ}
    (hinj : Function.Injective (fun v => (cs v : ZMod P))) : Function.Injective (w332670 P cs) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  intro a b hab
  by_contra w713276
  have h : ((cs a : ℤ) : ZMod P) ≠ ((cs b : ℤ) : ZMod P) := fun h => w713276 (hinj h)
  apply h
  apply (algebraMap (ZMod P) (w637941 P)).injective
  simpa [map_intCast, w332670] using OnePoint.coe_injective hab

open Classical in
theorem w023965 (w : w883580.w178017) (ω : v052466) {m : ℕ} (D : w904492.v999155 w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = w320320 (cs v)) (hfin : ∀ v, w.A.w152852 (D.z v)) {T : ℝ}
    (w463900 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (w931515 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2)
    {y : w.A.M.F} (w895458 : y.v463997 = 0) {R B e : ℝ} (hy : w.v090508 y R B e) {δ S K ε b : ℝ} (hδ : 0 < δ)
    (hS : (D.w492462 : ℝ) + |(D.v565840.v892529 ((s : ℚ), 1)).v463997| + 2 * δ ≤ S) (hS' : R + 2 * δ ≤ S) (hK : 0 < K)
    (h : ω.w953472 ε fun P => Function.Injective (fun v => (cs v : ZMod P)) ∧ (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (w637941 P) → (w.A.res P).M.F, (∀ v, z (w332670 P cs v) = w.A.w420401 P (D.z v)) →
        b ≤ w530770 (w926984 (P : ℕ) (Finset.univ.image (w332670 P cs)) z ((s : w637941 P) : OnePoint (w637941 P))) (w.A.w420401 P y))
    (hε : ε + w922166 w D T / (K * ω.Λ) + (w499288 w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - √(4 * D.w492462 * K) * w225675 y - ((w225675 (D.v565840.v892529 ((s : ℚ), 1)) + w225675 y) * (2 * (e + 4 * δ) + √(8 * S * K)) +
      (2 * (e + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ w530770 (D.v565840.v892529 ((s : ℚ), 1)) y := by
  classical
  obtain ⟨w762994, hxR, w405379⟩ := w502956 w D cs hg hfin w463900 s hs w931515
  have hxc := IsRat.w219048 w.w727006 w762994 hxR
  have hx : w.v090508 (D.v565840.v892529 ((s : ℚ), 1)).w219048 (D.w492462 + |(D.v565840.v892529 ((s : ℚ), 1)).v463997|) (w499288 w D T) 0 :=
    ⟨_, ⟨hxc.fin, hxc.mean, hxc.range, hxc.ht.trans w405379⟩, by simp⟩
  have w829029 : ∀ (L : Type) [w694147 L] (u v : w560912 L), v.v463997 = 0 → w530770 u.w219048 v = w530770 u v := by
    intro L _ u v w573381
    unfold w560912.w219048
    rw [w560912.w129695, w573381, mul_zero, add_zero]
  have w752278 := w891034 w ω D cs hg hfin w463900 s hK
  have hM := v052466.w953472.v873474 ω h w752278
  have hb : ω.w953472 (ε + w922166 w D T / (K * ω.Λ)) fun P =>
      b - √(4 * D.w492462 * K) * w225675 y ≤ w530770 (w.A.w420401 P (D.v565840.v892529 ((s : ℚ), 1)).w219048) (w.A.w420401 P y) := by
    refine v052466.w953472.mono ω hM le_rfl ?_
    rintro P - ⟨⟨hinj, hsne, w800715⟩, hnr⟩
    have hnd := w778582 P hinj
    let z : OnePoint (w637941 P) → (w.A.res P).M.F :=
      Function.extend (w332670 P cs) (fun v => w.A.w420401 P (D.z v)) 0
    have hz : ∀ v, z (w332670 P cs v) = w.A.w420401 P (D.z v) := fun v => hnd.extend_apply _ _ v
    have h1 := w800715 z hz
    have h2 := hnr hinj hsne z hz
    have hdist := Real.abs_le_sqrt h2
    rw [abs_of_nonneg dist_nonneg] at hdist
    have h3 := w366186 (w.A.w420401 P y) (w.A.w420401 P (D.v565840.v892529 ((s : ℚ), 1)))
      (w926984 (P : ℕ) (Finset.univ.image (w332670 P cs)) z ((s : w637941 P) : OnePoint (w637941 P)))
    rw [v746865.w466093, w044525 (w.A.w420401 P y), w044525 (w.A.w420401 P y)] at h3
    have h4 := mul_le_mul_of_nonneg_left hdist (w603083 y)
    have h5 := (abs_le.mp h3).1
    have w292763 : (w.A.w420401 P y).v463997 = 0 := by rw [(w194888 P y).1, w895458]
    rw [Lift.w767305, w829029 _ _ _ w292763]
    nlinarith [h1, h4, h5]
  have hB0 : 0 ≤ B := by
    obtain ⟨y₀, hy₀, -⟩ := hy
    exact (v622112.w285291 w.d hy₀.fin).trans hy₀.ht
  have hF0 : 0 ≤ w499288 w D T := (v622112.w285291 w.d w762994).trans w405379
  have hS0 : 0 ≤ S := by
    have := Nat.cast_nonneg (α := ℝ) D.w492462
    have := abs_nonneg (D.v565840.v892529 ((s : ℚ), 1)).v463997
    linarith
  have w007448 : 0 < K * ω.Λ := mul_pos hK ω.w077387
  have w220495 : 0 ≤ (w499288 w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) := by
    apply div_nonneg _ w007448.le
    have : 0 ≤ 2000 * S * (2 * S / δ) := by positivity
    linarith
  have w316566 : ε + w922166 w D T / (K * ω.Λ) < 1 := by linarith
  have hD := w920300.v307400.w501400.w490766 w hx hy hδ hS hS' hK ω hb w316566 hε
  rw [zero_add, w829029 _ _ _ w895458] at hD
  have hn := w560912.w257955 (w280452 w.A) (D.v565840.v892529 ((s : ℚ), 1))
  have w076856 : 0 ≤ 2 * (e + 4 * δ) + √(8 * S * K) := by
    have he : 0 ≤ e := by obtain ⟨y₀, -, hy₀⟩ := hy; exact dist_nonneg.trans hy₀
    have := Real.sqrt_nonneg (8 * S * K)
    linarith
  have hm := mul_le_mul_of_nonneg_right (add_le_add_right hn (w225675 y)) w076856
  linarith [hD, hm]

end w920300.w442165

module
public import P.M93406

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace w357961.w421636
open v747052 v747052.Sub v556251
variable {T : v556251} {n : T.tov747052.Sub Unit}

theorem w500009 {f : ℝ → ℝ} (hf : Antitone f) {a : ℝ} (h : ∀ r, a ≤ r → f r = 0) :
    IntegrableOn f (Ioi 0) := by
  have cover : Ioi (0 : ℝ) ⊆ Icc 0 (max a 0) ∪ Ioi (max a 0) := fun r hr => by
    rcases le_or_gt r (max a 0) with h' | h'
    exacts [.inl ⟨le_of_lt hr, h'⟩, .inr h']
  refine (IntegrableOn.union ((hf.antitoneOn _).integrableOn_isCompact isCompact_Icc) ?_).mono_set cover
  exact integrableOn_zero.congr_fun (fun r hr => (h r ((le_max_left _ _).trans (le_of_lt hr))).symm)
    measurableSet_Ioi

def drop (A B : T.tov747052.Sub Unit) (r : ℝ) : ℝ := (T.rel A (T.w857491 (-r) B)).toReal

theorem w595693 (A B : T.tov747052.Sub Unit) (r : ℝ) : 0 ≤ drop A B r := ENNReal.toReal_nonneg

theorem w316999 (A B : T.L Unit) (r : ℝ) : w919496.rel A (w529494.shift r B) = drop A.1 B.1 r := by
  rw [drop, T.w056433, neg_neg, w738040.w903916, ENNReal.toReal_ofReal (w919496.w858848 _ _)]
  rfl

theorem w888895 (x x' : T.tow738040.X) (r : ℝ) : v887503.w282760 x x' r = drop x.pt.1 x'.pt.1 r :=
  w316999 x.pt x'.pt r

theorem w068554 : (w529494.base : T.L Unit).1 = T.o := v556251.w972527 T.o

variable {A A' B B' : T.tov747052.Sub Unit}

theorem v493677 (hB : B ∈ T.L Unit) : drop A B 0 = (T.rel A B).toReal := by
  rw [drop, neg_zero, w033000 (T.w455080 _ hB)]

theorem w528225 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : Antitone (drop A B) := fun r r' h => by
  have le : T.w857491 (-r) B ≤ T.w857491 (-r') B := w884251 (neg_le_neg h) (T.w455080 _ hB)
  refine ENNReal.toReal_mono (w738040.w306537 (N := T.tow738040) ⟨A, hA⟩ ⟨_, w366062 (-r) hB⟩) ?_
  simpa only [T.w644840 le, add_zero] using T.w668624 A (T.w857491 (-r) B) (T.w857491 (-r') B)

theorem w248310 (hB : B ∈ T.L Unit) {a b r : ℝ} (h : A ≤ T.w857491 (-a) T.o) (h' : T.w857491 b T.o ≤ B)
    (hr : a + b ≤ r) : drop A B r = 0 := by
  have hC := T.w455080 _ w691356
  have e : T.w857491 (-r + b) T.o = T.w857491 (-r) (T.w857491 b T.o) := w571527 _ _ hC
  have le : A ≤ T.w857491 (-r) B := h.trans <| (w884251 (by linarith) hC).trans <| e.trans_le <|
    (w369498 _ (T.w647272 _ _ hC) (T.w455080 _ hB)).2 h'
  rw [drop, T.w644840 le, ENNReal.toReal_zero]

def v779970 (hn : n ∈ T.L Unit) {φ : ℝ} (h : T.w857491 φ T.o ≤ n) (h' : n ≤ T.w857491 (-φ) T.o) : T.tow738040.X where
  pt := ⟨n, hn⟩
  chain s hs := by
    have := T.w056433 (-s) (⟨n, hn⟩ : T.L Unit)
    rw [neg_neg] at this
    exact ((w033000 (T.w455080 _ hn)).ge.trans (w884251 (neg_nonpos.2 hs) (T.w455080 _ hn))).trans this.le
  w342715 := by
    simp only [w316999, w068554]
    exact w500009 (w528225 hn w691356) (a := φ + 0) fun r =>
      w248310 w691356 h' (w033000 (T.w455080 _ w691356)).le
  w217880 := by
    simp only [w316999, w068554]
    refine w500009 (w528225 w691356 hn) (a := 0 + φ) fun r => w248310 hn ?_ h
    rw [neg_zero, w033000 (T.w455080 _ w691356)]

theorem w075919 (x x' : T.tow738040.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := by
  have h := v887503.w836243 x x'
  have rk : w529494.rank (T.L Unit) = 1 := by
    show ((Fintype.card Unit : ℕ) : ℝ) = 1
    simp
  rw [rk, Real.sqrt_one, one_mul, w919496.w189959] at h
  rw [w738040.w903916, ENNReal.toReal_ofReal (w919496.w858848 _ _)]
  linarith [w919496.w858848 x'.pt x.pt]

theorem v930172 (x x' : T.tow738040.X) :
    dist x x' = √(2 * ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r)) := by
  simp only [v887503.w299754, w888895]

theorem w999721 (x x' : T.tow738040.X) {φ : ℝ} (h₁ : T.w857491 φ T.o ≤ x.pt.1) (h₂ : x.pt.1 ≤ T.w857491 (-φ) T.o)
    (h₁' : T.w857491 φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.w857491 (-φ) T.o) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ : 0 ≤ φ := w488782 (h₁.trans h₂)
  have hx := x.pt.2
  have hx' := x'.pt.2
  set g := fun r => drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r
  have anti : Antitone g := (w528225 hx hx').add (w528225 hx' hx)
  have zero : ∀ r, φ + φ ≤ r → g r = 0 := fun r hr => by
    simp only [g, w248310 hx' h₂ h₁' hr, w248310 hx h₂' h₁ hr, add_zero]
  have int := w500009 anti zero
  have split : ∫ r in Ioi (0:ℝ), g r = ∫ r in (0:ℝ)..φ + φ, g r := by
    rw [intervalIntegral.integral_of_le (by linarith), ← Ioc_union_Ioi_eq_Ioi (by linarith : (0:ℝ) ≤ φ + φ),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (int.mono_set Ioc_subset_Ioi_self)
        (int.mono_set (Ioi_subset_Ioi (by linarith))),
      show ∫ r in Ioi (φ + φ), g r = 0 from setIntegral_eq_zero_of_forall_eq_zero fun r hr => zero r (le_of_lt hr),
      add_zero]
  have bound : ∫ r in (0:ℝ)..φ + φ, g r ≤ ∫ _ in (0:ℝ)..φ + φ, g 0 :=
    intervalIntegral.integral_mono_on (by linarith) anti.intervalIntegrable intervalIntegrable_const
      fun r hr => anti hr.1
  have w586492 : g 0 = (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal := by
    simp only [g, v493677 hx', v493677 hx]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, w586492] at bound
  have pos : 0 ≤ ∫ r in Ioi (0:ℝ), g r :=
    setIntegral_nonneg measurableSet_Ioi fun r _ => add_nonneg (w595693 _ _ _) (w595693 _ _ _)
  rw [v930172, Real.sq_sqrt (mul_nonneg zero_le_two pos), split]
  nlinarith [bound]

def trunc (x : T.tow738040.X) (φ : ℕ) : T.tow738040.X :=
  v779970 (n := x.pt.1 ⊓ T.w857491 (-(φ : ℝ)) T.o ⊔ T.w857491 φ T.o) (φ := φ)
    ((T.L Unit).sup_mem ((T.L Unit).inf_mem x.pt.2 (w366062 _ w691356)) (w366062 _ w691356)) le_sup_right
    (sup_le inf_le_right (w884251 (neg_le_self φ.cast_nonneg) (T.w455080 _ w691356)))

theorem w107807 (x : T.tow738040.X) (φ : ℕ) :
    (trunc x φ).pt.1 = x.pt.1 ⊓ T.w857491 (-(φ : ℝ)) T.o ⊔ T.w857491 φ T.o := rfl

theorem w716128 (x : T.tow738040.X) :
    Tendsto (fun φ => T.rel (trunc x φ).pt.1 x.pt.1 + T.rel x.pt.1 (trunc x φ).pt.1) atTop (𝓝 0) := by
  have tails := (T.tails x.pt.1 x.pt.2).comp tendsto_natCast_atTop_atTop
  simp only [v556251.w972527] at tails
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tails (fun _ => bot_le) fun φ => ?_
  simp only [Function.comp_apply, w107807]
  rw [add_comm]
  generalize T.w857491 (-(φ : ℝ)) T.o = P
  generalize T.w857491 (φ : ℝ) T.o = Q
  generalize x.pt.1 = X
  refine add_le_add ((T.w668624 X (X ⊓ P) _).trans ?_) ((T.w668624 _ (Q ⊔ X) X).trans ?_)
  · rw [T.w644840 le_sup_left, add_zero]
    simpa only [inf_idem, inf_comm P] using T.w800780 X P X
  · rw [T.w644840 (sup_le (inf_le_left.trans le_sup_right) le_sup_left), zero_add]
    simpa only [sup_idem] using T.w650781 Q X X

theorem w324746 (x : T.tow738040.X) (φ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r ≤ drop T.o x.pt.1 r + drop x.pt.1 T.o r := by
  have hC := T.w455080 _ w691356
  let O : T.L Unit := ⟨T.o, w691356⟩
  let P : T.L Unit := ⟨_, w366062 (-(φ : ℝ)) w691356⟩
  let Q : T.L Unit := ⟨_, w366062 (φ : ℝ) w691356⟩
  have w926827 : Q ≤ O := T.w181628 _ φ.cast_nonneg _ hC
  have w321484 : O ≤ P := (w033000 hC).ge.trans (w884251 (neg_nonpos.2 φ.cast_nonneg) hC)
  have hx : x.pt ≤ w529494.shift r x.pt := x.chain r hr
  have e₁ : drop (trunc x φ).pt.1 x.pt.1 r = w919496.rel (x.pt ⊓ P ⊔ Q) (w529494.shift r x.pt) :=
    (w316999 _ _ r).symm
  have e₂ : drop x.pt.1 (trunc x φ).pt.1 r = w919496.rel x.pt (w529494.shift r (x.pt ⊓ P ⊔ Q)) :=
    (w316999 _ _ r).symm
  have e₃ : drop T.o x.pt.1 r = w919496.rel O (w529494.shift r x.pt) := (w316999 O x.pt r).symm
  have e₄ : drop x.pt.1 T.o r = w919496.rel x.pt (w529494.shift r O) := (w316999 x.pt O r).symm
  rw [e₁, e₂, e₃, e₄]
  refine add_le_add ?_ ?_
  · refine (w919496.w055940 _ _ _).trans ?_
    rw [w919496.w644840 (inf_le_left.trans hx), zero_add]
    exact w919496.w473026 w926827 _
  · have le : x.pt ⊓ w529494.shift r O ≤ w529494.shift r (x.pt ⊓ P ⊔ Q) := by
      rw [OrderIso.map_sup, OrderIso.map_inf]
      exact le_sup_of_le_left (inf_le_inf hx ((w529494.shift r).monotone w321484))
    refine (w919496.w895721 _ le).trans_eq ?_
    rw [w919496.rel, w919496.rel, ← inf_assoc, inf_idem]

theorem w607044 (x : T.tow738040.X) : Tendsto (trunc x) atTop (𝓝 x) := by
  have hx := x.pt.2
  have hG : IntegrableOn (fun r => drop T.o x.pt.1 r + drop x.pt.1 T.o r) (Ioi 0) :=
    ((v887503.w119537 v887503.o x).add (v887503.w119537 x v887503.o)).congr_fun
      (fun r _ => by simp only [Pi.add_apply, w888895, v887503.w590767, w068554]) measurableSet_Ioi
  have lim : Tendsto (fun φ : ℕ => ∫ r in Ioi (0:ℝ),
      (drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r)) atTop (𝓝 (∫ _ in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun φ => ((w528225 (trunc x φ).pt.2 hx).add
      (w528225 hx (trunc x φ).pt.2)).measurable.aestronglyMeasurable) hG (fun φ => ?_) ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      rw [Real.norm_of_nonneg (add_nonneg (w595693 _ _ _) (w595693 _ _ _))]
      exact w324746 x φ (le_of_lt hr)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      have up := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (w716128 x)
      rw [ENNReal.toReal_zero] at up
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
        (fun φ => add_nonneg (w595693 _ _ _) (w595693 _ _ _)) fun φ => ?_
      have ht := (trunc x φ).pt.2
      refine (add_le_add (w528225 ht hx (le_of_lt hr)) (w528225 hx ht (le_of_lt hr))).trans_eq ?_
      rw [v493677 hx, v493677 ht, Function.comp_apply, ENNReal.toReal_add
        (w738040.w306537 (N := T.tow738040) _ _) (w738040.w306537 (N := T.tow738040) _ _)]
  rw [integral_zero] at lim
  rw [tendsto_iff_dist_tendsto_zero]
  have := (lim.const_mul 2).sqrt
  rw [mul_zero, Real.sqrt_zero] at this
  exact this.congr fun φ => (v930172 _ _).symm

end w357961.w421636

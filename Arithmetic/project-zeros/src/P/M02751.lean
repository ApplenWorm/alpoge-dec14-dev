module

public import P.M91504
public import P.M69489
public import P.M42756
public import P.M40757
public import P.M11702
public import P.M84813
public import P.M40657
public import P.M37888
public import P.M55734
public import P.M46242
public import P.M98724
public import P.M94378
public import P.M74183
public import P.M67268
public import P.M26091
public import P.M68071
public import P.M17602
public import P.M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w295242
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem w679732 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → w354910 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)) (D : ∀ i, w131897 → w778835 E.w.D (E.P ^ r))
      (H : ∀ i, w131897 → w778835 E.w.D (E.w430760 r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.w323743 m (b i) (q i)) → (∀ i, E.w323743 m (c i) (q i)) → (∀ i, E.w328791 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.v886155 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      w369767 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      w530770 (E.S.v040221 (E.w158919 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ w851296 E.w.W (fun ω (i : ι) => D i ω))) (E.S.v040221 (E.w158919 c q X)) ≤ w530770 (E.S.v040221 (E.w158919 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ w851296 E.w.W (fun ω (i : ι) => D i ω))) (E.S.v040221 (E.w158919 c (fun _ => E.top) (fun i => E.w302592 r (D i) (H i) E.top))) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, w253493⟩ := w920300.w541013.w722392 (L := L) κ (k + κ + 5)
  obtain ⟨c₂, hV⟩ := w458213.w975806 (L := L) κ
  obtain ⟨c₃, hN⟩ := w920300.w541013.w696611 (L := L) κ
  obtain ⟨c₄, w601808⟩ := w184827.w988617 (L := L)
  refine ⟨k₁, c₁ + c₂ + c₃ + c₄ + k + κ + 20, ?_⟩
  intro E hE ι _ _ m r b c q _ X D H hι hr hb hc w561876 w910240 htop hU
  classical
  haveI := E.w.toExt.w175832
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ w081952 (by omega : c₁ + c₂ + c₃ + c₄ + k + κ + 20 ≠ 0)).trans hE.2.1
  have hcR : c₁ + c₂ + c₃ + c₄ + k + κ + 20 ≤ E.w229224 := hE.1
  set X' : ∀ i, w131897 → w778835 E.w.D (q i) := fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))
  set D'' : ∀ i, w131897 → w778835 E.w.D E.top := fun i => E.w302592 r (D i) (H i) E.top
  set W : ∀ i, w131897 → w778835 E.w.D E.top := fun i => E.w947723 (D'' i) (X' i)
  set w182391 : w131897 → ∀ i, w778835 E.w.D (q i) := fun ω i => X' i ω
  set w063846 : w131897 → ι → w778835 E.w.D (E.P ^ r) := fun ω i => D i ω
  set w384056 : w131897 → ι → w778835 E.w.D (E.w430760 r) := fun ω i => H i ω
  set w654877 : w131897 → ι → w778835 E.w.D E.top := fun ω i => W i ω
  set w117821 : w131897 → ι → w778835 E.w.D E.top := fun ω i => D'' i ω
  obtain ⟨w814983, w245832, hVc, hres, hiv, w523757, w375064⟩ :=
    hV E (hE.mono (by omega)) m r q X D H hι hr w910240 htop hU
  have w639430 : w369767 (v908891 w182391 (v908891 w063846 w384056)) := w814983
  have w623420 : w369767 (v908891 w182391 w654877) := w245832
  have hUc : w369767 (v908891 w117821 w182391) := hVc
  have hJX : E.w295295 X := w063112.w812984 (show w369767 (v908891 (fun ω (i : ι) => X i ω) (v908891 w063846 w384056)) from hU)
  have w929143 : E.w295295 W := w063112.w949131 w623420
  have w336062 : w369767 w182391 := w063112.w812984 w639430
  have w329765 : w369767 (v908891 w063846 w384056) := w063112.w949131 w639430
  have w575570 : w369767 w063846 := w063112.w812984 w329765
  have w658602 : w369767 w117821 := w063112.w812984 hUc
  have w878064 : ∀ i, w369767 (X' i) := fun i => ((w357961.w080701.w834876 (E := X')).1 w336062).1 i
  have w603770 : ∀ i, w369767 (W i) := fun i => ((w357961.w080701.w834876 (E := W)).1 w929143).1 i
  have w689466 : ∀ i, w369767 (D'' i) := fun i => ((w357961.w080701.w834876 (E := D'')).1 w658602).1 i
  have w741948 : ∀ i, E.w323743 m (c i) E.top := fun i =>
    w601808 E (hE.mono (by omega)) m (c i) (hc i).1 (hc i).2.1 (hc i).2.2.1 (hc i).2.2.2.1
  have w072199 : ∀ _ : ι, E.v886155 m r E.top := fun i => by
    refine w481474.w602048 E hr ?_
    have h1 := (w910240 i).1
    have w053036 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have h2 : (q i : ℝ) ≤ E.top := by exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ w053036) (htop i)
    linarith
  have e₁ := w253493 E (hE.mono (by omega)) m r c q (fun _ => E.top) X W hι hc w741948 w561876 w910240 w072199 hJX w929143 hres
  have w577631 : ∀ {a : w354910 L} {qq : ℕ}, E.w323743 m a qq → w733139 E.w E.sc E.w229224 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.w654594, E.w989337, hf.2.2.2.1⟩
  have w276029 : w357961.w080701.v050344 w182391 (E.w158919 b q X') :=
    w883580.Field.v690086.w993584.w223619.w615203 E.w _ fun i _ =>
      (E.ℛ.fix (X' i) (w577631 (hb i)) (hb i).2.2.2.2 (w878064 i)).mono (fun o o' h => congrFun h i)
  have w631487 : w521195 (E.w158919 b q X') := w883580.Field.v690086.w993584.w223619.w677037 E.w _ fun i _ =>
    E.ℛ.w252960 (X' i) (w577631 (hb i)) (hb i).2.2.2.2 (w878064 i)
  have w605284 : w357961.w080701.v050344 w654877 (E.w158919 c (fun _ => E.top) W) :=
    w883580.Field.v690086.w993584.w223619.w615203 E.w _ fun i _ =>
      (E.ℛ.fix (W i) (w577631 (w741948 i)) (w741948 i).2.2.2.2 (w603770 i)).mono (fun o o' h => congrFun h i)
  have hNB : w521195 (E.w158919 c (fun _ => E.top) W) := w883580.Field.v690086.w993584.w223619.w677037 E.w _ fun i _ =>
    E.ℛ.w252960 (W i) (w577631 (w741948 i)) (w741948 i).2.2.2.2 (w603770 i)
  have w381699 : ∀ i o o', D i o = D i o' → H i o = H i o' → D'' i o = D'' i o' := by
    intro i o o' h1 h2
    funext j
    show E.w302592 r (D i) (H i) E.top o j = E.w302592 r (D i) (H i) E.top o' j
    simp only [w541013.w302592]
    rw [w605544.w007417 E r (D i) o j, w605544.w007417 E r (D i) o' j, h1, h2]
  have w937423 : w357961.w080701.v050344 (v908891 w063846 w384056) (E.w158919 c (fun _ => E.top) D'') :=
    w883580.Field.v690086.w993584.w223619.w615203 E.w _ fun i _ =>
      (E.ℛ.fix (D'' i) (w577631 (w741948 i)) (w741948 i).2.2.2.2 (w689466 i)).mono (fun o o' h =>
        w381699 i o o' (congrArg (fun p => p.1 i) h) (congrArg (fun p => p.2 i) h))
  have w155331 : w521195 (E.w158919 c (fun _ => E.top) D'') :=
    w883580.Field.v690086.w993584.w223619.w677037 E.w _ fun i _ =>
      E.ℛ.w252960 (D'' i) (w577631 (w741948 i)) (w741948 i).2.2.2.2 (w689466 i)
  have w310520 : w357961.w080701.Loc w063846 := w575570.1
  have w184031 : w357961.w080701.v050344 (v908891 w063846 w384056) (w851296 E.w.W w063846) :=
    (w357961.w080701.w866599 w310520).mono (fun o o' h => congrArg Prod.fst h)
  have w033918 : w521195 (w851296 E.w.W w063846) := (w883580.Field.v690086.w690848 (h := E.w.tov166225) w310520).w252960
  have w558979 : w357961.w080701.Loc w182391 := w336062.1
  have w266158 : w883580.Field.v690086.w950391 E.w.tov166225 (w851296 E.w.W w182391) := w883580.Field.v690086.w690848 w558979
  obtain ⟨u', hu', ho', w752956, w195371⟩ := w920300.w379801.w763920 (h := E.w.tov166225) w639430 (1 : ℝ≥0)
  obtain ⟨u'', hu'', w343778, w776788, w229574⟩ := w920300.w379801.w763920 (h := E.w.tov166225) w623420 (1 : ℝ≥0)
  simp only [one_smul] at ho' w752956 w195371 w343778 w229574
  have hKA : w560912.w746031 (w851296 E.w.W w182391) u' (E.w158919 b q X' ⊞₂ w851296 E.w.W w063846) :=
    ho'.w867545 (w752956 _ w276029) (w195371 _ w033918 w184031)
  have w001437 : w560912.w746031 (w851296 E.w.W w182391) u' (E.w158919 c (fun _ => E.top) D'') := w195371 _ w155331 w937423
  have w733795 : w560912.w746031 (w851296 E.w.W w182391) u'' (E.w158919 c (fun _ => E.top) W) := w229574 _ hNB w605284
  have hν : (Fintype.card ι : ℝ) ≤ E.sc.T :=
    hι.trans ((pow_le_pow_right₀ w081952 (by omega : κ ≤ c₁ + c₂ + c₃ + c₄ + k + κ + 20)).trans hE.2.1)
  have w800729 := w920300.v476373.w632276 E.ℛ (a := c) (X := D'') (X' := W) (Z := w182391) hν (by omega)
    (fun i => w577631 (w741948 i)) (fun i => (w741948 i).2.2.2.2) (fun i => (w741948 i).2.2.2.2) hUc w603770
    (by rw [w357961.w080701.w369767.H w336062]; exact w523757) (fun _ => 1) (fun _ => Or.inl rfl)
    (fun i z => w136914 (E.w.v072991 1) (z i)) hiv
  have w001722 := w920300.w379801.w455550 E.S w266158 hu' hu'' ho' w343778 hKA w001437 w733795 w800729
  have w418712 : w357961.w080701.Indep w182391 w063846 :=
    (w357961.w080701.w369767.v255836 w639430).mono (w357961.w080701.w063112.w656511 _)
      (w357961.w080701.w063112.w918754 _ _)
  have w671926 : w530770 (E.w158919 b q X') (w851296 E.w.W w063846) = 0 := (w075432 w418712 w276029).2
  have hnA : w225675 (E.w158919 b q X') ≤ E.Z ^ (κ + 1) := hN E (hE.mono (by omega)) m b q X' hι hb w878064
  have w484146 : w225675 (w851296 E.w.W w063846) ^ 2 ≤ E.Z ^ (κ + 5) := by
    rw [w920300.w541013.w881223 E w063846 w575570]; exact w375064
  have hnα : w225675 (E.w158919 b q X' ⊞₂ w851296 E.w.W w063846) ≤ E.Z ^ (κ + 3) := by
    have hsq := w909958 (E.w158919 b q X') (w851296 E.w.W w063846)
    rw [w671926] at hsq
    have h0 : 0 ≤ w225675 (E.w158919 b q X' ⊞₂ w851296 E.w.W w063846) := dist_nonneg
    have w316850 : 0 ≤ w225675 (E.w158919 b q X') := dist_nonneg
    have hA2 : w225675 (E.w158919 b q X') ^ 2 ≤ E.Z ^ (2 * κ + 2) := by
      calc w225675 (E.w158919 b q X') ^ 2 ≤ (E.Z ^ (κ + 1)) ^ 2 := pow_le_pow_left₀ w316850 hnA 2
        _ = E.Z ^ (2 * κ + 2) := by ring
    have p1 : E.Z ^ (2 * κ + 2) ≤ E.Z ^ (2 * κ + 5) := pow_le_pow_right₀ w081952 (by omega)
    have p2 : E.Z ^ (κ + 5) ≤ E.Z ^ (2 * κ + 5) := pow_le_pow_right₀ w081952 (by omega)
    have w042049 : 2 * E.Z ^ (2 * κ + 5) ≤ (E.Z ^ (κ + 3)) ^ 2 := by
      have : (E.Z ^ (κ + 3)) ^ 2 = E.Z * E.Z ^ (2 * κ + 5) := by ring
      rw [this]
      have : (0 : ℝ) ≤ E.Z ^ (2 * κ + 5) := by positivity
      nlinarith [E.w472339]
    have hle : w225675 (E.w158919 b q X' ⊞₂ w851296 E.w.W w063846) ^ 2 ≤ (E.Z ^ (κ + 3)) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).1 hle
  have w399631 := (abs_le.1 (w366186 (E.S.v040221 (E.w158919 b q X' ⊞₂ w851296 E.w.W w063846)) (E.S.v040221 (E.w158919 c q X))
    (E.S.v040221 (E.w158919 c (fun _ => E.top) W)))).2
  rw [w920300.w379801.w704844.w659298] at w399631
  have hm1 : w225675 (E.w158919 b q X' ⊞₂ w851296 E.w.W w063846) *
      dist (E.S.v040221 (E.w158919 c q X)) (E.S.v040221 (E.w158919 c (fun _ => E.top) W)) ≤
      E.Z ^ (κ + 3) * (E.Z ^ (k + κ + 5))⁻¹ := mul_le_mul hnα e₁ dist_nonneg (by positivity)
  have he := w605544.w276402 E (j := k + κ + 5) (by omega) hZT
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.w126749.le (by positivity)
  have w304552 : w225675 (E.w158919 b q X' ⊞₂ w851296 E.w.W w063846) * (E.sc.e * E.sc.T ^ 2) ≤
      E.Z ^ (κ + 3) * (E.Z ^ (k + κ + 5))⁻¹ := mul_le_mul hnα he he0 (by positivity)
  have hfin : E.Z ^ (κ + 3) * (E.Z ^ (k + κ + 5))⁻¹ = (E.Z ^ (k + 2))⁻¹ := by
    rw [show k + κ + 5 = (κ + 3) + (k + 2) by ring, pow_add E.Z (κ + 3) (k + 2)]
    have : E.Z ^ (κ + 3) ≠ 0 := pow_ne_zero _ w019127.ne'
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ this, one_mul]
  have h2 : 2 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [show k + 2 = k + 1 + 1 by ring, pow_succ, pow_succ, mul_inv, mul_inv]
    have w222497 : E.Z⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [E.w472339])
    have w532320 : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.2 (pow_pos w019127 k)
    have w004785 : (0 : ℝ) ≤ E.Z⁻¹ := inv_nonneg.2 w019127.le
    have hx2 : E.Z⁻¹ * E.Z⁻¹ ≤ 1 / 16 := by nlinarith
    have hx3 := mul_le_mul_of_nonneg_left hx2 w532320.le
    nlinarith
  have key : w530770 (E.S.v040221 (E.w158919 b q X' ⊞₂ w851296 E.w.W w063846)) (E.S.v040221 (E.w158919 c q X)) ≤
      w530770 (E.S.v040221 (E.w158919 b q X' ⊞₂ w851296 E.w.W w063846)) (E.S.v040221 (E.w158919 c (fun _ => E.top) D'')) + (E.Z ^ k)⁻¹ := by
    linarith
  exact key

end w920300.w541013.w295242

end

module
public import P.M58192
public import P.M45391
public import P.M58555
public import P.M91504
public import P.M69489
public import P.M84813
public import P.M40657
public import P.M37888
public import P.M55734
public import P.M46242
public import P.M98724
public import P.M74183
public import P.M68071
public import P.M17602
public import P.M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w621177

set_option maxHeartbeats 800000 in
theorem w483602 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → w354910 L) (s : w354910 L) (G : Matrix ι ι ℤ)
      (w388578 w989692 : ι → ℕ) [∀ i, NeZero (w388578 i)] [∀ i, NeZero (w989692 i)]
      (X : ∀ i, w131897 → w778835 E.w.D (w388578 i)) (D : ∀ i, w131897 → w778835 E.w.D (w989692 i)) (H : ι → w131897 → w778835 E.w.D (E.w430760 r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.w323743 m (a i) (w388578 i)) → (∀ i, E.w323743 m s (w989692 i)) → (∀ i, E.w323743 m (c i) E.top) →
      (∀ i, E.P ^ r ∣ w388578 i) → (∀ i, E.P ^ r ∣ w989692 i) → (∀ i, w989692 i * E.Υ ≤ w388578 i) → (∀ i, w388578 i * E.Υ ≤ E.top) →
      w369767 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      w530770 (E.S.v040221 (E.w158919 a w388578 (fun i => w042137 (X i) (D i)) ⊞₂ E.w158919 (fun _ => s) w989692 D))
               (E.S.v040221 (E.w158919 c (fun _ => E.top) (w453209 E G (w073079 E G r D H) (fun i => w042137 (X i) (D i))))) ≤
        w530770 (E.S.v040221 (E.w158919 a w388578 (fun i => w042137 (X i) (D i)) ⊞₂ E.w158919 (fun _ => s) w989692 D)) (E.S.v040221 (E.w158919 c (fun _ => E.top) (w073079 E G r D H))) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hV⟩ := w028828.w861459 (L := L) κ
  obtain ⟨c₂, hN⟩ := w920300.w541013.w696611 (L := L) κ
  refine ⟨c₁ + c₂ + k + κ + 20, ?_⟩
  intro E hE ι _ _ m r a c s G w388578 w989692 _ _ X D H hι hr w254759 w557112 ha hs hc w769764 w883164 hDX w394185 hU
  classical
  haveI := E.w.toExt.w175832
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ w081952 (by omega : c₁ + c₂ + k + κ + 20 ≠ 0)).trans hE.2.1
  have hcR : c₁ + c₂ + k + κ + 20 ≤ E.w229224 := hE.1
  have w578864 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have w329684 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ w081952 (by norm_num)
    have hh : (r : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := (hr.trans w329684).trans (Nat.le_ceil _)
    exact_mod_cast hh
  set X' : ∀ i, w131897 → w778835 E.w.D (w388578 i) := fun i => w042137 (X i) (D i) with hX'
  set D'' : ι → w131897 → w778835 E.w.D E.top := w073079 E G r D H with w431364
  set W : ι → w131897 → w778835 E.w.D E.top := w453209 E G D'' X' with hW
  set w182391 : w131897 → ∀ i, w778835 E.w.D (w388578 i) := fun ω i => X' i ω
  set w063846 : w131897 → ∀ i, w778835 E.w.D (w989692 i) := fun ω i => D i ω
  set w384056 : w131897 → ι → w778835 E.w.D (E.w430760 r) := fun ω i => H i ω
  set w654877 : w131897 → ι → w778835 E.w.D E.top := fun ω i => W i ω
  set w117821 : w131897 → ι → w778835 E.w.D E.top := fun ω i => D'' i ω
  obtain ⟨hM1, hM2, hM3, w627551⟩ := w294577 E G r X D H w578864 w883164 w557112 hU
  obtain ⟨hVc, hiv, w523757⟩ :=
    hV E (hE.mono (by omega)) r G w388578 w989692 X D H hι hr w254759 w557112 w769764 w883164 hDX w394185 hU
  have w639430 : w369767 (v908891 w182391 (v908891 w063846 w384056)) := hM3
  have w623420 : w369767 (v908891 w182391 w654877) := w627551
  have hUc : w369767 (v908891 w117821 w182391) := hVc
  have w929143 : E.w295295 W := hM2
  have w336062 : w369767 w182391 := w063112.w812984 w639430
  have w329765 : w369767 (v908891 w063846 w384056) := w063112.w949131 w639430
  have w575570 : w369767 w063846 := w063112.w812984 w329765
  have w658602 : w369767 w117821 := w063112.w812984 hUc
  have w878064 : ∀ i, w369767 (X' i) := hM1
  have w603770 : ∀ i, w369767 (W i) := fun i => ((w357961.w080701.w834876 (E := W)).1 w929143).1 i
  have w793388 : ∀ i, w369767 (D i) := fun i => ((w357961.w080701.w834876 (E := D)).1 w575570).1 i
  have w689466 : ∀ i, w369767 (D'' i) := fun i => ((w357961.w080701.w834876 (E := D'')).1 w658602).1 i
  have w577631 : ∀ {b : w354910 L} {qq : ℕ}, E.w323743 m b qq → w733139 E.w E.sc E.w229224 E.B m b :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.w654594, E.w989337, hf.2.2.2.1⟩
  have w276029 : w357961.w080701.v050344 w182391 (E.w158919 a w388578 X') :=
    w883580.Field.v690086.w993584.w223619.w615203 E.w _ fun i _ =>
      (E.ℛ.fix (X' i) (w577631 (ha i)) (ha i).2.2.2.2 (w878064 i)).mono (fun o o' h => congrFun h i)
  have w773370 : w357961.w080701.v050344 (v908891 w063846 w384056) (E.w158919 (fun _ => s) w989692 D) :=
    w883580.Field.v690086.w993584.w223619.w615203 E.w _ fun i _ =>
      (E.ℛ.fix (D i) (w577631 (hs i)) (hs i).2.2.2.2 (w793388 i)).mono (fun o o' h => congrArg (fun p => p.1 i) h)
  have w790653 : w521195 (E.w158919 (fun _ => s) w989692 D) := w883580.Field.v690086.w993584.w223619.w677037 E.w _ fun i _ =>
    E.ℛ.w252960 (D i) (w577631 (hs i)) (hs i).2.2.2.2 (w793388 i)
  have w605284 : w357961.w080701.v050344 w654877 (E.w158919 c (fun _ => E.top) W) :=
    w883580.Field.v690086.w993584.w223619.w615203 E.w _ fun i _ =>
      (E.ℛ.fix (W i) (w577631 (hc i)) (hc i).2.2.2.2 (w603770 i)).mono (fun o o' h => congrFun h i)
  have hNB : w521195 (E.w158919 c (fun _ => E.top) W) := w883580.Field.v690086.w993584.w223619.w677037 E.w _ fun i _ =>
    E.ℛ.w252960 (W i) (w577631 (hc i)) (hc i).2.2.2.2 (w603770 i)
  have w381699 : ∀ i o o', (∀ l, D l o = D l o') → (∀ l, H l o = H l o') → D'' i o = D'' i o' := by
    intro i o o' h1 h2
    have hres : ∀ l, E.v163401 r (D l) o = E.v163401 r (D l) o' := fun l => by
      funext j
      rw [w605544.w007417, w605544.w007417, h1 l]
    show w073079 E G r D H i o = w073079 E G r D H i o'
    funext j
    simp only [w073079, w541013.w943211, hres, h2 i]
  have w937423 : w357961.w080701.v050344 (v908891 w063846 w384056) (E.w158919 c (fun _ => E.top) D'') :=
    w883580.Field.v690086.w993584.w223619.w615203 E.w _ fun i _ =>
      (E.ℛ.fix (D'' i) (w577631 (hc i)) (hc i).2.2.2.2 (w689466 i)).mono (fun o o' h =>
        w381699 i o o' (fun l => congrArg (fun p => p.1 l) h) (fun l => congrArg (fun p => p.2 l) h))
  have w155331 : w521195 (E.w158919 c (fun _ => E.top) D'') :=
    w883580.Field.v690086.w993584.w223619.w677037 E.w _ fun i _ =>
      E.ℛ.w252960 (D'' i) (w577631 (hc i)) (hc i).2.2.2.2 (w689466 i)
  have w558979 : w357961.w080701.Loc w182391 := w336062.1
  have w266158 : w883580.Field.v690086.w950391 E.w.tov166225 (w851296 E.w.W w182391) := w883580.Field.v690086.w690848 w558979
  obtain ⟨u', hu', ho', w752956, w195371⟩ := w920300.w379801.w763920 (h := E.w.tov166225) w639430 (1 : ℝ≥0)
  obtain ⟨u'', hu'', w343778, w776788, w229574⟩ := w920300.w379801.w763920 (h := E.w.tov166225) w623420 (1 : ℝ≥0)
  simp only [one_smul] at ho' w752956 w195371 w343778 w229574
  have hKA : w560912.w746031 (w851296 E.w.W w182391) u' (E.w158919 a w388578 X' ⊞₂ E.w158919 (fun _ => s) w989692 D) :=
    ho'.w867545 (w752956 _ w276029) (w195371 _ w790653 w773370)
  have w001437 : w560912.w746031 (w851296 E.w.W w182391) u' (E.w158919 c (fun _ => E.top) D'') := w195371 _ w155331 w937423
  have w733795 : w560912.w746031 (w851296 E.w.W w182391) u'' (E.w158919 c (fun _ => E.top) W) := w229574 _ hNB w605284
  have hν : (Fintype.card ι : ℝ) ≤ E.sc.T :=
    hι.trans ((pow_le_pow_right₀ w081952 (by omega : κ ≤ c₁ + c₂ + k + κ + 20)).trans hE.2.1)
  have w800729 := w920300.v476373.w632276 E.ℛ (a := c) (X := D'') (X' := W) (Z := w182391) hν (by omega)
    (fun i => w577631 (hc i)) (fun i => (hc i).2.2.2.2) (fun i => (hc i).2.2.2.2) hUc w603770
    (by rw [w357961.w080701.w369767.H w336062]; exact w523757) (fun _ => 1) (fun _ => Or.inl rfl)
    (fun i z => ∑ l, (G i l : 𝓞 L) * w136914 (E.w.v072991 1) (z l)) hiv
  have w001722 := w920300.w379801.w455550 E.S w266158 hu' hu'' ho' w343778 hKA w001437 w733795 w800729
  have hnA : w225675 (E.w158919 a w388578 X') ≤ E.Z ^ (κ + 1) := hN E (hE.mono (by omega)) m a w388578 X' hι ha w878064
  have hnS : w225675 (E.w158919 (fun _ => s) w989692 D) ≤ E.Z ^ (κ + 1) :=
    hN E (hE.mono (by omega)) m (fun _ => s) w989692 D hι hs w793388
  have hnα : w225675 (E.w158919 a w388578 X' ⊞₂ E.w158919 (fun _ => s) w989692 D) ≤ 2 * E.Z ^ (κ + 1) :=
    (w920300.w379801.w704844.w156876 _ _).trans (by linarith)
  have he := w605544.w276402 E (j := k + κ + 3) (by omega) hZT
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.w126749.le (by positivity)
  have hm : w225675 (E.w158919 a w388578 X' ⊞₂ E.w158919 (fun _ => s) w989692 D) * (E.sc.e * E.sc.T ^ 2) ≤
      2 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ := mul_le_mul hnα he he0 (by positivity)
  have hfin : 2 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hB : 0 < E.Z ^ k := pow_pos w019127 k
    have heq : 2 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ = 2 / E.Z ^ 2 * (E.Z ^ k)⁻¹ := by
      rw [show k + κ + 3 = (κ + 1) + k + 2 by ring, pow_add, pow_add]
      have hA : E.Z ^ (κ + 1) ≠ 0 := pow_ne_zero _ w019127.ne'
      have hB' : E.Z ^ k ≠ 0 := hB.ne'
      have hC : E.Z ^ 2 ≠ 0 := pow_ne_zero _ w019127.ne'
      field_simp
      ring
    rw [heq]
    have h2 : 2 / E.Z ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [E.w472339]
    calc 2 / E.Z ^ 2 * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hB.le)
      _ = (E.Z ^ k)⁻¹ := one_mul _
  linarith [w001722, hm.trans hfin]

end w621177

end w920300.w541013

end

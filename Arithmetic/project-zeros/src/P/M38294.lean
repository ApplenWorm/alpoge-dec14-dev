module
public import P.M91504
public import P.M01237
public import P.M69489
public import P.M81318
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
namespace w920300.w541013.w766123
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem v959090 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (a₁ a₀ s₁ s₀ : w354910 L) (a b : ν → w354910 L)
      (X : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 2)) (V : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 4))
      (T : ν → w131897 → w778835 E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e →
      E.w323743 m a₁ (E.P ^ e * E.Υ ^ 2) → E.w323743 m a₀ (E.P ^ e * E.Υ ^ 4) → E.w323743 m s₁ (E.P ^ e * E.Υ ^ 4) →
      E.w323743 m s₀ (E.P ^ e * E.Υ ^ 2) → (∀ z, E.w323743 m (a z) (E.P ^ e)) → (∀ z, E.w323743 m (b z) (E.P ^ e)) →
      E.v886155 m r (E.P ^ e) → E.v886155 m r (E.P ^ e * E.Υ ^ 2) → E.v886155 m r (E.P ^ e * E.Υ ^ 4) →
      w369767 (fun ω => (X ω, V ω, fun z => T z ω)) →
      w530770 (E.S.v040221 (E.ℛ.w293067 a₁ _ X ⊞₂ E.ℛ.w293067 a₀ _ V ⊞₂ E.w158919 a (fun _ => E.P ^ e) T))
               (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 V X) ⊞₂ E.ℛ.w293067 s₀ _ X ⊞₂ E.w158919 b (fun _ => E.P ^ e) T)) ≤
        w530770 (E.S.v040221 (E.ℛ.w293067 a₁ _ X ⊞₂ E.ℛ.w293067 a₀ _ V ⊞₂ E.w158919 a (fun _ => E.P ^ e) T))
          (E.S.v040221 (E.ℛ.w293067 s₁ _ V ⊞₂ E.ℛ.w293067 s₀ _ X ⊞₂ E.w158919 b (fun _ => E.P ^ e) T)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hN⟩ := w920300.w541013.w696611 (L := L) κ
  obtain ⟨c₂, hR⟩ := w920300.w541013.w776504 (L := L)
  obtain ⟨c₃, hW⟩ := w920300.w541013.w753741 (L := L)
  refine ⟨c₁ + c₂ + c₃ + k + κ + 20, ?_⟩
  intro E hE ν _ _ m r e a₁ a₀ s₁ s₀ a b X V T hν hr w795422 ha₁ ha₀ hs₁ hs₀ ha hb hS0 hS2 w224482 hU
  classical
  haveI := E.w.toExt.w175832
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ w081952 (by omega : c₁ + c₂ + c₃ + k + κ + 20 ≠ 0)).trans hE.2.1
  have hcR : c₁ + c₂ + c₃ + k + κ + 20 ≤ E.w229224 := hE.1
  have w577631 : ∀ {p : w354910 L} {qq : ℕ}, E.w323743 m p qq → w733139 E.w E.sc E.w229224 E.B m p :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.w654594, E.w989337, hf.2.2.2.1⟩
  set w687485 : w131897 → ν → w778835 E.w.D (E.P ^ e) := fun ω z => T z ω with w421401
  have w639430 : w369767 (v908891 X (v908891 V w687485)) := hU
  have w623420 : w369767 (v908891 X (v908891 (E.w947723 V X) w687485)) := w063112.w523873 hU
    { toFun := fun p => (p.1, fun j => p.2.1 j + (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
      invFun := fun p => (p.1, fun j => p.2.1 j - (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have w815779 : w369767 X := w063112.w812984 w639430
  have w463550 : w369767 (v908891 V w687485) := w063112.w949131 w639430
  have w406998 : w369767 V := w063112.w812984 w463550
  have w163927 : w369767 w687485 := w063112.w949131 w463550
  have hTi : ∀ z, w369767 (T z) := fun z => ((w357961.w080701.w834876 (E := T)).1 w163927).1 z
  have w062612 : w369767 (v908891 (E.w947723 V X) w687485) := w063112.w949131 w623420
  have w295312 : w369767 (E.w947723 V X) := w063112.w812984 w062612
  have w090455 : w369767 (v908891 X V) :=
    w063112.w812984 (E := v908891 X V) (E' := w687485) (w063112.w523873 hU (Equiv.prodAssoc _ _ _).symm)
  have w693917 : w369767 (v908891 V X) := w063112.w523873 w090455 (Equiv.prodComm _ _)
  have w539497 : ∀ {p : w354910 L}, E.w323743 m p (E.P ^ e * E.Υ ^ 2) → w357961.w080701.v050344 X (E.ℛ.w293067 p _ X) :=
    fun hf => E.ℛ.fix X (w577631 hf) hf.2.2.2.2 w815779
  have w249025 : ∀ {p : w354910 L}, E.w323743 m p (E.P ^ e * E.Υ ^ 4) → w357961.w080701.v050344 (v908891 V w687485) (E.ℛ.w293067 p _ V) :=
    fun hf => (E.ℛ.fix V (w577631 hf) hf.2.2.2.2 w406998).mono (fun o o' h => congrArg Prod.fst h)
  have w899990 : ∀ {p : w354910 L}, E.w323743 m p (E.P ^ e * E.Υ ^ 4) → w521195 (E.ℛ.w293067 p _ V) :=
    fun hf => E.ℛ.w252960 V (w577631 hf) hf.2.2.2.2 w406998
  have w862123 : ∀ {p : w354910 L}, E.w323743 m p (E.P ^ e * E.Υ ^ 4) →
      w357961.w080701.v050344 (v908891 (E.w947723 V X) w687485) (E.ℛ.w293067 p _ (E.w947723 V X)) :=
    fun hf => (E.ℛ.fix (E.w947723 V X) (w577631 hf) hf.2.2.2.2 w295312).mono (fun o o' h => congrArg Prod.fst h)
  have w139056 : ∀ {p : w354910 L}, E.w323743 m p (E.P ^ e * E.Υ ^ 4) → w521195 (E.ℛ.w293067 p _ (E.w947723 V X)) :=
    fun hf => E.ℛ.w252960 (E.w947723 V X) (w577631 hf) hf.2.2.2.2 w295312
  have w489198 : ∀ {c : ν → w354910 L}, (∀ z, E.w323743 m (c z) (E.P ^ e)) →
      w357961.w080701.v050344 (v908891 V w687485) (E.w158919 c (fun _ => E.P ^ e) T) :=
    fun hc => w883580.Field.v690086.w993584.w223619.w615203 E.w _ fun z _ =>
      (E.ℛ.fix (T z) (w577631 (hc z)) (hc z).2.2.2.2 (hTi z)).mono (fun o o' h => congrFun (congrArg Prod.snd h) z)
  have w277382 : ∀ {c : ν → w354910 L}, (∀ z, E.w323743 m (c z) (E.P ^ e)) →
      w357961.w080701.v050344 (v908891 (E.w947723 V X) w687485) (E.w158919 c (fun _ => E.P ^ e) T) :=
    fun hc => w883580.Field.v690086.w993584.w223619.w615203 E.w _ fun z _ =>
      (E.ℛ.fix (T z) (w577631 (hc z)) (hc z).2.2.2.2 (hTi z)).mono (fun o o' h => congrFun (congrArg Prod.snd h) z)
  have w523740 : ∀ {c : ν → w354910 L}, (∀ z, E.w323743 m (c z) (E.P ^ e)) → w521195 (E.w158919 c (fun _ => E.P ^ e) T) :=
    fun hc => w883580.Field.v690086.w993584.w223619.w677037 E.w _ fun z _ =>
      E.ℛ.w252960 (T z) (w577631 (hc z)) (hc z).2.2.2.2 (hTi z)
  have w266158 : w883580.Field.v690086.w950391 E.w.tov166225 (w851296 E.w.W X) := w883580.Field.v690086.w690848 w815779.1
  obtain ⟨u', hu', ho', w752956, w195371⟩ := w920300.w379801.w763920 (h := E.w.tov166225) w639430 (1 : ℝ≥0)
  obtain ⟨u'', hu'', w343778, w422619, w229574⟩ := w920300.w379801.w763920 (h := E.w.tov166225) w623420 (1 : ℝ≥0)
  simp only [one_smul] at ho' w752956 w195371 w343778 w422619 w229574
  have w500368 := w229574 _ (w139056 hs₁) (w862123 hs₁)
  have w044747 := w422619 _ (w539497 hs₀)
  have w730600 := w229574 _ (w523740 hb) (w277382 hb)
  have w244917 := w195371 _ (w899990 hs₁) (w249025 hs₁)
  have w456599 := w752956 _ (w539497 hs₀)
  have w660091 := w195371 _ (w523740 hb) (w489198 hb)
  have w414837 := ho'.w867545 (ho'.w867545 (w752956 _ (w539497 ha₁)) (w195371 _ (w899990 ha₀) (w249025 ha₀))) (w195371 _ (w523740 ha) (w489198 ha))
  have w112868 := w343778.w867545 (w343778.w867545 w500368 w044747) w730600
  have w609395 := ho'.w867545 (ho'.w867545 w244917 w456599) w660091
  have w985840 : E.P ^ e * E.Υ ^ 2 * E.Υ ≤ E.P ^ e * E.Υ ^ 4 := by
    have w053036 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne E.Υ)
    calc E.P ^ e * E.Υ ^ 2 * E.Υ = E.P ^ e * E.Υ ^ 3 := by ring
      _ ≤ E.P ^ e * E.Υ ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right w053036 (by norm_num))
  have hw1 := (hW E (hE.mono (by omega)) r (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 2) V X w693917 w985840).1
  have w069565 : v780494 (fun o => E.w.w623945 1 (E.w947723 V X) o ≠ 1 * E.w.w623945 1 V o + w136914 (E.w.v072991 1) (X o)) ≤
      E.sc.τ / 8 := by
    have e0 : (fun o => E.w.w623945 1 (E.w947723 V X) o ≠ 1 * E.w.w623945 1 V o + w136914 (E.w.v072991 1) (X o)) =
        fun o => E.w.w623945 1 (E.w947723 V X) o ≠ E.w.w623945 1 V o + E.w.w623945 1 X o := by
      funext o
      rw [one_mul]
    rw [e0]
    refine hw1.trans ?_
    have hτ : 0 ≤ E.sc.τ := E.sc.w282656.le
    linarith
  have hH : H X ≤ E.sc.T ^ 2 := by
    rw [w357961.w080701.w369767.H w815779, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have h1 := hs₀.2.2.2.2.2
    have w857782 : 1 ≤ E.sc.T := le_trans w081952 hZT
    nlinarith
  have w579870 := w920300.v476373.w511651 E.ℛ (by omega) (w577631 hs₁) hs₁.2.2.2.2 hs₁.2.2.2.2 w693917 w295312 hH 1
    (Or.inl rfl) (fun x => w136914 (E.w.v072991 1) x) w069565
  have e₁ : (E.ℛ.w293067 s₁ _ (E.w947723 V X) ⊞₂ E.ℛ.w293067 s₀ _ X ⊞₂ E.w158919 b (fun _ => E.P ^ e) T) ⊞₂ w851296 E.w.W X =
      E.w158919 b (fun _ => E.P ^ e) T ⊞₂ (E.ℛ.w293067 s₀ _ X ⊞₂ (E.ℛ.w293067 s₁ _ (E.w947723 V X) ⊞₂ w851296 E.w.W X)) := by
    rw [w661912 (E.ℛ.w293067 s₁ _ (E.w947723 V X) ⊞₂ E.ℛ.w293067 s₀ _ X), w343778.w184614 w730600 (w343778.w867545 w500368 w044747),
      w661912 (E.ℛ.w293067 s₁ _ (E.w947723 V X)), w343778.w184614 w044747 w500368]
  have e₂ : (E.ℛ.w293067 s₁ _ V ⊞₂ E.ℛ.w293067 s₀ _ X ⊞₂ E.w158919 b (fun _ => E.P ^ e) T) ⊞₂ w851296 E.w.W X =
      E.w158919 b (fun _ => E.P ^ e) T ⊞₂ (E.ℛ.w293067 s₀ _ X ⊞₂ (E.ℛ.w293067 s₁ _ V ⊞₂ w851296 E.w.W X)) := by
    rw [w661912 (E.ℛ.w293067 s₁ _ V ⊞₂ E.ℛ.w293067 s₀ _ X), ho'.w184614 w660091 (ho'.w867545 w244917 w456599),
      w661912 (E.ℛ.w293067 s₁ _ V), ho'.w184614 w456599 w244917]
  have hd : dist ((E.ℛ.w293067 s₁ _ (E.w947723 V X) ⊞₂ E.ℛ.w293067 s₀ _ X ⊞₂ E.w158919 b (fun _ => E.P ^ e) T) ⊞₂ w851296 E.w.W X)
      ((E.ℛ.w293067 s₁ _ V ⊞₂ E.ℛ.w293067 s₀ _ X ⊞₂ E.w158919 b (fun _ => E.P ^ e) T) ⊞₂ w851296 E.w.W X) ≤
        E.sc.e * E.sc.T ^ 2 := by
    rw [e₁, e₂]
    have h1 := w933315 (E.w158919 b (fun _ => E.P ^ e) T) (E.ℛ.w293067 s₀ _ X ⊞₂ (E.ℛ.w293067 s₁ _ (E.w947723 V X) ⊞₂ w851296 E.w.W X))
      (E.w158919 b (fun _ => E.P ^ e) T) (E.ℛ.w293067 s₀ _ X ⊞₂ (E.ℛ.w293067 s₁ _ V ⊞₂ w851296 E.w.W X))
    have h2 := w933315 (E.ℛ.w293067 s₀ _ X) (E.ℛ.w293067 s₁ _ (E.w947723 V X) ⊞₂ w851296 E.w.W X) (E.ℛ.w293067 s₀ _ X)
      (E.ℛ.w293067 s₁ _ V ⊞₂ w851296 E.w.W X)
    simp only [dist_self, zero_add] at h1 h2
    linarith
  have w001722 := w920300.w379801.w455550 E.S w266158 hu' hu'' ho' w343778 w414837 w609395 w112868 hd
  have hr1 : ∀ {p : w354910 L} {qq : ℕ} [NeZero qq] (Y : w131897 → w778835 E.w.D qq), E.w323743 m p qq → w369767 Y →
      w225675 (E.ℛ.w293067 p qq Y) ≤ E.Z := by
    intro p qq _ Y hf hY
    have h := hR E (hE.mono (by omega)) m qq p Y hf hY
    exact (pow_le_pow_iff_left₀ (w603083 _) w019127.le two_ne_zero).1 h
  have w399802 : w225675 (E.w158919 a (fun _ => E.P ^ e) T) ≤ E.Z ^ (κ + 1) :=
    hN E (hE.mono (by omega)) m a (fun _ => E.P ^ e) T hν ha hTi
  have w180398 : E.Z ≤ E.Z ^ (κ + 1) := le_self_pow₀ w081952 (by omega)
  have hnα : w225675 (E.ℛ.w293067 a₁ _ X ⊞₂ E.ℛ.w293067 a₀ _ V ⊞₂ E.w158919 a (fun _ => E.P ^ e) T) ≤ 3 * E.Z ^ (κ + 1) := by
    have h1 := w920300.w379801.w704844.w156876 (E.ℛ.w293067 a₁ _ X ⊞₂ E.ℛ.w293067 a₀ _ V) (E.w158919 a (fun _ => E.P ^ e) T)
    have h2 := w920300.w379801.w704844.w156876 (E.ℛ.w293067 a₁ _ X) (E.ℛ.w293067 a₀ _ V)
    have h3 := hr1 X ha₁ w815779
    have h4 := hr1 V ha₀ w406998
    linarith
  have he := w605544.w276402 E (j := k + κ + 3) (by omega) hZT
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.w126749.le (by positivity)
  have hm : w225675 (E.ℛ.w293067 a₁ _ X ⊞₂ E.ℛ.w293067 a₀ _ V ⊞₂ E.w158919 a (fun _ => E.P ^ e) T) * (E.sc.e * E.sc.T ^ 2) ≤
      3 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ := mul_le_mul hnα he he0 (by positivity)
  have hfin : 3 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hB : 0 < E.Z ^ k := pow_pos w019127 k
    have heq : 3 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ = 3 / E.Z ^ 2 * (E.Z ^ k)⁻¹ := by
      rw [show k + κ + 3 = (κ + 1) + k + 2 by ring, pow_add, pow_add]
      have hA : E.Z ^ (κ + 1) ≠ 0 := pow_ne_zero _ w019127.ne'
      have hB' : E.Z ^ k ≠ 0 := hB.ne'
      have hC : E.Z ^ 2 ≠ 0 := pow_ne_zero _ w019127.ne'
      field_simp
      ring
    rw [heq]
    have h2 : 3 / E.Z ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [E.w472339]
    calc 3 / E.Z ^ 2 * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hB.le)
      _ = (E.Z ^ k)⁻¹ := one_mul _
  linarith [w001722, hm.trans hfin]

end w920300.w541013.w766123

end

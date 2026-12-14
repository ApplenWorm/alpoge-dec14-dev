module

public import P.M91504
public import P.M58901
public import P.M49480
public import P.M15734
public import P.M83736
public import P.M02951
public import P.M40657
public import P.M79256
public import P.M34807
public import P.M35002
public import P.M01635
public import P.M98724
public import P.M59972
public import P.M26091
public import P.M68071
public import P.M74183
public import P.M67268
public import P.M17602
public import P.M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w295242
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w390152

theorem w210334 {a M N : ℕ} [NeZero a] [NeZero M] (hN : N = a * M) {z z' : ZMod a} {h h' : ZMod M}
    (he : ((z.val + a * h.val : ℕ) : ZMod N) = ((z'.val + a * h'.val : ℕ) : ZMod N)) : z = z' ∧ h = h' := by
  subst hN
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have bound : ∀ (y : ZMod a) (k : ZMod M), y.val + a * k.val < a * M := fun y k => by
    have hy := ZMod.val_lt y
    have hk := ZMod.val_lt k
    calc y.val + a * k.val < a + a * k.val := by omega
      _ = a * (k.val + 1) := by ring
      _ ≤ a * M := Nat.mul_le_mul_left _ hk
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (bound z h), Nat.mod_eq_of_lt (bound z' h')] at he
  have hz : z.val = z'.val := by
    have := congrArg (· % a) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt z),
      Nat.mod_eq_of_lt (ZMod.val_lt z')] at this
    exact this
  have hh : h.val = h'.val := by
    have := congrArg (· / a) he
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt z),
      Nat.div_eq_of_lt (ZMod.val_lt z'), zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ hz, ZMod.val_injective _ hh⟩

theorem w007417 (E : w541013 L) (r : ℕ) {q : ℕ} (Y : w131897 → w778835 E.w.D q) (o : w131897) (j : E.w.D) :
    E.v163401 r Y o j = ((Y o j).val : ZMod (E.P ^ r)) := by
  show (((E.w.v072991 1).repr (w136914 (E.w.v072991 1) (Y o)) j : ℤ) : ZMod (E.P ^ r)) = _
  rw [w577046]
  exact Int.cast_natCast _

end w390152

theorem w630586 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → w354910 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)) (D : ∀ i, w131897 → w778835 E.w.D (E.P ^ r))
      (H : ∀ i, w131897 → w778835 E.w.D (E.w430760 r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.w323743 m (b i) (q i)) → (∀ i, E.w323743 m (c i) (q i)) →
      (∀ i, E.v886155 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      w369767 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      w530770 (E.S.v040221 (w851296 E.w.W (fun ω (i : ι) => D i ω))) (E.S.v040221 (E.w158919 c (fun _ => E.top) (fun i => E.w302592 r (D i) (H i) E.top))) ≤ ∑ i, w850857 m (c i) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cF, hF⟩ := w920300.w541013.w964170.w988617 (L := L)
  refine ⟨k + κ + 3 + cF, ?_⟩
  intro E hE ι _ _ m r b c q _ X D G hι hr _hb hc w910240 htop hU
  classical
  have hEF : E.v364617 cF := hE.mono (by omega)
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ w081952 (by omega : k + κ + 3 + cF ≠ 0)) hE.2.1
  have w618342 : E.Z ^ κ ≤ E.sc.T :=
    le_trans (pow_le_pow_right₀ w081952 (by omega : κ ≤ k + κ + 3 + cF)) hE.2.1
  have w735590 : 0 < E.sc.T := by linarith
  set w063846 : w131897 → (ι → w778835 E.w.D (E.P ^ r)) := fun ω i => D i ω with w378312
  set w517287 : w131897 → (ι → w778835 E.w.D (E.w430760 r)) := fun ω i => G i ω with w112793
  set D2 : ι → w131897 → w778835 E.w.D E.top := fun i => E.w302592 r (D i) (G i) E.top with w750152
  set Z := v908891 w063846 w517287 with w508491
  have hXZ : w369767 (v908891 (fun ω (i : ι) => X i ω) Z) := hU
  have hZU : w369767 Z := w357961.w080701.w063112.w949131 hXZ
  have w437781 : w369767 (v908891 Z (fun ω (i : ι) => X i ω)) := w369767.swap hXZ
  have w561588 : w369767 w517287 := w357961.w080701.w063112.w949131 hZU
  have w449104 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have w329684 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ w081952 (by norm_num)
    exact_mod_cast (hr.trans w329684).trans (Nat.le_ceil _)
  have hN : E.top = E.P ^ r * E.w430760 r := by
    unfold w541013.top w541013.w430760
    rw [← pow_add, Nat.add_sub_cancel' w449104]
  let φ : (ι → w778835 E.w.D (E.P ^ r)) × (ι → w778835 E.w.D (E.w430760 r)) → (ι → w778835 E.w.D E.top) :=
    fun p i j => (((p.1 i j).val + E.P ^ r * (p.2 i j).val : ℕ) : ZMod E.top)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨d, h⟩ ⟨d', h'⟩ he
      have key : ∀ i j, d i j = d' i j ∧ h i j = h' i j := fun i j =>
        w390152.w210334 hN (congrFun (congrFun he i) j)
      simp only [Prod.mk.injEq]
      exact ⟨funext fun i => funext fun j => (key i j).1, funext fun i => funext fun j => (key i j).2⟩
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card]
      rw [hN]
      ring
  have w700213 : ∀ ω, (fun i => D2 i ω) = φ (Z ω) := by
    intro ω
    funext i j
    show (((E.v163401 r (D i) ω j).val + E.P ^ r * (G i ω j).val : ℕ) : ZMod E.top) =
      (((D i ω j).val + E.P ^ r * (G i ω j).val : ℕ) : ZMod E.top)
    rw [w390152.w007417, ZMod.natCast_zmod_val]
  have w101707 : w704569 (fun ω i => D2 i ω) Z := fun ω ω' h =>
    (w700213 ω).trans ((congrArg φ h).trans (w700213 ω').symm)
  have w840120 : w704569 Z (fun ω i => D2 i ω) := fun ω ω' h =>
    hφ.1 ((w700213 ω).symm.trans (h.trans (w700213 ω')))
  have w432773 : w369767 (fun ω i => D2 i ω) := by
    have h2 := w369767.comp hZU (w546029 (Equiv.ofBijective φ hφ))
    convert h2 using 1
    funext ω
    exact w700213 ω
  obtain ⟨w572924, w735404⟩ := (w357961.w080701.w834876 (E := D2)).1 w432773
  have w747623 : 1 ≤ E.Υ :=
    Nat.one_le_iff_ne_zero.2 (by unfold w541013.Υ; exact pow_ne_zero _ E.p.1.P.prop.ne_zero)
  have hqt : ∀ i, q i ≤ E.top := fun i => le_trans (Nat.le_mul_of_pos_right _ w747623) (htop i)
  have hft : ∀ i, E.w323743 m (c i) E.top := fun i => by
    have hs := w910240 i
    refine (hF E hEF m r (c i) (hc i).1 (hc i).2.2.1 (hc i).2.1 (hc i).2.2.2.1 hr ⟨?_, ?_, Or.inr rfl⟩).1
    · exact hs.1.trans (by exact_mod_cast hqt i)
    · exact hs.2.1.trans (hqt i)
  have w577631 : ∀ {a : w354910 L} {qq : ℕ}, E.w323743 m a qq → w733139 E.w E.sc E.w229224 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.w654594, E.w989337, hf.2.2.2.1⟩
  set y : ι → E.w.W.M.F := fun i => E.ℛ.w293067 (c i) E.top (D2 i) with hy
  have w043907 : ∀ i, v050344 (D2 i) (y i) := fun i => E.ℛ.fix (D2 i) (w577631 (hft i)) (hft i).2.2.2.2 (w572924 i)
  have w328037 : ∀ i, w521195 (y i) := fun i => E.ℛ.w252960 (D2 i) (w577631 (hft i)) (hft i).2.2.2.2 (w572924 i)
  set β := w381257 Finset.univ y with hβ
  set F : ι → E.w.W.M.F := fun i => w851296 E.w.W (D2 i) with w517647
  have w190356 : ∀ i, v050344 (D2 i) (F i) := fun i => w866599 (w572924 i).1
  have w804405 : ∀ i, w521195 (F i) := fun i => (w883580.Field.v690086.w690848 (h := E.w.tov166225) (w572924 i).1).w252960
  have w707145 : w851296 E.w.W Z = w381257 Finset.univ F := by
    rw [w357961.w080701.w715882 w840120 w101707]
    exact (w883580.Field.v690086.w950493 E.w.tov166225 w735404 fun i => (w572924 i).1).symm
  have w749115 : w530770 β (w851296 E.w.W Z) ≤
      ∑ i, w850857 m (c i) + (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) := by
    rw [w707145, w920300.v476373.w862793 w432773 y F w328037 w804405 w043907 w190356]
    have hi : ∀ i, w530770 (y i) (F i) ≤ w850857 m (c i) + E.sc.e * E.sc.T ^ 2 := fun i => by
      have h := w920300.v476373.w224956.w727510 E.ℛ (by have := hE.1; omega)
        (by have := hE.1; omega) (w577631 (hft i)) (hft i).2.2.2.2 (w572924 i)
      linarith [(abs_le.1 h).2]
    calc ∑ i, w530770 (y i) (F i) ≤ ∑ i, (w850857 m (c i) + E.sc.e * E.sc.T ^ 2) :=
          Finset.sum_le_sum fun i _ => hi i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w488933 : ∀ i : ι, H w517287 ≤ E.sc.T ^ 2 := fun i => by
    have hcard : (Fintype.card (ι → w778835 E.w.D (E.w430760 r)) : ℝ) =
        ((E.w430760 r : ℝ) ^ Fintype.card E.w.D) ^ Fintype.card ι := by
      simp [Fintype.card_fun, ZMod.card]
    rw [w369767.H w561588, hcard, Real.log_pow, Real.log_pow]
    have w610596 : E.w430760 r ≤ E.top := by
      unfold w541013.w430760 w541013.top
      exact Nat.pow_le_pow_right E.p.1.P.prop.pos (Nat.sub_le _ _)
    have w592473 : (0 : ℝ) < E.w430760 r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have w039027 : Real.log (E.w430760 r) ≤ Real.log E.top :=
      Real.log_le_log w592473 (by exact_mod_cast w610596)
    have w823810 : 0 ≤ Real.log (E.w430760 r) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
    have hdl : (Fintype.card E.w.D : ℝ) * Real.log (E.w430760 r) ≤ E.sc.T :=
      le_trans (mul_le_mul_of_nonneg_left w039027 (by positivity)) (hft i).2.2.2.2.2
    calc (Fintype.card ι : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.w430760 r)) ≤ E.sc.T * E.sc.T :=
          mul_le_mul (hι.trans w618342) hdl (by positivity) w735590.le
      _ = E.sc.T ^ 2 := by ring
  have w800715 : -((Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ w530770 (w851296 E.w.W w517287) β := by
    have h1 := w883580.Field.v690086.w003011.w777531.w696948 E.w (w851296 E.w.W w517287) Finset.univ y
    have h2 : ∀ i, -(E.sc.e * E.sc.T ^ 2) ≤ w530770 (w851296 E.w.W w517287) (y i) := fun i => by
      rw [w903466.w044525]
      exact w920300.v476373.w874615.w817524 E.ℛ (by have := hE.1; omega) (w577631 (hft i))
        (hft i).2.2.2.2 (w572924 i) w561588.1 (w488933 i)
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
    simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
    linarith
  obtain ⟨u₁, hu₁, ho₁, w759933, -⟩ := w920300.w379801.w763920 (h := E.w.tov166225) w437781 (1 : ℝ≥0)
  simp only [one_smul] at ho₁ w759933
  have w902245 : v050344 Z β := w883580.Field.v690086.w993584.w088508.w185167 E.w _ fun i _ =>
    (w043907 i).mono (fun o o' h => congrFun (w101707 o o' h) i)
  have w112868 : w560912.w746031 (w851296 E.w.W Z) u₁ β := w759933 _ w902245
  have w266158 : w883580.Field.v690086.w950391 E.w.tov166225 (w851296 E.w.W Z) := w883580.Field.v690086.w690848 hZU.1
  have R := w920300.w379801.w965826 E.S w266158 hu₁ ho₁ w112868
  have w286148 := (w920300.w379801.w457694 E.S hZU).1
  have e1 : w530770 (E.S.v040221 β) (E.S.v040221 (w851296 E.w.W w063846)) + w530770 (E.S.v040221 β) (E.S.v040221 (w851296 E.w.W w517287)) ≤
      w530770 β (w851296 E.w.W Z) := by
    calc _ ≤ w530770 (E.S.v040221 β) (E.S.v040221 (w851296 E.w.W w063846) ⊞₂ E.S.v040221 (w851296 E.w.W w517287)) :=
          w903466.w828581 (E.S.v040221 β) (E.S.v040221 (w851296 E.w.W w063846)) (E.S.v040221 (w851296 E.w.W w517287))
      _ = w530770 (E.S.v040221 β) (E.S.v040221 (w851296 E.w.W Z)) := (congrArg (w530770 (E.S.v040221 β)) w286148).symm
      _ = w530770 β (w851296 E.w.W Z) := R.2.1
  have w502227 : w530770 (w851296 E.w.W w517287) β ≤ w530770 (E.S.v040221 (w851296 E.w.W w517287)) (E.S.v040221 β) :=
    (w357961.w560912.w023146 _ _ _ _ _).1
  have e2 : -((Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ w530770 (E.S.v040221 β) (E.S.v040221 (w851296 E.w.W w517287)) := by
    rw [w903466.w044525]
    exact w800715.trans w502227
  have w857782 : (1 : ℝ) ≤ E.sc.T := by linarith
  have w462571 : E.sc.T ^ (k + κ + 1 + 2) ≤ E.sc.T ^ E.w229224 :=
    pow_le_pow_right₀ w857782 (by have := hE.1; omega)
  have hbound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + κ + 1))⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.w229224)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right E.w654594.1.1.1 (by positivity)
      _ ≤ (E.sc.T ^ (k + κ + 1 + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) w462571) (by positivity)
      _ = (E.sc.T ^ (k + κ + 1))⁻¹ := by
          rw [pow_add _ (k + κ + 1) 2, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ (k + κ + 1))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ w019127.le hZT _)
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by have := E.sc.w126749; positivity
  have hn : (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ (E.Z ^ (k + 1))⁻¹ := by
    calc (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ κ * (E.Z ^ (k + κ + 1))⁻¹ :=
          mul_le_mul hι hbound he0 (pow_pos w019127 κ).le
      _ = (E.Z ^ (k + 1))⁻¹ := by
          rw [show k + κ + 1 = κ + (k + 1) by ring, pow_add, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (pow_pos w019127 κ).ne', one_mul]
  have w512847 : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have w222497 : E.Z⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [E.w472339])
    have : 0 ≤ (E.Z ^ k)⁻¹ := (inv_pos.2 (pow_pos w019127 k)).le
    nlinarith
  change w530770 (E.S.v040221 (w851296 E.w.W w063846)) (E.S.v040221 β) ≤ _
  rw [w903466.w044525]
  linarith

end w920300.w541013.w295242

end

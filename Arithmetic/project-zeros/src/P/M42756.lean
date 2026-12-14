module

public import P.M80458
public import P.M55187

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w458213
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem w975806 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)) (D : ∀ i, w131897 → w778835 E.w.D (E.P ^ r))
      (H : ∀ i, w131897 → w778835 E.w.D (E.w430760 r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.v886155 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      w369767 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      w369767 (v908891 (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
          (v908891 (fun ω (i : ι) => D i ω) (fun ω (i : ι) => H i ω))) ∧
      w369767 (v908891 (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
          (fun ω (i : ι) => E.w947723 (E.w302592 r (D i) (H i) E.top)
            (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ω)) ∧
      w369767 (v908891 (fun ω (i : ι) => E.w302592 r (D i) (H i) E.top ω)
          (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))) ∧
      (∀ i, v780494 (fun o => E.v163401 r (X i) o ≠ E.v163401 r (E.w947723 (E.w302592 r (D i) (H i) E.top)
          (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i)))) o) ≤ E.sc.τ / 8) ∧
      (∀ i, v780494 (fun o => E.w.w623945 1 (E.w947723 (E.w302592 r (D i) (H i) E.top)
          (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i)))) o ≠
          1 * E.w.w623945 1 (E.w302592 r (D i) (H i) E.top) o +
            w136914 (E.w.v072991 1) (X i o - fun j => (((D i o j).val : ℕ) : ZMod (q i)))) ≤ E.sc.τ / 8) ∧
      Real.log (Fintype.card (∀ i : ι, w778835 E.w.D (q i))) ≤ E.sc.T ^ 2 ∧
      Real.log (Fintype.card (ι → w778835 E.w.D (E.P ^ r))) ≤ E.Z ^ (κ + 5) := by
  intro κ
  refine ⟨κ + 8, fun E w034648 ι _ _ m r q _ X D H hι hr w910240 hq hU => ?_⟩
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have hrc : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have w329684 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ w081952 (by norm_num)
    exact_mod_cast le_trans (le_trans hr w329684) (Nat.le_ceil _)
  have hN : E.top = E.P ^ r * E.w430760 r := by
    simp only [w541013.top, w541013.w430760, ← pow_add, Nat.add_sub_cancel' hrc]
  have h1 := w459836.w440379 X D H hU
  have h3 : w369767 (v908891 (fun ω (i : ι) => E.w302592 r (D i) (H i) E.top ω)
      (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))) := by
    have key := w063112.w523873 h1 (w459836.w949901 (D := E.w.D) q hN)
    convert key using 1
    funext ω
    ext i j <;> simp [w459836.w949901, w459836.w143041,
      w459836.w117678, w541013.w302592, w541013.v163401, w459836.w059539]
  have h2 : w369767 (v908891 (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
      (fun ω (i : ι) => E.w947723 (E.w302592 r (D i) (H i) E.top)
        (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ω)) := by
    have key := w063112.w523873 h3 (w459836.v766315 (D := E.w.D) q E.top)
    convert key using 1
    funext ω
    ext i j <;> simp [w459836.v766315, w541013.w947723]
  obtain ⟨hcR, hZT, _⟩ := w034648
  have w019127 : (0 : ℝ) < E.Z := by linarith [E.w472339]
  have w725523 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.w982104
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have w464893 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  have hdP : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ E.Z := by
    have hp : ((E.P : ℕ) : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
    calc (Fintype.card E.w.D : ℝ) * Real.log E.P = Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) := by
          rw [Real.log_pow]
      _ ≤ Real.log E.Z := Real.log_le_log (pow_pos (by linarith) _) hp
      _ ≤ E.Z := by linarith [Real.log_le_sub_one_of_pos w019127]
  have hT : E.Z ^ (κ + 8) ≤ E.sc.T := hZT
  have w973356 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ w081952 (by omega)) hT
  have w579870 : (0 : ℝ) ≤ Fintype.card E.w.D := by positivity
  have w522437 : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1l : 1 ≤ Real.log (E.P : ℝ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    nlinarith
  have w562145 : 16 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ := by
    obtain ⟨⟨⟨_, w665466⟩, hW⟩, _⟩ := E.w654594
    obtain ⟨_, _, w874779, w691213, _⟩ := hW
    have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
    have w830740 : E.w229224 ≠ 0 := by omega
    have w813904 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ w857782 w830740) w874779
    have w195375 : (1 : ℝ) ≤ E.g.β := le_trans w857782 w813904
    have w320978 : (1 : ℝ) ≤ E.g.β * E.sc.T := by nlinarith
    have hlo : E.g.β * E.sc.T ≤ E.sc.lo := le_trans (le_self_pow₀ w320978 w830740) w691213
    have w053036 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
      have := E.w512968
      simpa [w541013.Υ] using this
    have w814361 : 0 < E.g.β := by linarith
    have hτ : E.g.β⁻¹ ≤ E.sc.τ := w665466
    have w521748 : 0 < E.g.β⁻¹ := inv_pos.2 w814361
    have hsq : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have key : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = E.g.β * E.sc.T ^ 2 := by field_simp
    have w944431 : 16 * E.sc.T ≤ E.sc.T ^ 2 := by nlinarith [E.sc.w487912]
    calc 16 * (Fintype.card E.w.D : ℝ) ≤ 16 * E.sc.T := by linarith
      _ ≤ E.sc.T ^ 2 := w944431
      _ ≤ E.g.β * E.sc.T ^ 2 := by nlinarith
      _ = E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 := key.symm
      _ ≤ E.sc.τ * E.Υ := by
        apply mul_le_mul hτ (le_trans hsq w053036) (by positivity) (le_trans w521748.le hτ)
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_⟩
  · intro i
    have hXD : w369767 (v908891 (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
        (fun ω (i : ι) => D i ω)) := by
      obtain ⟨hA, hBC, hI⟩ := w250976.1 h1
      exact w250976.2 ⟨hA, w063112.w812984 hBC,
        hI.mono (w063112.w656511 _) (w063112.w918754 _ _)⟩
    have hw1 := w459836.w004731 (E.w.v072991 1) (q := fun _ => E.P ^ r) hXD i
    have w503105 := w459836.w004731 (E.w.v072991 1) (N := fun _ => E.top) h3 i
    have w574403 := w459836.w735269 hw1 w503105
    have hdvd : E.P ^ r ∣ E.top := ⟨E.w430760 r, hN⟩
    refine le_trans (w459836.w068157 ?_) (le_trans w574403 ?_)
    · intro o w713276
      by_contra hc
      push_neg at hc
      obtain ⟨e1, e2⟩ := hc
      apply w713276
      funext j
      have c1 := congrArg (fun t => (E.w.v072991 1).repr t j) e1
      have c2 := congrArg (fun t => (E.w.v072991 1).repr t j) e2
      simp only [map_add, Finsupp.add_apply, w883580.Field.w577046] at c1 c2
      simp only [Pi.sub_apply] at c1 c2
      have w306810 : (((X i o j).val : ℕ) : ℤ) =
          ((X i o j - (((D i o j).val : ℕ) : ZMod (q i))).val : ℤ) + ((D i o j).val : ℤ) := by
        rw [← c1, sub_add_cancel]
      have w431364 : ((((E.w302592 r (D i) (H i) E.top o j).val : ℕ) : ℤ) : ZMod (E.P ^ r)) = D i o j := by
        simp only [w541013.w302592]
        rw [w459836.w265166 hdvd, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
          zero_mul, add_zero, ZMod.natCast_zmod_val]
        simp only [w541013.v163401, w883580.Field.v690086.w178017.w623945]
        exact w459836.w059539 _ _ _
      simp only [w541013.v163401, w541013.w947723, w909024, w883580.Field.v690086.w178017.w623945, w883580.Field.w577046, Pi.sub_apply]
      rw [w306810, c2, Int.cast_add, Int.cast_add, w431364]
      push_cast [ZMod.natCast_zmod_val]
      ring
    · have w747623 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have w280692 : (0 : ℝ) < E.Υ := by linarith
      have w190203 : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
      have htop : (0 : ℝ) < E.top := by   exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hS : ((E.P ^ r : ℕ) : ℝ) *     (E.Υ : ℝ) ^ 2 ≤ q i := by exact_mod_cast (w910240 i).2.1
      have w077494 : (q i : ℝ) * E.Υ ≤ E.top := by exact_mod_cast hq i
      have w083329 : (0 : ℝ) ≤ ((E.P ^ r  : ℕ) : ℝ) := by positivity
      have w804048 : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
      have w680182 : ((E.P ^ r : ℕ) : ℝ) * E.Υ ≤ q i := le_trans (mul_le_mul_of_nonneg_left w804048 w083329) hS
      have e1 : (Fintype.card E.w.D :     ℝ) * ((E.P ^ r : ℕ) : ℝ) / q i ≤ Fintype.card E.w.D / E.Υ := by
        rw [div_le_div_iff₀ w190203 w280692]
        nlinarith [mul_le_mul_of_nonneg_left w680182 w579870]
      have e2 : (Fintype.card E.w.D :     ℝ) * q i / E.top ≤ Fintype.card E.w.D / E.Υ := by
        rw [div_le_div_iff₀ htop w280692]
        nlinarith [mul_le_mul_of_nonneg_left w077494 w579870]
      have w694113 : 2 * ((Fintype.card E.w.D : ℝ) / E.Υ) ≤ E.sc.τ / 8 := by
        rw [← mul_div_assoc, div_le_div_iff₀ w280692 (by norm_num)]
        linarith
      push_cast at e1 e2 ⊢
      linarith
  · intro i
    have hw := w459836.w004731 (E.w.v072991 1) (N := fun _ => E.top) h3 i
    have htop : (0 : ℝ) < E.top := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have w077494 : (q i : ℝ) * E.Υ ≤ E.top := by exact_mod_cast hq i
    have w190203 : (0 : ℝ) ≤ q i := by positivity
    have w890153 : (Fintype.card E.w.D : ℝ) * q i / E.top ≤ E.sc.τ / 8 := by
      rw [div_le_div_iff₀ htop (by norm_num)]
      have w551961 : 0 ≤ E.sc.τ := E.sc.w282656.le
      nlinarith [mul_le_mul_of_nonneg_left w077494 w551961, mul_le_mul_of_nonneg_left w562145 w190203]
    simp only [one_mul]
    exact le_trans hw w890153
  ·
    have hκ : E.Z ^ κ ≤ E.Z ^ (κ + 8) := pow_le_pow_right₀ w081952 (by omega)
    have w815779 : w369767 (fun o (i : ι) => X i o) :=
      w063112.w812984 (E' := fun ω => ((fun i : ι => D i ω), fun i : ι => H i ω)) hU
    refine (w883580.Field.v265048.w096924 w815779 (S := E.sc.T) (by linarith [E.sc.w487912]) ?_ ?_).2
    · intro i
      have w053036 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
      have hqt : q i ≤ E.top := le_trans (Nat.le_mul_of_pos_right _ w053036) (hq i)
      have w190203 : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
      have w463900 : Real.log (q i) ≤ ⌈E.Z ^ 5⌉₊ * Real.log E.P := by
        calc Real.log (q i) ≤ Real.log (E.top : ℝ) := Real.log_le_log w190203 (by exact_mod_cast hqt)
          _ = ⌈E.Z ^ 5⌉₊ * Real.log E.P := by simp [w541013.top, Real.log_pow]
      have hc : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have w022138 : E.Z ^ 5 + 1 ≤ 2 * E.Z ^ 5 := by nlinarith [one_le_pow₀ (n := 5) w081952]
      calc (Fintype.card E.w.D : ℝ) * Real.log (q i)
          ≤ (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log E.P) := by gcongr
        _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by ring
        _ ≤ (2 * E.Z ^ 5) * E.Z := by gcongr; linarith
        _ ≤ E.Z ^ (κ + 8) := by
          have : 2 * E.Z ^ 5 * E.Z ≤ E.Z ^ 7 := by
            have : (2 : ℝ) ≤ E.Z := by linarith [E.w472339]
            nlinarith [pow_pos w019127 6]
          exact le_trans this (pow_le_pow_right₀ w081952 (by omega))
        _ ≤ E.sc.T := hT
    · exact le_trans hι (le_trans hκ hT)
  ·
    have hcard : Real.log (Fintype.card (ι → w778835 E.w.D (E.P ^ r))) =
        Fintype.card ι * (r * ((Fintype.card E.w.D : ℝ) * Real.log E.P)) := by
      simp [Fintype.card_pi, ZMod.card, Real.log_pow]
      left
      ring
    rw [hcard]
    calc (Fintype.card ι : ℝ) * (r * ((Fintype.card E.w.D : ℝ) * Real.log E.P))
        ≤ E.Z ^ κ * (E.Z ^ 3 * E.Z) := by gcongr
      _ = E.Z ^ (κ + 4) := by ring
      _ ≤ E.Z ^ (κ + 5) := pow_le_pow_right₀ w081952 (by omega)

end w920300.w541013.w458213

end

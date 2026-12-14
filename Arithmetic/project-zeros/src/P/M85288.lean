module
public import P.M91504
public import P.M55734
public import P.M37888
public import P.M28371
public import P.M04437
public import P.M58901

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w287067
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.v476373

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w141870 {D O : Type} [Fintype D] [CommRing O] (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (x : D → ZMod q) (hx : ∀ j, x j ≠ 0) :
    w136914 b (-x) = -w136914 b x + ∑ j, (q : ℤ) • b j := by
  simp only [w883580.Field.w136914]
  have h : ∀ j, (((-x) j).val : ℤ) = (q : ℤ) - ((x j).val : ℤ) := by
    intro j
    have w573381 : ((-x) j).val = q - (x j).val := by
      rw [Pi.neg_apply]
      haveI : NeZero (x j) := ⟨hx j⟩
      exact ZMod.val_neg_of_ne_zero (x j)
    rw [w573381, Nat.cast_sub (ZMod.val_le (x j))]
  simp only [h, sub_smul, Finset.sum_sub_distrib]
  abel

set_option maxHeartbeats 800000 in
theorem w726761 {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ} (R : v476373 w sc c B)
    {m q : ℕ} [NeZero q] {a : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a) (hq : w668408 w sc m q)
    {X : w131897 → w778835 w.D q} (hX : w369767 X) (hz : v780494 (fun o => ∃ j, X o j = 0) ≤ sc.τ / 8) :
    dist (R.w293067 a q (fun o => -X o)) (R.w293067 a q X) ≤ sc.e * sc.T ^ 2 := by
  have hXZ : w369767 (v908891 X (fun _ : w131897 => ())) :=
    w063112.w523873 hX (Equiv.prodPUnit (w778835 w.D q)).symm
  have hX' : w369767 (fun o => -X o) := w063112.w523873 hX (Equiv.neg (w778835 w.D q))
  have hU : w369767 (fun _ : w131897 => ()) := w063112.w949131 hXZ
  have hH : H (fun _ : w131897 => ()) ≤ sc.T ^ 2 := by
    rw [w369767.H hU]; simp only [Fintype.card_unit, Nat.cast_one, Real.log_one]; positivity
  have hpr : v780494 (fun o => w.w623945 1 (fun o => -X o) o ≠ (-1 : 𝓞 L) * w.w623945 1 X o +
      ∑ j, (q : ℤ) • w.v072991 1 j) ≤ sc.τ / 8 := by
    refine le_trans (w357961.w080701.v724198.w344807 ?_) hz
    intro o ho
    by_contra w713276
    push Not at w713276
    apply ho
    change w883580.Field.w136914 (w.v072991 1) (-X o) = -1 * w883580.Field.w136914 (w.v072991 1) (X o) + ∑ j, (q : ℤ) • w.v072991 1 j
    rw [w141870 (w.v072991 1) (X o) w713276, neg_one_mul]
  have h := R.w511651 hc ha hq hq hXZ hX' hH (-1) (Or.inr (Or.inl rfl))
    (fun _ : Unit => ∑ j, (q : ℤ) • w.v072991 1 j) hpr
  simpa only [w246748, w360789] using h

theorem w063213 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ (e : ℕ) (X : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 2)),
    w369767 X → v780494 (fun o => ∃ j, X o j = 0) ≤ E.sc.τ / 8 := by
  refine ⟨1, fun E hE e X hX => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have w747623 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  obtain ⟨⟨-, hτ⟩, hW'⟩ := E.w654594.1
  obtain ⟨-, -, w874779, w691213, -⟩ := hW'
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have hc1 : 1 ≤ E.w229224 := le_trans (by norm_num) hcR
  have w108647 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ (by linarith) (by omega)) w874779
  have w055743 : 0 < E.g.β := by linarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) w691213
  have hY : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.w512968
    simp only [w541013.Υ, Nat.cast_pow]
    exact this
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h5 := E.w982104
    have w462571 := E.pow_le
    have hlt : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast hlt.le
    have w512847 : E.Z ≤ E.sc.T := by simpa using hZT
    linarith
  have w313343 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have w594193 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have h1 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have h2 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) := h1.trans hY
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have w843468 : 1 ≤ E.sc.τ * E.g.β := by
    have := mul_le_mul_of_nonneg_right hτ w055743.le
    rwa [inv_mul_cancel₀ w055743.ne'] at this
  have hPe : 1 ≤ E.P ^ e := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne _))
  have w077494 : (E.Υ : ℝ) ^ 2 ≤ ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by
    have : E.Υ ^ 2 ≤ E.P ^ e * E.Υ ^ 2 := Nat.le_mul_of_pos_left _ hPe
    exact_mod_cast this
  have hbt : 100 ≤ E.g.β * E.sc.T := by nlinarith
  have w423175 : 2 ≤ E.P ^ e * E.Υ ^ 2 := by
    have h4 : (100 : ℝ) ≤ (E.g.β * E.sc.T) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hbt 4]
    have : (2 : ℝ) ≤ ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have w313712 : (1 : ZMod (E.P ^ e * E.Υ ^ 2)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  haveI : NeZero (1 : ZMod (E.P ^ e * E.Υ ^ 2)) := ⟨fun h => by rw [h, ZMod.val_zero] at w313712; exact absurd w313712 (by norm_num)⟩
  have hneg1 : (-1 : ZMod (E.P ^ e * E.Υ ^ 2)).val = E.P ^ e * E.Υ ^ 2 - 1 := by
    rw [ZMod.val_neg_of_ne_zero, w313712]
  have himp : ∀ o, (∃ j, X o j = 0) →
      ∃ j ∈ (Finset.univ : Finset E.w.D), E.P ^ e * E.Υ ^ 2 - 1 ≤ (X o j - 1).val := by
    rintro o ⟨j, hj⟩
    refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [hj, zero_sub, hneg1]
  refine (w883580.w961856.w283086 himp).trans ?_
  refine (w883580.Field.w743368.w521121 _ _).trans ?_
  have hj : ∀ j, v780494 (fun o => E.P ^ e * E.Υ ^ 2 - 1 ≤ (X o j - 1).val) ≤
      1 / ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by
    intro j
    have w404303 : w369767 (fun o => X o j - 1) := by
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod (E.P ^ e * E.Υ ^ 2)) j) :=
        fun y => ⟨fun _ => y, rfl⟩
      have h1 := w369767.comp hX (w904530 _ hs)
      have h2 := w063112.w523873 h1 (Equiv.subRight (1 : ZMod (E.P ^ e * E.Υ ^ 2)))
      convert h2 using 1
      funext o
      rfl
    have := w883580.w961856.w386162 w404303 (E.P ^ e * E.Υ ^ 2 - 1)
    rwa [Nat.sub_sub_self (by omega), Nat.cast_one] at this
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w853981 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast w747623
  calc (Fintype.card E.w.D : ℝ) * (1 / ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ))
        ≤ E.sc.T * (1 / (E.g.β * E.sc.T) ^ 4) := by
        apply mul_le_mul hd _ (by positivity) (by linarith)
        exact one_div_le_one_div_of_le (by positivity) (w594193.trans w077494)
    _ ≤ E.sc.τ / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have h3 : 8 * (E.g.β * E.sc.T) ≤ (E.g.β * E.sc.T) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hbt 3]
        have h4 : 0 < E.sc.T := by linarith
        nlinarith [mul_le_mul_of_nonneg_left w843468 (by positivity : (0:ℝ) ≤ (E.g.β * E.sc.T) ^ 4 / E.g.β)]

theorem w595796 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e : ℕ} (w795422 : r ≤ e)
    (X : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : w131897 → w778835 E.w.D (E.P ^ e))
    (H H' : w131897 → w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → w131897 → w778835 E.w.D (E.P ^ e))
    (hU : w369767 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    E.w295295 (w302271.w946805 (q := fun _ => E.P ^ e) (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X)
      (fun ω j => -X ω j) T) := by
  have h0 : w369767 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) :=
    w063112.w812984 (E := fun ω => (X ω, Y ω, H ω, fun z => T z ω)) (E' := H') hU
  have hp := w643995.w712482 E r e X Y H T w795422 h0
  let f : w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × (w778835 E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → w778835 E.w.D (E.P ^ e))) ≃
      w778835 E.w.D (E.P ^ e * E.Υ ^ 4) × w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → w778835 E.w.D (E.P ^ e)) :=
    { toFun := fun p => (p.2.1, -p.1, p.2.2)
      invFun := fun p => (-p.2.1, p.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  exact w302271.w611200 E _ _ T (w063112.w523873 hp f)

theorem w986716 (E : w541013 L) {r e : ℕ} (w795422 : r ≤ e) (X : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 2))
    (H' : w131897 → w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (o : w131897) :
    E.v163401 r (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) o = E.v163401 r (fun ω j => -X ω j) o := by
  have w780940 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 4 := Dvd.dvd.mul_right (pow_dvd_pow _ w795422) _
  funext j
  conv_lhs => rw [w338991.w662881]
  simp only [w541013.w302592]
  rw [w302271.v220082 w780940, map_natCast]
  push_cast
  rw [ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero]

end w920300.w541013.w287067

namespace w920300.w541013.w200861
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem w375852 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : w354910 L) (b : ι → w354910 L)
      (X : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : w131897 → w778835 E.w.D (E.P ^ e))
      (H H' : w131897 → w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → w131897 → w778835 E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.w323743 m s₀ (E.P ^ e) → E.w323743 m s₀ (E.P ^ e * E.Υ ^ 2) → E.w323743 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.w323743 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.w323743 m (b z) (E.P ^ e)) →
      E.w328791 m r (E.Z ^ k')⁻¹ s₀ → E.w328791 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.w328791 m r (E.Z ^ k')⁻¹ (b z)) →
      E.v886155 m r (E.P ^ e) → E.v886155 m r (E.P ^ e * E.Υ ^ 4) →
      w369767 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.w293067 s₀ _ (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.w158919 b (fun _ => E.P ^ e) T))
          (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.w293067 s₀ _ X ⊞₂ E.w158919 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, w253493⟩ := w541013.w722392 (L := L) (κ + 1) (k + 1)
  obtain ⟨c₂, hz⟩ := w287067.w063213 (L := L)
  obtain ⟨c₃, he⟩ := w837589.w880173 (L := L) (k + 1)
  refine ⟨k', max (max c₁ c₂) (max c₃ 1), fun E hE ι _ _ m r e s₀ s₁ b X Y H H' T hcard _ w795422 _ hF0 w197090 _ w168154
    w172889 w221876 hR1 hRb hS w224482 hU => ?_⟩
  have hc : 1 ≤ E.w229224 := le_trans (by omega) hE.1
  have w901934 : E.w323743 m s₀ (E.P ^ e * E.Υ ^ 4) := ⟨hF0.1, hF0.2.1, hF0.2.2.1, hF0.2.2.2.1, w168154.2.2.2.2⟩
  have hS2 : E.v886155 m r (E.P ^ e * E.Υ ^ 2) := w302271.w597114 E hS w224482
  have hJ1 := w302271.w537632 E w795422 X Y H H' T hU
  have hJ2 := w287067.w595796 E w795422 X Y H H' T hU
  have w347133 : ∀ i, E.w323743 m (w302271.w975834 s₁ s₀ b i)
      (w302271.w814766 (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 4) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact w168154
    · exact w901934
    · exact w172889 z
  have w925322 : ∀ i, E.w323743 m (w302271.w975834 s₁ s₀ b i)
      (w302271.w814766 (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 2) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact w168154
    · exact w197090
    · exact w172889 z
  have h1 : dist (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.w293067 s₀ _ (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.w158919 b (fun _ => E.P ^ e) T))
      (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.w293067 s₀ (E.P ^ e * E.Υ ^ 2) (fun ω j => -X ω j) ⊞₂ E.w158919 b (fun _ => E.P ^ e) T)) ≤
      (E.Z ^ (k + 1))⁻¹ := by
    rw [w302271.w998972 E m s₁ s₀ b _ _ _ _ _ T w347133 hJ1, w302271.w998972 E m s₁ s₀ b _ _ _ _ _ T w925322 hJ2]
    refine w253493 E (hE.mono (by omega)) m r _ _ _ _ _ (w302271.v728609 E hcard) w347133 w925322 ?_ ?_ ?_ hJ1 hJ2 ?_
    · rintro (_ | _ | z)
      · exact hR1
      · exact w221876
      · exact hRb z
    · rintro (_ | _ | z)
      · exact w224482
      · exact w224482
      · exact hS
    · rintro (_ | _ | z)
      · exact w224482
      · exact hS2
      · exact hS
    · intro i
      have hτ : 0 < E.sc.τ := E.sc.w282656
      have h0 : ∀ o, E.v163401 r (w302271.w946805 (q := fun _ => E.P ^ e)
          (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o =
          E.v163401 r (w302271.w946805 (q := fun _ => E.P ^ e) (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (fun ω j => -X ω j) T i) o := by
        intro o
        rcases i with _ | _ | z
        · rfl
        · exact w287067.w986716 E w795422 X H' o
        · rfl
      have w918091 : (fun o => E.v163401 r (w302271.w946805 (q := fun _ => E.P ^ e)
          (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o ≠
          E.v163401 r (w302271.w946805 (q := fun _ => E.P ^ e) (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (fun ω j => -X ω j) T i) o) = fun _ => False := by
        funext o
        simp only [h0 o, ne_eq, not_true_eq_false]
      rw [w918091]
      simp only [v780494, Set.ofPred_false, measureReal_empty]
      linarith
  have hX : w369767 X := w063112.w812984 (w063112.w812984
    (E := fun ω => (X ω, Y ω, H ω, fun z => T z ω)) (E' := H') hU)
  have hn := w287067.w726761 E.ℛ hc (w302271.w990789 E w197090) w197090.2.2.2.2 hX
    (hz E (hE.mono (by omega)) e X hX)
  have h2 : dist (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.w293067 s₀ (E.P ^ e * E.Υ ^ 2) (fun ω j => -X ω j) ⊞₂ E.w158919 b (fun _ => E.P ^ e) T))
      (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.w293067 s₀ _ X ⊞₂ E.w158919 b (fun _ => E.P ^ e) T)) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (w920300.w379801.w704844.w167573 E.S _ _).trans ?_
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact hn
  have h3 := he E (hE.mono (by omega))
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have hfin : (E.Z ^ (k + 1))⁻¹ + (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have hu : 0 ≤ (E.Z ^ k)⁻¹ := by positivity
    have hzi : E.Z⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num
      linarith
    nlinarith
  linarith [dist_triangle
    (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.w293067 s₀ _ (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.w158919 b (fun _ => E.P ^ e) T))
    (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.w293067 s₀ (E.P ^ e * E.Υ ^ 2) (fun ω j => -X ω j) ⊞₂ E.w158919 b (fun _ => E.P ^ e) T))
    (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.w293067 s₀ _ X ⊞₂ E.w158919 b (fun _ => E.P ^ e) T))]

end w920300.w541013.w200861

end

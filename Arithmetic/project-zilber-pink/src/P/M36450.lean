import P.M19062
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace w581521.w608183
open Matrix
section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
theorem w633002 [w399838.T.Sc] (hG : w581521.w608183.T.w681509) (hE : w581521.w608183.T.w643235) (hU : w581521.w608183.T.w981869) (hF : w581521.w608183.T.w350316) : w581521.w608183.T.w920562 := by
  intro c
  obtain ⟨w661683, w868705⟩ := hG c
  obtain ⟨w110973, hCE⟩ := hE c
  obtain ⟨w685684, w768911⟩ := hU c
  obtain ⟨w929030, hCF⟩ := hF c
  refine ⟨(w685684 + w929030 + 2) * (w685684 + 1) + w661683, ?_⟩
  intro n L K _ _ v b w112801 V h h' r s hz hh hV w223575 h0 hrs w718680
  have hb := w812994 L v w112801
  have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
  have hp0 : ∀ k : ℕ, 0 ≤ b ^ k := fun k => by linarith [hp k]
  have w579527 : ∀ k ≤ (w685684 + w929030 + 2) * (w685684 + 1) + w661683, b ^ k * r ≤ b ^ ((w685684 + w929030 + 2) * (w685684 + 1) + w661683) * r :=
    fun k hk => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) h0
  obtain ⟨w690464, -, -⟩ := hCE n L K v b w112801
  have hz' := w528068 L hz
  have w562255 : -h ∈ V := V.neg_mem w223575
  have hs0 : 0 ≤ s := h0.trans hrs
  have w763151 : ∀ g : GL (Fin n) K, g ∈ w896646 L K → w581521.L.w954675 L g.1 := fun g hg =>
    ((Submonoid.mem_units_iff _ _).1 (w690464 hg).1).1
  constructor
  · intro hcf hz2 w372957 hs w387345 w752278
    have w786050 := hCF n L K v b w112801 V h r (fun i => V ⊓ lo L h' i) Set.univ hz hh hV w223575 h0
      (lt_of_le_of_lt (w579527 w929030 (by nlinarith)) w387345) trivial
      (fun i _ => ⟨inf_le_left, fun x hx y hy => ⟨hV x hx.1 y hy.1, by simpa using w016236 L hx.2 hy.2⟩,
        (w752278 i).1, (w752278 i).2⟩)
    obtain ⟨u, hu, w565316⟩ := w786050
    have hr1 : b ^ w929030 * r < 1 := lt_of_le_of_lt (w579527 w929030 (by nlinarith)) w387345
    have hB := (w768911 n L K v b w112801 V h (b ^ w929030 * r) hz hh hV w223575 (mul_nonneg (hp0 _) h0) (by linarith)).2
    obtain ⟨huG, -, w457044, -, -, -⟩ := hB u hu
    obtain ⟨-, w122337, -, -, -, -⟩ := hB u⁻¹ w457044
    have hδ : b ^ w685684 * (b ^ w929030 * r) = b ^ (w685684 + w929030) * r := by ring
    have hδ1 : b ^ w685684 * (b ^ w929030 * r) ≤ 1 := by
      rw [hδ]; linarith [w579527 (w685684 + w929030) (by nlinarith)]
    have w524104 : w779333 v 1 (u⁻¹).1 := w018114 v w122337 hδ1
    have w952903 : w581521.L.w954675 L (u⁻¹).1 := w763151 _ ((w896646 L K).inv_mem huG)
    have w319936 : ∀ i y, y ∈ V ⊓ lo L h i → u.1 *ᵥ y ∈ V ⊓ lo L h' i := fun i y hy => by
      rw [← w565316 i trivial]; exact Submodule.mem_map_of_mem hy
    have w266882 : ∀ i w, w ∈ V ⊓ lo L h' i → (u⁻¹).1 *ᵥ w ∈ V ⊓ lo L h i := fun i w hw => by
      rw [← w565316 i trivial] at hw
      obtain ⟨z, w922698, rfl⟩ := hw
      simpa [mulVec_mulVec] using w922698
    obtain ⟨h2, w004599⟩ : ∃ h2, h2 = (u⁻¹).1 *ᵥ h' := ⟨_, rfl⟩
    have w086483 : h' ∈ V ⊓ lo L h' 0 :=
      ⟨w372957, w350491 L h' 0 ((w521561 L).2 (by rw [w581521.L.w567354]; simp))⟩
    have w596422 : h2 ∈ V := by rw [w004599]; exact (w266882 0 h' w086483).1
    have w553822 : h2 - h ∈ V := V.sub_mem w596422 w223575
    have w400209 : ∀ j y, y ∈ V → y ∈ wt L h j → ad L K (h2 - h) *ᵥ y ∈ lo L h (j - 1) := by
      intro j y hy hyw
      have huy := w319936 j y ⟨hy, w350491 L h j hyw⟩
      have hw : ad L K h' *ᵥ (u.1 *ᵥ y) - (j : K) • (u.1 *ᵥ y) ∈ V ⊓ lo L h' (j - 1) :=
        ⟨V.sub_mem (hV h' w372957 _ huy.1) (V.smul_mem _ huy.1), w373548 L huy.2⟩
      have := (w266882 (j - 1) _ hw).2
      have e1 : (u⁻¹).1 *ᵥ (ad L K h' *ᵥ (u.1 *ᵥ y)) = ad L K h2 *ᵥ y := by
        rw [mulVec_mulVec, w952903 h', ← mulVec_mulVec, mulVec_mulVec y (u⁻¹).1 u.1, w004599]; simp
      have e2 : (u⁻¹).1 *ᵥ ((j : K) • (u.1 *ᵥ y)) = (j : K) • y := by
        rw [mulVec_smul, mulVec_mulVec]; simp
      rw [mulVec_sub, e1, e2] at this
      rw [w581521.L.w550753, sub_mulVec, (w521561 L).1 hyw]
      exact this
    have w471626 := w868705 n L K v b w112801 h hz hh
    choose w323966 w291169 w146873 w684597 using fun k : ℤ => w471626 {k}
    have w512579 : ∀ x ∈ V, ad L K h *ᵥ x ∈ V := fun x hx => hV h w223575 x hx
    have w362383 : ∀ k : ℤ, 0 ≤ k → ∀ y ∈ V, ad L K (w323966 k *ᵥ (h2 - h)) *ᵥ y = 0 := by
      intro k hk y hy
      rw [← w007584 L w684597 hz y, w697403]
      refine Finset.sum_eq_zero fun j _ => ?_
      have w204398 : w323966 j *ᵥ y ∈ V := w725803 w512579 (w291169 j) hy
      have w831707 : w323966 j *ᵥ y ∈ wt L h j := w795952 L (w684597 j) hz y
      rw [← w058140 L (w684597 k) (w684597 (j + k)) hz w831707]
      exact w532489 L (w684597 (j + k)) (by omega : j - 1 < j + k) (w400209 j _ w204398 w831707)
    have w532320 : ∀ k : ℤ, 0 ≤ k → w323966 k *ᵥ (h2 - h) = 0 := fun k hk =>
      hcf _ (w725803 w512579 (w291169 k) w553822) (w362383 k hk)
    have w589451 : h2 - h ∈ lo L h (-1) := by
      rw [← w007584 L w684597 hz (h2 - h)]
      refine Submodule.sum_mem _ fun k _ => ?_
      by_cases hk : 0 ≤ k
      · rw [w532320 k hk]; exact Submodule.zero_mem _
      · exact w759414 L h (by omega) (w350491 L h k (w795952 L (w684597 k) hz _))
    set w517237 := b ^ (w685684 + w929030 + 1) * s with hrm
    have w150084 : 0 ≤ w517237 := mul_nonneg (hp0 _) hs0
    have hdb : v080436 v w517237 (h2 - h) := by
      have e : h2 - h = (u⁻¹).1 *ᵥ (h' - h) + ((u⁻¹).1 - 1) *ᵥ h := by
        rw [w004599, mulVec_sub, sub_mulVec, one_mulVec]; abel
      rw [e]
      refine v080436.add (w587134 v (w524104.v821038 hs zero_le_one hs0) ?_)
        (w587134 v (w122337.v821038 hh (mul_nonneg (hp0 _) (mul_nonneg (hp0 _) h0)) (by linarith)) ?_)
      · rw [hrm, one_mul]; nlinarith [hp (w685684 + w929030 + 1)]
      · rw [hδ, hrm]
        calc b ^ (w685684 + w929030) * r * b ≤ b ^ (w685684 + w929030) * s * b :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrs (hp0 _)) (by linarith)
          _ = b ^ (w685684 + w929030 + 1) * s := by ring
    set b' := b ^ (w685684 + w929030 + 2) with hb'
    have hbb' : b ≤ b' := by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b' := pow_le_pow_right₀ hb (by omega)
    have w501082 : v364617 L v c b' := ⟨w112801.1, le_trans w112801.2 (mul_le_mul_of_nonneg_right hbb' (v.ν.nonneg _))⟩
    have w521401 : w517237 ≤ b' := by
      rw [hrm, hb']
      calc b ^ (w685684 + w929030 + 1) * s ≤ b ^ (w685684 + w929030 + 1) * b := mul_le_mul_of_nonneg_left w718680 (hp0 _)
        _ = b ^ (w685684 + w929030 + 2) := by ring
    have hmem : -(h2 - h) ∈ V ⊓ lo L (-(-h)) (-1) := by
      rw [neg_neg]; exact ⟨V.neg_mem w553822, (lo L h (-1)).neg_mem w589451⟩
    obtain ⟨u', hu', w207708⟩ := (w768911 n L K v b' w501082 V (-h) w517237 hz' (w587134 v (w484813 v hh) hbb') hV w562255
      w150084 w521401).1 _ hmem (w484813 v hdb)
    refine ⟨u, u', w938870 L v hu (w579527 w929030 (by nlinarith)), w938870 L v hu' ?_, ?_⟩
    · rw [hb', hrm, ← mul_assoc, ← pow_mul, ← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by nlinarith)) hs0
    · have e : u'.1 *ᵥ h = h2 := by
        have := congrArg Neg.neg w207708
        rw [Matrix.mulVec_neg, neg_neg] at this
        rw [this]; abel
      rw [Units.val_mul, ← mulVec_mulVec, e, w004599, mulVec_mulVec]; simp
  · intro u u' hu hu' hh' i
    by_cases w619423 : 1 ≤ b ^ ((w685684 + w929030 + 2) * (w685684 + 1) + w661683) * r
    · have triv : ∀ P Q : Submodule K (w295602 n K), w623087 v (b ^ ((w685684 + w929030 + 2) * (w685684 + 1) + w661683) * r) P Q :=
        fun P Q x _ t t0 ht => ⟨0, Q.zero_mem, fun k => by simpa using t0, fun k => by
          simpa using (ht k).trans (by nlinarith)⟩
      exact ⟨triv _ _, triv _ _⟩
    push_neg at w619423
    have w816854 := (w768911 n L K v b w112801 V h r hz hh hV w223575 h0 (hrs.trans w718680)).2
    have hBs := (w768911 n L K v b w112801 V (-h) s hz' (w484813 v hh) hV w562255 hs0 w718680).2
    obtain ⟨huG, w108786, w457044, -, -, -⟩ := w816854 u hu
    obtain ⟨-, w122337, -, -, -, -⟩ := w816854 u⁻¹ w457044
    obtain ⟨w913358, -, w014532, -, w879824, -⟩ := hBs u' hu'
    obtain ⟨-, -, -, -, w612854, -⟩ := hBs u'⁻¹ w014532
    simp only [neg_neg] at w879824 w612854
    have hcu : b ^ w685684 * r ≤ b ^ ((w685684 + w929030 + 2) * (w685684 + 1) + w661683) * r := w579527 w685684 (by nlinarith)
    have w519734 : 0 ≤ b ^ w685684 * r := mul_nonneg (hp0 _) h0
    have hu1 : w779333 v 1 u.1 := w018114 v w108786 (by linarith)
    have w826580 : w779333 v 1 (u⁻¹).1 := w018114 v w122337 (by linarith)
    have hg : w581521.L.w954675 L (u * u').1 := w763151 _ ((w896646 L K).mul_mem huG w913358)
    have hlo : lo L h' i = (lo L h i).map (u * u').1.mulVecLin := by rw [hh']; exact w973334 L hg h i
    have keep : ∀ (w : GL (Fin n) K), (∀ i, ∀ y ∈ lo L h i, w.1 *ᵥ y - y ∈ lo L h (i - 1)) →
        ∀ y ∈ lo L h i, w.1 *ᵥ y ∈ lo L h i := fun w hw y hy => by
      have := (lo L h i).add_mem hy (w759414 L h (by omega) (hw i y hy))
      simpa using this
    refine ⟨fun x hx t t0 ht => ?_, fun x hx t t0 ht => ?_⟩
    · rw [hlo] at hx
      obtain ⟨z', hz', rfl⟩ := hx
      refine ⟨u'.1 *ᵥ z', keep u' w879824 z' hz', ?_, ?_⟩
      · have := w826580.v821038 ht zero_le_one t0
        simpa [mulVec_mulVec] using this
      · have hzt : v080436 v t (u'.1 *ᵥ z') := by
          have := w826580.v821038 ht zero_le_one t0
          simpa [mulVec_mulVec] using this
        have e : (u * u').1.mulVecLin z' - u'.1 *ᵥ z' = (u.1 - 1) *ᵥ (u'.1 *ᵥ z') := by
          rw [Matrix.mulVecLin_apply, Units.val_mul, sub_mulVec, one_mulVec, mulVec_mulVec]
        rw [e]
        exact w587134 v (w108786.v821038 hzt w519734 t0) (mul_le_mul_of_nonneg_right hcu t0)
    · have hy : u.1 *ᵥ x ∈ lo L h' i := by
        rw [hlo]
        refine Submodule.mem_map.2 ⟨(u'⁻¹).1 *ᵥ x, keep u'⁻¹ w612854 x hx, ?_⟩
        simp [mulVec_mulVec]
      refine ⟨u.1 *ᵥ x, hy, by simpa using hu1.v821038 ht zero_le_one t0, ?_⟩
      have e : x - u.1 *ᵥ x = -((u.1 - 1) *ᵥ x) := by rw [sub_mulVec, one_mulVec]; abel
      rw [e]
      exact w484813 v (w587134 v (w108786.v821038 ht w519734 t0) (mul_le_mul_of_nonneg_right hcu t0))
end w581521.w608183

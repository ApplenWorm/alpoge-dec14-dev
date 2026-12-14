import P.M11548
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

namespace v001272

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F]

theorem w147118 (k : w032377) (w265582 : w606030) {t : Ω} (hB : v696127 L t) (X : Frame Ω F) (b : w267866 L t)
    {S : w753444 L} {M : w289150 Ω F S} {P : Finset S.w931005} (hP : w740853 X b.1 M P) (i : S.ι) : 0 ≤ S.d i := by
  have hpre := hP.model.pre
  obtain ⟨⟨w736210, hK0, hds⟩, -⟩ := w265582.w906912 L Ω F t hB X b S M hpre
  obtain ⟨-, hmul⟩ := w265582.mul L Ω F t hB X b S M hpre
  obtain ⟨w626430, w040478, w677075⟩ := (hmul _ w736210).1 3
  obtain ⟨-, w313712, w713276, w114966, -⟩ := w265582.one L Ω F t hB X b S M hpre _ w626430
  obtain ⟨-, -, w795580⟩ := w265582.deg L Ω F t hB X b S M hpre _ w626430
  obtain ⟨P₀⟩ := (@k.w482450.w807625 L (S.K i) _ _ _ _).nonempty
  set β : S.w931005 := ⟨i, P₀⟩ with hβ
  obtain ⟨s, hs, w621878, w000881⟩ := hP.gen β
  have w338332 := (k.form.w460837 L Ω F t hB X b S M hpre 3 (by norm_num) s hs).2
  have w053404 : w157548 M ((M.gen X)⁻¹ ^ (3 : ℤ)) = (3 : ℤ) • X.K := by
    rw [w040478, hK0]
  have hmem : s ∈ w210261 M ((M.gen X)⁻¹ ^ (3 : ℤ)) := by
    refine (w114966 s).2 ⟨?_, ?_⟩
    · rw [w053404]
      simpa [Frame.R] using hs
    · refine Finset.sup_le fun j _ => ?_
      have hj : M.w393737 X 3 j s ≤ 1 := by
        rw [w338332] at w621878
        exact (Finset.le_sup (f := fun i => M.w393737 X 3 i s) (Finset.mem_univ j)).trans w621878
      rw [(w677075 j).2.2, (hds j).2]
      simpa [w289150.w393737, map_div₀, map_zpow₀] using hj
  have ha : s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β ∈ M.v129527 β := hmem β
  have heq : s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β = s * M.gen X β ^ 3 := by
    simp [div_eq_mul_inv]
  have hR := ((w265582.rings L Ω F t hB X b S M hpre).2 β).2.2.2 _ ha
  have w597734 : M.ev β (s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β) ≠ 0 := by
    rw [heq]
    exact w000881
  obtain ⟨ha0, w457028⟩ := hR.2.2.2.mp w597734
  have hv1 : M.v β.1 (s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β) = 1 := by
    have h1 := ha.2.1
    have h2 := w457028.2.1
    rw [map_inv₀] at h2
    have hpos : M.v β.1 (s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β) ≠ 0 := by
      simpa using ha0
    exact le_antisymm h1 (by rwa [inv_le_one₀ (pos_iff_ne_zero.mpr hpos)] at h2)
  have w887263 : ((M.gen X)⁻¹ ^ (3 : ℤ)) β ≠ 0 := w626430.ne β
  have hvs : M.v β.1 s = w422934 M ((M.gen X)⁻¹ ^ (3 : ℤ)) β.1 := by
    rw [(w313712 β).2.2.1]
    rw [map_div₀] at hv1
    exact (div_eq_one_iff_eq ((M.v β.1).ne_zero_iff.mpr w887263)).mp hv1
  have h0 := w795580 s hmem β.1 hvs
  rw [(w677075 β.1).2.1, (hds β.1).1] at h0
  simpa [hβ] using h0

end v001272

theorem w002132 : w187602 := by
  intro k w265582 L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP
  have hpre := hM.pre
  have hd : ∀ i, 0 ≤ S.d i := v001272.w147118 k w265582 hB X b hP
  have hsum := k.model.degree L Ω F t hB X b S M hpre
  obtain ⟨⟨w736210, hK0, hds⟩, -⟩ := w265582.w906912 L Ω F t hB X b S M hpre
  obtain ⟨-, hmul⟩ := w265582.mul L Ω F t hB X b S M hpre
  have w462571 : ∀ n : ℕ, w076709 M ((M.gen X)⁻¹ ^ (n : ℤ)) ∧ w157548 M ((M.gen X)⁻¹ ^ (n : ℤ)) = n • X.K ∧
      ∀ i, w246623 M ((M.gen X)⁻¹ ^ (n : ℤ)) i = n * S.d i := by
    intro n
    obtain ⟨h1, h2, h3⟩ := (hmul _ w736210).1 n
    exact ⟨h1, by rw [h2, hK0, natCast_zsmul], fun i => by rw [(h3 i).2.1, (hds i).1]⟩
  refine ⟨hd, ?_, ?_⟩
  · have w713276 : (fun i => S.d i) ≠ 0 := by
      intro h
      have h0 : ∑ i, S.d i = 0 := Finset.sum_eq_zero fun i _ => by simpa using congrFun h i
      omega
    obtain ⟨n₀, w123711, w405861, w672845, hle⟩ := (w265582.w936423 L Ω F t hB X b S M hpre).2 (fun i => S.d i)
      (∑ j, (S.d j + S.val j) + 3) (Pi.le_def.mpr fun i => hd i) w713276
    refine ⟨n₀, fun n hn => ⟨(M.gen X)⁻¹ ^ (n : ℤ) * w123711, ?_⟩⟩
    obtain ⟨w875819, w379275, hdn⟩ := w462571 n
    obtain ⟨hG, hK, w573381⟩ := (hmul _ w875819).2.1 w123711 w405861
    refine ⟨hG, by rw [hK, w379275, w672845, add_zero], fun i => ?_⟩
    rw [(w573381 i).2.1, hdn i]
    have h1 := hle n hn i
    have h2 : S.d i + S.val i ≤ ∑ j, (S.d j + S.val j) :=
      Finset.single_le_sum (f := fun j => S.d j + (S.val j : ℤ))
        (fun j _ => add_nonneg (hd j) (Nat.cast_nonneg _)) (Finset.mem_univ i)
    omega
  · intro w605118 n hn3
    have w107972 : ∀ i, S.val i = 0 := fun i => by simp [w753444.val, w605118]
    have w339905 : ∀ β : S.w931005, S.w224517 β = β := fun β => by
      by_contra h
      have hmem : β ∈ S.v259673 := by simpa [w753444.v259673] using h
      simp [w605118] at hmem
    have hconn := k.conn L Ω F t hB hg X b S M hM
    have w313712 : ∀ i j : S.ι, i = j := fun i j => by
      have hu := hconn {i} (Set.singleton_nonempty i) (fun β hβ => by rw [w339905]; exact hβ)
      have hj : j ∈ ({i} : Set S.ι) := hu ▸ Set.mem_univ j
      exact (Set.mem_singleton_iff.mp hj).symm
    refine ⟨(M.gen X)⁻¹ ^ (n : ℤ), (w462571 n).1, (w462571 n).2.1, fun i => ?_⟩
    rw [(w462571 n).2.2 i, w107972 i]
    have hdi : ∑ j, S.d j = S.d i :=
      Finset.sum_eq_single i (fun j _ hj => absurd (w313712 j i) hj) (by simp)
    have h2 : 2 ≤ S.d i := by omega
    have h3 : (3 : ℤ) ≤ n := by exact_mod_cast hn3
    push_cast
    nlinarith

end w439130.w893729.v024315

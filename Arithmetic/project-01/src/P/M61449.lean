import Mathlib
import P.M21031
import P.M33099
import P.M45849
import P.M86995
import P.M36869
import P.M52803
import P.M96382
import P.M28102
import P.M91102
import P.M39547

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.F.w703862

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section


def v296077 {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] (ι τ : E →+* L)
    (w253539 : Fin 5 → E) (w704268 p : ℕ) : Prop :=
  τ (w253539 0) ≠ ι (w253539 0) ∧ ∃ w579066 : HeightOneSpectrum (𝓞 (v574918 ι τ)), (p : 𝓞 (v574918 ι τ)) ∈ w579066.asIdeal ∧
    Real.log p ≤ Real.log (Core.w034681 w579066 (v574918.right ι τ (w253539 0) - v574918.left ι τ (w253539 0)))⁻¹ ∧
    ∀ k ≤ w704268, Core.v621234 w579066 (fun i => v574918.left ι τ (w253539 i)) (fun i => v574918.right ι τ (w253539 i)) k

theorem w808052 {w131897 : Type} [Field w131897] [CharZero w131897] [DecidableEq w131897] (S : Subfield w131897) (l : w131897)
    (C : AddSubgroup (w651222 l).toAffine.Point) (hl : l ∈ S) (hsx : w986635 l C ∈ S) (w038255 : v379739 l C ∈ S)
    (w342257 : v405800 l C ∈ S) (i : Fin 5) : w219778 l C i ∈ S := by
  have hn : ∀ n : ℕ, (n : w131897) ∈ S := fun n => natCast_mem S n
  have w158765 : v150566 l ∈ S := by unfold v150566; exact neg_mem (add_mem (one_mem S) hl)
  fin_cases i
  · exact hl
  · show a l ∈ S
    unfold a
    exact div_mem (one_mem S) (mul_mem (mul_mem (by exact_mod_cast hn 2) hl) (sub_mem hl (one_mem S)))
  · show P l C ∈ S
    unfold P p
    exact add_mem (div_mem (sub_mem (div_mem w158765 (by exact_mod_cast hn 3)) hsx) (hn _)) hl
  · show Q l C ∈ S
    unfold Q
    refine div_mem (sub_mem (pow_mem w158765 2) (mul_mem (by exact_mod_cast hn 3)
      (sub_mem hl (mul_mem (by exact_mod_cast hn 5) w038255)))) (mul_mem (by exact_mod_cast hn 9) (pow_mem (hn _) 2))
  · show R l C ∈ S
    unfold R
    have h2 : (2 : w131897) ∈ S := by exact_mod_cast hn 2
    have h3 : (3 : w131897) ∈ S := by exact_mod_cast hn 3
    have h4 : (4 : w131897) ∈ S := by exact_mod_cast hn 4
    have h5 : (5 : w131897) ∈ S := by exact_mod_cast hn 5
    have h7 : (7 : w131897) ∈ S := by exact_mod_cast hn 7
    have w353514 : (27 : w131897) ∈ S := by exact_mod_cast hn 27
    have w356582 : l - 5 * v379739 l C ∈ S := sub_mem hl (mul_mem h5 w038255)
    refine div_mem (add_mem (sub_mem (div_mem (mul_mem h2 (pow_mem w158765 3)) w353514)
      (div_mem (mul_mem w158765 w356582) h3)) (sub_mem (mul_mem (mul_mem (neg_mem h4) w158765) w038255) (mul_mem h7 w342257)))
      (mul_mem h2 (pow_mem (hn _) 3))

theorem w789451 (w860088 : Core.Core) (w643367 : w733392.L.w556393) (w883164 : G.w022137) : w213348 := by
  intro K _ _ W _ N T hS w443466 fr w496529 w284538
  by_cases h1 : v818239 fr.lam ≤ (Core.w229605 w496529 : ℝ)
  · exact Or.inl h1
  by_cases h2 : (N : ℝ) ≤ 16 * (Core.w229605 w496529 : ℝ) ^ 9
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  intro Ps hPs
  have hN : 0 < N := hS.1
  obtain ⟨hNF, w900837, hsub, hfr⟩ := w733392.F.w316806 K W N T hS fr
  obtain ⟨hl, w177507, w005001, hx, hy⟩ := hfr fr (Set.mem_insert _ _)
  let _ : NumberField (w925012 fr T) := hNF
  have _ : IsGalois ℚ (w925012 fr T) := w900837
  let ι : w646443 W →+* w925012 fr T :=
    (algebraMap (w646443 W) (AlgebraicClosure K)).codRestrict (w925012 fr T) (fun x => hsub x x.2)
  let φ : w925012 fr T →+* AlgebraicClosure K := algebraMap (w925012 fr T) (AlgebraicClosure K)
  have w081924 : ∀ P Q : w300491 W, fr.v749107 (P + Q) = fr.v749107 P + fr.v749107 Q := (w733392.C.w998465 K W fr).2.1
  let w143953 : w300491 W →+ (w651222 fr.lam).toAffine.Point := AddMonoidHom.mk' fr.v749107 w081924
  have w078396 : Function.Injective fr.v749107 := (w733392.C.w998465 K W fr).2.2.1
  have w827265 : addOrderOf (fr.v749107 T) = N := by
    have := addOrderOf_injective w143953 w078396 T
    rw [← hS.2.1]; exact this
  obtain ⟨m, hm, hms⟩ := w733392.C.w082847 (w925012 fr T) (AlgebraicClosure K) φ ⟨fr.lam, hl⟩
  have w459353 : m w177507 = fr.v749107 T := by
    have w222079 : addOrderOf (m w177507) = N := by rw [addOrderOf_injective m hm w177507, w005001]
    revert hx hy w222079
    rcases w177507 with _ | ⟨x, y, hxy⟩
    · intro _ _ w222079
      change addOrderOf (m 0) = N at w222079
      change m 0 = fr.v749107 T
      rw [map_zero] at w222079 ⊢
      have hN1 : N = 1 := by rw [← w222079, addOrderOf_zero]
      rw [hN1] at w827265
      exact (AddMonoid.addOrderOf_eq_one_iff.mp w827265).symm
    · intro hx hy _
      obtain ⟨h', hm'⟩ := hms x y hxy
      rw [hm']
      revert hx hy w827265
      rcases fr.v749107 T with _ | ⟨x', y', hxy'⟩
      · intro w827265 _ _
        exfalso
        change addOrderOf (0 : (w651222 fr.lam).toAffine.Point) = N at w827265
        rw [addOrderOf_zero] at w827265
        rw [← w827265] at w005001
        exact Point.some_ne_zero hxy (AddMonoid.addOrderOf_eq_one_iff.mp w005001)
      · intro _ hx hy
        have hx' : φ x = x' := hx
        have hy' : φ y = y' := hy
        subst hx' hy'
        rfl
  rcases w177507 with _ | ⟨x1, w223984, h⟩
  · exfalso
    change addOrderOf (0 : (w651222 (⟨fr.lam, hl⟩ : w925012 fr T)).toAffine.Point) = N at w005001
    rw [addOrderOf_zero] at w005001
    omega
  let lL : w925012 fr T := ⟨fr.lam, hl⟩
  let C := AddSubgroup.zmultiples (Point.some x1 w223984 h)
  have w633204 : Nat.card C = N := by rw [Nat.card_zmultiples, w005001]
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  have w308160 : lL ≠ 0 := fun h0 => (w733392.C.w129522 K W fr).1 (congrArg Subtype.val h0)
  have w239942 : lL ≠ 1 := fun h0 => (w733392.C.w129522 K W fr).2 (congrArg Subtype.val h0)
  have w863052 : ∀ i, φ (w219778 lL C i) = w219778 fr.lam (fr.w915899 N T N) i := by
    intro i
    have := (w733392.F.w054536 (w925012 fr T) (AlgebraicClosure K) φ lL m hms C).2.1 i
    rw [AddMonoidHom.map_zmultiples, w459353] at this
    rw [← this]
    show _ = w219778 fr.lam (AddSubgroup.zmultiples (fr.v749107 ((N / N) • T))) i
    rw [Nat.div_self hN, one_smul]
    rfl
  have w639332 : ∀ w586492 : (w646443 W)[X], ∀ i, (w586492.map (algebraMap (w646443 W) (AlgebraicClosure K))).coeff i ∈ w646443 W :=
    fun w586492 i => by rw [Polynomial.coeff_map]; exact (w586492.coeff i).2
  have hf : f fr.lam = (f fr.w467429).map (algebraMap (w646443 W) (AlgebraicClosure K)) := by
    unfold f
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
    rfl
  have hsym := w733392.F.w698049 K W N T hS fr N dvd_rfl
  have hsx : w986635 fr.lam (fr.w915899 N T N) ∈ w646443 W := by
    have := hsym X (fun i => by
      rw [show (X : (AlgebraicClosure K)[X]) = (X : (w646443 W)[X]).map (algebraMap _ _) by simp]
      exact w639332 _ i)
    simpa [w986635] using this
  have w038255 : v379739 fr.lam (fr.w915899 N T N) ∈ w646443 W := by
    have := hsym (derivative (f fr.lam)) (fun i => by
      rw [hf, Polynomial.derivative_map]; exact w639332 _ i)
    simpa [v379739] using this
  have w342257 : v405800 fr.lam (fr.w915899 N T N) ∈ w646443 W := by
    have := hsym (2 * f fr.lam + X * derivative (f fr.lam)) (fun i => by
      rw [hf, Polynomial.derivative_map, show (2 * (f fr.w467429).map (algebraMap (w646443 W) (AlgebraicClosure K)) +
          X * ((derivative (f fr.w467429)).map (algebraMap (w646443 W) (AlgebraicClosure K)))) =
          (2 * f fr.w467429 + X * derivative (f fr.w467429)).map (algebraMap (w646443 W) (AlgebraicClosure K)) by
        simp [Polynomial.map_add, Polynomial.map_mul]]
      exact w639332 _ i)
    simpa [v405800] using this
  have w511185 : ∀ i, w219778 fr.lam (fr.w915899 N T N) i ∈ w646443 W := fun i =>
    w808052 (w646443 W).toSubfield fr.lam _ fr.w467429.2 hsx w038255 w342257 i
  let w253539 : Fin 5 → w646443 W := fun i => ⟨w219778 fr.lam (fr.w915899 N T N) i, w511185 i⟩
  have hy0 : ∀ i, ι (w253539 i) = w219778 lL C i := fun i => Subtype.ext (w863052 i).symm
  have w694920 : w253539 0 = fr.w467429 := Subtype.ext rfl
  have w540256 : ι fr.w467429 = lL := Subtype.ext rfl

  have hyv : (fun i => ι (w253539 i)) = w219778 lL C := funext hy0
  have w926297 : w767388 w253539 := (w733392.G.w888220 (w646443 W) (w925012 fr T) ι w253539 0).1.mp (by
    rw [hyv]; exact w733392.V.w115739 _ lL w308160 w239942 C)
  have w173801 : ¬ v818239 (w253539 0) ≤ (Core.w229605 w496529 : ℝ) := by
    rw [w694920, w365125.w229702]; exact h1
  have w681908 : ¬ Core.w426908 w253539 (Core.w229605 w496529) := by
    intro hL
    have hL' := (w733392.G.w888220 (w646443 W) (w925012 fr T) ι w253539 (Core.w229605 w496529)).2.mpr hL
    rw [hyv] at hL'
    have := w643367 (w925012 fr T) N (Core.w229605 w496529) lL x1 w223984 h w308160 w239942 w443466 w005001 hL'
    exact h2 (by exact_mod_cast this)
  have w017120 : v818239 lL = v818239 fr.lam := (w733392.G.w987207 (w925012 fr T) (AlgebraicClosure K) φ lL).symm
  have hB : Height.logHeight (G.w335640 w253539) / (Module.finrank ℚ (w646443 W) : ℝ) ≤
      5 * v818239 fr.lam + 25 * Real.log (6 * N) := by
    have h3 := w733392.G.w213864 (w646443 W) (w925012 fr T) ι (Fin 6) (G.w335640 w253539) (w422040 w253539)
    rw [w628419, hyv, w337748] at h3
    rw [← h3]
    have w911673 := w733392.V.w742573 (w925012 fr T) lL w308160 w239942 C
    have w472461 : v121985 lL C = N := w633204
    rw [w472461, w017120] at w911673
    exact w911673
  have key : ∀ p ∈ Ps, ∃ τ : w646443 W →+* w925012 fr T, v296077 ι τ w253539 (Core.w229605 w496529) p := by
    intro p hp
    obtain ⟨hpp, hMp, w270758, hpd, hunit⟩ := hPs p hp
    have hp2 : p ≠ 2 := by rintro rfl; exact w270758 ⟨3 * N, by ring⟩
    rcases w733392.F.w202810 (w646443 W) fr.w467429 (w925012 fr T) ι p hpp hp2 hpd with
      ⟨v, w710571, w373821⟩ | ⟨s, hs, w, w683248, hcong, w660186⟩
    · exfalso
      obtain ⟨w579066, c, hc, hwc⟩ := w883164 (w646443 W) (w925012 fr T) ι v
      have hmem := w278362 ι v w579066 c hc hwc p w710571
      obtain ⟨hu1, hu2⟩ := hunit w579066 hmem
      obtain ⟨hA1, -⟩ := w733392.G.w910201 (w646443 W) w579066
      have e1 : Core.w034681 v (ι fr.w467429) = 1 := by rw [hwc, (hA1 _).mpr hu1, one_pow]
      have e2 : Core.w034681 v (1 - ι fr.w467429) = 1 := by
        rw [show (1 : w925012 fr T) - ι fr.w467429 = ι (1 - fr.w467429) by rw [map_sub, map_one], hwc,
          (hA1 _).mpr hu2, one_pow]
      rcases w373821 with hb | hb
      · exact hb e1
      · exact hb e2
    · rw [w540256] at hs hcong
      obtain ⟨w579066, w455118, w035723, w501297⟩ := w923599 w883164 ι w253539 lL x1 w223984 h N w443466 w005001 hy0 p hpp w270758
        (Core.w229605 w496529) hMp s hs w w683248 hcong w660186
      refine ⟨(s : w925012 fr T →+* w925012 fr T).comp ι, ?_, w579066, w455118, w035723, w501297⟩
      rw [w694920]
      show s (ι fr.w467429) ≠ ι fr.w467429
      rw [w540256]
      exact hs
  classical
  let w257421 : ℕ → (w646443 W →+* w925012 fr T) := fun p => if hp : p ∈ Ps then Classical.choose (key p hp) else ι
  have w546120 : ∀ p (hp : p ∈ Ps), v296077 ι (w257421 p) w253539 (Core.w229605 w496529) p := by
    intro p hp
    have : w257421 p = Classical.choose (key p hp) := dif_pos hp
    rw [this]
    exact Classical.choose_spec (key p hp)
  have w152520 : 0 ≤ v818239 fr.lam := w435240.w663510 _
  have w823810 : 0 ≤ Real.log (6 * N) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  have hK : (0 : ℝ) < w496529 := by exact_mod_cast (show (0 : ℕ) < w496529 by omega)
  have w966046 : 0 ≤ (10 * fr.H + 50 * Real.log (6 * N)) / w496529 + (Core.w229605 w496529 : ℝ) := by
    have : 0 ≤ fr.H := by unfold Frame.H; linarith
    positivity
  have hcard : (Ps.image w257421).card ≤ Module.finrank ℚ (w646443 W) := by
    have := Finset.card_le_card_of_injOn (s := Ps.image w257421)
      (t := (Finset.univ : Finset (w646443 W →+* AlgebraicClosure (w925012 fr T))))
      (fun τ => (algebraMap (w925012 fr T) (AlgebraicClosure (w925012 fr T))).comp τ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
        intro a _ b _ hab
        exact RingHom.ext fun x =>
          (algebraMap (w925012 fr T) (AlgebraicClosure (w925012 fr T))).injective (DFunLike.congr_fun hab x))
    rw [Finset.card_univ, NumberField.Embeddings.card] at this
    exact this
  have hfin := w655862 Ps w257421 (Module.finrank ℚ (w646443 W)) hcard
    ((Module.finrank ℚ (w646443 W) : ℝ) ^ 2 * ((10 * fr.H + 50 * Real.log (6 * N)) / w496529 + (Core.w229605 w496529 : ℝ)))
    (by positivity) (by
      intro τ hτ
      obtain ⟨p0, hp0, w610715⟩ := Finset.mem_image.mp hτ
      have hspec : ∀ p ∈ Ps.filter (fun p => w257421 p = τ), v296077 ι τ w253539 (Core.w229605 w496529) p := by
        intro p hpf
        obtain ⟨hp, hpτ⟩ := Finset.mem_filter.mp hpf
        have := w546120 p hp
        rw [hpτ] at this
        exact this
      have w309611 : p0 ∈ Ps.filter (fun p => w257421 p = τ) := Finset.mem_filter.mpr ⟨hp0, w610715⟩
      let w001841 : ℕ → HeightOneSpectrum (𝓞 (v574918 ι τ)) := fun p =>
        if hpf : p ∈ Ps.filter (fun p => w257421 p = τ) then Classical.choose (hspec p hpf).2
        else Classical.choose (hspec p0 w309611).2
      have hw : ∀ p (hpf : p ∈ Ps.filter (fun p => w257421 p = τ)),
          (p : 𝓞 (v574918 ι τ)) ∈ (w001841 p).asIdeal ∧
          Real.log p ≤ Real.log (Core.w034681 (w001841 p) (v574918.right ι τ (w253539 0) - v574918.left ι τ (w253539 0)))⁻¹ ∧
          ∀ k ≤ Core.w229605 w496529, Core.v621234 (w001841 p) (fun i => v574918.left ι τ (w253539 i))
            (fun i => v574918.right ι τ (w253539 i)) k := by
        intro p hpf
        have : w001841 p = Classical.choose (hspec p hpf).2 := dif_pos hpf
        rw [this]
        exact Classical.choose_spec (hspec p hpf).2
      have hinj : Set.InjOn w001841 (Ps.filter (fun p => w257421 p = τ) : Finset ℕ) := by
        intro a ha b hb hab
        have ha' := (hw a ha).1
        have hb' := (hw b hb).1
        rw [hab] at ha'
        have hpa := (hPs a (Finset.mem_filter.mp ha).1).1
        have hpb := (hPs b (Finset.mem_filter.mp hb).1).1
        obtain ⟨-, -, -, -, w349498, -⟩ := w733392.G.w910201 (v574918 ι τ) (w001841 b)
        have := ((w349498 b hpb hb').2 a).mp (by simpa using ha')
        have hba : b ∣ a := by exact_mod_cast this
        exact ((Nat.prime_dvd_prime_iff_eq hpb hpa).mp hba).symm
      have hb := w834432 w860088 w733392.G.w371095 w733392.G.w888220 ι τ w253539 w926297 (hspec p0 w309611).1 w496529
        w284538 w173801 w681908 _ hB _ w001841 hinj (fun p hp => (hw p hp).2.1) (fun p hp => (hw p hp).2.2)
      have w795580 : (Module.finrank ℚ (v574918 ι τ) : ℝ) ≤ (Module.finrank ℚ (w646443 W) : ℝ) ^ 2 := by
        exact_mod_cast w573670 ι τ
      have h2B : 2 * (5 * v818239 fr.lam + 25 * Real.log (6 * N)) / w496529 + (Core.w229605 w496529 : ℝ) ≤
          (10 * fr.H + 50 * Real.log (6 * N)) / w496529 + (Core.w229605 w496529 : ℝ) := by
        have : 2 * (5 * v818239 fr.lam + 25 * Real.log (6 * N)) ≤ 10 * fr.H + 50 * Real.log (6 * N) := by
          unfold Frame.H; linarith
        have := div_le_div_of_nonneg_right this hK.le
        linarith
      calc _ ≤ _ := hb
        _ ≤ (Module.finrank ℚ (v574918 ι τ) : ℝ) *
            ((10 * fr.H + 50 * Real.log (6 * N)) / w496529 + (Core.w229605 w496529 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2B (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right w795580 w966046)
  calc _ ≤ _ := hfin
    _ = _ := by ring


end

end w733392.F.w703862

namespace w733392.F

theorem w690088 (w860088 : Core.Core) (w643367 : w733392.L.w556393) : w213348 :=
  w703862.w789451 w860088 w643367 w733392.G.w864986

end w733392.F

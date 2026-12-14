module
public import P.M83155
public import P.M42796
public import P.M26792
public import P.M77593
public import P.M80765
public import P.M48425
public import P.M45933
public import P.M07334
public import P.M67245
public import P.M11148
public import P.M60577
public import P.M70072
public import P.M96857
public import P.M90663

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.w957514

set_option maxHeartbeats 800000 in
theorem w331626 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : w903334 L := by
  refine ⟨300 * Module.finrank ℚ L, ?_⟩
  intro w β ω S G hR Y n N' _ w223238 hq hlq w246507
  have hdc : Fintype.card w.D = Module.finrank ℚ L := w.v462080
  rw [← hdc] at w223238 w246507 ⊢
  set d := Fintype.card w.D with w760176
  have hS : (100 : ℝ) ≤ S := hR.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hc : w.w809109 ^ 10 ≤ S := hR.2.2
  have hIn : w.w231743 ω := hR.2.1
  have hc1 : 100 ≤ w.w809109 := w.w949725.hundred
  have w110546 : 1 ≤ d := w.v304463
  have w718289 : (d : ℝ) ≤ w.w809109 := w.w284840
  have hD : 0 < d := w110546
  have w383785 : S ^ 5 ≤ (Y : ℝ) := by
    refine le_trans (pow_le_pow_right₀ hS1 ?_) w246507
    omega
  have w594193 : 2 ≤ Y := by
    have h1 : (2 : ℝ) ≤ Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    exact_mod_cast h1
  have hq' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := by exact_mod_cast hq
  have w226118 : (d : ℝ) * Real.log ((Y : ℝ) * N') ≤ S / 2 := by exact_mod_cast hlq
  have hN2 : 2 ≤ N' := by
    have w597482 : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
    have w722820 : (1 : ℝ) ≤ 2 * Y := by
      have : (2 : ℝ) ≤ Y := by exact_mod_cast w594193
      linarith
    have h1 : 2 * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ (n + 6) := le_self_pow₀ w722820 (by omega)
    have h2 : (2 : ℝ) ≤ N' := by nlinarith
    exact_mod_cast h2
  haveI : NeZero Y := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  set T := w223238.v319415 with hT
  have w406659 := w223238.1
  refine ⟨T.V β N', T.w271250 β w594193 hN2 hS1 w383785 hIn w406659 (inv_le_one_of_one_le₀ (one_le_pow₀ hS1)) hq, ?_⟩
  intro t k B i₀ ht hk w666504 w347809 hBS hn om hom hle w424931 _
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := ω.w654244
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have num := fun P (hP : P ∈ ω.S) =>
    w.w588998 hS hc hc1 w110546 w718289 ht hk w666504 (w406659 P hP).1 (w406659 P hP).2 hq' w226118
  obtain ⟨-, ⟨w119855, w121855, -, h3, -, w194575, hζ⟩, -, -, -, -, -⟩ := num P₀ hP₀
  set e : ℝ := 1 / (2 * (B : ℝ)) with he
  have hB : (2 : ℝ) ≤ B := by exact_mod_cast w347809
  have he0 : 0 < e := by positivity
  have w908112 : e ≤ 1 / 4 := by
    rw [he]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hn1 : 1 ≤ n := by omega
  have hyps : w464998 t ((k : ℝ) * t) e S k i₀ n om :=
    { w162176 := by nlinarith [one_le_pow₀ (n := 300 * d) hS1]
      k_pos := by
        have : (1 :  ℝ) ≤ k := le_trans (one_le_pow₀ hS1) hk
        exact_mod_cast this
      w193262 := rfl
      w126749 := he0
      w174030 := w908112
      w917391 := by
        have h1 : (1 : ℝ) / (2 * e) = B := by rw [he]; field_simp
        rw [h1]; exact_mod_cast hn
      w321324 := hom
      w856438 := hle
      w538826 := w424931 }
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have h1 : (7 : ℝ) < Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    have h2 := (w406659 P hP).1
    have h3 : 7 < Y := by exact_mod_cast h1
    omega
  have hM2 : 2 ≤ w.w116540 Y N' := by
    unfold w178017.w116540
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 2 * Y ≤ Y * N' := by nlinarith
      _ ≤ (Y * N') ^ d := Nat.le_self_pow (by omega) _
  have hex : ∀ P (hP : P ∈ ω.S), ∃ E : Fin 2 → w131897 → ZMod ((P : ℕ) ^ n),
      w369767 (v908891 (E 0) (E 1)) ∧ w.w098394 P n (v918804 S) E (T.V β N') ∧
      ∀ᶠ I in atTop, ∀ [Fintype (Lift.w790105 (w886509 (w.w451229 Y N')) I)],
        Nonempty (v893965.w862803 (w.sys P (h7 P hP)) n (E 0) (T.w311448 P n (E 1)) t ((k : ℝ) * t) e S k i₀ om
          (w.w451229 Y N') (Lift.w790105 (w886509 (w.w451229 Y N')) I) (T.w440205 β P n (w.w481891 Y S) k)
          (w.w716396 β (H' := w.w481891 Y S)) (w.w967804 β (H' := w.w481891 Y S)) (T.w900871 β P (H' := w.w481891 Y S))
          (T.v276258 P n) (T.v080436 β N') (w692662.w759922 S k) (1 / k) (S⁻¹ ^ 30) S (w.w094184 S P n Y N')
          ((S⁻¹ ^ 30) ^ 2 / 4) (w.w190365 Y S) (1 / (w.w481891 Y S : ℝ))) := by
    intro P hP
    obtain ⟨⟨hnS, hnp, w038255, w809222, w681322, -, w463900⟩, ⟨w813697, -, w465220, w977972, w767865, -, hζ'⟩, -,
      ⟨w237598, hQ, -, w205199, w438600, -, w355395, -⟩, ⟨w604525, w482615, hδ1, -⟩, ⟨w333658, w922698⟩, -⟩ := num P hP
    have w498202 := (w406659 P hP).1
    have w743643 : (P : ℕ) ≤ 2 * Y := by
      have h1 := (w406659 P hP).2
      have hz : (S ^ (300 * d))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
      have w597482 : (0 : ℝ) ≤ Y := by positivity
      have h2 : (P : ℝ) ≤ 2 * Y := by nlinarith
      exact_mod_cast h2
    obtain ⟨E, w904687, -, w455779⟩ := T.w104564 β w594193 hN2 (hIn hP) w498202 w237598
    have w504623 : w369767 (fun o α => E α o) := by
      have h1 : (fun o α => E α o) = fun o α => ![E 0, E 1] α o := by
        funext o α; fin_cases α <;> rfl
      rw [h1]; exact w120375.2 w904687
    have w076856 : w.w098394 P n (w692662.w099884 P n N') E (T.V β N') :=
      ⟨w504623, fun α => by unfold w692662.w099884; exact_mod_cast w455779 α⟩
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
    have w059889 := T.w081788 β hIn hP hn1 w076856
    have hτ1 : w.w617201 S P n Y N' ≤ 1 :=
      w355395.trans (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1))
    have w254702 : Real.sqrt (2 * Real.log ((Y : ℝ) * w.w116540 Y N')) ≤ S :=
      le_trans (le_add_of_nonneg_right zero_le_one) w463900
    have hL := T.w995412 β (k := k) hIn hP hn1 w594193 hN2 w498202 w743643 hQ hS hc hc1 w718289 hζ' w076856 hτ1 w813697 w977972 w767865
      (by omega) w254702
    obtain ⟨hcard, -⟩ := T.w555492 β P n (w.w481891 Y S) k (by omega)
    have w601808 : w225675 (w851296 (w.core P).W' (w886509 (w.w451229 Y N'))) + 1 ≤ S := by
      have h1 := (w339918 (w.core P).W' w594193 hM2).1
      change w225675 (w851296 (w.core P).W' (w886509 (w883580.w000129 Y (w.w116540 Y N')))) + 1 ≤ S
      exact le_trans (by linarith only [h1]) w463900
    refine ⟨E, w904687, ⟨w504623, fun α => (w076856.2 α).trans w438600⟩, ?_⟩
    exact v893965.w043385 (w.sys P (h7 P hP)) w.w012600 hyps (w120375.1 w059889.1)
      (fun i => T.w013864 β w594193 hN2 i) w059889 hL hcard hS1 hnS hnp w601808 w038255 (w922698.trans
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1))) w333658 w809222 w681322 w205199 w604525 (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) w482615 hδ1
      (by positivity)
  choose E w904687 w271495 hI using hex
  have w000881 : ∀ᶠ I in atTop, ∀ P ∈ ω.S, ∀ hP : P ∈ ω.S,
      ∀ [Fintype (Lift.w790105 (w886509 (w.w451229 Y N')) I)],
        Nonempty (v893965.w862803 (w.sys P (h7 P hP)) n (E P hP 0) (T.w311448 P n (E P hP 1)) t ((k : ℝ) * t) e S k i₀
          om (w.w451229 Y N') (Lift.w790105 (w886509 (w.w451229 Y N')) I) (T.w440205 β P n (w.w481891 Y S) k)
          (w.w716396 β (H' := w.w481891 Y S)) (w.w967804 β (H' := w.w481891 Y S)) (T.w900871 β P (H' := w.w481891 Y S))
          (T.v276258 P n) (T.v080436 β N') (w692662.w759922 S k) (1 / k) (S⁻¹ ^ 30) S (w.w094184 S P n Y N')
          ((S⁻¹ ^ 30) ^ 2 / 4) (w.w190365 Y S) (1 / (w.w481891 Y S : ℝ))) :=
    (eventually_all_finset ω.S).2 fun P hP => (hI P hP).mono fun I hx _ _ => hx
  obtain ⟨I, w293986⟩ := w000881.exists
  haveI : Finite (Lift.w790105 (w886509 (w.w451229 Y N')) I) := Lift.w107745 _ _
  letI : Fintype (Lift.w790105 (w886509 (w.w451229 Y N')) I) := Fintype.ofFinite _
  have hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0) := by positivity
  have hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ he0.le]
    linarith
  have w115161 := T.w379662 β hc1 w718289 hζ hS h3 w194575
  have w561876 := T.w084856 β hc1 w718289 hS hc h3
  refine ⟨Fin k → (Bool × (w.D → Fin (w.w481891 Y S))) × Lift.w790105 (w886509 (w.w451229 Y N')) I, inferInstance,
    ⟨w.w731575 w121855⟩, T.w226157 β N' t (1 / 2 + e.toNNReal) w594193 hN2 hD w121855 hθ hθ₁ w115161 w561876, ?_⟩
  intro P hP
  obtain ⟨F⟩ := w293986 P hP hP
  obtain ⟨-, -, -, -, -, -, ⟨w787951, w031684⟩⟩ := num P hP
  have hs := w481681.w276961 T β (h7 P hP) hIn hP hn1 (w904687 P hP) F w594193 hN2 hD w121855 hθ hθ₁ w115161 w561876
    w787951 w031684 hS1
  exact ⟨hs.1, E P hP, w271495 P hP, hs.2⟩

end w883580.Field.v690086

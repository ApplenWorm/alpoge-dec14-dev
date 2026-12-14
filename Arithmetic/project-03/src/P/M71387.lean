module
public import P.M38405
public import P.M66320
public import P.M93846
public import P.M38666
public import P.M53568
public import P.M69801
public import P.M92683
public import P.M57321
public import P.M19880
public import P.M99292
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual.w341153

open Module NumberField

section w738162

variable {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

theorem w097526 (u φ : F) (x : Fin g → F) : v489398 L (u * φ) x = u • v489398 L φ x := mul_smul _ _ _

theorem w152410 [CharZero L] (hB : w135282) {φ : F} {x : Fin g → F} (hx : AlgebraicIndependent L x)
    (hφ : φ ≠ 0) : v489398 L φ x ≠ 0 := by
  rw [← mul_one φ, w097526]
  exact smul_ne_zero hφ ((hB L F g x).2.1.1 hx)

end w738162

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra w687479 F]
  {a : L →+* w687479} {ψ : K →+* F} {g : ℕ}

theorem w846782 (hc : w475692 a ψ) {h : K} {c : w687479} (e : ψ h = algebraMap w687479 F c) :
    ∃ l : L, algebraMap L K l = h := by
  obtain ⟨-, lin, -⟩ := hc
  have w492315 (x : Fin 2 → K) (hx : ∀ s t : L, algebraMap L K s * x 0 + algebraMap L K t * x 1 = 0 → s = 0 ∧ t = 0)
      (s t : w687479) (hst : algebraMap w687479 F s * ψ (x 0) + algebraMap w687479 F t * ψ (x 1) = 0) : s = 0 ∧ t = 0 := by
    letI : Algebra L K := (algebraMap L K).toAlgebra
    letI : Algebra w687479 F := (algebraMap w687479 F).toAlgebra
    have k := lin 2 x (Fintype.linearIndependent_iff.2 fun v w573381 i => by
      rw [Fin.sum_univ_two] at w573381
      have := hx (v 0) (v 1) w573381
      fin_cases i
      exacts [this.1, this.2])
    have := Fintype.linearIndependent_iff.1 k ![s, t] (by rw [Fin.sum_univ_two]; exact hst)
    exact ⟨by simpa using this 0, by simpa using this 1⟩
  by_contra hn
  push_neg at hn
  have z := w492315 ![1, h] (fun s t hst => by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one] at hst
    by_cases ht : t = 0
    · subst ht
      exact ⟨by simpa using hst, rfl⟩
    · have t0 : algebraMap L K t ≠ 0 := by simpa using ht
      refine (hn (-s / t) ?_).elim
      rw [map_div₀, map_neg, div_eq_iff t0]
      linear_combination -hst) c (-1) (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, mul_one, e, map_neg]
    ring)
  exact absurd z.2 (by simp)

theorem w127447 (hM : w340221) (hc : w475692 a ψ) {φ φ' : K} {x x' : Fin g → K}
    (h : v489398 L φ x = v489398 L φ' x') : v489398 w687479 (ψ φ) (ψ ∘ x) = v489398 w687479 (ψ φ') (ψ ∘ x') := by
  have neg {L F : Type} [Field L] [Field F] [Algebra L F] (u : F) (y : Fin g → F) : v489398 L (-u) y = -v489398 L u y :=
    neg_smul _ _
  have k := (hM L K w687479 F a ψ g 2 ![φ, -φ'] ![x, x'] hc.1).1 (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h, neg, add_neg_cancel])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at k
  rwa [map_neg, neg, add_neg_eq_zero] at k

theorem w790345 (hB : w135282) (m : w219925 L K g) : m.v489398 ≠ 0 :=
  w152410 hB m.isTranscendenceBasis.1 fun h => m.coeff_ne_zero (Subtype.ext h)

variable {φ₀ : F} {x₀ : Fin g → F}

theorem w376664 (hB : w135282) (hA : w282408) (hAB : w202453) (hS : w541035) (hc : w475692 a ψ)
    (w217862 : w416098 φ₀ x₀) (m : w219925 L K g) : m.v703907 ↔ ∃ c : w687479, c ≠ 0 ∧
      v489398 w687479 (ψ m.coeff) (ψ ∘ fun j => (m.coord j : K)) = v489398 w687479 (algebraMap w687479 F c * φ₀) x₀ := by
  obtain ⟨basis, norm⟩ := (hA L K g).1 m
  have w713276 : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have base := hAB L K F a ψ hc g (m.coeff : K) (fun j => (m.coord j : K))
  have hb : v359387 w687479 (ψ ∘ fun j => (m.coord j : K)) := base.1.1 basis
  have hn : ψ m.coeff ≠ 0 := (map_ne_zero ψ).2 w713276
  have arch (σ : w687479 →+* ℂ) :
      w144350 σ (ψ m.coeff) (ψ ∘ fun j => (m.coord j : K)) = m.w484065 (σ.comp a) := by
    rw [base.2 basis w713276 σ, norm]
  constructor
  · intro r
    obtain ⟨c, e⟩ := (w217862.2.2 _ _).1 ⟨hb, hn, fun σ => by rw [arch]; exact r _⟩
    refine ⟨c, fun c0 => w152410 hB hb.1 hn ?_, e⟩
    rw [e, c0, map_zero, zero_mul]
    exact zero_smul _ _
  · rintro ⟨c, c0, e⟩ s
    obtain ⟨σ, rfl⟩ := (hS L a).2.2.1 s
    rw [← arch, (w217862.2.2 _ _).2 c hb hn e σ]
    have p := w217862.1.2.2 σ
    refine ⟨ENNReal.mul_pos ?_ p.1.ne', ENNReal.mul_lt_top (by simp) p.2⟩
    simpa using c0

theorem w267299 (hB : w135282) (hM : w340221) (hA : w282408) (hAB : w202453) (hS : w541035)
    (hc : w475692 a ψ) (w217862 : w416098 φ₀ x₀) {m m' : w219925 L K g} {l : L} (hl : l ≠ 0)
    (e : m.v489398 = algebraMap L K l • m'.v489398) (r : m'.v703907) : m.v703907 := by
  obtain ⟨c, c0, e'⟩ := (w376664 hB hA hAB hS hc w217862 m').1 r
  refine (w376664 hB hA hAB hS hc w217862 m).2 ⟨a l * c, mul_ne_zero ((map_ne_zero a).2 hl) c0, ?_⟩
  have k := w127447 hM hc (φ := (m.coeff : K)) (φ' := algebraMap L K l * m'.coeff)
    (x := fun j => (m.coord j : K)) (x' := fun j => (m'.coord j : K)) (by rw [w097526]; exact e)
  have hl' : ψ (algebraMap L K l) = algebraMap w687479 F (a l) := RingHom.congr_fun hc.1 l
  rw [k, map_mul, hl', w097526, e', ← w097526, ← mul_assoc, ← map_mul]

theorem v403105 (hB : w135282) (hM : w340221) (hA : w282408) (hAB : w202453) (hS : w541035)
    (hc : w475692 a ψ) (w217862 : w416098 φ₀ x₀) {m m' : w219925 L K g} (r : m.v703907)
    (r' : m'.v703907) : ∃ l : L, l ≠ 0 ∧ m.v489398 = algebraMap L K l • m'.v489398 := by
  obtain ⟨c, c0, e⟩ := (w376664 hB hA hAB hS hc w217862 m).1 r
  obtain ⟨c', w090228, e'⟩ := (w376664 hB hA hAB hS hc w217862 m').1 r'
  have basis' := ((hA L K g).1 m').1
  have hne' : (m'.coeff : K) ≠ 0 := fun h => m'.coeff_ne_zero (Subtype.ext h)
  obtain ⟨h, hh, -⟩ := ((hB L K g fun j => (m'.coord j : K)).2.2 basis').1 m.v489398
  obtain ⟨u, hu⟩ : ∃ u, h = u * m'.coeff := ⟨h / m'.coeff, (div_mul_cancel₀ h hne').symm⟩
  have k := w127447 hM hc (φ := (m.coeff : K)) (φ' := h) (x := fun j => (m.coord j : K))
    (x' := fun j => (m'.coord j : K)) hh
  have k' : algebraMap w687479 F c • v489398 w687479 φ₀ x₀ = (ψ u * algebraMap w687479 F c') • v489398 w687479 φ₀ x₀ := by
    rw [← w097526, ← w097526, ← e, mul_assoc, w097526 (ψ u), ← e', ← w097526, ← map_mul, ← hu]
    exact k
  have w475049 := smul_left_injective F (w152410 (L := w687479) hB w217862.1.1.1 w217862.1.2.1) k'
  obtain ⟨l, hl⟩ := w846782 hc (h := u) (c := c / c') (by
    rw [map_div₀, eq_div_iff ((map_ne_zero _).2 w090228), ← w475049])
  refine ⟨l, fun w702372 => c0 ?_, ?_⟩
  · rw [w702372, map_zero] at hl
    rw [← hl, map_zero, zero_mul] at w475049
    exact (map_eq_zero _).1 w475049
  · rw [hh, hl, hu, w097526]
    rfl

theorem w247468 (w980278 : w506709) (hc : w475692 a ψ) (S : Finset F) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (_ : IsGalois L L')
      (_ : FiniteDimensional L L') (a' : L' →+* w687479) (K' : Type) (_ : Field K') (_ : Algebra L' K')
      (_ : Algebra K K') (ψ' : K' →+* F), w765773 (algebraMap L L') (algebraMap L K) (algebraMap L' K')
        (algebraMap K K') ∧ w475692 a' ψ' ∧ (S : Set F) ⊆ Set.range ψ' := by
  obtain ⟨L₁, _, -, w425014, hS⟩ := (w980278 L K F a ψ hc).1 S ∅
  let L₂ := IntermediateField.normalClosure ℚ L₁ w687479
  have le : L₁ ≤ L₂ := IntermediateField.le_normalClosure L₁
  haveI : NumberField L₂ := { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ L₂).injective }
  let b : L →+* L₂ := a.codRestrict L₂.toSubfield fun x => le (w425014 ⟨x, rfl⟩)
  letI : Algebra L L₂ := b.toAlgebra
  have hb : (algebraMap L₂ w687479).comp (algebraMap L L₂) = a := by ext; rfl
  obtain ⟨⟨K', _, _, _, hK'⟩, w433116⟩ := (w980278 L K F a ψ hc).2 L₂ (algebraMap L L₂) (algebraMap L₂ w687479) hb
  obtain ⟨ψ', hc', -, hrange⟩ := w433116 K' hK'
  haveI : IsGalois L L₂ := IsGalois.tower_top_of_isGalois ℚ L L₂
  haveI : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
  refine ⟨L₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, algebraMap L₂ w687479, K',
    inferInstance, inferInstance, inferInstance, ψ', hK', hc', fun y hy => ?_⟩
  rw [← RingHom.coe_fieldRange, hrange]
  exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
    (show (L₁ : Set w687479) ⊆ Set.range (algebraMap L₂ w687479) from fun z hz => ⟨⟨z, le hz⟩, rfl⟩)))
    (hS hy)

end w439130.w611278.Dual.w341153

namespace w439130.w611278.Dual

open w341153

theorem w945858 : w074550 := by
  classical
  intro hB hM hA hAB hS w980278 L K F _ _ _ _ _ _ a ψ hc g φ₀ x₀ w217862
  have w768465 : w080034 := w438394 w734905
    (w906558 w031090 w391756) w610239
    w715246 w930532
  obtain ⟨L', _, _, _, _, _, a', K', _, _, _, ψ', hK', hc', hsub⟩ :=
    w247468 w980278 hc (insert φ₀ (Finset.univ.image x₀))
  obtain ⟨φ₁, hφ₁⟩ := hsub (Finset.mem_insert_self _ _)
  choose x₁ hx₁ using fun j => hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x₀ (Finset.mem_univ j)))
  have hx : ψ' ∘ x₁ = x₀ := funext hx₁
  have w072158 : v359387 L' x₁ := ((hAB L' K' F a' ψ' hc' g φ₁ x₁).1).2 (hx ▸ w217862.1.1)
  have w538120 : φ₁ ≠ 0 := fun h => w217862.1.2.1 (by rw [← hφ₁, h, map_zero])
  obtain ⟨m₁, w158730, w110357⟩ := ((hA L' K' g).2 φ₁ x₁ w072158 w538120).1
  have w639826 : m₁.v703907 := (w376664 hB hA hAB hS hc' w217862 m₁).2 ⟨1, one_ne_zero, by
    rw [map_one, one_mul, w158730, hφ₁, ← hx]
    congr 1
    exact funext fun j => by simp [w110357]⟩
  obtain ⟨m, w288756, -⟩ := w768465 g L L' K K' (algebraMap K K') hK'
    (fun _ _ r r' => v403105 hB hM hA hAB hS hc' w217862 r r')
    (fun _ _ _ w702372 e r' => w267299 hB hM hA hAB hS hc' w217862 w702372 e r') ⟨m₁, w639826⟩
    (w341339 g L L' K K' (algebraMap K K') hK' ⟨m₁⟩)
  refine ⟨m, w288756, fun m' => ⟨fun r' => ?_, fun ⟨l, e⟩ => ?_⟩⟩
  · obtain ⟨l, -, e⟩ := v403105 hB hM hA hAB hS hc w217862 r' w288756
    exact ⟨l, e⟩
  · have w702372 : l ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_smul] at e
      exact w790345 hB m' e
    exact w267299 hB hM hA hAB hS hc w217862 w702372 e w288756

end w439130.w611278.Dual

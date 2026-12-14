module

public import P.M66060
public import P.M18455
public import P.M50049
public import P.M01645
public import P.M68406
public import P.M19182
public import P.M44968
public import P.M10057
public import P.M42796
import P.M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898.w827452.w189047

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w326514 {R : Type*} [CommRing R] {r : ℕ} (s : R) (y : Fin (r + 1) → R) :
    w047857.w786356 (-s) (w047857.w786356 s y) = y := by
  unfold w047857.w786356
  rw [Matrix.mulVec_mulVec, w047857.w700195, neg_add_cancel, w047857.w582252, Matrix.one_mulVec]

def w175284 {R : Type*} [CommRing R] {κ Λ : Type*} {r : ℕ} (s : R) :
    ((κ × Fin (r + 1)) × Λ → R) ≃ ((κ × Fin (r + 1)) × Λ → R) where
  toFun z x := w047857.w786356 s (fun l => z ((x.1.1, l), x.2)) x.1.2
  invFun z x := w047857.w786356 (-s) (fun l => z ((x.1.1, l), x.2)) x.1.2
  left_inv z := funext fun x => congrFun (w326514 s fun l => z ((x.1.1, l), x.2)) x.1.2
  right_inv z := funext fun x => by
    have h := congrFun (w326514 (-s) fun l => z ((x.1.1, l), x.2)) x.1.2
    rw [neg_neg] at h
    exact h

theorem w154155 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) (n : ℕ) {q : ℕ}
    (Z : w131897 → w778835 w.D q) (F₀ : w131897 → w.D → ZMod ((P : ℕ) ^ n)) (Q : w131897 → w.D → Fin (q / (P : ℕ) ^ n))
    (hX : ∀ j, v780494 (fun o => (((Z o j).val : ℕ) : ℤ) ≠
      (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q)
    (τ' : L ≃ₐ[ℚ] L) :
    v780494 (fun o => w099053 (w.v072991 1) (fun τ : L ≃ₐ[ℚ] L =>
             (w.w834790 P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) (F₀ o) τ' ≠
             w.w293067 P n (τ' • w.w623945 1 Z o)) ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q := by
  classical
  have hrd : ∀ a, w.w293067 P n a = w.w834790 P hP n a := fun a => by rw [w178017.w293067, dif_pos hP]; rfl
  have hsub : ∀ o, w099053 (w.v072991 1) (fun τ : L ≃ₐ[ℚ] L =>
        (w.w834790 P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) (F₀ o) τ' ≠
        w.w293067 P n (τ' • w.w623945 1 Z o) →
      ∃ j : w.D, (((Z o j).val : ℕ) : ℤ) ≠ (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ) := by
    intro o ho
    by_contra hc
    push_neg at hc
    apply ho
    have w373938 : F₀ o = fun j => ((((Z o j).val : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
      funext j
      have h := congrArg (fun z : ℤ => (z : ZMod ((P : ℕ) ^ n))) (hc j)
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val] at h
      rw [Int.cast_natCast]
      exact h.symm
    rw [w373938, hrd]
    simp only [w099053, w178017.w623945, w883580.Field.w136914, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
      Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm τ' (((Z o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
  calc _ ≤ v780494 (fun o => ∃ j : w.D, (((Z o j).val : ℕ) : ℤ) ≠
          (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ)) :=
        MeasureTheory.measureReal_mono (fun o ho => hsub o ho)
    _ ≤ ∑ j : w.D, v780494 (fun o => (((Z o j).val : ℕ) : ℤ) ≠
          (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ)) := w285966.w521121 _
    _ ≤ ∑ _j : w.D, (((P : ℕ) ^ n : ℕ) : ℝ) / q := Finset.sum_le_sum fun j _ => hX j
    _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

theorem w101331 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ]
    (hcard : (Fintype.card ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q₂ : ℕ} [NeZero q₂]
    (w619423 : w524132 ω S n q₂) {P : Nat.Primes} (hP : P ∈ ω.S) (w683593 : (n : ℝ) * Real.log P ≤ S)
    (Z : κ × Fin (r + 1) → w131897 → w778835 w.D q₂)
    (F₀ : κ × Fin (r + 1) → w131897 → w.D → ZMod ((P : ℕ) ^ n))
    (Q : κ × Fin (r + 1) → w131897 → w.D → Fin (q₂ / (P : ℕ) ^ n))
    {m : ℕ} [NeZero m] (U : κ × Fin (r + 1) → w131897 → w778835 w.D m)
    (w133356 : w369767 (v908891 (v908891 (fun o x => F₀ x o) fun o x => Q x o) fun o ν => U ν o))
    (hX : ∀ x j, v780494 (fun o => (((Z x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q₂)
    (v : ℤ) (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ ν : κ × Fin (r + 1) × w.D, w883580.w849085 n (A ν.1 ν.2.1)) (ϱ : ℝ≥0)
    (w033741 : (ϱ : ℝ) ≤ S) (w041845 : ∀ (ν : κ × Fin (r + 1) × w.D) μ, A ν.1 ν.2.1 0 μ ≤ ϱ)
    (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n))
    (hE : w.w356504 P n (v918804 S) E fun ν => w.w623945 1 (Z ν)) :
    dist (w.v886128.v896483 P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
          w047857.w786356 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1))
      (w855193 w P n A (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E) ≤ S ^ (-5 : ℝ) := by
  classical
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hPs : P ∈ w.w467740 := hreg.2.1 hP
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · unfold w855193 w883580.w178017.v896483 w883580.w178017.v439092
    simp only [dif_neg h7]
    rw [w352282.w131576 (fun _ _ => rfl), w352282.w131576 (fun _ _ => rfl), dist_self]
    exact Real.rpow_nonneg hS0.le _
  haveI := (w.core P).dense
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have w281617 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Module.finrank_eq_card_basis (w.v072991 1), NumberField.RingOfIntegers.rank, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  let eq : (L ≃ₐ[ℚ] L) ≃ w.D := Fintype.equivOfCardEq w281617
  let w528699 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod ((P : ℕ) ^ n) := fun τ' =>
    (w.w834790 P hPs n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (w099053 (w.v072991 1) w528699) := w.w448164 hPs n
  let w494532 : w778835 w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) := Equiv.ofBijective _ hb
  let w074002 : (κ × Fin (r + 1) → w778835 w.D ((P : ℕ) ^ n)) ≃ ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    ((Equiv.piCongrRight fun _ => w494532).trans (Equiv.curry _ _ _).symm).trans (w175284 (v : ZMod ((P : ℕ) ^ n)))
  let T1 : (κ × Fin (r + 1) → w778835 w.D ((P : ℕ) ^ n)) ≃ ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    ((Equiv.piCongrRight fun _ => eq.symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _).symm).trans
      (w175284 (v : ZMod ((P : ℕ) ^ n)))
  have hF0 : w369767 fun o x => F₀ x o := w133356.v206528.v206528
  have hG : w369767 fun o => w074002 (fun y => F₀ y o) := hF0.comp (w546029 w074002)
  have w203289 : w369767 fun o => T1 (fun y => F₀ y o) := hF0.comp (w546029 T1)
  have w400209 : w369767 fun o (y : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) => E y o := by convert hE.1
  have hX2 : w369767 fun o => w175284 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) :=
    w400209.comp (w546029 (w175284 (v : ZMod ((P : ℕ) ^ n))))
  have hA' : ∀ x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L), w883580.w849085 n (A x.1.1 x.1.2) :=
    fun x => hA (x.1.1, x.1.2, eq x.2)
  have w213400 : ∀ x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L), ∀ μ ∈ w357961.w560388.v383305 (P : ℕ), A x.1.1 x.1.2 0 μ ≤ ϱ :=
    fun x μ _ => w041845 (x.1.1, x.1.2, eq x.2) μ
  let e1 : κ × Fin (r + 1) × w.D ≃ (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) :=
    (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (Equiv.refl _) eq.symm)
  have w795422 := w883580.w178017.w186621 w.v886128 P n e1 hA' (E := fun x o => T1 (fun y => F₀ y o) x) w203289
  have hLHS : w.v886128.v896483 P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1)
      (fun (ν : κ × Fin (r + 1) × w.D) o => w047857.w786356 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1) =
      w.v886128.v896483 P n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2)
        (fun x o => T1 (fun y => F₀ y o) x) := by
    refine Eq.trans ?_ w795422
    congr 1
    funext ν o
    obtain ⟨k, i, j⟩ := ν
    show _ = w047857.w786356 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (k, l) o (eq (eq.symm j))) i
    rw [Equiv.apply_symm_apply]
  have w596486 : w855193 w P n A (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E =
      w.v886128.v896483 P n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2)
        (fun x o => w175284 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) x) := rfl
  have w266278 : ∀ F : w131897 → (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n),
      w.v886128.v896483 P n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2) (fun x o => F o x) =
        (w.v886128.core P).v133105 (w883580.Cone.v896483 (w.v886128.sys P h7) n (fun x => A x.1.1 x.1.2) F) := by
    intro F
    simp only [w883580.w178017.v896483, w883580.Cone.v896483, w883580.w544622]
    congr 1
    funext i
    simp only [w883580.w178017.v439092, dif_pos h7]
  have w791086 := w266278 fun o => T1 (fun y => F₀ y o)
  have w376330 := w266278 fun o => w175284 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o)
  beta_reduce at w791086 w376330
  rw [hLHS, w596486, w791086, w376330, (w.v886128.core P).w188693.dist_eq]
  let g : Matrix (L ≃ₐ[ℚ] L) (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ n)) := fun τ' τ'' => w528699 τ' (w.v072991 1 (eq τ''))
  have w247319 : ∀ y : w778835 w.D ((P : ℕ) ^ n), Matrix.mulVec g (fun τ'' => y (eq τ'')) = w494532 y := by
    intro y
    funext τ'
    simp only [Matrix.mulVec, dotProduct, g, w494532, Equiv.ofBijective_apply, w099053]
    exact (Finset.sum_congr rfl fun x _ => mul_comm _ _).trans
      (Equiv.sum_comp eq (fun j => y j * w528699 τ' (w.v072991 1 j)))
  have hgu : IsUnit g := Matrix.mulVec_surjective_iff_isUnit.1 fun t =>
    ⟨fun τ'' => w494532.symm t (eq τ''), by rw [w247319 (w494532.symm t), Equiv.apply_symm_apply]⟩
  have hgl := w920300.v493898.w045919 (w.v886128.sys P h7) (b := fun k : κ × Fin (r + 1) => A k.1 k.2)
    (fun k => hA (k.1, k.2, eq 1)) hgu.unit w203289
  have w839725 : ∀ o (x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)),
      ∑ d, g x.2 d * T1 (fun y => F₀ y o) (x.1, d) = w074002 (fun y => F₀ y o) x := by
    rintro o ⟨⟨k, i⟩, τ'⟩
    show ∑ d, g τ' d * w047857.w786356 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (k, l) o (eq d)) i =
      w047857.w786356 (v : ZMod ((P : ℕ) ^ n)) (fun l => w494532 (F₀ (k, l) o) τ') i
    simp only [w047857.w786356, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← w247319 (F₀ (k, l) o)]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  have w453590 : w883580.Cone.v896483 (w.v886128.sys P h7) n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2)
      (fun o => T1 (fun y => F₀ y o)) =
      w883580.Cone.v896483 (w.v886128.sys P h7) n (fun x => A x.1.1 x.1.2) (fun o => w074002 (fun y => F₀ y o)) := by
    rw [← hgl, IsUnit.unit_spec]
    congr 1
    funext o x
    exact w839725 o x
  rw [w453590]
  refine (w883580.Cone.w979182 (w.v886128.sys P h7) hA' w213400 hG hX2).trans ?_
  set u : ℝ := S⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hS0
  have hu1 : u ≤ 1 / 100 := by rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hS)
  have w240064 : S * u = 1 := mul_inv_cancel₀ hS0.ne'
  have w240723 : v918804 S = u ^ 20 := by simp only [w883580.v918804, hu]
  have hd : (Fintype.card w.D : ℝ) ≤ S := w178017.w913560.v728609 w hreg
  have w423175 : (0 : ℝ) < q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₂)
  have w125084 : (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ u ^ 80 := by
    rw [div_le_iff₀ w423175]
    calc (((P : ℕ) ^ n : ℕ) : ℝ) = ((P : ℕ) : ℝ) ^ n * (S * u) ^ 80 := by
          rw [w240064, one_pow, mul_one, Nat.cast_pow]
      _ = u ^ 80 * (((P : ℕ) : ℝ) ^ n * S ^ 80) := by ring
      _ ≤ u ^ 80 * q₂ := mul_le_mul_of_nonneg_left (w619423 P hP) (by positivity)
  have hc0 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ + v918804 S ≤ 2 * u ^ 20 := by
    have h1 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ S * u ^ 80 := by
      rw [mul_div_assoc]; exact mul_le_mul hd w125084 (by positivity) hS0.le
    have h2 : S * u ^ 80 ≤ u ^ 20 := by
      calc S * u ^ 80 = (S * u) * u ^ 79 := by ring
        _ = u ^ 79 := by rw [w240064, one_mul]
        _ ≤ u ^ 20 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have w908846 : ∀ y : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L),
      v780494 (fun o => w494532 (F₀ y.1 o) y.2 ≠ E y o) ≤
        (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ + v918804 S := by
    intro y
    have h1 := w154155 w hPs n (Z y.1) (F₀ y.1) (Q y.1) (hX y.1) y.2
    have h2 := hE.2 y.1 y.2
    calc v780494 (fun o => w494532 (F₀ y.1 o) y.2 ≠ E y o)
        ≤ v780494 (fun o => w494532 (F₀ y.1 o) y.2 ≠ w.w293067 P n (y.2 • w.w623945 1 (Z y.1) o)) +
          v780494 (fun o => E (y.1, y.2) o ≠ w.w293067 P n (y.2 • w.w623945 1 (Z y.1) o)) := by
          refine (MeasureTheory.measureReal_mono ?_).trans (MeasureTheory.measureReal_union_le _ _)
          intro o ho
          by_contra hc
          simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
          exact ho (hc.1.trans hc.2.symm)
      _ ≤ _ := add_le_add h1 h2
  have hp : v780494 (fun o => w074002 (fun y => F₀ y o) - w175284 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) ≠ 0) ≤
      2 * u ^ 19 := by
    have hsub : v780494 (fun o => w074002 (fun y => F₀ y o) - w175284 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) ≠ 0) ≤
        v780494 (fun o => ∃ y : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L), w494532 (F₀ y.1 o) y.2 ≠ E y o) := by
      refine MeasureTheory.measureReal_mono ?_
      intro o ho
      by_contra hc
      simp only [Set.mem_setOf_eq, not_exists, not_not] at hc
      apply ho
      rw [sub_eq_zero]
      exact congrArg (w175284 (v : ZMod ((P : ℕ) ^ n))) (funext hc)
    refine (hsub.trans (w285966.w521121 _)).trans ((Finset.sum_le_sum fun y _ => w908846 y).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc _ ≤ S * (2 * u ^ 20) := mul_le_mul hcard hc0 (by rw [w240723]; positivity) hS0.le
      _ = 2 * u ^ 19 * (S * u) := by ring
      _ = 2 * u ^ 19 := by rw [w240064, mul_one]
  have hD : Loc fun o => w074002 (fun y => F₀ y o) - w175284 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) :=
    (Loc.v908891 hG.1 hX2.1).comp fun z => z.1 - z.2
  have w463900 : Real.log (Fintype.card ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) : ℝ) ≤ S * S := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow]
    have h0 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    exact mul_le_mul hcard w683593 h0 hS0.le
  have hp0 : 0 ≤ v780494 (fun o => w074002 (fun y => F₀ y o) - w175284 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) ≠ 0) := by
    unfold v780494; exact measureReal_nonneg
  have w229564 : 2 * u ^ 19 ≤ u ^ 18 := by
    have e : 2 * u ^ 19 = (2 * u) * u ^ 18 := by ring
    rw [e]; exact mul_le_of_le_one_left (by positivity) (by linarith)
  have w427748 : Real.binEntropy (v780494 fun o => w074002 (fun y => F₀ y o) - w175284 (v : ZMod ((P : ℕ) ^ n))
      (fun y => E y o) ≠ 0) ≤ 3 * u ^ 13 := by
    refine (w423174 hp0
      (hp.trans (w229564.trans (pow_le_one₀ hu0.le (by linarith))))).trans ?_
    have h1 := Real.rpow_le_rpow hp0 (hp.trans w229564) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have h2 : (u ^ 18) ^ ((3 : ℝ) / 4) ≤ u ^ 13 := by
      rw [← Real.rpow_natCast u 18, ← Real.rpow_mul hu0.le, ← Real.rpow_natCast u 13]
      exact Real.rpow_le_rpow_of_exponent_ge hu0 (by linarith) (by norm_num)
    linarith
  have w954584 : H (fun o => w074002 (fun y => F₀ y o) - w175284 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o)) ≤
      (u ^ 6 / 4) ^ 2 := by
    have hH := w304879 hD 0
    have w618899 := mul_le_mul hp w463900 (Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)) (by positivity)
    have w672676 : 2 * u ^ 19 * (S * S) = 2 * u ^ 17 := by
      calc 2 * u ^ 19 * (S * S) = 2 * u ^ 17 * ((S * u) * (S * u)) := by ring
        _ = 2 * u ^ 17 := by rw [w240064]; ring
    have w299581 : u ^ 17 ≤ u ^ 13 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hfin : 5 * u ^ 13 ≤ (u ^ 6 / 4) ^ 2 := by
      have e1 : (u ^ 6 / 4) ^ 2 = u ^ 12 / 16 := by ring
      have e2 : 5 * u ^ 13 = (5 * u) * u ^ 12 := by ring
      rw [e1, e2]
      have w938489 : 0 ≤ u ^ 12 := by positivity
      nlinarith
    linarith
  have hsq : √(H (fun o => w074002 (fun y => F₀ y o) - w175284 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o))) ≤
      u ^ 6 / 4 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ u ^ 6 / 4)]
    exact Real.sqrt_le_sqrt w954584
  have w574061 : S ^ (-5 : ℝ) = u ^ 5 := by
    rw [Real.rpow_neg hS0.le, hu, inv_pow]; norm_cast
  rw [w574061]
  calc 4 * (ϱ : ℝ) * √(H fun o => w074002 (fun y => F₀ y o) - w175284 (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o))
      ≤ 4 * S * (u ^ 6 / 4) := mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by linarith)
    _ = (S * u) * u ^ 5 := by ring
    _ = u ^ 5 := by rw [w240064, one_mul]

end w920300.v493898.w827452.w189047

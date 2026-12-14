module

public import P.M98809
public import P.M19182
public import P.M51577
public import P.M88897
public import P.M10266
public import P.M10057
public import P.M92601

@[expose] public section

open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w144010 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} [NeZero ((P : ℕ) ^ n)]
    {ν Θ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ] {S : ℝ} (hS : 100 ≤ S) {q₁ : ℕ} [NeZero q₁]
    (hq₁ : ((P : ℕ) : ℝ) ^ n * S ^ 80 ≤ q₁)
    (hcard : (Fintype.card ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    (X : Fin (r + 1) × ν → w131897 → w778835 w.D q₁) {T : w131897 → Θ} (hU : w369767 (v908891 (fun o x => X x o) T))
    (hH : H (v908891 (fun o x => X x o) T) ≤ S ^ 2) (B : Fin (r + 1) → w036615)
    (hB : ∀ l, (B l).Is (v908891 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o))
    (hoff : ∀ l, (B l).w490609 fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o) :
    ∃ (F : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n))
      (Q : Fin (r + 1) × ν → w131897 → w.D → Fin (q₁ / (P : ℕ) ^ n)),
      w.w356504 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q₁) F (fun x => w.w623945 1 (X x)) ∧
      w369767 (v908891 (v908891 (fun o i => F i o) fun o x => Q x o) T) ∧
      ∀ (A : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0), (∀ i, w849085 n (A i)) →
      ∀ ϱ : ℝ≥0, (ϱ : ℝ) ≤ S → (∀ i, ∀ μ ∈ w357961.w560388.v383305 (P : ℕ), A i 0 μ ≤ ϱ) →
      ∀ (u : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
        (φ : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → Θ → ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →
          (Fin (r + 1) × ν → w.D → Fin (q₁ / (P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n)),
        (∀ i t (Y Y' : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n))
          (R R' : Fin (r + 1) × ν → w.D → Fin (q₁ / (P : ℕ) ^ n)),
          (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → (∀ x, x.1 < i.1.1 → R x = R' x) → φ i t Y R = φ i t Y' R') →
        dist (w444045 (w.A.res P) B ϱ (w.v886128.v896483 P n A fun i o =>
            (u i : ZMod ((P : ℕ) ^ n)) * F i o + φ i (T o) (fun j => F j o) fun x => Q x o))
          (w.v886128.v896483 P n A F) ≤ 6 * (r + 1) * S ^ (-13 : ℝ) := by
  classical
  haveI := (w.core P).dense
  set m : ℕ := (P : ℕ) ^ n with hm
  have w864776 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ (by linarith)
  have w125084 : m ≤ q₁ := by
    have h : (m : ℝ) ≤ q₁ := by
      calc (m : ℝ) = ((P : ℕ) : ℝ) ^ n := by simp [hm]
        _ ≤ ((P : ℕ) : ℝ) ^ n * S ^ 80 := le_mul_of_one_le_right (by positivity) w864776
        _ ≤ q₁ := hq₁
    exact_mod_cast h
  obtain ⟨F₀, Q, w133356, hX⟩ := w118998 (ι := Fin (r + 1) × ν) (D := w.D) (m := m) w125084 hU
  let w528699 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.w834790 P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (w099053 (w.v072991 1) w528699) := w.w448164 hP n
  let w494532 : w778835 w.D m ≃ ((L ≃ₐ[ℚ] L) → ZMod m) := Equiv.ofBijective _ hb
  refine ⟨fun i o => w494532 (F₀ i.1 o) i.2, Q, ⟨?_, ?_⟩, ?_, ?_⟩
  · convert w323099 (w.v072991 1) w528699 hb w133356.v206528.v206528 using 1 <;> first | rfl | exact Subsingleton.elim _ _ | skip
  · intro α τ'
    have hrd : ∀ a, w.w293067 P n a = w.w834790 P hP n a := fun a => by rw [w178017.w293067, dif_pos hP]; rfl
    have hsub : ∀ o, w494532 (F₀ α o) τ' ≠ w.w293067 P n (τ' • w.w623945 1 (X α) o) →
        ∃ j : w.D, (((X α o j).val : ℕ) : ℤ) ≠ (((F₀ α o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q α o j : ℕ) : ℤ) := by
      intro o ho
      by_contra hc
      push_neg at hc
      apply ho
      have w373938 : F₀ α o = fun j => ((((X α o j).val : ℕ) : ℤ) : ZMod m) := by
        funext j
        have h := congrArg (fun z : ℤ => (z : ZMod m)) (hc j)
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
          ZMod.natCast_zmod_val] at h
        rw [Int.cast_natCast]
        exact h.symm
      show w099053 (w.v072991 1) w528699 (F₀ α o) τ' = _
      rw [w373938, hrd]
      simp only [w099053, w528699, w178017.w623945, w883580.Field.w136914, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm τ' (((X α o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
    calc v780494 (fun o => w494532 (F₀ α o) τ' ≠ w.w293067 P n (τ' • w.w623945 1 (X α) o))
        ≤ v780494 (fun o => ∃ j : w.D, (((X α o j).val : ℕ) : ℤ) ≠
            (((F₀ α o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q α o j : ℕ) : ℤ)) :=
          MeasureTheory.measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ j : w.D, v780494 (fun o => (((X α o j).val : ℕ) : ℤ) ≠
            (((F₀ α o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q α o j : ℕ) : ℤ)) := w285966.w521121 _
      _ ≤ ∑ _j : w.D, (m : ℝ) / q₁ := Finset.sum_le_sum fun j _ => hX α j
      _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q₁ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  · let w772004 : (Fin (r + 1) × ν → w778835 w.D m) ≃ ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod m) :=
      (Equiv.piCongrRight fun _ => w494532).trans (Equiv.curry _ _ _).symm
    have h := w063112.w523873 w133356 ((w772004.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _))
    convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
  · intro A hA ϱ w033741 w041845 u φ hφ
    have w266278 : ∀ E : w131897 → (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod m,
        w.v886128.v896483 P n A (fun i o => E o i) = (w.v886128.core P).v133105 (w883580.Cone.v896483 (w.v886128.sys P h7) n A E) := by
      intro E
      simp only [w883580.w178017.v896483, w883580.Cone.v896483, w883580.w544622]
      congr 1
      funext i
      simp only [w883580.w178017.v439092, dif_pos h7]
    have hL : ∀ l : Fin (r + 1), Loc (v908891 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o) :=
      fun l => hU.1.comp (fun z : (Fin (r + 1) × ν → w778835 w.D q₁) × Θ =>
        (z.2, fun x : {x : Fin (r + 1) × ν // x.1 < l} => z.1 x.1))
    have e1 := w266278 fun o i =>
      (u i : ZMod m) * w494532 (F₀ i.1 o) i.2 + φ i (T o) (fun j => w494532 (F₀ j.1 o) j.2) fun x => Q x o
    have e2 := w266278 fun o i => w494532 (F₀ i.1 o) i.2
    simp only [] at e1 e2 ⊢
    rw [e1, e2]
    erw [← w189320.w699709 (w.v886128.core P) B hB hL, (w.v886128.core P).w188693.dist_eq]
    exact w720570 (w.v886128.sys P h7) hS hq₁ hcard X hU hH B hB hoff F₀ Q w133356 hX w494532 A hA ϱ w033741 w041845 u φ hφ

end w920300.v493898

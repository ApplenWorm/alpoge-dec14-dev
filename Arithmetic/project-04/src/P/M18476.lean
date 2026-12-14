import P.M88644
import P.M91011

noncomputable section

namespace w439130.v518328.w933120

open MvPolynomial NumberField Height w351061 V.w618655 Module Classical

variable {K : Type} [Field K] {M : ℕ} (x : Fin (M + 1) → K)

def v169393 {R : Type} [One R] (y : Fin (M + 1) → R) (b : Fin (M + 1)) : R := if x b = 0 then 1 else y b

def v407508 : MvPolynomial (Fin (M + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin (M + 1)) ℤ :=
  aeval fun b => if x b = 0 then 0 else X b

variable {x}

theorem w560023 {R : Type} [One R] (y : Fin (M + 1) → R) {b : Fin (M + 1)} (h : x b ≠ 0) : v169393 x y b = y b :=
  if_neg h

theorem w489703 {R : Type} [One R] (y : Fin (M + 1) → R) {b : Fin (M + 1)} (h : x b = 0) : v169393 x y b = 1 :=
  if_pos h

theorem w752622 (b : Fin (M + 1)) : v169393 x x b ≠ 0 := by
  unfold v169393
  split_ifs with h
  exacts [one_ne_zero, h]

theorem w009310 (hx : x 0 = 1) (b : Fin (M + 1)) :
    ∃ c, x c ≠ 0 ∧ ∀ (R : Type) [One R] (y : Fin (M + 1) → R), y 0 = 1 → v169393 x y b = y c := by
  by_cases h : x b = 0
  · exact ⟨0, hx ▸ one_ne_zero, fun _ _ y hy => (w489703 y h).trans hy.symm⟩
  · exact ⟨b, h, fun _ _ y _ => w560023 y h⟩

theorem w162077 {R : Type} [CommRing R] {y z : Fin (M + 1) → R} (h : ∀ b, x b = 0 → y b = 0)
    (hz : ∀ b, x b ≠ 0 → z b = y b) (p : MvPolynomial (Fin (M + 1)) ℤ) : aeval z (v407508 x p) = aeval y p := by
  rw [v407508, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext b
  split_ifs with hb
  · rw [map_zero, h b hb]
  · rw [aeval_X, hz b hb]

theorem w114992 {R : Type} [CommRing R] {y : Fin (M + 1) → R} (h : ∀ b, x b = 0 → y b = 0)
    (p : MvPolynomial (Fin (M + 1)) ℤ) : aeval (v169393 x y) (v407508 x p) = aeval y p :=
  w162077 h (fun _ hb => w560023 y hb) p

theorem v964708 {p : MvPolynomial (Fin (M + 1)) ℤ} {e : ℕ} (h : p.IsHomogeneous e) :
    (v407508 x p).IsHomogeneous e := by
  have := h.aeval (n := 1) (fun b => if x b = 0 then (0 : MvPolynomial (Fin (M + 1)) ℤ) else X b) fun b => by
    split_ifs
    exacts [isHomogeneous_zero _ _ _, isHomogeneous_X _ _]
  rwa [one_mul] at this

theorem v885381 {p : MvPolynomial (Fin (M + 1)) ℤ} {g : ℕ} (h : v992012 g p) : v992012 (g + g * 1) (v407508 x p) :=
  (w951798 _ _ g 1 p 0).2.2.2.2.2.2.2.2.2.2.2.1 h _ fun b => by
    split_ifs
    exacts [(w951798 _ Unit 1 1 0 0).2.1, (w951798 _ Unit 1 1 0 0).2.2.1 b]

variable {F : Type} [Field F] {y : Fin (M + 1) → F}

theorem v164489 (h : w440010 x y) (b : Fin (M + 1)) (hb : x b = 0) : y b = 0 := by
  simpa using h (X b) (by simpa using hb)

theorem w177947 (h : w440010 x y) (hx : x 0 = 1) : y 0 = 1 := by
  have := h (X 0 - 1) (by simp [hx])
  simpa [sub_eq_zero] using this

theorem w312409 (h : w440010 x y) : w440010 (v169393 x x) (v169393 x y) := fun f hf => by
  have key : ∀ (R : Type) [CommRing R] (z : Fin (M + 1) → R),
      aeval z (aeval (v169393 x (X : _ → MvPolynomial (Fin (M + 1)) ℤ)) f) = aeval (v169393 x z) f := fun R _ z => by
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext b
    unfold v169393
    split_ifs <;> simp
  rw [← key] at hf ⊢
  exact h _ hf

theorem w210270 [NumberField F] (h₀ : ∀ b, x b = 0 → y b = 0) (hy : y 0 = 1) :
    logHeight (v169393 x y) = logHeight y := by
  refine le_antisymm ?_ ?_
  · have : v169393 x y = y ∘ fun b => if x b = 0 then 0 else b := funext fun b => by
      simp only [v169393, Function.comp]
      split_ifs <;> simp [hy]
    rw [this]
    exact logHeight_comp_le _ _
  · have : y = Matrix.vecCons 0 (v169393 x y) ∘ fun b => if x b = 0 then 0 else b.succ := funext fun b => by
      simp only [Function.comp]
      split_ifs with hb
      · simp [h₀ b hb]
      · simp [w560023 y hb]
    calc logHeight y = _ := congrArg logHeight this
      _ ≤ _ := logHeight_comp_le _ _
      _ = _ := logHeight_cons_zero _

theorem w337783 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (hx : x 0 = 1)
    (h₀ : ∀ b, x b = 0 → y b = 0) (hy : y 0 = 1) (a : Γ) (e : ℕ) :
    (∃ b, a < v (v169393 x y b) ^ e) ↔ ∃ b, a < v (y b) ^ e := by
  refine ⟨fun ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ⟨b, hb.trans_le (pow_le_pow_left' ?_ e)⟩⟩
  · obtain ⟨c, -, hc⟩ := w009310 hx b
    exact ⟨c, by rwa [hc F y hy] at hb⟩
  · by_cases h : x b = 0
    · simp [h₀ b h]
    · rw [w560023 y h]

abbrev v908891 [CharZero K] (hx : x 0 = 1) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) {n r : ℕ}
    (D : Basis (Fin n) K (Derivation ℚ K K)) {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ}
    (hB : ∀ j, (B j).IsHomogeneous (e j)) (ne : ∃ j, aeval x (B j) ≠ 0) : Pair where
  K := K
  M := M
  x := v169393 x x
  x_zero := (w560023 x (hx ▸ one_ne_zero)).trans hx
  x_ne := w752622
  w501751 := by
    refine top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))
    rintro _ ⟨b, rfl⟩
    by_cases h : x b = 0
    · rw [h]
      exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨b, w560023 x h⟩
  n := n
  w107538 := D
  r := r
  g j := v407508 x (B j)
  deg := e
  homogeneous j := v964708 (hB j)
  proper := ne.imp fun j hj => by rwa [w114992 fun _ h => h]

theorem w667821 (hx : x 0 = 1) (O : ValuationSubring K) (b : Fin (M + 1)) (h : ∀ i, v169393 x x i / v169393 x x b ∈ O) :
    ∃ c, x c ≠ 0 ∧ v169393 x x b = x c ∧ (∀ i, x i / x c ∈ O) ∧
      ∀ p, aeval (fun i => v169393 x x i / v169393 x x b) (v407508 x p) = aeval (fun i => x i / x c) p := by
  obtain ⟨c, hc, e⟩ := w009310 hx b
  replace e := e K x hx
  refine ⟨c, hc, e, fun i => ?_, w162077 (fun i hi => by rw [hi, zero_div]) fun i hi => by rw [w560023 x hi, e]⟩
  by_cases hi : x i = 0
  · rw [hi, zero_div]
    exact zero_mem _
  · simpa only [w560023 x hi, e] using h i

end w439130.v518328.w933120

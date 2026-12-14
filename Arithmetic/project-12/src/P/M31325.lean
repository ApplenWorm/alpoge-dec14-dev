import P.M84131
import P.M87010

noncomputable section
namespace w439130.w208215.v855993
open Classical w439130.w469703 w439130.w057554 w439130.w208215 w439130.w208215.w700302 w439130.w208215.w476770 w439130.w208215.w260169 w439130.w208215.w265044

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {w982453 : (F → F) → Set F}
  {C : Complex 2 K F D base w982453} {w702952 : (F → F) → F} {t : F} {k : ℕ} {θ : ℝ}

theorem w574434 (hN : ∀ x, v468383 K (C.S x).w579066) (hF : w889322 C w702952 t k θ) (hθ : θ < 0) (w846707 : t ≠ 0)
    {m : F} (hm : m = 1 ∨ m = t) {z : C.V} {d : (C.S z).Dir}
    (hI : (C.S z).w d m = max 1 ((C.S z).w d t)) (hz : ¬ w934633 C t z ∨ w553964 ((C.S z).w579066 t) = 0) (d' : (C.S z).Dir) :
    (C.S z).w579066 ((w702952 ((C.S z).δ d') - w702952 (C.S z).δ0) / m ^ k) < 1 := by
  by_cases h0 : w702952 ((C.S z).δ d') - w702952 (C.S z).δ0 = 0
  · rw [h0, zero_div, map_zero]; exact zero_lt_one
  have cl := hF.cl z d'
  rcases cl with c | c
  · exact absurd ((Valuation.zero_iff _).1 c) h0
  have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, w846707]
  have n := (Valuation.ne_zero_iff (C.S z).w579066).2 (div_ne_zero h0 (pow_ne_zero k m0))
  refine w557721 n ?_
  rcases hz with hz | hz
  · rw [(v022429 C hN k w846707 h0 hm hz hI).1]; unfold v054334; linarith
  · have w482155 : (C.S z).w579066 t ≠ 0 := (Valuation.ne_zero_iff _).2 w846707
    have lm : w553964 ((C.S z).w579066 m) = 0 := by
      rcases hm with rfl | rfl
      · rw [map_one, w094607]
      · exact hz
    rw [w167291 k ((Valuation.ne_zero_iff _).2 h0) ((Valuation.ne_zero_iff _).2 m0)]
    rw [hz, max_self, mul_zero, add_zero] at c
    rw [lm, mul_zero, sub_zero]; linarith

theorem w587270 {w : Valuation F Γ} {a b : F} (ha : w a < 1) (hb : w b < 1) : w (a - b) < 1 :=
  lt_of_le_of_lt (w.map_sub a b) (max_lt ha hb)
theorem w498432 {w : Valuation F Γ} {a b : F} (ha : w a < 1) (hb : w b < 1) : w (a + b) < 1 :=
  lt_of_le_of_lt (w.map_add a b) (max_lt ha hb)

theorem w555720 (hN : ∀ x, v468383 K (C.S x).w579066) (hF : w889322 C w702952 t k θ) (hθ : θ < 0) (w846707 : t ≠ 0) (w802162 : t ∈ base)
    {m : F} (hm : m = 1 ∨ m = t) (w318454 : ∀ δ, w702952 δ / m ^ k ∈ w982453 δ) (hb : ∀ z, w439161 C w702952 t k θ z ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ w982453 ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1)
    {c : K} (hc : ‖c‖ ≤ 1) {e1 e2 : Σ x, (C.S x).Dir} (hs : v155653 C t e1 e2)
    (hI : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t))
    (w573381 : (C.S e1.1).w e1.2 (w702952 ((C.S e1.1).δ e1.2) / m ^ k - ι c) < 1) :
    (C.S e2.1).w e2.2 (w702952 ((C.S e2.1).δ e2.2) / m ^ k - ι c) < 1 := by
  cases hs with
  | edge he =>
    have w333905 : (C.S e1.1).δ e1.2 = (C.S e2.1).δ e2.2 := (C.edge _ _ he).1
    rw [← w333905]
    refine hlast _ _ he _ (w318454 _) c ?_ w573381
    rw [show w702952 ((C.S e1.1).δ e1.2) / m ^ k = (w702952 ((C.S e1.1).δ e1.2) / m ^ k - ι c) + ι c by ring]
    exact (Valuation.map_add _ _ _).trans (max_le w573381.le (v159485 _ (hN _) hc _))
  | @w694462 z d d' hz =>
    dsimp only at hI w573381 ⊢
    have small : ∀ d1 d2, (C.S z).w d2 ((w702952 ((C.S z).δ d1) - w702952 (C.S z).δ0) / m ^ k) < 1 := fun d1 d2 =>
      w500199 (S := C.S z) d2 (w574434 hN hF hθ w846707 hm hI (Or.inl hz) d1)
    have w146431 : (C.S z).w d (w702952 (C.S z).δ0 / m ^ k - ι c) < 1 := by
      rw [show w702952 (C.S z).δ0 / m ^ k - ι c = (w702952 ((C.S z).δ d) / m ^ k - ι c) -
        (w702952 ((C.S z).δ d) - w702952 (C.S z).δ0) / m ^ k by ring]
      exact w587270 w573381 (small d d)
    have key : ∀ d2, (C.S z).w d2 (w702952 (C.S z).δ0 / m ^ k - ι c) < 1 := by
      by_cases w586492 : w702952 (C.S z).δ0 = 0
      · rw [w586492, zero_div, zero_sub, Valuation.map_neg] at w146431
        intro d2; rw [w586492, zero_div, zero_sub, Valuation.map_neg]; exact w314917 _ w146431 d2
      have sh := v022429 C hN k w846707 w586492 hm hz hI
      have hp : v054334 (C.S z) (w702952 (C.S z).δ0) t k ≤ 0 := by
        have := hb z; unfold w439161 at this; rwa [if_neg w586492] at this
      have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, w846707]
      have w010739 : ∀ (v : Valuation F Γ), v (w702952 (C.S z).δ0 / m ^ k) ≠ 0 := fun v =>
        (Valuation.ne_zero_iff _).2 (div_ne_zero w586492 (pow_ne_zero _ m0))
      rcases hp.lt_or_eq with hp | hp
      · have w087246 : (C.S z).w579066 (w702952 (C.S z).δ0 / m ^ k) < 1 := w557721 (w010739 _) (by rw [sh.1]; exact hp)
        have cd : (C.S z).w d (ι c) < 1 := by
          rw [show ι c = w702952 (C.S z).δ0 / m ^ k - (w702952 (C.S z).δ0 / m ^ k - ι c) by ring]
          exact w587270 (w500199 (S := C.S z) d w087246) w146431
        exact fun d2 => w587270 (w500199 (S := C.S z) d2 w087246) (w314917 _ cd d2)
      · have hns : ¬ ((C.S z).w579066 t = 1 ∧ ∀ c : K, ¬ (C.S z).w579066 (t - ι c) < 1) := fun ⟨a, b⟩ =>
          hz (w324983 _ (hN z) a b)
        have w947021 : w553964 ((C.S z).w579066 t) = 0 → ∀ d, w875373 ((C.S z).w d t) = 0 := fun h0 d => by
          rw [flat (C.S z) w846707 hns h0 d, w291038]
        have w001209 : w439161 C w702952 t k θ z = 0 := by unfold w439161; rw [if_neg w586492, hp]
        have zero := (w268912 hF w846707 w802162 w947021 (by rw [w001209]; exact hθ) (fun z' => by rw [w001209]; exact hb z')).1
        obtain ⟨c', hc'⟩ := (C.S z).regular (w702952 (C.S z).δ0 / m ^ k) fun d'' =>
          w337596 (w010739 _) (by rw [(C.S z).size, sh.1, hp]) (by rw [sh.2 d'', zero d''])
        have cd : (C.S z).w d (ι c' - ι c) < 1 := by
          rw [show ι c' - ι c = (w702952 (C.S z).δ0 / m ^ k - ι c) - (w702952 (C.S z).δ0 / m ^ k - ι c') by ring]
          exact w587270 w146431 (w500199 (S := C.S z) d hc')
        rw [← map_sub] at cd
        intro d2
        rw [show w702952 (C.S z).δ0 / m ^ k - ι c = (w702952 (C.S z).δ0 / m ^ k - ι c') + ι (c' - c) by rw [map_sub]; ring]
        exact w498432 (w500199 (S := C.S z) d2 hc') (w314917 _ cd d2)
    rw [show w702952 ((C.S z).δ d') / m ^ k - ι c = (w702952 (C.S z).δ0 / m ^ k - ι c) +
      (w702952 ((C.S z).δ d') - w702952 (C.S z).δ0) / m ^ k by ring]
    exact w498432 (key d') (small d' d')

theorem w321859 (hN : ∀ x, v468383 K (C.S x).w579066) (hc : ∀ x, w559789.w505239 (C.S x) ∅)
    (hcov : ∀ w ∈ v878938 K t, ∃ x, (C.S x).w579066.IsEquiv w) (x0 : {x // w934633 C t x})
    (hF : w889322 C w702952 t k θ) (hθ : θ < 0) (w846707 : t ≠ 0) (w802162 : t ∈ base)
    (w857782 : ∀ δ, w702952 δ / 1 ^ k ∈ w982453 δ) (w421401 : ∀ δ, w702952 δ / t ^ k ∈ w982453 δ) (hb : ∀ z, w439161 C w702952 t k θ z ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ w982453 ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1) :
    (w700302.v761929 hc hcov x0).w767388 k fun x => w702952 (C.S x.1).δ0 := by
  refine ⟨fun x d => w915817 hF hθ w846707 w802162 hb x.2 d, fun e e' he m hm hI => ?_⟩
  have hm' : m = 1 ∨ m = t := by simpa using hm
  have w318454 : ∀ δ, w702952 δ / m ^ k ∈ w982453 δ := by rcases hm' with rfl | rfl; exacts [w857782, w421401]
  have w414016 : ∀ δ, t ∈ w982453 δ ∧ t⁻¹ ∈ w982453 δ := fun δ => ⟨(hF.tm δ).2.1, (hF.tm δ).2.2⟩
  obtain ⟨x, d⟩ := e
  obtain ⟨x', d'⟩ := e'
  change (C.S x.1).w d m = max 1 ((C.S x.1).w d t) at hI
  change Relation.TransGen (v155653 C t) ⟨x.1, d⟩ ⟨x'.1, d'⟩ at he
  change (C.S x'.1).w d' m = max 1 ((C.S x'.1).w d' t) ∧ ∃ c : K,
    (C.S x.1).w d (w702952 (C.S x.1).δ0 / m ^ k - ι c) < 1 ∧ (C.S x'.1).w d' (w702952 (C.S x'.1).δ0 / m ^ k - ι c) < 1
  have m0 : m ≠ 0 := by rcases hm' with rfl | rfl; exacts [one_ne_zero, w846707]
  have w544947 : (C.S x.1).w d m ≠ 0 := (Valuation.ne_zero_iff _).2 m0
  have start : (C.S x.1).w d (w702952 (C.S x.1).δ0 / m ^ k) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 w544947) _), hI]
    exact w915817 hF hθ w846707 w802162 hb x.2 d
  obtain ⟨c, w144612⟩ := (C.S x.1).value d _ start
  have hc1 : ‖c‖ ≤ 1 := by
    refine w907546 _ (hN _) (d := d) ?_
    rw [show ι c = w702952 (C.S x.1).δ0 / m ^ k - (w702952 (C.S x.1).δ0 / m ^ k - ι c) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le start w144612.le)
  have w702372 : ∀ y : {x // w934633 C t x}, w553964 ((C.S y.1).w579066 t) = 0 := fun y => by rw [w918631 y.2, w094607]
  refine ⟨?_, c, w144612, ?_⟩
  · exact w213200 (fun a b h hh => w007453 C hN w846707 w414016 hm' h hh) he hI
  · have P : ∀ a b : Σ x, (C.S x).Dir, v155653 C t a b →
        ((C.S a.1).w a.2 m = max 1 ((C.S a.1).w a.2 t) ∧ (C.S a.1).w a.2 (w702952 ((C.S a.1).δ a.2) / m ^ k - ι c) < 1) →
        ((C.S b.1).w b.2 m = max 1 ((C.S b.1).w b.2 t) ∧ (C.S b.1).w b.2 (w702952 ((C.S b.1).δ b.2) / m ^ k - ι c) < 1) :=
      fun a b h hh => ⟨w007453 C hN w846707 w414016 hm' h hh.1, w555720 hN hF hθ w846707 w802162 hm' w318454 hb hlast hc1 h hh.1 hh.2⟩
    have s0 : (C.S x.1).w d (w702952 ((C.S x.1).δ d) / m ^ k - ι c) < 1 := by
      rw [show w702952 ((C.S x.1).δ d) / m ^ k - ι c = (w702952 (C.S x.1).δ0 / m ^ k - ι c) +
        (w702952 ((C.S x.1).δ d) - w702952 (C.S x.1).δ0) / m ^ k by ring]
      exact w498432 w144612 (w500199 (S := C.S x.1) d (w574434 hN hF hθ w846707 hm' hI (Or.inr (w702372 x)) d))
    obtain ⟨hI', hv'⟩ := w213200 P he ⟨hI, s0⟩
    dsimp only at hI' hv'
    rw [show w702952 (C.S x'.1).δ0 / m ^ k - ι c = (w702952 ((C.S x'.1).δ d') / m ^ k - ι c) -
      (w702952 ((C.S x'.1).δ d') - w702952 (C.S x'.1).δ0) / m ^ k by ring]
    exact w587270 hv' (w500199 (S := C.S x'.1) d' (w574434 hN hF hθ w846707 hm' hI' (Or.inr (w702372 x')) d'))

end w439130.w208215.v855993

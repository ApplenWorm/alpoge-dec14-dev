import P.M51035

noncomputable section
namespace w439130.w208215.w265044
open Classical w439130.w469703 w439130.w057554 w439130.w208215 w439130.w208215.w700302 w439130.w208215.w476770

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem w168669 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : w553964 a ≤ w553964 b := by
  rcases (w159508 ha hb).1 h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le
theorem w393109 {a b : Γ} (ha : a ≠ 0) (h : b = 0 ∨ w553964 b < w553964 a) : b < a := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.2 ha
  · by_cases hb : b = 0
    · rw [hb]; exact zero_lt_iff.2 ha
    exact lt_of_le_of_ne ((w159508 hb ha).2 (Or.inl h)) fun e => by rw [e] at h; exact lt_irrefl _ h

theorem v202846 (S : v895175 2 K F D) {g h : F} (hg : g ≠ 0) (hh : S.w579066 h = 0 ∨ w553964 (S.w579066 h) < w553964 (S.w579066 g)) :
    S.w579066 (g + h) = S.w579066 g ∧ ∀ d, S.w d (g + h) = S.w d g := by
  have l := w393109 ((Valuation.ne_zero_iff _).2 hg) hh
  exact ⟨S.w579066.map_add_eq_of_lt_left l, fun d => (S.w d).map_add_eq_of_lt_left (w197283 (S := S) d l)⟩

variable {base : Set F} {w982453 : (F → F) → Set F}

theorem w198138 (C : Complex 2 K F D base w982453) {z z' : C.V} {d : (C.S z).Dir} {d' : (C.S z').Dir}
    (he : C.Edge ⟨z, d⟩ ⟨z', d'⟩) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (w846707 : t ≠ 0)
    (hT : g ∈ w982453 ((C.S z).δ d) ∧ t ∈ w982453 ((C.S z).δ d)) (h0 : w553964 ((C.S z).w579066 t) = 0) :
    ∃ len : ℝ, 0 < len ∧ v054334 (C.S z') g t k =
      v054334 (C.S z) g t k - len * (w875373 ((C.S z).w d g) - k * min 0 (w875373 ((C.S z).w d t)) : ℤ) := by
  obtain ⟨-, len, hlen, hl⟩ := C.edge _ _ he
  have eg := (hl g hT.1).2.1
  have w368920 := (hl t hT.2).2.1
  rw [(C.S z').size, (C.S z).size] at eg w368920
  refine ⟨len, hlen, ?_⟩
  unfold v054334
  rw [eg, w368920, h0, max_self]
  rcases le_total 0 (w875373 ((C.S z).w d t)) with h | h
  · rw [min_eq_left h, max_eq_left (by nlinarith [show (0 : ℝ) ≤ w875373 ((C.S z).w d t) by exact_mod_cast h])]
    push_cast; ring
  · rw [min_eq_right h, max_eq_right (by nlinarith [show (w875373 ((C.S z).w d t) : ℝ) ≤ 0 by exact_mod_cast h])]
    push_cast; ring

theorem w782284 (C : Complex 2 K F D base w982453) {z : C.V} (d : (C.S z).Dir) {g t : F} (k : ℕ) (hg0 : g ≠ 0)
    (w846707 : t ≠ 0) (w802162 : t ∈ base) (hT : g ∈ w982453 ((C.S z).δ d) ∧ t ∈ w982453 ((C.S z).δ d) ∧ t⁻¹ ∈ w982453 ((C.S z).δ d))
    (w947021 : w553964 ((C.S z).w579066 t) = 0 → ∀ d, w875373 ((C.S z).w d t) = 0)
    (hE : ∀ z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → v054334 (C.S z') g t k ≤ v054334 (C.S z) g t k)
    (hF : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → (∀ x ∈ R, D x ∈ R ∧ (C.S z).δ d x ∈ R) → g ∈ R)
    (hU : ∀ u : Valuation F Γ, w877358 K u → (∀ x, u ((C.S z).δ d x) ≤ u x) → u g ≤ max 1 (u t) ^ k) :
    0 ≤ w751525 (C.S z) g t k d := by
  have w482155 : ∀ d, (C.S z).w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 w846707
  rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, hu3, hu⟩
  · obtain ⟨len, hlen, e⟩ := w707886 C he k hg0 w846707 hT w947021
    have := hE z' d' he
    rw [e] at this
    have : (0 : ℝ) ≤ w751525 (C.S z) g t k d := by
      by_contra h; push_neg at h; nlinarith
    exact_mod_cast this
  · have w836701 := (hR' g (hF R hR fun x hx => ⟨(hR' x hx).1, (hR' x hx).2.1⟩)).2.2
    have w163234 := (hR' t (hR t w802162).1).2.2
    have w354858 := (hR' t⁻¹ (hR t w802162).2).2.2
    rw [map_inv₀, w234412 (w482155 d)] at w354858
    have : w875373 ((C.S z).w d t) = 0 := by omega
    unfold w751525; rw [this]; simp only [mul_zero, ite_self, sub_zero]; exact w836701
  · have hP : w877358 K u := ⟨hu1, hu2⟩
    have w924294 := hU u hP hu3
    obtain ⟨eg, -⟩ := hu g hT.1
    obtain ⟨w368920, w038255⟩ := hu t hT.2.1
    obtain ⟨-, hi1⟩ := hu t⁻¹ hT.2.2
    have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
    unfold w751525; rw [eg]
    rcases lt_trichotomy (w553964 ((C.S z).w579066 t)) 0 with h | h | h
    · rw [if_neg (not_lt.2 h.le)]
      have := w038255 (w557721 (w482155 d) (by rw [(C.S z).size]; exact h)).le
      rw [max_eq_left this, one_pow] at w924294
      simpa using w171314 (un g hg0) (hu1 g) w924294
    · rw [if_neg (by rw [h]; exact lt_irrefl _)]
      have := w038255 (w337596 (w482155 d) (by rw [(C.S z).size, h]) (by rw [w947021 h d]))
      rw [max_eq_left this, one_pow] at w924294
      simpa using w171314 (un g hg0) (hu1 g) w924294
    · rw [if_pos h, w368920]
      have h1 : (C.S z).w d t⁻¹ ≤ 1 := by
        rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (w928839 (w482155 d) (by rw [(C.S z).size]; exact h))).le
      have := w171314 (un _ (inv_ne_zero w846707)) (hu1 _) (hi1 h1)
      rw [map_inv₀, w234412 (un t w846707)] at this
      have w235300 : 1 ≤ u t := w972402 (un t w846707) (hu1 t) (by omega)
      rw [max_eq_right w235300] at w924294
      rcases (w159508 (un g hg0) (pow_ne_zero _ (un t w846707))).1 w924294 with h' | ⟨-, h'⟩
      · rw [hu1, w814998 (un t w846707), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
      · rw [w650837 (un t w846707)] at h'; omega

theorem w143701 (C : Complex 2 K F D base w982453) {z : C.V} (d : (C.S z).Dir) {g t : F} (k : ℕ) (hg0 : g ≠ 0)
    (w846707 : t ≠ 0) (w802162 : t ∈ base) (hT : g ∈ w982453 ((C.S z).δ d) ∧ t ∈ w982453 ((C.S z).δ d))
    (h0 : w553964 ((C.S z).w579066 t) = 0)
    (hE : ∀ z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → v054334 (C.S z') g t k ≤ v054334 (C.S z) g t k)
    (hF : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → (∀ x ∈ R, D x ∈ R ∧ (C.S z).δ d x ∈ R) → g ∈ R)
    (hU : ∀ u : Valuation F Γ, w877358 K u → (∀ x, u ((C.S z).δ d x) ≤ u x) → u g ≤ max 1 (u t) ^ k) :
    k * min 0 (w875373 ((C.S z).w d t)) ≤ w875373 ((C.S z).w d g) := by
  rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, hu3, hu⟩
  · obtain ⟨len, hlen, e⟩ := w198138 C he k hg0 w846707 hT h0
    have := hE z' d' he
    rw [e] at this
    have : (0 : ℝ) ≤ ((w875373 ((C.S z).w d g) - k * min 0 (w875373 ((C.S z).w d t)) : ℤ) : ℝ) := by
      by_contra h; push_neg at h; nlinarith
    have h2 : 0 ≤ w875373 ((C.S z).w d g) - k * min 0 (w875373 ((C.S z).w d t)) := by exact_mod_cast this
    omega
  · have w836701 := (hR' g (hF R hR fun x hx => ⟨(hR' x hx).1, (hR' x hx).2.1⟩)).2.2
    have w163234 := (hR' t (hR t w802162).1).2.2
    have : min 0 (w875373 ((C.S z).w d t)) = 0 := min_eq_left w163234
    rw [this, mul_zero]; exact w836701
  · have hP : w877358 K u := ⟨hu1, hu2⟩
    have w924294 := hU u hP hu3
    obtain ⟨eg, -⟩ := hu g hT.1
    obtain ⟨w368920, -⟩ := hu t hT.2
    have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
    rw [eg, w368920]
    rcases le_total 0 (w875373 (u t)) with h | h
    · rw [min_eq_left h, mul_zero]
      rw [max_eq_left (w337596 (un t w846707) (by rw [hu1]) h), one_pow] at w924294
      exact w171314 (un g hg0) (hu1 g) w924294
    · rw [min_eq_right h]
      rw [max_eq_right (w972402 (un t w846707) (hu1 t) h)] at w924294
      rcases (w159508 (un g hg0) (pow_ne_zero _ (un t w846707))).1 w924294 with h' | ⟨-, h'⟩
      · rw [hu1, w814998 (un t w846707), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
      · rw [w650837 (un t w846707)] at h'; exact h'

theorem w159602 (S : v895175 2 K F D) {g t : F} (k : ℕ) (nonneg : ∀ d, 0 ≤ w751525 S g t k d) : ∀ d, w751525 S g t k d = 0 := by
  have fg := S.fin g
  have w785716 := S.fin t
  have fin : (Function.support fun d => w751525 S g t k d).Finite := by
    refine (fg.union w785716).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [w751525, h.1, h.2])
  have sum : ∑ᶠ d, w751525 S g t k d = 0 := by
    unfold w751525
    by_cases h : 0 < w553964 (S.w579066 t)
    · simp only [if_pos h]
      rw [finsum_sub_distrib fg (w785716.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
        ← mul_finsum (fun d => w875373 (S.w d t)) (k : ℤ), S.sum g, S.sum t]; simp
    · simp only [if_neg h, mul_zero, sub_zero]; exact S.sum g
  intro d
  refine le_antisymm ?_ (nonneg d)
  rw [← sum]; exact single_le_finsum d fin nonneg

section w002935
variable (C : Complex 2 K F D base w982453) (w702952 : (F → F) → F) (t : F) (k : ℕ) (θ : ℝ)

def w439161 (z : C.V) : ℝ := if w702952 (C.S z).δ0 = 0 then θ else v054334 (C.S z) (w702952 (C.S z).δ0) t k

structure w889322 : Prop where
  tm : ∀ δ, w702952 δ ∈ w982453 δ ∧ t ∈ w982453 δ ∧ t⁻¹ ∈ w982453 δ
  w510753 : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) → w702952 δ ∈ R
  pl : ∀ (δ : F → F) (u : Valuation F Γ), w877358 K u → (∀ x, u (δ x) ≤ u x) → u (w702952 δ) ≤ max 1 (u t) ^ k
  cl : ∀ z (d : (C.S z).Dir), (C.S z).w579066 (w702952 ((C.S z).δ d) - w702952 (C.S z).δ0) = 0 ∨
    w553964 ((C.S z).w579066 (w702952 ((C.S z).δ d) - w702952 (C.S z).δ0)) ≤ θ + k * max 0 (w553964 ((C.S z).w579066 t))
end w002935

variable {C : Complex 2 K F D base w982453} {w702952 : (F → F) → F} {t : F} {k : ℕ} {θ : ℝ}

theorem w956394 (hF : w889322 C w702952 t k θ) {z : C.V} (h0 : w702952 (C.S z).δ0 ≠ 0)
    (hM : θ < v054334 (C.S z) (w702952 (C.S z).δ0) t k) (d : (C.S z).Dir) :
    (C.S z).w579066 (w702952 ((C.S z).δ d)) = (C.S z).w579066 (w702952 (C.S z).δ0) ∧
      ∀ d', (C.S z).w d' (w702952 ((C.S z).δ d)) = (C.S z).w d' (w702952 (C.S z).δ0) := by
  have := v202846 (C.S z) h0 (h := w702952 ((C.S z).δ d) - w702952 (C.S z).δ0) (by
    rcases hF.cl z d with h | h
    · exact Or.inl h
    · right; unfold v054334 at hM; linarith)
  rwa [add_sub_cancel] at this

theorem w277539 (hF : w889322 C w702952 t k θ) (z : C.V) (d : (C.S z).Dir) (hd : w702952 ((C.S z).δ d) ≠ 0) :
    v054334 (C.S z) (w702952 ((C.S z).δ d)) t k ≤ max (w439161 C w702952 t k θ z) θ := by
  have e : w702952 ((C.S z).δ d) = w702952 (C.S z).δ0 + (w702952 ((C.S z).δ d) - w702952 (C.S z).δ0) := by ring
  have nd : (C.S z).w579066 (w702952 ((C.S z).δ d)) ≠ 0 := (Valuation.ne_zero_iff _).2 hd
  have w304660 := (C.S z).w579066.map_add (w702952 (C.S z).δ0) (w702952 ((C.S z).δ d) - w702952 (C.S z).δ0)
  rw [← e] at w304660
  unfold w439161 v054334
  rcases max_cases ((C.S z).w579066 (w702952 (C.S z).δ0)) ((C.S z).w579066 (w702952 ((C.S z).δ d) - w702952 (C.S z).δ0)) with ⟨hm, -⟩ | ⟨hm, -⟩
  · rw [hm] at w304660
    by_cases h0 : w702952 (C.S z).δ0 = 0
    · rw [h0, map_zero] at w304660; exact absurd (le_antisymm w304660 zero_le') nd
    · rw [if_neg h0]
      have := w168669 nd ((Valuation.ne_zero_iff _).2 h0) w304660
      exact le_max_of_le_left (by linarith)
  · rw [hm] at w304660
    have w258507 : (C.S z).w579066 (w702952 ((C.S z).δ d) - w702952 (C.S z).δ0) ≠ 0 := fun e0 => by
      rw [e0] at w304660; exact nd (le_antisymm w304660 zero_le')
    have l1 := w168669 nd w258507 w304660
    rcases hF.cl z d with h | h
    · exact absurd h w258507
    · exact le_max_of_le_right (by linarith)

theorem w268912 (hF : w889322 C w702952 t k θ) {z : C.V} (w846707 : t ≠ 0) (w802162 : t ∈ base)
    (w947021 : w553964 ((C.S z).w579066 t) = 0 → ∀ d, w875373 ((C.S z).w d t) = 0)
    (hM : θ < w439161 C w702952 t k θ z) (hmax : ∀ z', w439161 C w702952 t k θ z' ≤ w439161 C w702952 t k θ z) :
    (∀ d, w751525 (C.S z) (w702952 (C.S z).δ0) t k d = 0) ∧
      ∀ z' d d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → w439161 C w702952 t k θ z' = w439161 C w702952 t k θ z := by
  have h0 : w702952 (C.S z).δ0 ≠ 0 := fun h => by unfold w439161 at hM; rw [if_pos h] at hM; exact lt_irrefl _ hM
  have w717726 : w439161 C w702952 t k θ z = v054334 (C.S z) (w702952 (C.S z).δ0) t k := by unfold w439161; rw [if_neg h0]
  rw [w717726] at hM hmax
  have cd := w956394 hF h0 hM
  have nd : ∀ d, w702952 ((C.S z).δ d) ≠ 0 := fun d h => by
    have := (cd d).1; rw [h, map_zero] at this; exact h0 ((Valuation.zero_iff _).1 this.symm)
  have pd : ∀ d, v054334 (C.S z) (w702952 ((C.S z).δ d)) t k = v054334 (C.S z) (w702952 (C.S z).δ0) t k := fun d => by
    unfold v054334; rw [(cd d).1]
  have w278090 : ∀ d z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → v054334 (C.S z') (w702952 ((C.S z).δ d)) t k ≤ v054334 (C.S z) (w702952 ((C.S z).δ d)) t k := by
    intro d z' d' he
    have w333905 : (C.S z).δ d = (C.S z').δ d' := (C.edge _ _ he).1
    rw [pd d, w333905]
    refine (w277539 hF z' d' (w333905 ▸ nd d)).trans (max_le (hmax z') hM.le)
  have nonneg : ∀ d, 0 ≤ w751525 (C.S z) (w702952 (C.S z).δ0) t k d := fun d => by
    have := w782284 C d k (nd d) w846707 w802162 (hF.tm _) w947021 (w278090 d)
      (fun R hR hR' => hF.w510753 R hR _ hR') (fun u hu hu' => hF.pl _ u hu hu')
    unfold w751525 at this ⊢; rwa [(cd d).2 d] at this
  have zero := w159602 (C.S z) k nonneg
  refine ⟨zero, fun z' d d' he => le_antisymm (w717726 ▸ hmax z') ?_⟩
  have w333905 : (C.S z).δ d = (C.S z').δ d' := (C.edge _ _ he).1
  obtain ⟨len, -, e⟩ := w707886 C he k (nd d) w846707 (hF.tm _) w947021
  have w333658 : w751525 (C.S z) (w702952 ((C.S z).δ d)) t k d = 0 := by
    have := zero d; unfold w751525 at this ⊢; rwa [(cd d).2 d]
  rw [w333658, Int.cast_zero, mul_zero, sub_zero, pd d] at e
  have := w277539 hF z' d' (w333905 ▸ nd d)
  rw [← w333905, e] at this
  rw [w717726]
  rcases le_max_iff.1 this with h | h
  · exact h
  · exact absurd h (not_le.2 hM)

theorem w256713 (hF : w889322 C w702952 t k θ) (w846707 : t ≠ 0) (w802162 : t ∈ base)
    (w947021 : ∀ z : C.V, ¬ w934633 C t z → w553964 ((C.S z).w579066 t) = 0 → ∀ d, w875373 ((C.S z).w d t) = 0) {z : C.V}
    (hM : θ < w439161 C w702952 t k θ z) (hmax : ∀ z', w439161 C w702952 t k θ z' ≤ w439161 C w702952 t k θ z) {x0 : C.V} (hx0 : w934633 C t x0) :
    ∃ x, w934633 C t x ∧ w439161 C w702952 t k θ x = w439161 C w702952 t k θ z := by
  have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) z y →
      (∃ x, w934633 C t x ∧ w439161 C w702952 t k θ x = w439161 C w702952 t k θ z) ∨ w439161 C w702952 t k θ y = w439161 C w702952 t k θ z := by
    intro y hy
    induction hy with
    | refl => exact Or.inr rfl
    | @tail y y' _ w315725 ih =>
      rcases ih with h | h
      · exact Or.inl h
      · by_cases w573381 : w934633 C t y
        · exact Or.inl ⟨y, w573381, h⟩
        · obtain ⟨d, d', he⟩ := w315725
          right
          have := (w268912 hF w846707 w802162 (w947021 y w573381) (by rw [h]; exact hM) (fun z' => by rw [h]; exact hmax z')).2 y' d d' he
          rw [this, h]
  rcases key x0 (w574980 C _ _) with h | h
  · exact h
  · exact ⟨x0, hx0, h⟩

theorem w163752 {t : F} {w : Valuation F Γ} (hw : w ∈ v878938 K t) (c : K) : 1 ≤ w (t - ι c) := by
  have e := hw.2 (Polynomial.X - Polynomial.C c)
  have h1 : (1 : ℕ) ∈ (Polynomial.X - Polynomial.C c).support := by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C,
      if_neg one_ne_zero, sub_zero]; exact one_ne_zero
  have := Finset.le_sup (f := fun n => w (ι ((Polynomial.X - Polynomial.C c).coeff n))) h1
  rw [← e] at this
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C, if_neg one_ne_zero, sub_zero,
    map_one, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
  exact this

theorem both (S : v895175 2 K F D) {A B : F} {M : ℝ} (hA : A ≠ 0) (w571516 : w553964 (S.w579066 A) = M) (hM : 0 < M)
    (hB : B = 0 ∨ w553964 (S.w579066 B) ≤ M) (hs : S.w579066 (A + B) ≤ 1) : B ≠ 0 ∧ w553964 (S.w579066 B) = M := by
  have n746359 : S.w579066 A ≠ 0 := (Valuation.ne_zero_iff _).2 hA
  by_contra hc
  have lt : S.w579066 B = 0 ∨ w553964 (S.w579066 B) < w553964 (S.w579066 A) := by
    by_cases w277002 : B = 0
    · exact Or.inl (by rw [w277002, map_zero])
    · right; rcases hB with h | h
      · exact absurd h w277002
      · rw [w571516]; exact lt_of_le_of_ne h fun e => hc ⟨w277002, e⟩
  have := (v202846 S hA lt).1
  rw [this] at hs
  have := w617052 n746359 hs
  linarith

theorem w944057 {w565677 : (F → F) → F} (hF : w889322 C w702952 t 3 θ) (hF' : w889322 C w565677 t 3 θ) (hθ : θ < 0) (w846707 : t ≠ 0)
    (w802162 : t ∈ base) {x : C.V} (hx : w934633 C t x) {M : ℝ} (hM : 0 < M)
    (hY : ∀ z, w439161 C w702952 t 3 θ z ≤ M) (hY' : ∀ z, w439161 C w565677 t 3 θ z ≤ M)
    (hat : w439161 C w702952 t 3 θ x = M ∨ w439161 C w565677 t 3 θ x = M)
    (hs : (C.S x).w579066 (t ^ 7 * w702952 (C.S x).δ0 + w565677 (C.S x).δ0) ≤ 1) : False := by
  set S := C.S x with hS
  have t1 : S.w579066 t = 1 := w918631 hx
  have w702372 : w553964 (S.w579066 t) = 0 := by rw [t1, w094607]
  have w482155 : ∀ d, S.w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 w846707
  have w788092 : ∀ g : F, v054334 S g t 3 = w553964 (S.w579066 g) := fun g => by unfold v054334; rw [w702372, max_self, mul_zero, sub_zero]
  have w864189 : ∀ (G : (F → F) → F), G S.δ0 ≠ 0 → w439161 C G t 3 θ x = w553964 (S.w579066 (G S.δ0)) := fun G h => by
    unfold w439161; rw [if_neg h, w788092]
  have w085608 : ∀ (G : (F → F) → F), G S.δ0 = 0 ∨ w553964 (S.w579066 (G S.δ0)) ≤ w439161 C G t 3 θ x := fun G => by
    by_cases h : G S.δ0 = 0
    · exact Or.inl h
    · exact Or.inr (w864189 G h).ge
  have w105799 : ∀ g : F, S.w579066 (t ^ 7 * g) = S.w579066 g := fun g => by rw [map_mul, map_pow, t1, one_pow, one_mul]
  obtain ⟨w279962, w043384, w410848, w631898⟩ : w702952 S.δ0 ≠ 0 ∧ w553964 (S.w579066 (w702952 S.δ0)) = M ∧ w565677 S.δ0 ≠ 0 ∧ w553964 (S.w579066 (w565677 S.δ0)) = M := by
    rcases hat with h | h
    · have h0 : w702952 S.δ0 ≠ 0 := fun e => by unfold w439161 at h; rw [if_pos e] at h; linarith
      have hm : w553964 (S.w579066 (w702952 S.δ0)) = M := by rw [← w864189 _ h0]; exact h
      have := both S (A := t ^ 7 * w702952 S.δ0) (B := w565677 S.δ0) (mul_ne_zero (pow_ne_zero _ w846707) h0) (by rw [w105799, hm]) hM
        (by rcases w085608 w565677 with e | e; exact Or.inl e; exact Or.inr (e.trans (hY' x))) hs
      exact ⟨h0, hm, this⟩
    · have h0 : w565677 S.δ0 ≠ 0 := fun e => by unfold w439161 at h; rw [if_pos e] at h; linarith
      have hm : w553964 (S.w579066 (w565677 S.δ0)) = M := by rw [← w864189 _ h0]; exact h
      have := both S (A := w565677 S.δ0) (B := t ^ 7 * w702952 S.δ0) h0 hm hM
        (by rcases w085608 w702952 with e | e
            · exact Or.inl (by rw [e, mul_zero])
            · exact Or.inr (by rw [w105799]; exact e.trans (hY x))) (by rwa [add_comm])
      have w279962 : w702952 S.δ0 ≠ 0 := fun e => this.1 (by rw [e, mul_zero])
      exact ⟨w279962, by rw [← w105799]; exact this.2, h0, hm⟩
  have w421570 : ∀ (G : (F → F) → F), w889322 C G t 3 θ → G S.δ0 ≠ 0 → w553964 (S.w579066 (G S.δ0)) = M →
      (∀ z, w439161 C G t 3 θ z ≤ M) → ∀ d, 3 * min 0 (w875373 (S.w d t)) ≤ w875373 (S.w d (G S.δ0)) := by
    intro G hG w586492 w285131 w121071 d
    have hM' : θ < v054334 S (G S.δ0) t 3 := by rw [w788092, w285131]; linarith
    have cd := w956394 hG w586492 hM'
    have nd : G (S.δ d) ≠ 0 := fun h => by
      have := (cd d).1; rw [h, map_zero] at this; exact w586492 ((Valuation.zero_iff _).1 this.symm)
    have := w143701 C d 3 nd w846707 w802162 ⟨(hG.tm _).1, (hG.tm _).2.1⟩ w702372 (fun z' d' he => by
        have w333905 : S.δ d = (C.S z').δ d' := (C.edge _ _ he).1
        rw [w333905]
        refine (w277539 hG z' d' (w333905 ▸ nd)).trans (max_le (w121071 z') ?_) |>.trans (le_of_eq ?_)
        · linarith
        · rw [← w333905, w788092, (cd d).1, w285131])
      (fun R hR hR' => hG.w510753 R hR _ hR') (fun u hu hu' => hG.pl _ u hu hu')
    rwa [(cd d).2 d] at this
  have w448801 := w421570 w702952 hF w279962 w043384 hY
  have w088287 := w421570 w565677 hF' w410848 w631898 hY'
  have w562150 : ∀ d, w875373 (S.w d (w565677 S.δ0)) = 7 * w875373 (S.w d t) + w875373 (S.w d (w702952 S.δ0)) := by
    intro d
    have a0 : S.w d (t ^ 7 * w702952 S.δ0) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero (pow_ne_zero _ w846707) w279962)
    have w277002 : S.w d (w565677 S.δ0) ≠ 0 := (Valuation.ne_zero_iff _).2 w410848
    have w974190 : w875373 (S.w d (t ^ 7 * w702952 S.δ0)) = 7 * w875373 (S.w d t) + w875373 (S.w d (w702952 S.δ0)) := by
      rw [map_mul, map_pow, w295601 (pow_ne_zero _ (w482155 d)) ((Valuation.ne_zero_iff _).2 w279962), w650837 (w482155 d)]; push_cast; ring
    rw [← w974190]
    by_contra w713276
    have la : w553964 (S.w d (t ^ 7 * w702952 S.δ0)) = M := by rw [S.size, w105799, w043384]
    have lb : w553964 (S.w d (w565677 S.δ0)) = M := by rw [S.size, w631898]
    have w361782 : w553964 (S.w d (t ^ 7 * w702952 S.δ0 + w565677 S.δ0)) ≤ 0 := by
      rw [S.size]
      by_cases z0 : t ^ 7 * w702952 S.δ0 + w565677 S.δ0 = 0
      · rw [z0, map_zero]; simp [w553964]
      · exact w617052 ((Valuation.ne_zero_iff _).2 z0) hs
    rcases lt_or_gt_of_ne (show S.w d (t ^ 7 * w702952 S.δ0) ≠ S.w d (w565677 S.δ0) from fun e => w713276 (by rw [e])) with h | h
    · rw [(S.w d).map_add_eq_of_lt_right h, lb] at w361782; linarith
    · rw [(S.w d).map_add_eq_of_lt_left h, la] at w361782; linarith
  have some : ∃ d, w875373 (S.w d t) ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨c, hc⟩ := S.regular t fun d => w337596 (w482155 d) (by rw [S.size, w702372]) (by rw [h d])
    exact not_lt.2 (w163752 hx c) hc
  have nonneg : ∀ d, 0 ≤ w875373 (S.w d (w565677 S.δ0)) - 5 * w875373 (S.w d t) := fun d => by
    have := w448801 d; have := w088287 d; have := w562150 d
    rcases le_total 0 (w875373 (S.w d t)) with h | h
    · rw [min_eq_left h] at *; omega
    · rw [min_eq_right h] at *; omega
  have w387513 := S.fin (w565677 S.δ0)
  have w785716 := S.fin t
  have fin : (Function.support fun d => w875373 (S.w d (w565677 S.δ0)) - 5 * w875373 (S.w d t)).Finite := by
    refine (w387513.union w785716).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [h.1, h.2])
  have sum : ∑ᶠ d, (w875373 (S.w d (w565677 S.δ0)) - 5 * w875373 (S.w d t)) = 0 := by
    rw [finsum_sub_distrib w387513 (w785716.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
      ← mul_finsum (fun d => w875373 (S.w d t)) (5 : ℤ), S.sum, S.sum]; simp
  obtain ⟨d, hd⟩ := some
  have := single_le_finsum d fin nonneg
  rw [sum] at this
  have := w448801 d; have := w088287 d; have := w562150 d
  rcases le_total 0 (w875373 (S.w d t)) with h | h
  · rw [min_eq_left h] at *; omega
  · rw [min_eq_right h] at *; omega

theorem w241721 {w565677 : (F → F) → F} (hF : w889322 C w702952 t 3 θ) (hF' : w889322 C w565677 t 3 θ) (hθ : θ < 0) (w846707 : t ≠ 0)
    (w802162 : t ∈ base) (w947021 : ∀ z : C.V, ¬ w934633 C t z → w553964 ((C.S z).w579066 t) = 0 → ∀ d, w875373 ((C.S z).w d t) = 0)
    {x0 : C.V} (hx0 : w934633 C t x0)
    (hs : ∀ x, w934633 C t x → (C.S x).w579066 (t ^ 7 * w702952 (C.S x).δ0 + w565677 (C.S x).δ0) ≤ 1) :
    ∀ z, w439161 C w702952 t 3 θ z ≤ 0 ∧ w439161 C w565677 t 3 θ z ≤ 0 := by
  haveI := C.finite
  haveI : Nonempty C.V := ⟨C.root⟩
  obtain ⟨z, hz⟩ := Finite.exists_max fun z => max (w439161 C w702952 t 3 θ z) (w439161 C w565677 t 3 θ z)
  have hY : ∀ z', w439161 C w702952 t 3 θ z' ≤ max (w439161 C w702952 t 3 θ z) (w439161 C w565677 t 3 θ z) :=
    fun z' => (le_max_left _ _).trans (hz z')
  have hY' : ∀ z', w439161 C w565677 t 3 θ z' ≤ max (w439161 C w702952 t 3 θ z) (w439161 C w565677 t 3 θ z) :=
    fun z' => (le_max_right _ _).trans (hz z')
  suffices h : max (w439161 C w702952 t 3 θ z) (w439161 C w565677 t 3 θ z) ≤ 0 from fun z' => ⟨(hY z').trans h, (hY' z').trans h⟩
  by_contra hM
  push_neg at hM
  rcases max_choice (w439161 C w702952 t 3 θ z) (w439161 C w565677 t 3 θ z) with e | e
  · obtain ⟨x, hx, hxe⟩ := w256713 hF w846707 w802162 w947021 (z := z) (by rw [← e]; linarith) (fun z' => by rw [← e]; exact hY z') hx0
    exact w944057 hF hF' hθ w846707 w802162 hx hM hY hY' (Or.inl (by rw [hxe, e])) (hs x hx)
  · obtain ⟨x, hx, hxe⟩ := w256713 hF' w846707 w802162 w947021 (z := z) (by rw [← e]; linarith) (fun z' => by rw [← e]; exact hY' z') hx0
    exact w944057 hF hF' hθ w846707 w802162 hx hM hY hY' (Or.inr (by rw [hxe, e])) (hs x hx)

theorem conv {w : Valuation F Γ} {g t : F} {k : ℕ} (hg : g ≠ 0) (ht : t ≠ 0) (w473521 : w553964 (w g) = 0) (w978236 : w553964 (w t) = 0)
    (ho : k * min 0 (w875373 (w t)) ≤ w875373 (w g)) : w g ≤ max 1 (w t) ^ k := by
  have w902116 : w g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have w482155 : w t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  rcases le_total 0 (w875373 (w t)) with h | h
  · rw [min_eq_left h, mul_zero] at ho
    rw [max_eq_left (w337596 w482155 w978236.le h), one_pow]
    exact w337596 w902116 w473521.le ho
  · rw [min_eq_right h] at ho
    rw [max_eq_right (w972402 w482155 w978236 h)]
    refine (w159508 w902116 (pow_ne_zero _ w482155)).2 (Or.inr ⟨by rw [w814998 w482155, w978236, w473521, mul_zero], ?_⟩)
    rw [w650837 w482155]; exact ho

theorem w915817 (hF : w889322 C w702952 t k θ) (hθ : θ < 0) (w846707 : t ≠ 0) (w802162 : t ∈ base) (hb : ∀ z, w439161 C w702952 t k θ z ≤ 0)
    {x : C.V} (hx : w934633 C t x) (d : (C.S x).Dir) :
    (C.S x).w d (w702952 (C.S x).δ0) ≤ max 1 ((C.S x).w d t) ^ k := by
  have t1 : (C.S x).w579066 t = 1 := w918631 hx
  have w702372 : w553964 ((C.S x).w579066 t) = 0 := by rw [t1, w094607]
  have w788092 : ∀ g : F, v054334 (C.S x) g t k = w553964 ((C.S x).w579066 g) := fun g => by unfold v054334; rw [w702372, max_self, mul_zero, sub_zero]
  by_cases w586492 : w702952 (C.S x).δ0 = 0
  · rw [w586492, map_zero]; exact zero_le'
  have hl : w553964 ((C.S x).w579066 (w702952 (C.S x).δ0)) ≤ 0 := by
    have := hb x; unfold w439161 at this; rw [if_neg w586492, w788092] at this; exact this
  rcases hl.lt_or_eq with h | h
  · exact (w500199 (S := C.S x) d (w557721 ((Valuation.ne_zero_iff _).2 w586492) h)).le.trans
      (one_le_pow₀ (le_max_left _ _))
  · have hM' : θ < v054334 (C.S x) (w702952 (C.S x).δ0) t k := by rw [w788092, h]; exact hθ
    have cd := w956394 hF w586492 hM'
    have nd : w702952 ((C.S x).δ d) ≠ 0 := fun e => by
      have := (cd d).1; rw [e, map_zero] at this; exact w586492    ((Valuation.zero_iff _).1 this.symm)
    have := w143701 C d k nd w846707 w802162 ⟨(hF.tm _).1, (hF.tm  _).2.1⟩ w702372 (fun z' d' he => by
        have w333905 : (C.S x).δ d = (C.S z').δ d' := (C.edge _    _ he).1
        rw [w333905]
        refine (w277539 hF z' d' (w333905 ▸ nd)).trans (max_le     (hb z') hθ.le) |>.trans (le_of_eq ?_)
        rw [← w333905, w788092, (cd d).1, h])
      (fun R hR hR' => hF.w510753 R hR _ hR') (fun u hu hu' =>     hF.pl _ u hu hu')
    rw [(cd d).2 d] at this
    exact conv w586492 w846707 (by rw [(C.S x).size, h]) (by rw [(C.S x).size, w702372]) this

end w439130.w208215.w265044

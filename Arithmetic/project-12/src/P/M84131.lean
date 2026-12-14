import P.M51035

noncomputable section
namespace w439130.w208215.w260169
open Classical w439130.w469703 w439130.w057554 w439130.w208215 w439130.w208215.w700302 w439130.w208215.w476770

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem v159485 (S : v895175 2 K F D) (hN : v468383 K S.w579066) {c : K} (hc : ‖c‖ ≤ 1) (d : S.Dir) :
    S.w d (ι c) ≤ 1 := by
  have : S.w579066 (ι c) ≤ 1 := by
    have := (hN c 1).2 (by rw [norm_one]; exact hc); rwa [map_one, Valuation.map_one] at this
  exact w997359 d this (S.const d c)

theorem w314917 (S : v895175 2 K F D) {c : K} {d : S.Dir} (h : S.w d (ι c) < 1) (d' : S.Dir) :
    S.w d' (ι c) < 1 := by
  by_cases c0 : ι c = 0
  · rw [c0, Valuation.map_zero]; exact zero_lt_one
  have n : ∀ d, S.w d (ι c) ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 c0
  have l : w553964 (S.w d (ι c)) < 0 := by
    rcases (w617052 (n d) h.le).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (w718088 (n d) one_ne_zero (by rw [h', w094607]) (by rw [S.const, w291038])) h.ne
  rw [S.size] at l
  exact w557721 (n d') (by rw [S.size]; exact l)

theorem w907546 (S : v895175 2 K F D) (hN : v468383 K S.w579066) {c : K} {d : S.Dir} (h : S.w d (ι c) ≤ 1) :
    ‖c‖ ≤ 1 := by
  by_cases c0 : ι c = 0
  · rw [(map_eq_zero_iff _ (algebraMap K F).injective).1 c0, norm_zero]; exact zero_le_one
  have n := (Valuation.ne_zero_iff S.w579066).2 c0
  have l := w617052 ((Valuation.ne_zero_iff _).2 c0) h
  rw [S.size] at l
  have : S.w579066 (ι c) ≤ 1 := w337596 n l (by rw [S.w342915])
  have := (hN c 1).1 (by rwa [map_one, Valuation.map_one])
  rwa [norm_one] at this

section
variable {base : Set F} {w982453 : (F → F) → Set F} (C : Complex 2 K F D base w982453)

theorem w901202 {t g : F} (k : ℕ) (w846707 : t ≠ 0) (hg0 : g ≠ 0) (hb : g ∈ base ∧ t ∈ base)
    (hT : ∀ δ, g ∈ w982453 δ ∧ t ∈ w982453 δ ∧ t⁻¹ ∈ w982453 δ) (hgl : g ∈ w176095 K t k)
    (hmax : ∀ z, v054334 (C.S z) g t k ≤ 0) {x : C.V} (hx : w934633 C t x) (hle : (C.S x).w579066 g ≤ 1)
    (d : (C.S x).Dir) : (C.S x).w d g ≤ max 1 ((C.S x).w d t) ^ k := by
  have w902116 : ∀ (S : v895175 2 K F D) d, S.w d g ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 hg0
  have w482155 : ∀ (S : v895175 2 K F D) d, S.w d t ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 w846707
  have w978236 : w553964 ((C.S x).w d t) = 0 := by rw [(C.S x).size, w918631 hx, w094607]
  have w473521 : w553964 ((C.S x).w d g) ≤ 0 := by
    rw [(C.S x).size]; exact w617052 ((Valuation.ne_zero_iff _).2 hg0) hle
  rcases w473521.lt_or_eq with hl | hl
  · exact (w557721 (w902116 _ d) hl).le.trans (one_le_pow₀ (le_max_left _ _))
  have Q : (0 ≤ w875373 ((C.S x).w d t) → 0 ≤ w875373 ((C.S x).w d g)) ∧
      (w875373 ((C.S x).w d t) < 0 → k * w875373 ((C.S x).w d t) ≤ w875373 ((C.S x).w d g)) := by
    rcases C.kinds x d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, -, hu⟩
    · obtain ⟨-, len, hlen, hl'⟩ := C.edge _ _ he
      have eg := (hl' g (hT _).1).2.1
      have w368920 := (hl' t (hT _).2.1).2.1
      simp only [] at eg w368920
      rw [(C.S z').size] at eg w368920
      have hm := hmax z'
      unfold v054334 at hm
      rw [eg, w368920, hl, w978236] at hm
      constructor
      · intro h
        have : max 0 (0 - len * (w875373 ((C.S x).w d t) : ℝ)) = 0 :=
          max_eq_left (by have h0 : (0 : ℝ) ≤ w875373 ((C.S x).w d t) := (by exact_mod_cast h); nlinarith)
        rw [this] at hm
        have : (0 : ℝ) ≤ w875373 ((C.S x).w d g) := by by_contra b; push_neg at b; nlinarith
        exact_mod_cast this
      · intro h
        have h' : (w875373 ((C.S x).w d t) : ℝ) < 0 := by exact_mod_cast h
        have : max 0 (0 - len * (w875373 ((C.S x).w d t) : ℝ)) = 0 - len * w875373 ((C.S x).w d t) :=
          max_eq_right (by nlinarith)
        rw [this] at hm
        have : (k : ℝ) * w875373 ((C.S x).w d t) ≤ w875373 ((C.S x).w d g) := by
          by_contra b; push_neg at b; nlinarith
        exact_mod_cast this
    · have w836701 := (hR' g (hR g hb.1).1).2.2
      have w163234 := (hR' t (hR t hb.2).1).2.2
      have w354858 := (hR' t⁻¹ (hR t hb.2).2).2.2
      rw [map_inv₀, w234412 (w482155 _ d)] at w354858
      exact ⟨fun _ => w836701, fun h => by omega⟩
    · have hP : w877358 K u := ⟨hu1, hu2⟩
      have w924294 := hgl u hP
      obtain ⟨eg, -⟩ := hu g (hT _).1
      obtain ⟨w368920, -⟩ := hu t (hT _).2.1
      have un : ∀ y : F, y ≠ 0 → u y ≠ 0 := fun y hy => (Valuation.ne_zero_iff _).2 hy
      rw [eg, w368920]
      constructor
      · intro h
        have : u t ≤ 1 := w337596 (un t w846707) (by rw [hu1]) h
        rw [max_eq_left this, one_pow] at w924294
        exact w171314 (un g hg0) (hu1 g) w924294
      · intro h
        have w235300 : 1 ≤ u t := w972402 (un t w846707) (hu1 t) h.le
        rw [max_eq_right w235300] at w924294
        rcases (w159508 (un g hg0) (pow_ne_zero _ (un t w846707))).1 w924294 with h' | ⟨-, h'⟩
        · rw [hu1, w814998 (un t w846707), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
        · rwa [w650837 (un t w846707)] at h'
  rcases le_or_gt 0 (w875373 ((C.S x).w d t)) with h | h
  · have : (C.S x).w d t ≤ 1 := w337596 (w482155 _ d) w978236.le h
    rw [max_eq_left this, one_pow]
    exact w337596 (w902116 _ d) hl.le (Q.1 h)
  · have w235300 : 1 ≤ (C.S x).w d t := w972402 (w482155 _ d) w978236 h.le
    rw [max_eq_right w235300]
    refine (w159508 (w902116 _ d) (pow_ne_zero _ (w482155 _ d))).2 (Or.inr ⟨?_, ?_⟩)
    · rw [w814998 (w482155 _ d), w978236, hl, mul_zero]
    · rw [w650837 (w482155 _ d)]; exact Q.2 h
end

theorem w213200 {α : Type*} {r : α → α → Prop} {P : α → Prop} (h : ∀ a b, r a b → P a → P b) {a b : α}
    (hab : Relation.TransGen r a b) (ha : P a) : P b := by
  induction hab with
  | single hs => exact h _ _ hs ha
  | tail _ hs ih => exact h _ _ hs ih

section steps
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {w982453 : (F → F) → Set F} (C : Complex 2 K F D base w982453)

theorem w584755 {v : Valuation F Γ} {t : F} (w846707 : t ≠ 0) (h : v t⁻¹ ≤ 1) : 1 ≤ v t :=
  calc (1 : Γ) = v (t * t⁻¹) := by rw [mul_inv_cancel₀ w846707, Valuation.map_one]
    _ = v t * v t⁻¹ := Valuation.map_mul _ _ _
    _ ≤ v t * 1 := mul_le_mul_right h _
    _ = v t := mul_one _

theorem inv_le_one' {v : Valuation F Γ} {t : F} (w846707 : t ≠ 0) (h : 1 ≤ v t) : v t⁻¹ ≤ 1 := by
  by_contra b
  rw [not_le] at b
  have : (1 : Γ) < v t * v t⁻¹ := lt_of_lt_of_le b (le_mul_of_one_le_left' h)
  rw [← Valuation.map_mul, mul_inv_cancel₀ w846707, Valuation.map_one] at this
  exact lt_irrefl _ this

theorem w007453 (hN : ∀ x, v468383 K (C.S x).w579066) {t m : F} (w846707 : t ≠ 0) (w421401 : ∀ δ, t ∈ w982453 δ ∧ t⁻¹ ∈ w982453 δ)
    (hm : m = 1 ∨ m = t) {e1 e2 : Σ x, (C.S x).Dir} (hs : v155653 C t e1 e2)
    (h : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t)) :
    (C.S e2.1).w e2.2 m = max 1 ((C.S e2.1).w e2.2 t) := by
  cases hs with
  | edge he =>
    obtain ⟨-, len, -, hl⟩ := C.edge _ _ he
    have c1 := (hl t (w421401 _).1).2.2
    have c2 := (hl t⁻¹ (w421401 _).2).2.2
    rcases hm with rfl | rfl
    · rw [Valuation.map_one] at h ⊢
      have : (C.S e1.1).w e1.2 t ≤ 1 := by
        have := le_max_right 1 ((C.S e1.1).w e1.2 t); rwa [← h] at this
      exact (max_eq_left (c1.1 this)).symm
    · have : 1 ≤ (C.S e1.1).w e1.2 m := by
        have := le_max_left 1 ((C.S e1.1).w e1.2 m); rwa [← h] at this
      exact (max_eq_right (w584755 w846707 (c2.1 (inv_le_one' w846707 this)))).symm
  | w694462 d d' hz =>
    dsimp only at h ⊢
    rename_i z
    have hns : ¬ ((C.S z).w579066 t = 1 ∧ ∀ c : K, ¬ (C.S z).w579066 (t - ι c) < 1) := fun ⟨a, b⟩ =>
      hz (w324983 _ (hN z) a b)
    rcases v484508 (C.S z) hns with hl | hg
    · rw [max_eq_left (hl d)] at h; rw [max_eq_left (hl d')]
      rcases hm with rfl | rfl
      · exact Valuation.map_one _
      · have w702372 : w553964 ((C.S z).w579066 m) = 0 := by rw [← (C.S z).size d, h, w094607]
        exact flat (C.S z) w846707 hns w702372 d'
    · rw [max_eq_right (hg d).le] at h; rw [max_eq_right (hg d').le]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one] at h; exact absurd h (hg d).ne
      · rfl

theorem w167291 {v : Valuation F Γ} {g m : F} (k : ℕ) (hg : v g ≠ 0) (hm : v m ≠ 0) :
    w553964 (v (g / m ^ k)) = w553964 (v g) - k * w553964 (v m) := by
  rw [map_div₀, Valuation.map_pow, div_eq_mul_inv, w309752 hg (inv_ne_zero (pow_ne_zero _ hm)),
    w012748 (pow_ne_zero _ hm), w814998 hm]; ring

theorem w542589 {v : Valuation F Γ} {g m : F} (k : ℕ) (hg : v g ≠ 0) (hm : v m ≠ 0) :
    w875373 (v (g / m ^ k)) = w875373 (v g) - k * w875373 (v m) := by
  rw [map_div₀, Valuation.map_pow, div_eq_mul_inv, w295601 hg (inv_ne_zero (pow_ne_zero _ hm)),
    w234412 (pow_ne_zero _ hm), w650837 hm]; ring

theorem v022429 (hN : ∀ x, v468383 K (C.S x).w579066) {t g m : F} (k : ℕ) (w846707 : t ≠ 0) (hg0 : g ≠ 0)
    (hm : m = 1 ∨ m = t) {z : C.V} (hz : ¬ w934633 C t z) {d : (C.S z).Dir}
    (h : (C.S z).w d m = max 1 ((C.S z).w d t)) :
    w553964 ((C.S z).w579066 (g / m ^ k)) = v054334 (C.S z) g t k ∧ ∀ d'', w875373 ((C.S z).w d'' (g / m ^ k)) = w751525 (C.S z) g t k d'' := by
  have hns : ¬ ((C.S z).w579066 t = 1 ∧ ∀ c : K, ¬ (C.S z).w579066 (t - ι c) < 1) := fun ⟨a, b⟩ =>
    hz (w324983 _ (hN z) a b)
  have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, w846707]
  have w687516 : ∀ (v : Valuation F Γ) {y : F}, y ≠ 0 → v y ≠ 0 := fun v y hy => (Valuation.ne_zero_iff _).2 hy
  unfold v054334 w751525
  rcases lt_trichotomy (w553964 ((C.S z).w579066 t)) 0 with hl | hl | hl
  ·
    have w891295 : (C.S z).w d t < 1 := w557721 (w687516 _ w846707) (by rw [(C.S z).size]; exact hl)
    have e1 : m = 1 := by
      rcases hm with rfl | rfl
      · rfl
      · rw [max_eq_left w891295.le] at h; exact absurd h w891295.ne
    subst e1
    simp only [one_pow, div_one, max_eq_left hl.le, mul_zero, sub_zero, if_neg (not_lt.2 hl.le), implies_true,
      and_self]
  · have fl := flat (C.S z) w846707 hns hl
    have w247127 : (C.S z).w579066 t = 1 := w718088 (w687516 _ w846707) one_ne_zero (by rw [hl, w094607]) (by rw [(C.S z).w342915, w291038])
    refine ⟨?_, fun d'' => ?_⟩
    · rw [w167291 k (w687516 _ hg0) (w687516 _ m0), hl, max_self, mul_zero, sub_zero]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, w094607, mul_zero, sub_zero]
      · rw [w247127, w094607, mul_zero, sub_zero]
    · rw [w542589 k (w687516 _ hg0) (w687516 _ m0), if_neg (by rw [hl]; exact lt_irrefl _), mul_zero, sub_zero]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, w291038, mul_zero, sub_zero]
      · rw [fl d'', w291038, mul_zero, sub_zero]
  ·
    have w378771 : 1 < (C.S z).w d t := w928839 (w687516 _ w846707) (by rw [(C.S z).size]; exact hl)
    have e1 : m = t := by
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, max_eq_right w378771.le] at h; exact absurd h.symm w378771.ne'
      · rfl
    subst e1
    refine ⟨?_, fun d'' => ?_⟩
    · rw [w167291 k (w687516 _ hg0) (w687516 _ w846707), max_eq_right hl.le]
    · rw [w542589 k (w687516 _ hg0) (w687516 _ w846707), if_pos hl]

theorem w522764 (hN : ∀ x, v468383 K (C.S x).w579066) {t g m : F} (k : ℕ) (w846707 : t ≠ 0) (hg0 : g ≠ 0)
    (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ w982453 δ ∧ t ∈ w982453 δ ∧ t⁻¹ ∈ w982453 δ)
    (w318454 : ∀ δ, g / m ^ k ∈ w982453 δ) (hgl : g ∈ w176095 K t k) (hmax : ∀ z, v054334 (C.S z) g t k ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ w982453 ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1)
    (hm : m = 1 ∨ m = t) {c : K} (hc : ‖c‖ ≤ 1) {e1 e2 : Σ x, (C.S x).Dir} (hs : v155653 C t e1 e2)
    (hI : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t))
    (w573381 : (C.S e1.1).w e1.2 (g / m ^ k - ι c) < 1) : (C.S e2.1).w e2.2 (g / m ^ k - ι c) < 1 := by
  cases hs with
  | edge he =>
    refine hlast _ _ he _ (w318454 _) c ?_ w573381
    rw [show g / m ^ k = (g / m ^ k - ι c) + ι c by ring]
    exact (Valuation.map_add _ _ _).trans (max_le w573381.le (v159485 _ (hN _) hc _))
  | w694462 d d' hz =>
    dsimp only at hI w573381 ⊢
    rename_i z
    have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, w846707]
    have x0 : g / m ^ k ≠ 0 := div_ne_zero hg0 (pow_ne_zero _ m0)
    have w687516 : ∀ (v : Valuation F Γ) {y : F}, y ≠ 0 → v y ≠ 0 := fun v y hy => (Valuation.ne_zero_iff _).2 hy
    obtain ⟨hlg, w088828⟩ := v022429 C hN k w846707 hg0 hm hz hI
    have w947021 : ∀ z : C.V, ¬ w934633 C t z → w553964 ((C.S z).w579066 t) = 0 → ∀ d, w875373 ((C.S z).w d t) = 0 :=
      fun z hz h0 d => by rw [flat (C.S z) w846707 (fun ⟨a, b⟩ => hz (w324983 _ (hN z) a b)) h0 d, w291038]
    rcases (hmax z).lt_or_eq with hp | hp
    · have xl : ∀ d'', (C.S z).w d'' (g / m ^ k) < 1 := fun d'' =>
        w557721 (w687516 _ x0) (by rw [(C.S z).size, hlg]; exact hp)
      have cl : (C.S z).w d (ι c) < 1 := by
        rw [show ι c = g / m ^ k - (g / m ^ k - ι c) by ring]
        exact (Valuation.map_sub _ _ _).trans_lt (max_lt (xl d) w573381)
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt (xl d') (w314917 _ cl d'))
    · have w098429 : ∀ z', v054334 (C.S z') g t k ≤ v054334 (C.S z) g t k := fun z' => (hmax z').trans hp.symm.le
      have w144327 := w653966 C k hg0 w846707 w098429 w947021 hz hb hT hgl
      have x1 : ∀ d'', (C.S z).w d'' (g / m ^ k) ≤ 1 := fun d'' =>
        w337596 (w687516 _ x0) (by rw [(C.S z).size, hlg, hp]) (by rw [w088828, w144327])
      obtain ⟨c', hc'⟩ := (C.S z).regular _ x1
      have l' : ∀ d'', (C.S z).w d'' (g / m ^ k - ι c') < 1 := fun d'' => w500199 (S := C.S z) d'' hc'
      have cd : (C.S z).w d (ι (c' - c)) < 1 := by
        rw [map_sub, show ι c' - ι c = (g / m ^ k - ι c) - (g / m ^ k - ι c') by ring]
        exact (Valuation.map_sub _ _ _).trans_lt (max_lt w573381 (l' d))
      have w576969 := w314917 _ cd d'
      rw [map_sub] at w576969
      rw [show g / m ^ k - ι c = (g / m ^ k - ι c') + (ι c' - ι c) by ring]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt (l' d') w576969)
end steps

section w104601
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {w982453 : (F → F) → Set F}
  {C : Complex 2 K F D base w982453}

theorem w117456 (core : Core C) (hN : ∀ x, v468383 K (C.S x).w579066) (hc : ∀ x, w559789.w505239 (C.S x) ∅) {t : F}
    (hcov : ∀ w ∈ v878938 K t, ∃ x, (C.S x).w579066.IsEquiv w) (x0 : {x // w934633 C t x}) (G : Set (ℕ × F))
    (hD : D t ≠ 0) (h1 : (1 : F) ∈ base) (w802162 : t ∈ base) (w075897 : ∀ s ∈ G, s.2 ∈ base)
    (hT : ∀ δ, t ∈ w982453 δ ∧ t⁻¹ ∈ w982453 δ ∧ ∀ s ∈ G, s.2 ∈ w982453 δ ∧ s.2 / t ^ s.1 ∈ w982453 δ)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ w982453 ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1) :
    (v761929 hc hcov x0).w077896 G := by
  rintro ⟨k, g⟩ hs hgl hle
  dsimp only at hgl hle ⊢
  have w846707 : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  have w421401 : ∀ δ, t ∈ w982453 δ ∧ t⁻¹ ∈ w982453 δ := fun δ => ⟨(hT δ).1, (hT δ).2.1⟩
  have w418686 : ∀ {m : F}, m = 1 ∨ m = t → ∀ {e1 e2 : Σ x, (C.S x).Dir}, Relation.TransGen (v155653 C t) e1 e2 →
      (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t) → (C.S e2.1).w e2.2 m = max 1 ((C.S e2.1).w e2.2 t) :=
by
    intro m hm e1 e2 p h
    exact w213200 (P := fun e : (Σ x, (C.S x).Dir) => (C.S e.1).w e.2 m = max 1 ((C.S e.1).w e.2 t))
      (fun _ _ s h => w007453 C hN w846707 w421401 hm s h) p h
  have mem : ∀ {m : F}, m ∈ ({1, t} : Set F) → m = 1 ∨ m = t := fun hm => by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
  by_cases hg0 : g = 0
  · subst hg0
    refine ⟨fun x d => by rw [Valuation.map_zero]; exact zero_le', fun e e' he m hm h => ⟨w418686 (mem hm) he h, 0, ?_, ?_⟩⟩
    · rw [zero_div, map_zero, sub_zero, Valuation.map_zero]; exact zero_lt_one
    · rw [zero_div, map_zero, sub_zero, Valuation.map_zero]; exact zero_lt_one
  have w137398 : ∀ δ, g ∈ w982453 δ ∧ t ∈ w982453 δ ∧ t⁻¹ ∈ w982453 δ := fun δ => ⟨((hT δ).2.2 _ hs).1, (hT δ).1, (hT δ).2.1⟩
  have hb : g ∈ base ∧ t ∈ base := ⟨w075897 _ hs, w802162⟩
  have w389279 : ∀ x, w934633 C t x → (C.S x).w579066 g ≤ 1 := fun x hx => by
    have := hle _ hx 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this
  have hlg : ∀ x, w934633 C t x → w553964 ((C.S x).w579066 g) ≤ 0 := fun x hx =>
    w617052 ((Valuation.ne_zero_iff _).2 hg0) (w389279 x hx)
  have hmax := w708435 C core hN k hg0 hD h1 hb w137398 hgl hlg
  have g1 : ∀ (x : {x // w934633 C t x}) d, (C.S x.1).w d g ≤ max 1 ((C.S x.1).w d t) ^ k := fun x d =>
    w901202 C k w846707 hg0 hb w137398 hgl hmax x.2 (w389279 _ x.2) d
  refine ⟨fun x d => g1 x d, fun e e' he m hm h => ?_⟩
  change (C.S e.1.1).w e.2 m = max 1 ((C.S e.1.1).w e.2 t) at h
  change (C.S e'.1.1).w e'.2 m = max 1 ((C.S e'.1.1).w e'.2 t) ∧ ∃ c : K,
    (C.S e.1.1).w e.2 (g / m ^ k - ι c) < 1 ∧ (C.S e'.1.1).w e'.2 (g / m ^ k - ι c) < 1
  have hm' := mem hm
  have m0 : m ≠ 0 := by rcases hm' with rfl | rfl; exacts [one_ne_zero, w846707]
  have w318454 : ∀ δ, g / m ^ k ∈ w982453 δ := fun δ => by
    rcases hm' with rfl | rfl
    · rw [one_pow, div_one]; exact ((hT δ).2.2 _ hs).1
    · exact ((hT δ).2.2 _ hs).2
  have st : (C.S e.1.1).w e.2 (g / m ^ k) ≤ 1 := by
    have hw : (C.S e.1.1).w e.2 m ≠ 0 := (Valuation.ne_zero_iff _).2 m0
    rw [map_div₀, Valuation.map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ hw))]
    have := g1 e.1 e.2; rwa [← h] at this
  obtain ⟨c, w144612⟩ := (C.S e.1.1).value e.2 _ st
  have hc : ‖c‖ ≤ 1 := by
    refine w907546 (C.S e.1.1) (hN _) (d := e.2) ?_
    rw [show ι c = g / m ^ k - (g / m ^ k - ι c) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le st w144612.le)
  have res := w213200 (P := fun e : (Σ x, (C.S x).Dir) => (C.S e.1).w e.2 m = max 1 ((C.S e.1).w e.2 t) ∧
      (C.S e.1).w e.2 (g / m ^ k - ι c) < 1)
    (fun _ _ s ⟨hI, w573381⟩ => ⟨w007453 C hN w846707 w421401 hm' s hI,
      w522764 C hN k w846707 hg0 hb w137398 w318454 hgl hmax hlast hm' hc s hI w573381⟩) he ⟨h, w144612⟩
  exact ⟨res.1, c, w144612, res.2⟩
end w104601

end w439130.w208215.w260169

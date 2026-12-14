import P.M61979

noncomputable section
namespace w439130.w208215.w476770
open Classical w439130.w469703 w439130.w057554 w439130.w208215 w439130.w208215.w700302

def w656176 (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)
theorem w283727 (x y : ℝ) (k j : ℤ) : w656176 x k * w656176 y j = w656176 (x + y) (k + j) := by
  unfold w656176; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl
theorem w619373 (x : ℝ) (k : ℤ) : (w656176 x k)⁻¹ = w656176 (-x) (-k) := by
  unfold w656176; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl
theorem w218961 (x : ℝ) (k : ℤ) : w553964 (w656176 x k) = x := by simp [w553964, w656176]
theorem w423106 (x : ℝ) (k : ℤ) : w875373 (w656176 x k) = -k := by simp [w875373, w656176]
theorem w187816 (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = w656176 x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [w656176]⟩
theorem w544298 : (1 : Γ) = w656176 0 0 := rfl
theorem w094607 : w553964 (1 : Γ) = 0 := by rw [w544298, w218961]
theorem w291038 : w875373 (1 : Γ) = 0 := by rw [w544298, w423106]; rfl
theorem w309752 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a * b) = w553964 a + w553964 b := by
  obtain ⟨x, k, rfl⟩ := w187816 a ha; obtain ⟨y, j, rfl⟩ := w187816 b hb
  rw [w283727, w218961, w218961, w218961]
theorem w295601 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a * b) = w875373 a + w875373 b := by
  obtain ⟨x, k, rfl⟩ := w187816 a ha; obtain ⟨y, j, rfl⟩ := w187816 b hb
  rw [w283727, w423106, w423106, w423106]; ring
theorem w012748 {a : Γ} (ha : a ≠ 0) : w553964 a⁻¹ = -w553964 a := by
  obtain ⟨x, k, rfl⟩ := w187816 a ha; rw [w619373, w218961, w218961]
theorem w234412 {a : Γ} (ha : a ≠ 0) : w875373 a⁻¹ = -w875373 a := by
  obtain ⟨x, k, rfl⟩ := w187816 a ha; rw [w619373, w423106, w423106]
theorem w814998 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w553964 (a ^ n) = n * w553964 a := by
  induction n with
  | zero => simp [w094607]
  | succ n ih => rw [pow_succ, w309752 (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem w650837 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w875373 (a ^ n) = n * w875373 a := by
  induction n with
  | zero => simp [w291038]
  | succ n ih => rw [pow_succ, w295601 (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem w718088 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : w553964 a = w553964 b) (h2 : w875373 a = w875373 b) : a = b :=
  le_antisymm ((w159508 ha hb).2 (Or.inr ⟨h1, h2.ge⟩)) ((w159508 hb ha).2 (Or.inr ⟨h1.symm, h2.le⟩))
theorem w617052 {a : Γ} (ha : a ≠ 0) (h : a ≤ 1) : w553964 a ≤ 0 := by
  rcases (w159508 ha one_ne_zero).1 h with h | ⟨h, -⟩
  · rw [w094607] at h; exact h.le
  · rw [w094607] at h; exact h.le
theorem w557721 {a : Γ} (ha : a ≠ 0) (h : w553964 a < 0) : a < 1 :=
  lt_of_le_of_ne ((w159508 ha one_ne_zero).2 (Or.inl (by rwa [w094607])))
    fun e => by rw [e, w094607] at h; exact lt_irrefl _ h
theorem w928839 {a : Γ} (ha : a ≠ 0) (h : 0 < w553964 a) : 1 < a :=
  lt_of_le_of_ne ((w159508 one_ne_zero ha).2 (Or.inl (by rwa [w094607])))
    fun e => by rw [← e, w094607] at h; exact lt_irrefl _ h
theorem w337596 {a : Γ} (ha : a ≠ 0) (h1 : w553964 a ≤ 0) (h2 : 0 ≤ w875373 a) : a ≤ 1 := by
  refine (w159508 ha one_ne_zero).2 ?_
  rcases h1.lt_or_eq with h | h
  · exact Or.inl (by rwa [w094607])
  · exact Or.inr ⟨by rw [h, w094607], by rw [w291038]; exact h2⟩
theorem w171314 {a : Γ} (ha : a ≠ 0) (h0 : w553964 a = 0) (h : a ≤ 1) : 0 ≤ w875373 a := by
  rcases (w159508 ha one_ne_zero).1 h with h | ⟨-, h⟩
  · rw [w094607, h0] at h; exact absurd h (lt_irrefl _)
  · rwa [w291038] at h
theorem w972402 {a : Γ} (ha : a ≠ 0) (h0 : w553964 a = 0) (h : w875373 a ≤ 0) : 1 ≤ a :=
  (w159508 one_ne_zero ha).2 (Or.inr ⟨by rw [w094607, h0], by rwa [w291038]⟩)

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem w918631 {t : F} {w : Valuation F Γ} (hw : w ∈ v878938 K t) : w t = 1 := by
  simpa using hw.2 Polynomial.X

def v054334 (S : v895175 2 K F D) (g t : F) (k : ℕ) : ℝ := w553964 (S.w579066 g) - k * max 0 (w553964 (S.w579066 t))
def w751525 (S : v895175 2 K F D) (g t : F) (k : ℕ) (d : S.Dir) : ℤ :=
  w875373 (S.w d g) - k * (if 0 < w553964 (S.w579066 t) then w875373 (S.w d t) else 0)

theorem flat (S : v895175 2 K F D) {t : F} (ht : t ≠ 0) (hns : ¬ (S.w579066 t = 1 ∧ ∀ c : K, ¬ S.w579066 (t - ι c) < 1))
    (h0 : w553964 (S.w579066 t) = 0) (d : S.Dir) : S.w d t = 1 := by
  have e1 : S.w579066 t = 1 := w718088 ((Valuation.ne_zero_iff _).2 ht) one_ne_zero (by rw [h0, w094607])
    (by rw [S.w342915, w291038])
  push_neg at hns
  obtain ⟨c, hc⟩ := hns e1
  have hc1 : S.w579066 (ι c) = 1 := by
    have := S.w579066.map_sub_eq_of_lt_left (x := t) (y := t - ι c) (by rw [e1]; exact hc)
    rwa [sub_sub_cancel, e1] at this
  have c0 : ι c ≠ 0 := fun h => by rw [h, map_zero] at hc1; exact zero_ne_one hc1
  have w110546 : S.w d (ι c) = 1 := w718088 ((Valuation.ne_zero_iff _).2 c0) one_ne_zero
    (by rw [S.size, hc1, w094607]) (by rw [S.const, w291038])
  have := (S.w d).map_add_eq_of_lt_right (x := t - ι c) (y := ι c) (by rw [w110546]; exact w500199 (S := S) d hc)
  rwa [sub_add_cancel, w110546] at this

variable {base : Set F} {w982453 : (F → F) → Set F}

theorem w707886 (C : Complex 2 K F D base w982453) {z z' : C.V} {d : (C.S z).Dir} {d' : (C.S z').Dir}
    (he : C.Edge ⟨z, d⟩ ⟨z', d'⟩) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (w846707 : t ≠ 0)
    (hT : g ∈ w982453 ((C.S z).δ d) ∧ t ∈ w982453 ((C.S z).δ d) ∧ t⁻¹ ∈ w982453 ((C.S z).δ d))
    (w947021 : w553964 ((C.S z).w579066 t) = 0 → ∀ d, w875373 ((C.S z).w d t) = 0) :
    ∃ len : ℝ, 0 < len ∧ v054334 (C.S z') g t k = v054334 (C.S z) g t k - len * w751525 (C.S z) g t k d := by
  obtain ⟨-, len, hlen, hl⟩ := C.edge _ _ he
  have eg := (hl g hT.1).2.1
  have w368920 := (hl t hT.2.1).2.1
  have w070244 := (hl t⁻¹ hT.2.2).2.2
  simp only [] at eg w368920 w070244
  rw [(C.S z').size, (C.S z).size] at eg w368920
  have t0 : ∀ (S : v895175 2 K F D) (d : S.Dir), S.w d t ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 w846707
  refine ⟨len, hlen, ?_⟩
  unfold v054334 w751525
  rcases lt_trichotomy (w553964 ((C.S z).w579066 t)) 0 with h | h | h
  · have h1 : (C.S z).w d t ≤ 1 := (w557721 (t0 _ _) (by rw [(C.S z).size]; exact h)).le
    have h2 := w617052 (t0 _ _) ((hl t hT.2.1).2.2.1 h1)
    rw [(C.S z').size] at h2
    rw [max_eq_left h.le, max_eq_left h2, if_neg (not_lt.2 h.le), eg]; push_cast; ring
  · have h2 : w553964 ((C.S z').w579066 t) = 0 := by rw [w368920, h, w947021 h d]; simp
    rw [h, h2, if_neg (lt_irrefl _), eg]; push_cast;  ring
  · have h1 : (C.S z).w d t⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (w928839 (t0 _ _) (by rw [(C.S z).size]; exact h))).le
    have h2 := w617052 ((Valuation.ne_zero_iff _).2 (inv_ne_zero w846707)) (w070244.1 h1)
    rw [map_inv₀, w012748 (t0 _ _), (C.S z').size] at h2
    rw [max_eq_right h.le, max_eq_right (by linarith), if_pos h, eg, w368920]; push_cast; ring

theorem w653966 (C : Complex 2 K F D base w982453) {z : C.V} {g t : F} (k : ℕ) (hg0 : g ≠ 0) (w846707 : t ≠ 0)
    (hmax : ∀ z', v054334 (C.S z') g t k ≤ v054334 (C.S z) g t k)
    (w947021 : ∀ z : C.V, ¬ w934633 C t z → w553964 ((C.S z).w579066 t) = 0 → ∀ d, w875373 ((C.S z).w d t) = 0)
    (hz : ¬ w934633 C t z) (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ w982453 δ ∧ t ∈ w982453 δ ∧ t⁻¹ ∈ w982453 δ)
    (hgl : g ∈ w176095 K t k) : ∀ d, w751525 (C.S z) g t k d = 0 := by
  have w902116 : ∀ d, (C.S z).w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 hg0
  have w482155 : ∀ d, (C.S z).w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 w846707
  have nonneg : ∀ d, 0 ≤ w751525 (C.S z) g t k d := by
    intro d
    rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, -, hu⟩
    · obtain ⟨len, hlen, e⟩ := w707886 C he k hg0 w846707 (hT _) (w947021 z hz)
      have := hmax z'
      rw [e] at this
      have : (0 : ℝ) ≤ w751525 (C.S z) g t k d := by
        by_contra h; push_neg at h; nlinarith
      exact_mod_cast this
    · have w836701 := (hR' g (hR g hb.1).1).2.2
      have w163234 := (hR' t (hR t hb.2).1).2.2
      have w354858 := (hR' t⁻¹ (hR t hb.2).2).2.2
      rw [map_inv₀, w234412 (w482155 d)] at w354858
      have : w875373 ((C.S z).w d t) = 0 := by omega
      unfold w751525; rw [this]; simp only [mul_zero, ite_self, sub_zero]; exact w836701
    · have hP : w877358 K u := ⟨hu1, hu2⟩
      have w924294 := hgl u hP
      obtain ⟨eg, -⟩ := hu g (hT _).1
      obtain ⟨w368920, w038255⟩ := hu t (hT _).2.1
      obtain ⟨-, hi1⟩ := hu t⁻¹ (hT _).2.2
      have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
      unfold w751525; rw [eg]
      rcases lt_trichotomy (w553964 ((C.S z).w579066 t)) 0 with h | h | h
      · rw [if_neg (not_lt.2 h.le)]
        have := w038255 (w557721 (w482155 d) (by rw [(C.S z).size]; exact h)).le
        rw [max_eq_left this, one_pow] at w924294
        simpa using w171314 (un g hg0) (hu1 g) w924294
      · rw [if_neg (by rw [h]; exact lt_irrefl _)]
        have := w038255 (w337596 (w482155 d) (by rw [(C.S z).size, h]) (by rw [w947021 z hz h d]))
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
  have fg := (C.S z).fin g
  have w785716 := (C.S z).fin t
  have fin : (Function.support fun d => w751525 (C.S z) g t k d).Finite := by
    refine (fg.union w785716).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [w751525, h.1, h.2])
  have sum : ∑ᶠ d, w751525 (C.S z) g t k d = 0 := by
    unfold w751525
    by_cases h : 0 < w553964 ((C.S z).w579066 t)
    · simp only [if_pos h]
      rw [finsum_sub_distrib fg (w785716.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
        ← mul_finsum (fun d => w875373 ((C.S z).w d t)) (k : ℤ), (C.S z).sum g, (C.S z).sum t]; simp
    · simp only [if_neg h, mul_zero, sub_zero]; exact (C.S z).sum g
  intro d
  refine le_antisymm ?_ (nonneg d)
  rw [← sum]; exact single_le_finsum d fin nonneg

theorem w708435 [IsUltrametricDist K] [IsAlgClosed K] (C : Complex 2 K F D base w982453) (core : Core C)
    (hN : ∀ x, v468383 K (C.S x).w579066) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (hD : D t ≠ 0) (h1 : (1 : F) ∈ base)
    (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ w982453 δ ∧ t ∈ w982453 δ ∧ t⁻¹ ∈ w982453 δ) (hgl : g ∈ w176095 K t k)
    (hle : ∀ x, w934633 C t x → w553964 ((C.S x).w579066 g) ≤ 0) : ∀ z, v054334 (C.S z) g t k ≤ 0 := by
  have w846707 : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  have w947021 : ∀ z : C.V, ¬ w934633 C t z → w553964 ((C.S z).w579066 t) = 0 → ∀ d, w875373 ((C.S z).w d t) = 0 :=
    fun z hz h0 d => by
      rw [flat (C.S z) w846707 (fun ⟨a, b⟩ => hz (w324983 _ (hN z) a b)) h0 d, w291038]
  have hV : ∀ x, w934633 C t x → v054334 (C.S x) g t k ≤ 0 := fun x hx => by
    unfold v054334; rw [w918631 hx, w094607, max_self, mul_zero, sub_zero]; exact hle x hx
  haveI := C.finite
  haveI : Nonempty C.V := ⟨C.root⟩
  obtain ⟨z, hz⟩ := Finite.exists_max fun z => v054334 (C.S z) g t k
  suffices v054334 (C.S z) g t k ≤ 0 from fun y => (hz y).trans this
  by_contra hpos
  push_neg at hpos
  obtain ⟨x, hx⟩ := w693345 C core hN h1 hb.2 (fun δ => (hT δ).2.1) hD
  have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) z y →
      v054334 (C.S y) g t k = v054334 (C.S z) g t k := by
    intro y hy
    induction hy with
    | refl => rfl
    | @tail y y' _ w315725 ih =>
      obtain ⟨d, d', he⟩ := w315725
      have ny : ¬ w934633 C t y := fun h => by have := hV y h; linarith
      have hmax : ∀ z', v054334 (C.S z') g t k ≤ v054334 (C.S y) g t k := fun z' => ih ▸ hz z'
      obtain ⟨len, -, e⟩ := w707886 C he k hg0 w846707 (hT _) (w947021 y ny)
      rw [e, w653966 C k hg0 w846707 hmax w947021 ny hb hT hgl d, ih]; simp
  have := key x (w574980 C _ _)
  have := hV x hx
  linarith

end w439130.w208215.w476770

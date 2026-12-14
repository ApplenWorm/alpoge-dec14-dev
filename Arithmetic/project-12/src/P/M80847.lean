import P.M60787

noncomputable section

namespace w439130.w376741

open Classical w439130.w469703 w439130.w057554 IntermediateField

namespace w347808

theorem w627241 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  rw [w553964, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem w127348 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    w875373 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  rw [w875373, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem w309752 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w553964 (x * y) = w553964 x + w553964 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, w627241, w627241, w627241, toAdd_mul]
  rfl

theorem w012748 {x : Γ} (hx : x ≠ 0) : w553964 x⁻¹ = -w553964 x := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, w627241, w627241, toAdd_inv]
  rfl

theorem w982526 {x y : Γ} (hy : y ≠ 0) (h : w553964 x < w553964 y) : x < y := by
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  by_cases hx : x = 0
  · rw [hx]; exact WithZero.zero_lt_coe v
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [w627241, w627241] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, ← toLex_ofLex (Multiplicative.toAdd u),
    ← toLex_ofLex (Multiplicative.toAdd v), Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem w599189 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : w553964 x ≤ w553964 y := by
  have hy : y ≠ 0 := fun e => hx (le_antisymm (e ▸ h) zero_le)
  by_contra c
  exact absurd h (not_le.mpr (w982526 hx (not_le.mp c)))

theorem w313055 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w553964 (max x y) = max (w553964 x) (w553964 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (w599189 hx h)]
  · rw [max_eq_left h, max_eq_left (w599189 hy h)]

theorem v332159 {x y : Γ} : max x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    exact ⟨le_antisymm (h ▸ le_max_left x y) zero_le, le_antisymm (h ▸ le_max_right x y) zero_le⟩
  · rintro ⟨rfl, rfl⟩; exact max_self 0

def w249114 (x y : Γ) : Prop := (x = 0 ↔ y = 0) ∧ w553964 x = w553964 y

theorem w249114.v419109 (x : Γ) : w249114 x x := ⟨Iff.rfl, rfl⟩

theorem w249114.symm {x y : Γ} (h : w249114 x y) : w249114 y x := ⟨h.1.symm, h.2.symm⟩

theorem w249114.trans {x y z : Γ} (h : w249114 x y) (h' : w249114 y z) : w249114 x z :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem w249114.mul {x y x' y' : Γ} (h : w249114 x x') (h' : w249114 y y') : w249114 (x * y) (x' * y') := by
  refine ⟨by simp only [mul_eq_zero, h.1, h'.1], ?_⟩
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, zero_mul, zero_mul]
  by_cases hy : y = 0
  · rw [hy, h'.1.mp hy, mul_zero, mul_zero]
  rw [w309752 hx hy, w309752 (mt h.1.mpr hx) (mt h'.1.mpr hy), h.2, h'.2]

theorem w249114.v308409 {x x' : Γ} (h : w249114 x x') : w249114 x⁻¹ x'⁻¹ := by
  refine ⟨by simp only [inv_eq_zero, h.1], ?_⟩
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, inv_zero]
  rw [w012748 hx, w012748 (mt h.1.mpr hx), h.2]

theorem w249114.v964276 {x y x' y' : Γ} (h : w249114 x x') (h' : w249114 y y') : w249114 (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact h.mul h'.v308409

theorem w249114.pow {x x' : Γ} (h : w249114 x x') (n : ℕ) : w249114 (x ^ n) (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact w249114.v419109 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem w249114.max {x y x' y' : Γ} (h : w249114 x x') (h' : w249114 y y') : w249114 (max x y) (max x' y') := by
  refine ⟨?_, ?_⟩
  · rw [v332159, v332159, h.1, h'.1]
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, max_eq_right zero_le, max_eq_right zero_le]; exact h'.2
  by_cases hy : y = 0
  · rw [hy, h'.1.mp hy, max_eq_left zero_le, max_eq_left zero_le]; exact h.2
  rw [w313055 hx hy, w313055 (mt h.1.mpr hx) (mt h'.1.mpr hy), h.2, h'.2]

theorem w249114.v479243 {ι : Type*} (s : Finset ι) {f g : ι → Γ} (h : ∀ i ∈ s, w249114 (f i) (g i)) :
    w249114 (s.sup f) (s.sup g) := by
  induction s using Finset.cons_induction with
  | empty => exact w249114.v419109 _
  | cons i s hi ih =>
    rw [Finset.sup_cons, Finset.sup_cons]
    exact (h i (Finset.mem_cons_self i s)).max (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem w503359 {x y c : Γ} (h : w249114 x y) : w553964 (max x c) = w553964 (max y c) := by
  have := (h.max (w249114.v419109 c)).2
  exact this

theorem w171405 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (g : F) : w249114 (S.w d g) (S.w579066 g) :=
  ⟨by simp only [map_eq_zero], S.size d g⟩

theorem w214285 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : w553964 x = w553964 y) (h2 : w875373 x = w875373 y) :
    x = y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [w627241, w627241] at h1
  rw [w127348, w127348, neg_inj] at h2
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem w263880 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) : S.w d 2 = S.w579066 2 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  refine w214285 (by simp [h2]) (by simp [h2]) (S.size d 2) ?_
  rw [S.w342915]
  have := S.const d 2
  rwa [map_ofNat] at this

end w347808

namespace w347808

theorem w295601 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w875373 (x * y) = w875373 x + w875373 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, w127348, w127348, w127348, toAdd_mul]
  show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd v)).2) = _
  ring

theorem w234412 {x : Γ} (hx : x ≠ 0) : w875373 x⁻¹ = -w875373 x := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, w127348, w127348, toAdd_inv]
  rfl

theorem w425041 {x y : Γ} (hx : x ≠ 0) (h0x : w875373 x = 0) (w285138 : w875373 y = 0) (h : x < y) :
    w553964 x < w553964 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rcases lt_or_eq_of_le (w599189 hx h.le) with h' | h'
  · exact h'
  · exact absurd (w214285 hx hy h' (h0x.trans w285138.symm)) h.ne

theorem w977517 {x y x' y' : Γ} (hx : w249114 x x') (hy : w249114 y y') (hy0 : y ≠ 0)
    (h : w553964 x < w553964 y) : x' < y' :=
  w982526 (mt hy.1.mpr hy0) (hx.2 ▸ hy.2 ▸ h)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  {w w' : Valuation F Γ} (hw : ∀ g, w249114 (w g) (w' g)) (δ : F → F) (a : Fin 4 → F)
include hw

theorem w031903 : w249114 (n746359 w a) (n746359 w' a) := w249114.v479243 _ fun i _ => hw (a i)

theorem w515370 : w249114 (f670928 D w a) (f670928 D w' a) :=
  (w249114.v479243 _ fun _ _ => hw _).v964276 ((w031903 hw a).pow 2)

theorem w779996 : w249114 (o153732 D w a) (o153732 D w' a) :=
  ((hw _).max (hw _)).v964276 ((w031903 hw a).pow 2)

theorem w907321 : w249114 (v081207 w a) (v081207 w' a) := by
  unfold v081207
  refine w249114.v964276 ?_ (w031903 hw a)
  have h1 := (hw (a 0)).max (hw (a 1))
  have h2 := (hw (a 2)).max (hw (a 3))
  refine ⟨?_, ?_⟩
  · rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h
    · rw [min_eq_left h]
      constructor
      · intro e; rw [h1.1.mp e]; exact min_eq_left zero_le
      · intro e
        rcases min_choice (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with m | m
        · rw [m] at e; exact h1.1.mpr e
        · rw [m] at e; exact le_antisymm (h.trans (le_of_eq (h2.1.mpr e))) zero_le
    · rw [min_eq_right h]
      constructor
      · intro e; rw [h2.1.mp e]; exact min_eq_right zero_le
      · intro e
        rcases min_choice (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with m | m
        · rw [m] at e; exact le_antisymm (h.trans (le_of_eq (h1.1.mpr e))) zero_le
        · rw [m] at e; exact h2.1.mpr e
  · by_cases e1 : max (w (a 0)) (w (a 1)) = 0
    · have w791086 := h1.1.mp e1
      rw [e1, w791086, min_eq_left zero_le, min_eq_left zero_le]
    by_cases e2 : max (w (a 2)) (w (a 3)) = 0
    · have w376330 := h2.1.mp e2
      rw [e2, w376330, min_eq_right zero_le, min_eq_right zero_le]
    have n1 := mt h1.1.mpr e1
    have w570428 := mt h2.1.mpr e2
    rcases lt_trichotomy (w553964 (max (w (a 0)) (w (a 1)))) (w553964 (max (w (a 2)) (w (a 3)))) with
      l | l | l
    · rw [min_eq_left (w982526 e2 l).le,
        min_eq_left (w977517 h1 h2 e2 l).le, h1.2]
    · rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h <;>
      rcases le_total (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with h' | h' <;>
      simp only [min_eq_left, min_eq_right, h, h'] <;> linarith [h1.2, h2.2]
    · rw [min_eq_right (w982526 e1 l).le,
        min_eq_right (w977517 h2 h1 e1 l).le, h2.2]

theorem w944429 : w249114 (e721402 w a) (e721402 w' a) := ((hw _).max (hw _)).v964276 (w031903 hw a)

theorem w459457 : w249114 (o097893 w a) (o097893 w' a) := (hw _).v964276 ((w031903 hw a).pow 8)

theorem w309474 : w249114 (w153357 D w a) (w153357 D w' a) := (hw _).v964276 ((w031903 hw a).pow 2)

theorem w950245 (k : Fin 4) : w249114 (w544947 D w δ a k) (w544947 D w' δ a k) :=
  (hw _).v964276 ((w031903 hw a).pow 3)

theorem w231141 : w249114 (w874362 D w δ a) (w874362 D w' δ a) := w249114.v479243 _ fun k _ => w950245 D hw δ a k

theorem w885683 : w249114 (p531163 D w a) (p531163 D w' a) :=
  (((w515370 D hw a).pow 4).mul ((w459457 hw a).pow 2)).v964276
    (((w944429 hw a).pow 4).mul ((w459457 hw a).max ((hw 4).mul ((w944429 hw a).pow 8))))

end
end w347808

namespace w347808

def w262278 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : Prop :=
  w211410 D w δ b ≤ (w 2 * (e721402 w b * f670928 D w b) ^ 2) ^ 2

theorem w049026 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    w359541 D w δ b = if w262278 D w δ b then o153732 D w b * f670928 D w b else w130820 D w δ b := by
  unfold w359541; exact if_congr Iff.rfl rfl rfl

theorem w240262 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) : v157470 a ζ (0, false) = a := by
  simp [v157470, v992182, w002935]

theorem w306556 {F : Type} [Field F] (b : Fin 4 → F) (i : Fin 4) :
    w023256 b i = b ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) := by
  fin_cases i <;> rfl

theorem w510973 (i : Fin 4) :
    (![2, 3, 0, 1] : Fin 4 → Fin 4) ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) = i := by
  fin_cases i <;> rfl

theorem w935051 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w (w023256 b) = n746359 w b := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    simp only [w306556]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w (w023256 b i))
      (Finset.mem_univ ((![2, 3, 0, 1] : Fin 4 → Fin 4) i))
    simp only [w306556, w510973] at this
    exact this

theorem w004828 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j : Fin 4) :
    v132842 D (w023256 b) i j =
      v132842 D b ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) ((![2, 3, 0, 1] : Fin 4 → Fin 4) j) := by
  simp only [v132842, w306556]

theorem w347771 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : f670928 D w (w023256 b) = f670928 D w b := by
  unfold f670928
  rw [w935051]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    simp only [w004828]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
      (Finset.mem_univ (((![2, 3, 0, 1] : Fin 4 → Fin 4) q.1), (![2, 3, 0, 1] : Fin 4 → Fin 4) q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D (w023256 b) q.1 q.2))
      (Finset.mem_univ (((![2, 3, 0, 1] : Fin 4 → Fin 4) q.1), (![2, 3, 0, 1] : Fin 4 → Fin 4) q.2))
    simp only [w004828, w510973] at this
    exact this

theorem w390347 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : o153732 D w (w023256 b) = o153732 D w b := by
  unfold o153732
  rw [w935051, show v132842 D (w023256 b) 0 1 = v132842 D b 2 3 from rfl,
    show v132842 D (w023256 b) 2 3 = v132842 D b 0 1 from rfl, max_comm]

theorem w235316 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    o153732 D w (v992182 s b) * f670928 D w (v992182 s b) = o153732 D w b * f670928 D w b := by
  cases s
  · rfl
  · show o153732 D w (w023256 b) * f670928 D w (w023256 b) = _
    rw [w390347, w347771]

theorem w144864 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (a : Fin 4 → F) (ζ : F) (d : S.Dir) (i : Fin 3) (s s0 : Bool) :
    w249114 (o153732 D (S.w d) (v157470 a ζ (i, s)) * f670928 D (S.w d) (v157470 a ζ (i, s)))
      (o153732 D S.w579066 (v157470 a ζ (i, s0)) * f670928 D S.w579066 (v157470 a ζ (i, s0))) := by
  unfold v157470
  rw [w235316, w235316]
  exact (w779996 D (w171405 S d) _).mul (w515370 D (w171405 S d) _)

theorem w249075 {F : Type} [Field F] (k : Fin 4) (b : Fin 4 → F) :
    w021641 k (w023256 b) = w021641 (k + 2) b := by
  fin_cases k <;> ext j <;> fin_cases j <;> rfl

theorem w200310 {F : Type} [Field F] (k : Fin 4) (b : Fin 4 → F) :
    w021641 k b = w021641 (k + 2) (w023256 b) := by
  fin_cases k <;> ext j <;> fin_cases j <;> rfl

theorem w370056 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    w130820 D w δ (v157470 a ζ (i, s)) = w130820 D w δ (v157470 a ζ (i, false)) := by
  cases s
  · rfl
  · show Finset.univ.sup (fun k => w743370 D w δ (w021641 k (v992182 true (w002935 ζ i a)))) =
      Finset.univ.sup (fun k => w743370 D w δ (w021641 k (v992182 false (w002935 ζ i a))))
    simp only [v992182, ite_true, Bool.false_eq_true, ite_false]
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      rw [w249075]
      exact Finset.le_sup (f := fun k => w743370 D w δ (w021641 k (w002935 ζ i a))) (Finset.mem_univ _)
    · refine Finset.sup_le fun k _ => ?_
      rw [w200310]
      exact Finset.le_sup (f := fun k => w743370 D w δ (w021641 k (w023256 (w002935 ζ i a))))
        (Finset.mem_univ _)

theorem w900698 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have w376869 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h | h | h
  · exact absurd w376869 (pow_lt_one₀ zero_le h (by norm_num)).ne
  · exact h
  · exact absurd w376869 (one_lt_pow₀ h (by norm_num)).ne'

theorem w050812 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (q : Fin 3 × Bool) (i : Fin 4) : w (v157470 a ζ q i) ≤ n746359 w a := by
  have hle : ∀ j, w (a j) ≤ n746359 w a := fun j =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ j)
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s <;> fin_cases i <;> simp [v157470, v992182, w002935, w023256, hζ, hle]

theorem w148210 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (w713276 : ∀ i, a i ≠ 0) (q : Fin 3 × Bool) (h : e721402 w (v157470 a ζ q) < 1) :
    w (v157470 a ζ q 0) < n746359 w a ∧ w (v157470 a ζ q 1) < n746359 w a := by
  have hb : n746359 w (v157470 a ζ q) ≤ n746359 w a := Finset.sup_le fun i _ => w050812 w a ζ hζ q i
  have hM : 0 < n746359 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (w713276 0))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  have h0 : w (v157470 a ζ q 0) ≤ n746359 w (v157470 a ζ q) :=
    Finset.le_sup (f := fun i => w (v157470 a ζ q i)) (Finset.mem_univ 0)
  have h1 : w (v157470 a ζ q 1) ≤ n746359 w (v157470 a ζ q) :=
    Finset.le_sup (f := fun i => w (v157470 a ζ q i)) (Finset.mem_univ 1)
  by_cases hz : n746359 w (v157470 a ζ q) = 0
  · rw [hz] at h0 h1
    exact ⟨lt_of_le_of_lt h0 hM, lt_of_le_of_lt h1 hM⟩
  have hp : 0 < n746359 w (v157470 a ζ q) := lt_of_le_of_ne zero_le (Ne.symm hz)
  have hm := (div_lt_one₀ hp).mp h
  exact ⟨lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hm) hb,
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hm) hb⟩

theorem w785464 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {M : Γ} (h : w x < M) :
    w (x ^ 8) < M ^ 8 := by
  rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem w031509 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hs : w897359 D a) (k : Fin 4)
    (h : ∀ j, j ≠ k → w (a j) < n746359 w a) : False := by
  obtain ⟨w450000, -, w532320⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have w037248 : w (a w450000) = n746359 w a := w532320.symm
  have hk : w450000 = k := by
    by_contra c; exact absurd w037248 (h w450000 c).ne
  subst hk
  have e := hs.eq
  have key : w (a w450000 ^ 8) < n746359 w a ^ 8 := by
    fin_cases w450000 <;> dsimp only at h ⊢ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at h ⊢
    · have : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (w785464 w (h 1 (by decide)))
        (w785464 w (h 2 (by decide)))) (w785464           w (h 3 (by decide)))
    · have : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (w785464 w (h 0 (by decide)))
        (w785464 w (h 3 (by decide)))) (w785464           w (h 2 (by decide)))
    · have : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (w785464 w (h 0 (by decide)))
        (w785464 w (h 3 (by decide)))) (w785464           w (h 1 (by decide)))
    · have : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (w785464 w (h 1 (by decide)))
        (w785464 w (h 2 (by decide)))) (w785464           w (h 0 (by decide)))
  rw [map_pow] at key
  rw [w037248] at key
  exact lt_irrefl _ key

theorem w088922 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : w897359 D a)
    (q q' : Fin 3 × Bool) (h : e721402 w (v157470 a ζ q) < 1) (h' : e721402 w (v157470 a ζ q') < 1) : q = q' := by
  have hw := w900698 w ζ hζ
  obtain ⟨h0, h1⟩ := w148210 w a ζ hw hs.ne q h
  obtain ⟨w918091, w860464⟩ := w148210 w a ζ hw hs.ne q' h'
  clear h h'
  obtain ⟨k, s⟩ := q
  obtain ⟨k', s'⟩ := q'
  fin_cases k <;> cases s <;> fin_cases k' <;> cases s' <;>
    simp [v157470, v992182, w002935, w023256, hw] at h0 h1 w918091 w860464 <;>
    try rfl
  all_goals first
    | (exfalso; refine w031509 w a hs 0 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)
    | (exfalso; refine w031509 w a hs 1 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)
    | (exfalso; refine w031509 w a hs 2 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)
    | (exfalso; refine w031509 w a hs 3 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)

theorem w195163 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (b : Fin 4 → F) : w875373 (n746359 S.w579066 b) = 0 := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.w579066 (b i))
  show w875373 (Finset.univ.sup fun i => S.w579066 (b i)) = 0
  rw [hi]
  exact S.w342915 _

theorem w984340 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (b : Fin 4 → F) (h0 : e721402 S.w579066 b ≠ 0) : w875373 (e721402 S.w579066 b) = 0 := by
  have hN : n746359 S.w579066 b ≠ 0 := by
    intro e; apply h0; unfold e721402; rw [e, div_zero]
  have hM : max (S.w579066 (b 0)) (S.w579066 (b 1)) ≠ 0 := by
    intro e; apply h0; unfold e721402; rw [e, zero_div]
  have w059133 : w875373 (max (S.w579066 (b 0)) (S.w579066 (b 1))) = 0 := by
    rcases max_choice (S.w579066 (b 0)) (S.w579066 (b 1)) with e | e <;> rw [e] <;> exact S.w342915 _
  unfold e721402
  rw [div_eq_mul_inv, w295601 hM (inv_ne_zero hN), w234412 hN, w059133, w195163 S b]
  simp

theorem w502708 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (b : Fin 4 → F) (h : e721402 S.w579066 b < 1) : e721402 (S.w d) b < 1 := by
  have hs : w249114 (e721402 (S.w d) b) (e721402 S.w579066 b) := w944429 (fun g => w171405 S d g) b
  by_cases h0 : e721402 S.w579066 b = 0
  · rw [hs.1.mpr h0]; exact zero_lt_one
  have h1 : w875373 (1 : Γ) = 0 := by simpa using S.w342915 1
  have hl := w425041 h0 (w984340 S b h0) h1 h
  exact w977517 hs.symm (w249114.v419109 1) one_ne_zero hl

theorem w990055 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y e : Fin 4 → F) (φ : F) (k : Fin 4) :
    v015178 D a (fun i => y i + φ * D (a i) + e i) k = v015178 D a y k + v015178 D a e k := by
  simp only [v015178, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem w335821 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a e : Fin 4 → F) (k : Fin 4) :
    v015178 D a e k = e (k.succAbove 2) * v132842 D a (k.succAbove 0) (k.succAbove 1) -
      e (k.succAbove 1) * v132842 D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 0) * v132842 D a (k.succAbove 1) (k.succAbove 2) := by
  simp only [v015178, v132842, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem w456957 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a e : Fin 4 → F) (c : Γ) (k : Fin 4)
    (he : ∀ i, w (e i) ≤ c * w (a i)) :
    w (v015178 D a e k) ≤
      c * n746359 w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2) := by
  rw [w335821]
  have hM : ∀ i s t, w (e i * v132842 D a s t) ≤
      c * n746359 w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2) := by
    intro i s t
    rw [map_mul]
    exact mul_le_mul' ((he i).trans (mul_le_mul_right
      (Finset.le_sup (f := fun j => w (a j)) (Finset.mem_univ i)) c))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2)) (Finset.mem_univ (s, t)))
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hM _ _ _) (hM _ _ _)) (hM _ _ _)

theorem w975373 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (b : Fin 4 → F) (k : Fin 4) :
    S.w579066 (m768693 D (S.δ d) b k - m768693 D S.δ0 b k) ≤ S.w579066 8 * (f670928 D S.w579066 b * n746359 S.w579066 b ^ 3) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ i, S.w579066 (S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) ≤ S.w579066 2 * S.w579066 (b i) := by
    intro i
    have := hφ (b i)
    rwa [Nat.cast_ofNat] at this
  have hcol : (S.δ d ∘ b) = fun i => (S.δ0 ∘ b) i + φ * D (b i) +
      (S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) := by
    funext i; simp only [Function.comp]; ring
  have hdiff : m768693 D (S.δ d) b k - m768693 D S.δ0 b k =
      4 * v015178 D b (fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) k := by
    unfold m768693; rw [hcol, w990055]; ring
  have w700477 := w456957 D S.w579066 b (fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i))
    (S.w579066 2) k hφ'
  have w376869 : S.w579066 8 = S.w579066 4 * S.w579066 2 := by rw [← map_mul]; norm_num
  rw [hdiff, map_mul, w376869, mul_assoc]
  refine mul_le_mul_right (w700477.trans ?_) _
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  by_cases h0 : n746359 S.w579066 b = 0
  · simp [h0]
  · apply le_of_eq
    unfold f670928
    rw [show n746359 S.w579066 b ^ 3 = n746359 S.w579066 b ^ 2 * n746359 S.w579066 b from pow_succ _ 2, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 h0), mul_comm]

theorem w691333 {ι : Type*} (s : Finset ι) (f g : ι → Γ) {c : Γ} (hc : c ≠ 0)
    (h : ∀ i ∈ s, w553964 (max (f i) c) = w553964 (max (g i) c)) :
    w553964 (max (s.sup f) c) = w553964 (max (s.sup g) c) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i s hi ih =>
    rw [Finset.sup_cons, Finset.sup_cons]
    have e : ∀ x y : Γ, max (x ⊔ y) c = max (max x c) (max y c) := fun x y =>
      sup_sup_distrib_right x y c
    have n : ∀ x : Γ, max x c ≠ 0 := fun x m => hc (v332159.mp m).2
    rw [e, e, w313055 (n _) (n _), w313055 (n _) (n _), h i (Finset.mem_cons_self i s),
      ih fun j hj => h j (Finset.mem_cons_of_mem hj)]

theorem w618796 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (δ δ' : F → F) (b : Fin 4 → F) {c : Γ} (hc : c ≠ 0)
    (h : ∀ k, w553964 (max (w743370 D w δ (w021641 k b)) c) = w553964 (max (w743370 D w' δ' (w021641 k b)) c)) :
    w553964 (max (w130820 D w δ b) c) = w553964 (max (w130820 D w' δ' b) c) :=
  w691333 _ _ _ hc fun k _ => h k

theorem w261384 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (c : Fin 4 → F) : w875373 (n746359 S.w579066 c) = 0 := by
  obtain ⟨j, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => S.w579066 (c i)
  unfold n746359; rw [e]; exact S.w342915 _

theorem w776905 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F) (i : Fin 4)
    (h : S.w d (c i) = n746359 (S.w d) c) : S.w579066 (c i) = n746359 S.w579066 c := by
  have hs := w031903 (w171405 S d) c
  by_cases h0 : c i = 0
  · have e : n746359 (S.w d) c = 0 := by rw [← h, h0, map_zero]
    rw [h0, map_zero, hs.1.mp e]
  have n0 : S.w579066 (c i) ≠ 0 := (map_ne_zero _).mpr h0
  have w371131 : n746359 S.w579066 c ≠ 0 := fun e =>
    n0 (le_antisymm (e ▸ Finset.le_sup (f := fun j => S.w579066 (c j)) (Finset.mem_univ i)) zero_le)
  refine w214285 n0 w371131 ?_ ?_
  · rw [← S.size d, h]; exact hs.2
  · rw [S.w342915, w261384]

theorem w760384 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (r c : Γ)
    (h : r * v (x - y) ≤ c) : max (r * v x) c = max (r * v y) c := by
  have key : ∀ x y : F, r * v (x - y) ≤ c → max (r * v x) c ≤ max (r * v y) c := by
    intro x y h
    refine max_le ?_ (le_max_right _ _)
    have w573381 : v x ≤ max (v y) (v (x - y)) := by
      have e : x = y + (x - y) := by ring
      calc v x = v (y + (x - y)) := by rw [← e]
        _ ≤ max (v y) (v (x - y)) := v.map_add _ _
    rcases le_total (v y) (v (x - y)) with m | m
    · rw [max_eq_right m] at w573381
      exact (mul_le_mul_right w573381 r).trans (h.trans (le_max_right _ _))
    · rw [max_eq_left m] at w573381
      exact (mul_le_mul_right w573381 r).trans (le_max_left _ _)
  refine le_antisymm (key x y h) (key y x ?_)
  rwa [← Valuation.map_neg, neg_sub]

theorem w186622 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (r c : Γ)
    (h : v (x - y) < v y) : max (r * v x) c = max (r * v y) c := by
  rw [Valuation.map_eq_of_sub_lt v h]

theorem w810870 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ) (w452804 w425015 : F)
    (h : n746359 S.w579066 c * S.w579066 (w452804 - w425015) ≤ x0) :
    w553964 (max (n746359 (S.w d) c * S.w d w452804) x0) = w553964 (max (n746359 S.w579066 c * S.w579066 w425015) x0) := by
  rw [w503359 ((w031903 (w171405 S d) c).mul (w171405 S d w452804)),
    w760384 S.w579066 w452804 w425015 _ x0 h]

theorem w267073 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (t0 : S.w d (c 0) = n746359 (S.w d) c ↔ S.w579066 (c 0) = n746359 S.w579066 c)
    (t2 : S.w d (c 2) = n746359 (S.w d) c ↔ S.w579066 (c 2) = n746359 S.w579066 c)
    (hA : S.w579066 (c 0) = n746359 S.w579066 c → n746359 S.w579066 c * S.w579066 (w104755 D (S.δ d) c - w104755 D S.δ0 c) ≤ x0)
    (hB : S.w579066 (c 2) = n746359 S.w579066 c →
      n746359 S.w579066 c * S.w579066 (w409785 D (S.δ d) c - w409785 D S.δ0 c) ≤ x0)
    (hB' : S.w579066 (c 0) ≠ n746359 S.w579066 c → S.w579066 (c 2) ≠ n746359 S.w579066 c →
      n746359 S.w579066 c * S.w579066 (w409785 D (S.δ d) ![c 0, c 2, c 1, c 3] -
      w409785 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) :
    w553964 (max (w743370 D (S.w d) (S.δ d) c) x0) = w553964 (max (w743370 D S.w579066 S.δ0 c) x0) := by
  unfold w743370
  by_cases e0 : S.w579066 (c 0) = n746359 S.w579066 c
  · rw [if_pos e0, if_pos (t0.mpr e0)]; exact w810870 S d c x0 _ _ (hA e0)
  rw [if_neg e0, if_neg (mt t0.mp e0)]
  by_cases e2 : S.w579066 (c 2) = n746359 S.w579066 c
  · rw [if_pos e2, if_pos (t2.mpr e2)]; exact w810870 S d c x0 _ _ (hB e2)
  rw [if_neg e2, if_neg (mt t2.mp e2)]
  exact w810870 S d c x0 _ _ (hB' e0 e2)

theorem w475487 (x y n : Γ) : max (x * n) (y * n) = max x y * n := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_left h n)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_left h n)]

theorem w439136 {F : Type} [Field F] (x y : F) :
    x ^ 2 - y ^ 2 = (x - y) * ((x - y) + 2 * y) := by ring

theorem w659437 {F : Type} [Field F] (v : Valuation F Γ) (u m : F) (E M n : Γ)
    (hu : v u ≤ E * n ^ 3) (hm : v m = M * n ^ 3) :
    v (u * (u + 2 * m)) ≤ E * max E (v 2 * M) * (n ^ 3 * n ^ 3) := by
  have h2 : v (u + 2 * m) ≤ max E (v 2 * M) * n ^ 3 := by
    refine (v.map_add _ _).trans ?_
    rw [map_mul, hm, ← w475487, ← mul_assoc]
    exact max_le_max hu le_rfl
  rw [map_mul]
  calc v u * v (u + 2 * m) ≤ (E * n ^ 3) * (max E (v 2 * M) * n ^ 3) :=
        mul_le_mul' hu h2
    _ = E * max E (v 2 * M) * (n ^ 3 * n ^ 3) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]

theorem w631658 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F) (h0 : S.w579066 (c 0) = n746359 S.w579066 c) :
    n746359 S.w579066 c * S.w579066 (w104755 D (S.δ d) c - w104755 D S.δ0 c) ≤
      S.w579066 8 * f670928 D S.w579066 c * max (S.w579066 8 * f670928 D S.w579066 c) (S.w579066 2 * w544947 D S.w579066 S.δ0 c 0) := by
  by_cases hn : n746359 S.w579066 c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : w104755 D (S.δ d) c - w104755 D S.δ0 c =
      (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) *
        ((m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) + 2 * m768693 D S.δ0 c 0) / c 0 ^ 7 := by
    unfold w104755; rw [← w439136]; ring
  have hm : S.w579066 (m768693 D S.δ0 c 0) = w544947 D S.w579066 S.δ0 c 0 * n746359 S.w579066 c ^ 3 := by
    unfold w544947; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hu : S.w579066 (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) ≤
      S.w579066 8 * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3 := by
    rw [mul_assoc]; exact w975373 S d c 0
  have hp := w659437 S.w579066 _ _ _ _ _ hu hm
  rw [e, map_div₀, map_pow, h0]
  have hpos : (0 : Γ) < n746359 S.w579066 c ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  calc n746359 S.w579066 c * (S.w579066 ((m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) *
        ((m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) + 2 * m768693 D S.δ0 c 0)) / n746359 S.w579066 c ^ 7)
      ≤ n746359 S.w579066 c * (S.w579066 8 * f670928 D S.w579066 c *
          max (S.w579066 8 * f670928 D S.w579066 c) (S.w579066 2 * w544947 D S.w579066 S.δ0 c 0) *
          (n746359 S.w579066 c ^ 3 * n746359 S.w579066 c ^ 3) / n746359 S.w579066 c ^ 7) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right hp (le_of_lt hpos)
    _ = _ := by
        have w586233 : n746359 S.w579066 c ^ 7 = n746359 S.w579066 c * (n746359 S.w579066 c ^ 3 * n746359 S.w579066 c ^ 3) := by
          rw [← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), w586233]
        ac_rfl

theorem w629115 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F) (h2 : S.w579066 (c 2) = n746359 S.w579066 c) :
    n746359 S.w579066 c * S.w579066 (w409785 D (S.δ d) c - w409785 D S.δ0 c) ≤
      S.w579066 8 * f670928 D S.w579066 c * max (S.w579066 8 * f670928 D S.w579066 c) (S.w579066 2 * w544947 D S.w579066 S.δ0 c 2) := by
  by_cases hn : n746359 S.w579066 c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : w409785 D (S.δ d) c - w409785 D S.δ0 c = c 0 ^ 7 *
      ((m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) *
        ((m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) + 2 * m768693 D S.δ0 c 2)) / c 2 ^ 14 := by
    unfold w409785; rw [← w439136]; ring
  have hm : S.w579066 (m768693 D S.δ0 c 2) = w544947 D S.w579066 S.δ0 c 2 * n746359 S.w579066 c ^ 3 := by
    unfold w544947; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hu : S.w579066 (m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) ≤
      S.w579066 8 * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3 := by
    rw [mul_assoc]; exact w975373 S d c 2
  have hp := w659437 S.w579066 _ _ _ _ _ hu hm
  have h0 : S.w579066 (c 0) ≤ n746359 S.w579066 c :=
    Finset.le_sup (f := fun j => S.w579066 (c j)) (Finset.mem_univ 0)
  rw [e, map_div₀, map_mul, map_pow, map_pow, h2]
  have hpos : (0 : Γ) < n746359 S.w579066 c ^ 14 := pow_pos (zero_lt_iff.mpr hn) 14
  calc n746359 S.w579066 c * (S.w579066 (c 0) ^ 7 * S.w579066 ((m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) *
        ((m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) + 2 * m768693 D S.δ0 c 2)) / n746359 S.w579066 c ^ 14)
      ≤ n746359 S.w579066 c * (n746359 S.w579066 c ^ 7 * (S.w579066 8 * f670928 D S.w579066 c *
          max (S.w579066 8 * f670928 D S.w579066 c) (S.w579066 2 * w544947 D S.w579066 S.δ0 c 2) *
          (n746359 S.w579066 c ^ 3 * n746359 S.w579066 c ^ 3)) / n746359 S.w579066 c ^ 14) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right (mul_le_mul' (pow_le_pow_left₀ zero_le h0 7) hp)
          (le_of_lt hpos)
    _ = _ := by
        have w155865 : n746359 S.w579066 c ^ 14 =
            n746359 S.w579066 c * (n746359 S.w579066 c ^ 7 * (n746359 S.w579066 c ^ 3 * n746359 S.w579066 c ^ 3)) := by
          rw [← pow_add, ← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), w155865]
        ac_rfl

theorem w105347 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
  simp [Fin.univ_succ, Finset.sup_insert]


theorem w871702 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    n746359 w (w021641 k c) = n746359 w c := by
  fin_cases k <;> simp [w021641, w023256, n746359, w105347] <;> ac_rfl


theorem w469293 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) (hk : w (a k) = n746359 w a) :
    ∃ j, j ≠ k ∧ w (a j) = n746359 w a := by
  by_contra hc
  push Not at hc
  have lt : ∀ j, j ≠ k → w (a j ^ 8) < n746359 w a ^ 8 := fun j hj => by
    rw [map_pow]
    exact pow_lt_pow_left₀ (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (a i))
      (Finset.mem_univ j)) (hc j hj)) zero_le (by norm_num)
  have top : w (a k ^ 8) = n746359 w a ^ 8 := by rw [map_pow, hk]
  have key : ∀ x y t : F, w x < n746359 w a ^ 8 → w y < n746359 w a ^ 8 → w t < n746359 w a ^ 8 →
      w (x + y - t) < n746359 w a ^ 8 := fun x y t hx hy ht =>
    (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt hx hy)) ht)
  have w886431 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases w886431 with rfl | rfl | rfl | rfl
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 3 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 2 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 1 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 0 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this


theorem w016318 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k l : Fin 4) (w794563 : k ≠ l)
    (hs : ∀ m, m ≠ k → m ≠ l → w (a m) < n746359 w a) :
    w (a k) = n746359 w a ∧ w (a l) = n746359 w a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have ht' : w (a t) = n746359 w a := ht.symm
  obtain ⟨t', htt', ht''⟩ := w469293 w a heq t ht'
  have mem : ∀ m, w (a m) = n746359 w a → m = k ∨ m = l := fun m hm => by
    by_contra hc
    push Not at hc
    exact (hs m hc.1 hc.2).ne hm
  rcases mem t ht' with rfl | rfl <;> rcases mem t' ht'' with rfl | rfl
  · exact absurd rfl htt'
  · exact ⟨ht', ht''⟩
  · exact ⟨ht'', ht'⟩
  · exact absurd rfl htt'


theorem w869117 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (h : e721402 w b < 1) : w (b 0) < n746359 w b ∧ w (b 1) < n746359 w b := by
  have h0 : 0 < n746359 w b := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  rw [e721402, div_lt_one₀ h0] at h
  exact max_lt_iff.mp h


theorem w667485 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hb : c 0 ≠ 0) (h : e721402 S.w579066 c < 1)
    (j : Fin 4) : S.w d (c j) = n746359 (S.w d) c ↔ S.w579066 (c j) = n746359 S.w579066 c := by
  have cls : ∀ v : Valuation F Γ, e721402 v c < 1 →
      v (c 0) < n746359 v c ∧ v (c 1) < n746359 v c ∧ v (c 2) = n746359 v c ∧ v (c 3) = n746359 v c := by
    intro v w573381
    obtain ⟨w702372, l1⟩ := w869117 v c hb w573381
    obtain ⟨e2, w694113⟩ := w016318 v c heq 2 3 (by decide) fun m h2 h3 => by
      fin_cases m
      · exact w702372
      · exact l1
      · exact absurd rfl h2
      · exact absurd rfl h3
    exact ⟨w702372, l1, e2, w694113⟩
  obtain ⟨a0, a1, a2, a3⟩ := cls _ (w502708 S d c h)
  obtain ⟨w277002, w747348, w583709, w462446⟩ := cls _ h
  fin_cases j
  · exact ⟨fun e => absurd e a0.ne, fun e => absurd e w277002.ne⟩
  · exact ⟨fun e => absurd e a1.ne, fun e => absurd e w747348.ne⟩
  · exact ⟨fun _ => w583709, fun _ => a2⟩
  · exact ⟨fun _ => w462446, fun _ => a3⟩

theorem w908367 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hb : c 0 ≠ 0) (h : e721402 S.w579066 c < 1)
    (k i : Fin 4) :
    S.w d (w021641 k c i) = n746359 (S.w d) (w021641 k c) ↔ S.w579066 (w021641 k c i) = n746359 S.w579066 (w021641 k c) := by
  rw [w871702, w871702]
  have key := w667485 S d c heq hb h
  fin_cases k <;> fin_cases i <;>
    first | exact key 0 | exact key 1 | exact key 2 | exact key 3

theorem w248657 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y e : Fin 4 → F) (φ : F) (k : Fin 4) :
    v015178 D a (fun i => y i + φ * D (a i) + e i) k = v015178 D a y k + v015178 D a e k := by
  simp only [v015178, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem w738473 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a e : Fin 4 → F) (k : Fin 4) :
    v015178 D a e k = e (k.succAbove 2) * v132842 D a (k.succAbove 0) (k.succAbove 1) -
      e (k.succAbove 1) * v132842 D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 0) * v132842 D a (k.succAbove 1) (k.succAbove 2) := by
  simp only [v015178, v132842, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem w307399 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (b : Fin 4 → F) (k : Fin 4) :
    S.w579066 (m768693 D (S.δ d) b k - m768693 D S.δ0 b k) ≤ S.w579066 8 * max (max
      (S.w579066 (b (k.succAbove 2)) * S.w579066 (v132842 D b (k.succAbove 0) (k.succAbove 1)))
      (S.w579066 (b (k.succAbove 1)) * S.w579066 (v132842 D b (k.succAbove 0) (k.succAbove 2))))
      (S.w579066 (b (k.succAbove 0)) * S.w579066 (v132842 D b (k.succAbove 1) (k.succAbove 2))) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  set e : Fin 4 → F := fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i) with he
  have hφ' : ∀ i, S.w579066 (e i) ≤ S.w579066 2 * S.w579066 (b i) := by
    intro i
    have := hφ (b i)
    rwa [Nat.cast_ofNat] at this
  have hcol : (S.δ d ∘ b) = fun i => (S.δ0 ∘ b) i + φ * D (b i) + e i := by
    funext i; simp only [Function.comp, he]; ring
  have hdiff : m768693 D (S.δ d) b k - m768693 D S.δ0 b k = 4 * v015178 D b e k := by
    unfold m768693; rw [hcol, w248657]; ring
  have term : ∀ i s t, S.w579066 (e i * v132842 D b s t) ≤
      S.w579066 2 * (S.w579066 (b i) * S.w579066 (v132842 D b s t)) := by
    intro i s t
    rw [map_mul, ← mul_assoc]
    exact mul_le_mul_left (hφ' i) _
  rw [hdiff, map_mul, w738473]
  have w376869 : S.w579066 8 = S.w579066 4 * S.w579066 2 := by rw [← map_mul]; norm_num
  rw [w376869, mul_assoc]
  refine mul_le_mul_right ?_ _
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · exact (term _ _ _).trans (mul_le_mul_right ((le_max_left _ _).trans (le_max_left _ _)) _)
  · exact (term _ _ _).trans (mul_le_mul_right ((le_max_right _ _).trans (le_max_left _ _)) _)
  · exact (term _ _ _).trans (mul_le_mul_right (le_max_right _ _) _)

namespace w197509

theorem w295545 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (w452804 w425015 : F) (h : n746359 S.w579066 c * S.w579066 (w452804 - w425015) ≤ x0 ∨ S.w579066 (w452804 - w425015) < S.w579066 w425015) :
    w553964 (max (n746359 (S.w d) c * S.w d w452804) x0) = w553964 (max (n746359 S.w579066 c * S.w579066 w425015) x0) := by
  rw [w503359 ((w031903 (w171405 S d) c).mul (w171405 S d w452804))]
  rcases h with h | h
  · rw [w760384 S.w579066 w452804 w425015 _ x0 h]
  · rw [w186622 S.w579066 w452804 w425015 _ x0 h]

theorem w764287 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (x0 : Γ)
    (hA : S.w579066 (c 0) = n746359 S.w579066 c →
      n746359 S.w579066 c * S.w579066 (w104755 D (S.δ d) c - w104755 D S.δ0 c) ≤ x0 ∨
        S.w579066 (w104755 D (S.δ d) c - w104755 D S.δ0 c) < S.w579066 (w104755 D S.δ0 c))
    (hB : S.w579066 (c 2) = n746359 S.w579066 c →
      n746359 S.w579066 c * S.w579066 (w409785 D (S.δ d) c - w409785 D S.δ0 c) ≤ x0 ∨
        S.w579066 (w409785 D (S.δ d) c - w409785 D S.δ0 c) < S.w579066 (w409785 D S.δ0 c))
    (hB' : S.w579066 (c 1) = n746359 S.w579066 c → S.w579066 (c 3) = n746359 S.w579066 c →
      n746359 S.w579066 c * S.w579066 (w409785 D (S.δ d) ![c 0, c 2, c 1, c 3] -
          w409785 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0 ∨
        S.w579066 (w409785 D (S.δ d) ![c 0, c 2, c 1, c 3] - w409785 D S.δ0 ![c 0, c 2, c 1, c 3]) <
          S.w579066 (w409785 D S.δ0 ![c 0, c 2, c 1, c 3]))
    (w534630 : S.w579066 (c 0) = n746359 S.w579066 c → S.w579066 (c 2) = n746359 S.w579066 c →
      n746359 S.w579066 c * S.w579066 (w104755 D S.δ0 c - w409785 D S.δ0 c) ≤ x0)
    (w518910 : S.w579066 (c 0) = n746359 S.w579066 c → S.w579066 (c 1) = n746359 S.w579066 c → S.w579066 (c 3) = n746359 S.w579066 c →
      n746359 S.w579066 c * S.w579066 (w104755 D S.δ0 c - w409785 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0)
    (w755176 : S.w579066 (c 0) < n746359 S.w579066 c → S.w579066 (c 1) = n746359 S.w579066 c → S.w579066 (c 2) = n746359 S.w579066 c →
      S.w579066 (c 3) = n746359 S.w579066 c →
      n746359 S.w579066 c * S.w579066 (w409785 D S.δ0 c - w409785 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) :
    w553964 (max (w743370 D (S.w d) (S.δ d) c) x0) = w553964 (max (w743370 D S.w579066 S.δ0 c) x0) := by
  have w692547 : ∀ v : Valuation F Γ, ∀ i, v (c i) ≤ n746359 v c := fun v i =>
    Finset.le_sup (f := fun j => v (c j)) (Finset.mem_univ i)
  unfold w743370
  by_cases d0 : S.w d (c 0) = n746359 (S.w d) c
  · have a0 := w776905 S d c 0 d0
    rw [if_pos d0, if_pos a0]
    exact w295545 S d c x0 _ _ (hA a0)
  rw [if_neg d0]
  by_cases d2 : S.w d (c 2) = n746359 (S.w d) c
  · have a2 := w776905 S d c 2 d2
    rw [if_pos d2, w295545 S d c x0 _ _ (hB a2)]
    by_cases a0 : S.w579066 (c 0) = n746359 S.w579066 c
    · rw [if_pos a0, w760384 S.w579066 _ _ _ x0 (w534630 a0 a2)]
    · rw [if_neg a0, if_pos a2]
  rw [if_neg d2]
  obtain ⟨d1, d3⟩ := w016318 (S.w d) c heq 1 3 (by decide) fun m h1 h3 => by
    fin_cases m
    · exact lt_of_le_of_ne (w692547 _ 0) d0
    · exact absurd rfl h1
    · exact lt_of_le_of_ne (w692547 _ 2) d2
    · exact absurd rfl h3
  have a1 := w776905 S d c 1 d1
  have a3 := w776905 S d c 3 d3
  rw [w295545 S d c x0 _ _ (hB' a1 a3)]
  by_cases a0 : S.w579066 (c 0) = n746359 S.w579066 c
  · rw [if_pos a0, w760384 S.w579066 _ _ _ x0 (w518910 a0 a1 a3)]
  rw [if_neg a0]
  by_cases a2 : S.w579066 (c 2) = n746359 S.w579066 c
  · rw [if_pos a2,
      w760384 S.w579066 _ _ _ x0 (w755176 (lt_of_le_of_ne (w692547 _ 0) a0) a1 a2 a3)]
  rw [if_neg a2]

theorem w901735 {ι : Type*} [Fintype ι] (σ : ι → ι) (hσ : Function.Surjective σ)
    (f : ι → Γ) : Finset.univ.sup (fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun j _ => ?_
    obtain ⟨i, rfl⟩ := hσ j
    exact Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ i)

theorem w611649 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : Function.Surjective σ) :
    n746359 w (c ∘ σ) = n746359 w c ∧ f670928 D w (c ∘ σ) = f670928 D w c := by
  have h1 : n746359 w (c ∘ σ) = n746359 w c :=
    w901735 σ hσ (fun i => w (c i))
  refine ⟨h1, ?_⟩
  unfold f670928
  rw [h1]
  congr 1
  have hs : Function.Surjective (fun q : Fin 4 × Fin 4 => (σ q.1, σ q.2)) := by
    intro q
    obtain ⟨i, hi⟩ := hσ q.1
    obtain ⟨j, hj⟩ := hσ q.2
    exact ⟨(i, j), by simp [hi, hj]⟩
  exact w901735 _ hs (fun q => w (v132842 D c q.1 q.2))

theorem w022356 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Surjective σ)
    (hm : ∀ k, w (m768693 D δ (c ∘ σ) k) = w (m768693 D δ c (σ k))) :
    w874362 D w δ (c ∘ σ) = w874362 D w δ c := by
  unfold w874362
  have h1 := (w611649 D w c σ hσ).1
  have : w544947 D w δ (c ∘ σ) = fun k => w544947 D w δ c (σ k) := by
    funext k
    simp only [w544947, h1, hm]
  rw [this]
  exact w901735 σ hσ (w544947 D w δ c)

theorem w471198 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : x = y ∨ x = -y) : w x = w y := by
  rcases h with h | h
  · rw [h]
  · rw [h, Valuation.map_neg]

theorem w993120 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (σ : Fin 4 → Fin 4)
    (hσ : σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3])
    (k : Fin 4) : w (m768693 D δ (c ∘ σ) k) = w (m768693 D δ c (σ k)) := by
  apply w471198
  apply mul_self_eq_mul_self_iff.1
  rcases hσ with rfl | rfl | rfl | rfl <;> fin_cases k <;>
    simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove, Function.comp,
      -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
    ring1

theorem w902657 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    m768693 D δ ![c 0, c 2, c 1, c 3] 0 = -m768693 D δ c 0 := by
  simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove, Function.comp]
  ring
theorem w054794 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, n746359 w (w021641 k c) = n746359 w c ∧ f670928 D w (w021641 k c) = f670928 D w c ∧
      w874362 D w δ (w021641 k c) = w874362 D w δ c) ∧
    n746359 w ![c 0, c 2, c 1, c 3] = n746359 w c ∧ f670928 D w ![c 0, c 2, c 1, c 3] = f670928 D w c ∧
      w874362 D w δ ![c 0, c 2, c 1, c 3] = w874362 D w δ c ∧ w104755 D δ ![c 0, c 2, c 1, c 3] = w104755 D δ c := by
  have hK : ∀ k : Fin 4, ∃ σ : Fin 4 → Fin 4, w021641 k c = c ∘ σ ∧
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) ∨
      w021641 k c = c := by
    intro k
    fin_cases k
    · exact ⟨id, Or.inr rfl⟩
    · exact ⟨![1, 0, 3, 2], Or.inl ⟨by funext i; fin_cases i <;> rfl, Or.inl rfl⟩⟩
    · exact ⟨![2, 3, 0, 1], Or.inl ⟨by funext i; fin_cases i <;> rfl, Or.inr (Or.inl rfl)⟩⟩
    · exact ⟨![3, 2, 1, 0], Or.inl ⟨by funext i; fin_cases i <;> rfl,
        Or.inr (Or.inr (Or.inl rfl))⟩⟩
  have hsurj : ∀ σ : Fin 4 → Fin 4,
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) →
      Function.Surjective σ := by
    intro σ hσ
    rcases hσ with rfl | rfl | rfl | rfl <;> decide
  have w264725 : ∀ σ : Fin 4 → Fin 4,
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) →
      n746359 w (c ∘ σ) = n746359 w c ∧ f670928 D w (c ∘ σ) = f670928 D w c ∧ w874362 D w δ (c ∘ σ) = w874362 D w δ c :=
    fun σ hσ => ⟨(w611649 D w c σ (hsurj σ hσ)).1,
      (w611649 D w c σ (hsurj σ hσ)).2,
      w022356 D w δ c σ (hsurj σ hσ) (w993120 D w δ c σ hσ)⟩
  have w221939 : (![c 0, c 2, c 1, c 3] : Fin 4 → F) = c ∘ ![0, 2, 1, 3] := by
    funext i; fin_cases i <;> rfl
  have hS := w264725 ![0, 2, 1, 3] (Or.inr (Or.inr (Or.inr rfl)))
  rw [← w221939] at hS
  refine ⟨fun k => ?_, hS.1, hS.2.1, hS.2.2, ?_⟩
  · obtain ⟨σ, ⟨h, hσ⟩ | h⟩ := hK k
    · rw [h]; exact w264725 σ hσ
    · rw [h]; exact ⟨rfl, rfl, rfl⟩
  · unfold w104755
    rw [w902657]
    simp only [v132842, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring

theorem w232509 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (c : Fin 4 → F) (k : Fin 4) (x0 : Γ)
    (h : S.w579066 8 * f670928 D S.w579066 c * max (S.w579066 8 * f670928 D S.w579066 c) (S.w579066 2 * w874362 D S.w579066 S.δ0 c) ≤ x0) :
    S.w579066 8 * f670928 D S.w579066 c * max (S.w579066 8 * f670928 D S.w579066 c) (S.w579066 2 * w544947 D S.w579066 S.δ0 c k) ≤ x0 := by
  refine le_trans ?_ h
  have hk : w544947 D S.w579066 S.δ0 c k ≤ w874362 D S.w579066 S.δ0 c :=
    Finset.le_sup (f := w544947 D S.w579066 S.δ0 c) (Finset.mem_univ k)
  gcongr


theorem w390117 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (h : S.w579066 8 * f670928 D S.w579066 c * max (S.w579066 8 * f670928 D S.w579066 c) (S.w579066 2 * w874362 D S.w579066 S.δ0 c) ≤ x0) :
    (S.w579066 (c 0) = n746359 S.w579066 c → n746359 S.w579066 c * S.w579066 (w104755 D (S.δ d) c - w104755 D S.δ0 c) ≤ x0) ∧
    (S.w579066 (c 2) = n746359 S.w579066 c → n746359 S.w579066 c * S.w579066 (w409785 D (S.δ d) c - w409785 D S.δ0 c) ≤ x0) ∧
    (S.w579066 (c 1) = n746359 S.w579066 c → n746359 S.w579066 c * S.w579066 (w409785 D (S.δ d) ![c 0, c 2, c 1, c 3] -
      w409785 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) := by
  refine ⟨fun h0 => (w631658 S d c h0).trans (w232509 S c 0 x0 h),
    fun h2 => (w629115 S d c h2).trans (w232509 S c 2 x0 h), fun h1 => ?_⟩
  obtain ⟨-, hnA, hep, hjm, -⟩ := w054794 D S.w579066 S.δ0 c
  have h2' : S.w579066 (![c 0, c 2, c 1, c 3] 2) = n746359 S.w579066 ![c 0, c 2, c 1, c 3] := by
    rw [hnA]; exact h1
  have hb := w629115 S d ![c 0, c 2, c 1, c 3] h2'
  rw [hnA, hep] at hb
  refine hb.trans (le_trans ?_ h)
  have hk : w544947 D S.w579066 S.δ0 ![c 0, c 2, c 1, c 3] 2 ≤ w874362 D S.w579066 S.δ0 c := by
    rw [← hjm]; exact Finset.le_sup (f := w544947 D S.w579066 S.δ0 _) (Finset.mem_univ 2)
  gcongr

theorem w073024 {F : Type} [Field F] [CharZero F]
    (a0 a1 a2 a3 d0 d1 d2 d3 e0 e1 e2 w694113 : F)
    (h0 : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8)
    (h1 : a0 ^ 7 * d0 + a3 ^ 7 * d3 = a1 ^ 7 * d1 + a2 ^ 7 * d2)
    {w248954 w061671 w967918 w210787 w959590 m0 w066881 H y K G : F}
    (w298922 : w248954 = a0 * d1 - a1 * d0) (w129824 : w061671 = a0 * d3 - a3 * d0)
    (w843367 : w967918 = a1 * d2 - a2 * d1) (w692786 : w210787 = a1 * d3 - a3 * d1)
    (w237631 : w959590 = a2 * d3 - a3 * d2)
    (hm0 : m0 = 4 * (w694113 * w967918 - e2 * w210787 + e1 * w959590))
    (w304552 : w066881 = 4 * (w694113 * w248954 - e1 * w061671 + e0 * w210787))
    (hH : H = 4 * (a0 ^ 7 * e0 + a3 ^ 7 * w694113 - a1 ^ 7 * e1 - a2 ^ 7 * e2) +
      (a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) ^ 2 / 2)
    (hy : y = (a0 ^ 4 - a1 ^ 4) * (a0 ^ 4 - a2 ^ 4) +
      (a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) * a3 ^ 4)
    (hK : K = (a0 ^ 8 - a1 ^ 8) * (a0 ^ 8 - a2 ^ 8))
    (hG : G = (a0 ^ 4 - a1 ^ 4) * (a0 ^ 4 - a2 ^ 4) *
      ((a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) * a3 ^ 4 - a0 ^ 4 * (a1 ^ 4 + a2 ^ 4)) + a3 ^ 8 * y) :
    (m0 ^ 2 + a1 * a2 * w210787 * w959590) * a2 ^ 14 -
        a0 ^ 7 * (a0 ^ 7 * w066881 ^ 2 + w210787 * (a2 ^ 8 * a3 * w248954 + (a0 ^ 8 - a1 ^ 8) * a0 * w210787)) =
      2 * (a2 ^ 7 * m0 * (H - y) * w210787 + H * y * w210787 ^ 2 - (K + G) * w210787 ^ 2) -
        H ^ 2 * w210787 ^ 2 := by
  have r1 : a2 ^ 7 * m0 + a0 ^ 7 * w066881 = (H - y) * w210787 := by
    subst w298922 w129824 w843367 w692786 w237631 hm0 w304552 hH hy
    linear_combination (a1 * d3 / 2 - a3 * d1 / 2 + 4 * d1 * w694113 - 4 * d3 * e1) * h0 +
      (-4 * a1 * w694113 + 4 * a3 * e1) * h1
  have r2 : a1 * a2 ^ 15 * w959590 - a0 ^ 7 * a2 ^ 8 * a3 * w248954 -
      a0 ^ 8 * (a0 ^ 8 - a1 ^ 8) * w210787 = -K * w210787 := by
    subst w298922 w692786 w237631 hK
    linear_combination (-a1 * a2 ^ 8 * d3) * h0 + (a1 * a2 ^ 8 * a3) * h1
  have w080042 : y ^ 2 = K + 2 * G := by
    subst hG hK hy
    linear_combination (-a3 ^ 8) * h0
  linear_combination (a2 ^ 7 * m0 - a0 ^ 7 * w066881 - (H - y) * w210787) * r1 + w210787 * r2 +
    (-w210787 ^ 2) * w080042

theorem w499607 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (w713276 : ∀ j, c j ≠ 0) (h0 : w (c 0) = n746359 w c) (h2' : w (c 2) = n746359 w c) :
    n746359 w c * w (w104755 D δ c - w409785 D δ c) ≤ w 2 * max (f670928 D w c) (w874362 D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w595136 : n746359 w c ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (w713276 0)
  have w128625 : (0 : Γ) < n746359 w c := zero_lt_iff.mpr w595136
  have h21 : w 2 ≤ 1 := h2.le
  have hc : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hp : ∀ i j, w (v132842 D c i j) ≤ max (f670928 D w c) (w874362 D w δ c) * n746359 w c ^ 2 := by
    intro i j
    have e : f670928 D w c * n746359 w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2) := by
      unfold f670928; rw [div_mul_cancel₀ _ (pow_ne_zero 2 w595136)]
    have h1 : w (v132842 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by
      rw [e]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hm : ∀ k, w (m768693 D δ c k) ≤ max (f670928 D w c) (w874362 D w δ c) * n746359 w c ^ 3 := by
    intro k
    have h1 : w544947 D w δ c k ≤ w874362 D w δ c := Finset.le_sup (f := w544947 D w δ c) (Finset.mem_univ k)
    have e : w (m768693 D δ c k) = w544947 D w δ c k * n746359 w c ^ 3 := by
      unfold w544947; rw [div_mul_cancel₀ _ (pow_ne_zero 3 w595136)]
    rw [e]; exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have e := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub] at e
    linear_combination e / 8
  have hm0 : m768693 D δ c 0 = 4 * (δ (c 3) * v132842 D c 1 2 - δ (c 2) * v132842 D c 1 3 +
      δ (c 1) * v132842 D c 2 3) := by
    unfold m768693; rw [w738473]; rfl
  have w304552 : m768693 D δ c 2 = 4 * (δ (c 3) * v132842 D c 0 1 - δ (c 1) * v132842 D c 0 3 +
      δ (c 0) * v132842 D c 1 3) := by
    unfold m768693; rw [w738473]; rfl
  obtain ⟨H, w830699⟩ : ∃ H : F, H = 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
      c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 :=
    ⟨_, rfl⟩
  obtain ⟨y, w590547⟩ : ∃ y : F, y = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
      (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := ⟨_, rfl⟩
  obtain ⟨K', w243701⟩ : ∃ K' : F, K' = (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) := ⟨_, rfl⟩
  obtain ⟨G, w779249⟩ : ∃ G : F, G = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
      ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 - c 0 ^ 4 * (c 1 ^ 4 + c 2 ^ 4)) +
      c 3 ^ 8 * y := ⟨_, rfl⟩
  have key := w073024 (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2))
    (D (c 3)) (δ (c 0)) (δ (c 1)) (δ (c 2)) (δ (c 3)) heq hD (w248954 := v132842 D c 0 1)
    (w061671 := v132842 D c 0 3) (w967918 := v132842 D c 1 2) (w210787 := v132842 D c 1 3) (w959590 := v132842 D c 2 3)
    rfl rfl rfl rfl rfl hm0 w304552 w830699 w590547 w243701 w779249
  have w954584 : w H ≤ w 2 * n746359 w c ^ 8 := by rw [w830699]; exact (hR K F w δ h2 hap).1 c heq
  have w810668 : ∀ i, w (c i ^ 4) ≤ n746359 w c ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hc i) 4
  have w709898 : ∀ i, w (c i ^ 8) ≤ n746359 w c ^ 8 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hc i) 8
  have w734877 : n746359 w c ^ 8 = n746359 w c ^ 4 * n746359 w c ^ 4 := by rw [← pow_add]
  have w301197 : n746359 w c ^ 16 = n746359 w c ^ 8 * n746359 w c ^ 8 := by rw [← pow_add]
  have hS : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ n746359 w c ^ 4 :=
    w.map_sub_le (w.map_sub_le (w.map_add_le (w810668 0) (w810668 3)) (w810668 1)) (w810668 2)
  have hP : w (c 0 ^ 4 - c 1 ^ 4) ≤ n746359 w c ^ 4 := w.map_sub_le (w810668 0) (w810668 1)
  have hQ : w (c 0 ^ 4 - c 2 ^ 4) ≤ n746359 w c ^ 4 := w.map_sub_le (w810668 0) (w810668 2)
  have hPQ : w ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4)) ≤ n746359 w c ^ 8 := by
    rw [map_mul, w734877]; exact mul_le_mul' hP hQ
  have hyb : w y ≤ n746359 w c ^ 8 := by
    rw [w590547]
    refine w.map_add_le hPQ ?_
    rw [map_mul, w734877]; exact mul_le_mul' hS (w810668 3)
  have w594884 : w K' ≤ n746359 w c ^ 16 := by
    rw [w243701, map_mul, w301197]
    exact mul_le_mul' (w.map_sub_le (w709898 0) (w709898 1)) (w.map_sub_le (w709898 0) (w709898 2))
  have w075897 : w G ≤ n746359 w c ^ 16 := by
    rw [w779249]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, w301197]
      refine mul_le_mul' hPQ ?_
      refine w.map_sub_le ?_ ?_
      · rw [map_mul, w734877]; exact mul_le_mul' hS (w810668 3)
      · rw [map_mul, w734877]; exact mul_le_mul' (w810668 0) (w.map_add_le (w810668 1) (w810668 2))
    · rw [map_mul, w301197]; exact mul_le_mul' (w709898 3) hyb
  have w014067 : w H ≤ n746359 w c ^ 8 := w954584.trans (mul_le_of_le_one_left' h21)
  have w471291 : w (H - y) ≤ n746359 w c ^ 8 := w.map_sub_le w014067 hyb
  have hKG : w (K' + G) ≤ n746359 w c ^ 16 := w.map_add_le w594884 w075897
  have hU : w (c 2 ^ 7 * m768693 D δ c 0) ≤
      n746359 w c ^ 7 * (max (f670928 D w c) (w874362 D w δ c) * n746359 w c ^ 3) := by
    rw [map_mul, map_pow]; exact mul_le_mul' (pow_le_pow_left' (hc 2) 7) (hm 0)
  have hp2 : w (v132842 D c 1 3 ^ 2) ≤ (max (f670928 D w c) (w874362 D w δ c) * n746359 w c ^ 2) ^ 2 := by
    rw [map_pow]; exact pow_le_pow_left' (hp 1 3) 2
  have hX : w (c 2 ^ 7 * m768693 D δ c 0 * (H - y) * v132842 D c 1 3 + H * y * v132842 D c 1 3 ^ 2 -
      (K' + G) * v132842 D c 1 3 ^ 2) ≤ max (f670928 D w c) (w874362 D w δ c) ^ 2 * n746359 w c ^ 20 := by
    refine w.map_sub_le (w.map_add_le ?_ ?_) ?_
    · rw [map_mul, map_mul]
      refine (mul_le_mul' (mul_le_mul' hU w471291) (hp 1 3)).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [map_mul, map_mul]
      refine (mul_le_mul' (mul_le_mul' w014067 hyb) hp2).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [map_mul]
      refine (mul_le_mul' hKG hp2).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hT : w (2 * (c 2 ^ 7 * m768693 D δ c 0 * (H - y) * v132842 D c 1 3 + H * y * v132842 D c 1 3 ^ 2 -
      (K' + G) * v132842 D c 1 3 ^ 2) - H ^ 2 * v132842 D c 1 3 ^ 2) ≤
      w 2 * (max (f670928 D w c) (w874362 D w δ c) ^ 2 * n746359 w c ^ 20) := by
    refine w.map_sub_le ?_ ?_
    · rw [map_mul]; exact mul_le_mul' le_rfl hX
    · rw [map_mul, map_pow]
      calc w H ^ 2 * w (v132842 D c 1 3 ^ 2)
          ≤ (w 2 * n746359 w c ^ 8) ^ 2 * (max (f670928 D w c) (w874362 D w δ c) * n746359 w c ^ 2) ^ 2 :=
            mul_le_mul' (pow_le_pow_left' w954584 2) hp2
        _ = w 2 * (w 2 * (max (f670928 D w c) (w874362 D w δ c) ^ 2 * n746359 w c ^ 20)) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * (max (f670928 D w c) (w874362 D w δ c) ^ 2 * n746359 w c ^ 20) :=
            mul_le_mul' le_rfl (mul_le_of_le_one_left' h21)
  have e1 : w104755 D δ c - w409785 D δ c = (2 * (c 2 ^ 7 * m768693 D δ c 0 * (H - y) * v132842 D c 1 3 +
      H * y * v132842 D c 1 3 ^ 2 - (K' + G) * v132842 D c 1 3 ^ 2) - H ^ 2 * v132842 D c 1 3 ^ 2) /
      (c 0 ^ 7 * c 2 ^ 14) := by
    unfold w104755 w409785 v641011
    rw [div_sub_div _ _ (pow_ne_zero 7 (w713276 0)) (pow_ne_zero 14 (w713276 2)), key]
  rw [e1, map_div₀, map_mul, map_pow, map_pow, h0, h2', mul_div_assoc',
    div_le_iff₀ (mul_pos (pow_pos w128625 7) (pow_pos w128625 14))]
  calc n746359 w c * w (2 * (c 2 ^ 7 * m768693 D δ c 0 * (H - y) * v132842 D c 1 3 +
        H * y * v132842 D c 1 3 ^ 2 - (K' + G) * v132842 D c 1 3 ^ 2) - H ^ 2 * v132842 D c 1 3 ^ 2)
      ≤ n746359 w c * (w 2 * (max (f670928 D w c) (w874362 D w δ c) ^ 2 * n746359 w c ^ 20)) :=
        mul_le_mul' le_rfl hT
    _ = w 2 * max (f670928 D w c) (w874362 D w δ c) ^ 2 * (n746359 w c ^ 7 * n746359 w c ^ 14) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem w496985 {F : Type} [Field F] (x0 x1 w838305 w862646 m1 w066881 H w248954 w308836 w061671 w210787 w959590 : F)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : w838305 ≠ 0) (h3 : w862646 ≠ 0)
    (w221876 : x0 ^ 7 * w061671 = x1 ^ 7 * w210787 + w838305 ^ 7 * w959590)
    (w146387 : x0 ^ 7 * w862646 * w248954 = x1 * w838305 ^ 7 * w959590 - (x0 ^ 8 - x1 ^ 8) * w210787)
    (w376242 : x0 ^ 7 * w862646 * w308836 = w838305 * x1 ^ 7 * w210787 - (x0 ^ 8 - w838305 ^ 8) * w959590)
    (hM : x1 ^ 7 * w066881 + w838305 ^ 7 * m1 = H * w061671) :
    (x0 ^ 7 * w066881 ^ 2 + w210787 * (w838305 ^ 8 * w862646 * w248954 + (x0 ^ 8 - x1 ^ 8) * x0 * w210787)) / w838305 ^ 14 -
      (x0 ^ 7 * m1 ^ 2 + w959590 * (x1 ^ 8 * w862646 * w308836 + (x0 ^ 8 - w838305 ^ 8) * x0 * w959590)) / x1 ^ 14 =
      ((H ^ 2 - (x0 ^ 8 - x1 ^ 8) * (x0 ^ 8 - w838305 ^ 8)) * w061671 * (w838305 ^ 7 * w959590 - x1 ^ 7 * w210787) +
        2 * H * (w066881 * w210787 * x1 ^ 14 - m1 * w959590 * w838305 ^ 14)) / (x1 ^ 14 * w838305 ^ 14) := by
  have e1 : m1 = (H * w061671 - x1 ^ 7 * w066881) / w838305 ^ 7 := by
    field_simp
    linear_combination hM
  have w973938 : w061671 = (x1 ^ 7 * w210787 + w838305 ^ 7 * w959590) / x0 ^ 7 := by
    field_simp
    linear_combination w221876
  have w704676 : w248954 = (x1 * w838305 ^ 7 * w959590 - (x0 ^ 8 - x1 ^ 8) * w210787) / (x0 ^ 7 * w862646) := by
    field_simp
    linear_combination w146387
  have w278773 : w308836 = (w838305 * x1 ^ 7 * w210787 - (x0 ^ 8 - w838305 ^ 8) * w959590) / (x0 ^ 7 * w862646) := by
    field_simp
    linear_combination w376242
  subst e1
  subst w973938
  subst w704676
  subst w278773
  field_simp
  ring

theorem w173828 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {a b : Γ}
    (hx : w x ≤ a) (hy : w y ≤ b) : w (x * y) ≤ a * b := by
  rw [map_mul]
  exact mul_le_mul' hx hy

theorem w082996 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {a : Γ}
    (hx : w x ≤ a) (n : ℕ) : w (x ^ n) ≤ a ^ n := by
  rw [map_pow]
  exact pow_le_pow_left' hx n

theorem w201378 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (w713276 : ∀ j, c j ≠ 0) (h0 : w (c 0) < n746359 w c) (h1 : w (c 1) = n746359 w c)
    (h2' : w (c 2) = n746359 w c) :
    n746359 w c * w (w409785 D δ c - w409785 D δ ![c 0, c 2, c 1, c 3]) ≤
      w 2 * max (f670928 D w c) (w874362 D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN : n746359 w c ≠ 0 := by rw [← h1]; exact (map_ne_zero w).mpr (w713276 1)
  have w558977 : w 2 ≤ 1 := h2.le
  have hci : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have w148024 : ∀ i, w (c i ^ 4) ≤ n746359 w c ^ 4 := fun i => w082996 w (hci i) 4
  have w618899 : ∀ i j, w (v132842 D c i j) ≤ max (f670928 D w c) (w874362 D w δ c) * n746359 w c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : f670928 D w c * n746359 w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2) := by
      simp only [f670928]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
    calc w (v132842 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by rw [e]; exact h
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have hmi : ∀ k, w (m768693 D δ c k) ≤ max (f670928 D w c) (w874362 D w δ c) * n746359 w c ^ 3 := by
    intro k
    have h : w544947 D w δ c k ≤ w874362 D w δ c := Finset.le_sup (f := w544947 D w δ c) (Finset.mem_univ k)
    have e : w544947 D w δ c k * n746359 w c ^ 3 = w (m768693 D δ c k) := by
      simp only [w544947]
      exact div_mul_cancel₀ _ (pow_ne_zero 3 hN)
    rw [← e]
    exact mul_le_mul' (h.trans (le_max_right _ _)) le_rfl
  have w881168 : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have w376869 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ w376869
    norm_num at h
    linear_combination h
  have w221876 : c 0 ^ 7 * v132842 D c 0 3 = c 1 ^ 7 * v132842 D c 1 3 + c 2 ^ 7 * v132842 D c 2 3 := by
    simp only [v132842]
    linear_combination D (c 3) * heq - c 3 * w881168
  have w146387 : c 0 ^ 7 * c 3 * v132842 D c 0 1 =
      c 1 * c 2 ^ 7 * v132842 D c 2 3 - (c 0 ^ 8 - c 1 ^ 8) * v132842 D c 1 3 := by
    simp only [v132842]
    linear_combination (c 1 * D (c 3)) * heq - (c 1 * c 3) * w881168
  have w376242 : c 0 ^ 7 * c 3 * v132842 D c 0 2 =
      c 2 * c 1 ^ 7 * v132842 D c 1 3 - (c 0 ^ 8 - c 2 ^ 8) * v132842 D c 2 3 := by
    simp only [v132842]
    linear_combination (c 2 * D (c 3)) * heq - (c 2 * c 3) * w881168
  have hM : c 1 ^ 7 * m768693 D δ c 2 + c 2 ^ 7 * m768693 D δ c 1 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        v132842 D c 0 3 := by
    simp only [m768693, v015178, v132842, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (c 0) * δ (c 3) - D (c 3) * δ (c 0))) * heq -
      (4 * (c 0 * δ (c 3) - c 3 * δ (c 0))) * w881168
  obtain ⟨H, hH⟩ : ∃ H : F, H =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) :=
    ⟨_, rfl⟩
  rw [← hH] at hM
  have w831082 := (hR K F w δ h2 hap).1 c heq
  rw [← hH] at w831082
  have key : w409785 D δ c - w409785 D δ ![c 0, c 2, c 1, c 3] =
      ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * v132842 D c 0 3 *
          (c 2 ^ 7 * v132842 D c 2 3 - c 1 ^ 7 * v132842 D c 1 3) +
        2 * H * (m768693 D δ c 2 * v132842 D c 1 3 * c 1 ^ 14 - m768693 D δ c 1 * v132842 D c 2 3 * c 2 ^ 14)) /
        (c 1 ^ 14 * c 2 ^ 14) := by
    have e1 : w409785 D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * m768693 D δ c 1 ^ 2 + v132842 D c 2 3 *
        (c 1 ^ 8 * c 3 * v132842 D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * v132842 D c 2 3)) / c 1 ^ 14 := rfl
    have e2 : w409785 D δ c = (c 0 ^ 7 * m768693 D δ c 2 ^ 2 + v132842 D c 1 3 *
        (c 2 ^ 8 * c 3 * v132842 D c 0 1 + (c 0 ^ 8 - c 1 ^ 8) * c 0 * v132842 D c 1 3)) / c 2 ^ 14 := rfl
    rw [e1, e2]
    exact w496985 (c 0) (c 1) (c 2) (c 3) (m768693 D δ c 1) (m768693 D δ c 2) H (v132842 D c 0 1)
      (v132842 D c 0 2) (v132842 D c 0 3) (v132842 D c 1 3) (v132842 D c 2 3) (w713276 0) (w713276 1) (w713276 2) (w713276 3)
      w221876 w146387 w376242 hM
  rw [key, map_div₀, map_mul, map_pow, map_pow, h1, h2']
  have hY : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [div_eq_iff two_ne_zero]
    linear_combination (-1 : F) * heq
  rw [hY] at w831082
  have het : H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) ^ 2 -
      2 * (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) *
        ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) +
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) *
          c 3 ^ 4 + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) * (c 3 ^ 4) ^ 2 -
        (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
          (c 1 ^ 4 * (c 0 ^ 4 - c 2 ^ 4) + c 2 ^ 4 * (c 0 ^ 4 - c 1 ^ 4)) -
        2 * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * c 1 ^ 4 * c 2 ^ 4) := by
    linear_combination (-(c 3 ^ 4) ^ 2) * heq
  generalize w070265 : n746359 w c = N at *
  generalize w416322 : max (f670928 D w c) (w874362 D w δ c) = T at *
  generalize w513159 : c 0 ^ 4 - c 1 ^ 4 = P at *
  generalize w308868 : c 0 ^ 4 - c 2 ^ 4 = Q at *
  generalize w779249 : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 = G at *
  have hP : w P ≤ N ^ 4 := w513159 ▸ w.map_sub_le (w148024 0) (w148024 1)
  have hQ : w Q ≤ N ^ 4 := w308868 ▸ w.map_sub_le (w148024 0) (w148024 2)
  have hG : w G ≤ N ^ 4 :=
    w779249 ▸ w.map_sub_le (w.map_sub_le (w.map_add_le (w148024 0) (w148024 3)) (w148024 1)) (w148024 2)
  have w099323 : w (P * Q + G * c 3 ^ 4) ≤ N ^ 8 :=
    w.map_add_le ((w173828 w hP hQ).trans_eq (by rw [← pow_add]))
      ((w173828 w hG (w148024 3)).trans_eq (by rw [← pow_add]))
  generalize w948063 : P * Q + G * c 3 ^ 4 = Y at *
  have hr : w (H + Y) ≤ w 2 * N ^ 8 := w831082
  have w954584 : w H ≤ N ^ 8 := by
    have e : H = (H + Y) - Y := by ring
    rw [e]
    exact w.map_sub_le (hr.trans (mul_le_of_le_one_left' w558977)) w099323
  have w512847 : w (P * Q * G * c 3 ^ 4 + Y * (c 3 ^ 4) ^ 2 - P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P) -
      2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 := by
    have a1 : w (P * Q * G * c 3 ^ 4) ≤ N ^ 16 :=
      (w173828 w (w173828 w (w173828 w hP hQ) hG) (w148024 3)).trans_eq
        (by simp only [← pow_add])
    have a2 : w (Y * (c 3 ^ 4) ^ 2) ≤ N ^ 16 :=
      (w173828 w w099323 (w082996 w (w148024 3) 2)).trans_eq
        (by simp only [← pow_add, ← pow_mul])
    have a3 : w (P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P)) ≤ N ^ 16 :=
      (w173828 w (w173828 w hP hQ)
        (w.map_add_le (w173828 w (w148024 1) hQ) (w173828 w (w148024 2) hP))).trans_eq
        (by simp only [← pow_add])
    have w560602 : w (2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 :=
      (w173828 w (w173828 w (w173828 w
        (w173828 w w558977 hP) hQ) (w148024 1)) (w148024 2)).trans_eq
        (by simp only [one_mul, ← pow_add])
    exact w.map_sub_le (w.map_sub_le (w.map_add_le a1 a2) a3) w560602
  have w965158 : w (H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) ≤ w 2 * N ^ 16 := by
    rw [het]
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_
    · calc w ((H + Y) ^ 2) ≤ (w 2 * N ^ 8) ^ 2 := w082996 w hr 2
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_pow, pow_two (w 2), ← pow_mul, mul_assoc]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' w558977)
    · calc w (2 * (H + Y) * Y) ≤ w 2 * (w 2 * N ^ 8) * N ^ 8 :=
            w173828 w (w173828 w le_rfl hr) w099323
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' w558977)
    · exact w173828 w le_rfl w512847
  have hD : w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * v132842 D c 0 3 *
          (c 2 ^ 7 * v132842 D c 2 3 - c 1 ^ 7 * v132842 D c 1 3) +
        2 * H * (m768693 D δ c 2 * v132842 D c 1 3 * c 1 ^ 14 - m768693 D δ c 1 * v132842 D c 2 3 * c 2 ^ 14)) ≤
      w 2 * T ^ 2 * N ^ 27 := by
    refine w.map_add_le ?_ ?_
    · refine (w173828 w (w173828 w w965158 (w618899 0 3))
        (w.map_sub_le (w173828 w (w082996 w (hci 2) 7) (w618899 2 3))
          (w173828 w (w082996 w (hci 1) 7) (w618899 1 3)))).trans_eq ?_
      rw [show (27 : ℕ) = 16 + 2 + 7 + 2 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    · refine (w173828 w (w173828 w le_rfl w954584)
        (w.map_sub_le
          (w173828 w (w173828 w (hmi 2) (w618899 1 3))
            (w082996 w (hci 1) 14))
          (w173828 w (w173828 w (hmi 1) (w618899 2 3))
            (w082996 w (hci 2) 14)))).trans_eq ?_
      rw [show (27 : ℕ) = 8 + 3 + 2 + 14 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
  calc N * (w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * v132842 D c 0 3 *
          (c 2 ^ 7 * v132842 D c 2 3 - c 1 ^ 7 * v132842 D c 1 3) +
        2 * H * (m768693 D δ c 2 * v132842 D c 1 3 * c 1 ^ 14 - m768693 D δ c 1 * v132842 D c 2 3 * c 2 ^ 14)) /
        (N ^ 14 * N ^ 14)) ≤ N * (w 2 * T ^ 2 * N ^ 27 / (N ^ 14 * N ^ 14)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' le_rfl (mul_le_mul' hD le_rfl)
    _ = w 2 * T ^ 2 * (N ^ 27 * (N ^ 27)⁻¹) * (N * N⁻¹) := by
        rw [← pow_add, show 14 + 14 = 27 + 1 from rfl, pow_succ N 27, div_eq_mul_inv, mul_inv]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = w 2 * T ^ 2 := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hN), mul_inv_cancel₀ hN, mul_one, mul_one]

theorem w580436 {F : Type} [Field F] [CharZero F] (a b s ρ p w492572 w352017 w926680 w569026 : F)
    (hab : a + b = s * p) (hs : s = ρ - (w492572 + w569026 - w352017 - w926680) ^ 2 / 2)
    (h1 : w492572 ^ 2 + w569026 ^ 2 = w352017 ^ 2 + w926680 ^ 2) :
    a ^ 2 - b ^ 2 + p * (p * (w492572 ^ 2 - w352017 ^ 2) * (w926680 ^ 2 - w492572 ^ 2)) =
      2 * (a * p * ρ - a * p * ((w492572 - w352017) * (w492572 - w926680) + (w492572 + w569026 - w352017 - w926680) * w569026) +
        p ^ 2 * ρ * ((w492572 - w352017) * (w492572 - w926680) + (w492572 + w569026 - w352017 - w926680) * w569026) -
        p ^ 2 * ((w492572 - w352017) ^ 2 * (w492572 - w926680) ^ 2 + (w492572 - w352017) * (w492572 - w926680) * (w492572 + w569026 - w352017 - w926680) * w569026 +
          ((w492572 - w352017) * (w492572 - w926680) + (w492572 + w569026 - w352017 - w926680) * w569026) * w569026 ^ 2 +
          (w492572 - w352017) * (w492572 - w926680) * ((w492572 - w352017) * w926680 + (w492572 - w926680) * w352017) +
          2 * (w492572 - w352017) * (w492572 - w926680) * w352017 * w926680)) -
      p ^ 2 * ρ ^ 2 := by
  subst hs
  linear_combination (a - b - (ρ - (w492572 + w569026 - w352017 - w926680) ^ 2 / 2) * p) * hab +
    (p * (4 * a - 4 * p * ρ + 3 * p * w492572 ^ 2 - 4 * p * w492572 * w352017 - 4 * p * w492572 * w926680 +
      4 * p * w492572 * w569026 + p * w352017 ^ 2 + 4 * p * w352017 * w926680 - 4 * p * w352017 * w569026 + p * w926680 ^ 2 -
      4 * p * w926680 * w569026 + 7 * p * w569026 ^ 2) / 4) * h1

theorem w407533 {F : Type} [Field F] [CharZero F]
    (x0 x1 w838305 w862646 d0 d1 d2 d3 w586492 g1 g2 w731638 m0 w066881 ρ : F)
    (h1 : x0 ^ 8 + w862646 ^ 8 = x1 ^ 8 + w838305 ^ 8)
    (h2 : x0 ^ 7 * d0 + w862646 ^ 7 * d3 = x1 ^ 7 * d1 + w838305 ^ 7 * d2)
    (hm0 : m0 = 4 * (w731638 * (x1 * d2 - w838305 * d1) - g2 * (x1 * d3 - w862646 * d1) +
      g1 * (w838305 * d3 - w862646 * d2)))
    (w304552 : w066881 = 4 * (w731638 * (x0 * d1 - x1 * d0) - g1 * (x0 * d3 - w862646 * d0) +
      w586492 * (x1 * d3 - w862646 * d1)))
    (hρ : ρ = 4 * (x0 ^ 7 * w586492 + w862646 ^ 7 * w731638 - x1 ^ 7 * g1 - w838305 ^ 7 * g2) +
      (x0 ^ 4 + w862646 ^ 4 - x1 ^ 4 - w838305 ^ 4) ^ 2 / 2) :
    w838305 ^ 14 * (m0 ^ 2 + x1 * w838305 * (x1 * d3 - w862646 * d1) * (w838305 * d3 - w862646 * d2)) -
      x0 ^ 7 * (x0 ^ 7 * w066881 ^ 2 + (x1 * d3 - w862646 * d1) * (w838305 ^ 8 * w862646 * (x0 * d1 - x1 * d0) +
        (x0 ^ 8 - x1 ^ 8) * x0 * (x1 * d3 - w862646 * d1))) =
      2 * ((w838305 ^ 7 * m0) * (x1 * d3 - w862646 * d1) * ρ - (w838305 ^ 7 * m0) * (x1 * d3 -
          w862646 * d1) * (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (w838305 ^ 4)) + ((x0 ^ 4) + (w862646 ^ 4) -
          (x1 ^ 4) - (w838305 ^ 4)) * (w862646 ^ 4)) +
        (x1 * d3 - w862646 * d1) ^ 2 * ρ * (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (w838305 ^ 4)) + ((x0 ^ 4) +
            (w862646 ^ 4) - (x1 ^ 4) - (w838305 ^ 4)) * (w862646 ^ 4)) -
        (x1 * d3 - w862646 * d1) ^ 2 * (((x0 ^ 4) - (x1 ^ 4)) ^ 2 * ((x0 ^ 4) - (w838305 ^ 4)) ^ 2 +
            ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (w838305 ^ 4)) * ((x0 ^ 4) + (w862646 ^ 4) - (x1 ^ 4) -
            (w838305 ^ 4)) * (w862646 ^ 4) +
          (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (w838305 ^ 4)) + ((x0 ^ 4) + (w862646 ^ 4) - (x1 ^ 4) -
              (w838305 ^ 4)) * (w862646 ^ 4)) * (w862646 ^ 4) ^ 2 +
          ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (w838305 ^ 4)) * (((x0 ^ 4) - (x1 ^ 4)) * (w838305 ^ 4) +
              ((x0 ^ 4) - (w838305 ^ 4)) * (x1 ^ 4)) +
          2 * ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (w838305 ^ 4)) * (x1 ^ 4) * (w838305 ^ 4))) -
      (x1 * d3 - w862646 * d1) ^ 2 * ρ ^ 2 := by
  have hab : w838305 ^ 7 * m0 + x0 ^ 7 * w066881 =
      4 * (x0 ^ 7 * w586492 + w862646 ^ 7 * w731638 - x1 ^ 7 * g1 - w838305 ^ 7 * g2) * (x1 * d3 - w862646 * d1) := by
    subst hm0 w304552
    linear_combination 4 * (g1 * w862646 - w731638 * x1) * h2 + 4 * (d1 * w731638 - d3 * g1) * h1
  have hq : x1 * w838305 ^ 15 * (w838305 * d3 - w862646 * d2) - x0 ^ 7 * w838305 ^ 8 * w862646 * (x0 * d1 - x1 * d0) -
      x0 ^ 8 * (x0 ^ 8 - x1 ^ 8) * (x1 * d3 - w862646 * d1) =
      (x1 * d3 - w862646 * d1) * (x0 ^ 8 - x1 ^ 8) * (w838305 ^ 8 - x0 ^ 8) := by
    linear_combination (x1 * w838305 ^ 8 * w862646) * h2 - (d3 * x1 * w838305 ^ 8) * h1
  have w860464 : (x0 ^ 4) ^ 2 + (w862646 ^ 4) ^ 2 = (x1 ^ 4) ^ 2 + (w838305 ^ 4) ^ 2 := by
    linear_combination h1
  have hs : 4 * (x0 ^ 7 * w586492 + w862646 ^ 7 * w731638 - x1 ^ 7 * g1 - w838305 ^ 7 * g2) =
      ρ - (x0 ^ 4 + w862646 ^ 4 - x1 ^ 4 - w838305 ^ 4) ^ 2 / 2 := by
    rw [hρ]; ring
  rw [← w580436 _ _ _ ρ _ _ _ _ _ hab hs w860464]
  linear_combination (x1 * d3 - w862646 * d1) * hq

theorem w981593 {F : Type} [Field F] (w : Valuation F Γ) (w492572 w352017 w926680 w569026 : F)
    (h : w492572 ^ 2 + w569026 ^ 2 = w352017 ^ 2 + w926680 ^ 2) (h0 : w w492572 ≤ 1) (h2 : w w926680 ≤ 1) (h3 : w w569026 ≤ 1) :
    w (w492572 + w569026 - w352017 - w926680) ≤ max (w (w492572 - w352017)) (w 2) := by
  have key : (w492572 + w569026 - w352017 - w926680) ^ 2 =
      2 * ((w492572 - w352017) * (w492572 - w926680) + (w492572 + w569026 - w352017 - w926680) * w569026) := by
    linear_combination (-1 : F) * h
  by_contra hc
  push Not at hc
  have hpos : 0 < w (w492572 + w569026 - w352017 - w926680) := lt_of_le_of_lt zero_le hc
  have hP : w (w492572 - w352017) < w (w492572 + w569026 - w352017 - w926680) := lt_of_le_of_lt (le_max_left _ _) hc
  have hR : w (w492572 - w926680) ≤ 1 := (w.map_sub _ _).trans (max_le h0 h2)
  have hS : w ((w492572 - w352017) * (w492572 - w926680) + (w492572 + w569026 - w352017 - w926680) * w569026) ≤
      w (w492572 + w569026 - w352017 - w926680) := by
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul' hP.le hR).trans (le_of_eq (mul_one _))
    · rw [map_mul]
      exact (mul_le_mul' le_rfl h3).trans (le_of_eq (mul_one _))
  have hm : w (w492572 + w569026 - w352017 - w926680) * w (w492572 + w569026 - w352017 - w926680) ≤
      w 2 * w (w492572 + w569026 - w352017 - w926680) := by
    rw [← map_mul, ← pow_two, key, map_mul]
    exact mul_le_mul' le_rfl hS
  have w032940 : w (w492572 + w569026 - w352017 - w926680) ≤ w 2 := le_of_mul_le_mul_right hm hpos
  exact absurd (lt_of_le_of_lt (le_max_right _ _) hc) (not_lt.mpr w032940)

theorem w741647 {F : Type} [Field F] (w : Valuation F Γ) (u v : F) (n : Γ)
    (hm : max (w u) (w v) = n) (hl : w (u ^ 8 - v ^ 8) < n ^ 8) : w u = n ∧ w v = n := by
  rcases lt_trichotomy (w u) (w v) with h | h | h
  · exfalso
    have w573381 : w v = n := by rw [← hm, max_eq_right h.le]
    have e : w (u ^ 8 - v ^ 8) = n ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right w (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)), map_pow, w573381]
    exact hl.ne e
  · have hu : w u = n := by rw [← hm, h, max_self]
    exact ⟨hu, h ▸ hu⟩
  · exfalso
    have hu : w u = n := by rw [← hm, max_eq_left h.le]
    have e : w (u ^ 8 - v ^ 8) = n ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left w (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)), map_pow, hu]
    exact hl.ne e

theorem w541629 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (hx : w x ≤ M) (hy : w y ≤ 1) : w (x * y) ≤ M := by
  rw [map_mul]; exact (mul_le_mul' hx hy).trans (le_of_eq (mul_one M))

theorem w705235 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (hx : w x ≤ 1) (hy : w y ≤ M) : w (x * y) ≤ M := by
  rw [mul_comm]; exact w541629 w hy hx

theorem w605186 {F : Type} [Field F] (w : Valuation F Γ) (a p ρ w492572 w352017 w926680 w569026 : F)
    (T M : Γ) (ha : w a ≤ T) (hp : w p ≤ T) (hρ : w ρ ≤ w 2) (h0 : w w492572 ≤ 1) (h1 : w w352017 ≤ 1)
    (h2 : w w926680 ≤ 1) (h3 : w w569026 ≤ 1) (hP : w (w492572 - w352017) ≤ M) (he : w (w492572 + w569026 - w352017 - w926680) ≤ M)
    (w889174 : w 2 ≤ M) (hM : M ≤ 1) :
    w (2 * (a * p * ρ - a * p * ((w492572 - w352017) * (w492572 - w926680) + (w492572 + w569026 - w352017 - w926680) * w569026) +
          p ^ 2 * ρ * ((w492572 - w352017) * (w492572 - w926680) + (w492572 + w569026 - w352017 - w926680) * w569026) -
          p ^ 2 * ((w492572 - w352017) ^ 2 * (w492572 - w926680) ^ 2 + (w492572 - w352017) * (w492572 - w926680) * (w492572 + w569026 - w352017 -
              w926680) * w569026 +
            ((w492572 - w352017) * (w492572 - w926680) + (w492572 + w569026 - w352017 - w926680) * w569026) * w569026 ^ 2 +
            (w492572 - w352017) * (w492572 - w926680) * ((w492572 - w352017) * w926680 + (w492572 - w926680) * w352017) +
            2 * (w492572 - w352017) * (w492572 - w926680) * w352017 * w926680)) -
        p ^ 2 * ρ ^ 2) ≤
      w 2 * T ^ 2 * M := by
  have h21 : w 2 ≤ 1 := w889174.trans hM
  have hP1 : w (w492572 - w352017) ≤ 1 := hP.trans hM
  have hR : w (w492572 - w926680) ≤ 1 := (w.map_sub _ _).trans (max_le h0 h2)
  have he1 : w (w492572 + w569026 - w352017 - w926680) ≤ 1 := he.trans hM
  have hPR : w ((w492572 - w352017) * (w492572 - w926680)) ≤ M := w541629 w hP hR
  have hS : w ((w492572 - w352017) * (w492572 - w926680) + (w492572 + w569026 - w352017 - w926680) * w569026) ≤ M :=
    (w.map_add _ _).trans (max_le hPR (w541629 w he h3))
  have hS1 : w ((w492572 - w352017) * (w492572 - w926680) + (w492572 + w569026 - w352017 - w926680) * w569026) ≤ 1 := hS.trans hM
  have hsq : ∀ x : F, w x ≤ 1 → w (x ^ 2) ≤ 1 := fun x hx => by
    rw [map_pow]; exact pow_le_one₀ zero_le hx
  have hQ : w ((w492572 - w352017) ^ 2 * (w492572 - w926680) ^ 2 + (w492572 - w352017) * (w492572 - w926680) * (w492572 + w569026 - w352017 - w926680) * w569026 +
      ((w492572 - w352017) * (w492572 - w926680) + (w492572 + w569026 - w352017 - w926680) * w569026) * w569026 ^ 2 +
      (w492572 - w352017) * (w492572 - w926680) * ((w492572 - w352017) * w926680 + (w492572 - w926680) * w352017) + 2 * (w492572 - w352017) * (w492572 -
               w926680) * w352017 * w926680) ≤ M := by
    refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le
      ((w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_)
    · refine w541629 w ?_ (hsq _ hR)
      rw [pow_two]; exact w541629 w hP hP1
    · exact w541629 w (w541629 w hPR he1) h3
    · exact w541629 w hS (hsq _ h3)
    · refine w541629 w hPR ((w.map_add _ _).trans (max_le ?_ ?_))
      · rw [map_mul]; exact (mul_le_mul' hP1 h2).trans (le_of_eq (mul_one 1))
      · rw [map_mul]; exact (mul_le_mul' hR h1).trans (le_of_eq (mul_one 1))
    · refine w541629 w (w541629 w ?_ h1) h2
      rw [mul_assoc]; exact w705235 w h21 hPR
  have hp2 : w (p ^ 2) ≤ T ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hp 2
  have hap : w (a * p) ≤ T ^ 2 := by rw [map_mul, pow_two]; exact mul_le_mul' ha hp
  have w751357 : w (a * p * ρ - a * p * ((w492572 - w352017) * (w492572 - w926680) + (w492572 + w569026 - w352017 - w926680) * w569026) +
      p ^ 2 * ρ * ((w492572 - w352017) * (w492572 - w926680) + (w492572 + w569026 - w352017 - w926680) * w569026) - p ^ 2 * ((w492572 -
      w352017) ^ 2 * (w492572 - w926680) ^ 2 +
      (w492572 - w352017) * (w492572 - w926680) * (w492572 + w569026 - w352017 - w926680) * w569026 + ((w492572 - w352017) * (w492572 - w926680) + (w492572 + w569026 - w352017 -
               w926680) * w569026) * w569026 ^ 2 + (w492572 - w352017) * (w492572 - w926680) * ((w492572 - w352017) * w926680 + (w492572 - w926680) * w352017) +
      2 * (w492572 - w352017) * (w492572 - w926680) * w352017 * w926680)) ≤ T ^ 2 * M := by
    refine (w.map_sub _ _).trans (max_le ((w.map_add _ _).trans (max_le
      ((w.map_sub _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · rw [map_mul]; exact mul_le_mul' hap (hρ.trans w889174)
    · rw [map_mul]; exact mul_le_mul' hap hS
    · rw [map_mul, map_mul]
      calc w (p ^ 2) * w ρ * w ((w492572 - w352017) * (w492572 - w926680) + (w492572 + w569026 - w352017 -
          w926680) * w569026) ≤ T ^ 2 * 1 * M := mul_le_mul' (mul_le_mul' hp2 (hρ.trans h21)) hS
        _ = T ^ 2 * M := by rw [mul_one]
    · rw [map_mul]; exact mul_le_mul' hp2 hQ
  refine (w.map_sub _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc w 2 * w _ ≤ w 2 * (T ^ 2 * M) := mul_le_mul' le_rfl w751357
      _ = w 2 * T ^ 2 * M := (mul_assoc _ _ _).symm
  · rw [map_mul, map_pow w ρ]
    calc w (p ^ 2) * w ρ ^ 2 ≤ T ^ 2 * (w 2 * M) := by
          refine mul_le_mul' hp2 ?_
          rw [pow_two]; exact mul_le_mul' hρ (hρ.trans w889174)
      _ = w 2 * T ^ 2 * M := by rw [mul_left_comm, mul_assoc]

theorem w322123 {F : Type} [Field F] (u a p ρ w492572 w352017 w926680 w569026 : F) (hu : u ≠ 0) :
    2 * (a * p * ρ - a * p * ((w492572 - w352017) * (w492572 - w926680) + (w492572 + w569026 - w352017 - w926680) * w569026) +
        p ^ 2 * ρ * ((w492572 - w352017) * (w492572 - w926680) + (w492572 + w569026 - w352017 - w926680) * w569026) -
        p ^ 2 * ((w492572 - w352017) ^ 2 * (w492572 - w926680) ^ 2 + (w492572 - w352017) * (w492572 - w926680) * (w492572 + w569026 - w352017 - w926680) * w569026 +
          ((w492572 - w352017) * (w492572 - w926680) + (w492572 + w569026 - w352017 - w926680) * w569026) * w569026 ^ 2 +
          (w492572 - w352017) * (w492572 - w926680) * ((w492572 - w352017) * w926680 + (w492572 - w926680) * w352017) +
          2 * (w492572 - w352017) * (w492572 - w926680) * w352017 * w926680)) -
      p ^ 2 * ρ ^ 2 =
      u ^ 20 * (2 * ((a / u ^ 10) * (p / u ^ 2) * (ρ / u ^ 8) -
          (a / u ^ 10) * (p / u ^ 2) * (((w492572 / u ^ 4) - (w352017 / u ^ 4)) * ((w492572 / u ^ 4) -
          (w926680 / u ^ 4)) + ((w492572 / u ^ 4) + (w569026 / u ^ 4) - (w352017 / u ^ 4) -
          (w926680 / u ^ 4)) * (w569026 / u ^ 4)) +
          (p / u ^ 2) ^ 2 * (ρ / u ^ 8) * (((w492572 / u ^ 4) - (w352017 / u ^ 4)) * ((w492572 / u ^ 4) -
              (w926680 / u ^ 4)) + ((w492572 / u ^ 4) + (w569026 / u ^ 4) - (w352017 / u ^ 4) -
              (w926680 / u ^ 4)) * (w569026 / u ^ 4)) -
          (p / u ^ 2) ^ 2 * (((w492572 / u ^ 4) - (w352017 / u ^ 4)) ^ 2 * ((w492572 / u ^ 4) - (w926680 / u ^ 4)) ^ 2 +
              ((w492572 / u ^ 4) - (w352017 / u ^ 4)) * ((w492572 / u ^ 4) - (w926680 / u ^ 4)) * ((w492572 / u ^ 4) +
              (w569026 / u ^ 4) - (w352017 / u ^ 4) - (w926680 / u ^ 4)) * (w569026 / u ^ 4) +
            (((w492572 / u ^ 4) - (w352017 / u ^ 4)) * ((w492572 / u ^ 4) - (w926680 / u ^ 4)) + ((w492572 / u ^ 4) +
                (w569026 / u ^ 4) - (w352017 / u ^ 4) - (w926680 / u ^ 4)) * (w569026 / u ^ 4)) * (w569026 / u ^ 4) ^ 2 +
            ((w492572 / u ^ 4) - (w352017 / u ^ 4)) * ((w492572 / u ^ 4) - (w926680 / u ^ 4)) * (((w492572 / u ^ 4) -
                (w352017 / u ^ 4)) * (w926680 / u ^ 4) + ((w492572 / u ^ 4) - (w926680 / u ^ 4)) * (w352017 / u ^ 4)) +
            2 * ((w492572 / u ^ 4) - (w352017 / u ^ 4)) * ((w492572 / u ^ 4) -
                (w926680 / u ^ 4)) * (w352017 / u ^ 4) * (w926680 / u ^ 4))) -
        (p / u ^ 2) ^ 2 * (ρ / u ^ 8) ^ 2) := by
  field_simp

theorem w268461 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (c : Fin 4 → F) (hs : w897359 D c) (hr : w022940 D w δ c) (he : ¬ e721402 w c < 1) :
    (n746359 w c * w (w104755 D δ c - w409785 D δ c)) ^ 2 ≤
      w 2 ^ 2 * max (p531163 D w c) ((w 2 * f670928 D w c ^ 2) ^ 2) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨heq, w713276, -, -⟩ := hs
  have w512847 : e721402 w (w023256 c) = 1 ∧ o097893 w c < 1 ∧ o153732 D w c < f670928 D w c ∧ w874362 D w δ c < f670928 D w c := by
    have h := hr
    unfold w022940 at h
    rwa [if_neg he] at h
  obtain ⟨hac, hnb, -, hjm⟩ := w512847
  have hle : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ i)
  have w143865 : 0 < n746359 w c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((map_ne_zero w).mpr (w713276 0))) (hle 0)
  have hnz : n746359 w c ≠ 0 := w143865.ne'
  have w912459 : max (w (c 0)) (w (c 1)) = n746359 w c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    by_contra h
    push Not at h
    exact he (by rw [e721402, div_lt_one₀ w143865]; exact h)
  have w676891 : max (w (c 2)) (w (c 3)) = n746359 w c := by
    have hA : n746359 w (w023256 c) = n746359 w c := w871702 w c 2
    have e1 : e721402 w (w023256 c) = max (w (c 2)) (w (c 3)) / n746359 w c := by
      rw [e721402, hA]; rfl
    rw [e1, div_eq_one_iff_eq hnz] at hac
    exact hac
  have hbe : w (c 0 ^ 8 - c 1 ^ 8) < n746359 w c ^ 8 := by
    have h := hnb
    unfold o097893 v641011 at h
    rwa [div_lt_one₀ (pow_pos w143865 8)] at h
  obtain ⟨h0, h1⟩ := w741647 w _ _ _ w912459 hbe
  have w729057 : w (c 2 ^ 8 - c 3 ^ 8) < n746359 w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rwa [e]
  obtain ⟨h2', -⟩ := w741647 w _ _ _ w676891 w729057
  have hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have w376869 := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      show 8 - 1 = 7 from rfl] at w376869
    linear_combination (1 / 8 : F) * w376869
  have hm0 : m768693 D δ c 0 = 4 * (δ (c 3) * (c 1 * D (c 2) - c 2 * D (c 1)) -
      δ (c 2) * (c 1 * D (c 3) - c 3 * D (c 1)) + δ (c 1) * (c 2 * D (c 3) - c 3 * D (c 2))) := by
    rw [m768693, w738473]; rfl
  have w304552 : m768693 D δ c 2 = 4 * (δ (c 3) * (c 0 * D (c 1) - c 1 * D (c 0)) -
      δ (c 1) * (c 0 * D (c 3) - c 3 * D (c 0)) + δ (c 0) * (c 1 * D (c 3) - c 3 * D (c 1))) := by
    rw [m768693, w738473]; rfl
  obtain ⟨ρ, w457600⟩ : ∃ ρ : F, ρ = 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 := ⟨_, rfl⟩
  have hρ : w ρ ≤ w 2 * n746359 w c ^ 8 := by rw [w457600]; exact (hR K F w δ h2 hap).1 c heq
  have hE := w407533 (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2)) (D (c 3))
    (δ (c 0)) (δ (c 1)) (δ (c 2)) (δ (c 3)) (m768693 D δ c 0) (m768693 D δ c 2) ρ heq hd hm0 w304552 w457600
  have c0 : c 0 ≠ 0 := w713276 0
  have c2 : c 2 ≠ 0 := w713276 2
  have hdiff : w104755 D δ c - w409785 D δ c = (c 2 ^ 14 * (m768693 D δ c 0 ^ 2 + c 1 * c 2 *
      (c 1 * D (c 3) - c 3 * D (c 1)) * (c 2 * D (c 3) - c 3 * D (c 2))) -
      c 0 ^ 7 * (c 0 ^ 7 * m768693 D δ c 2 ^ 2 + (c 1 * D (c 3) - c 3 * D (c 1)) *
        (c 2 ^ 8 * c 3 * (c 0 * D (c 1) - c 1 * D (c 0)) +
          (c 0 ^ 8 - c 1 ^ 8) * c 0 * (c 1 * D (c 3) - c 3 * D (c 1))))) /
      (c 0 ^ 7 * c 2 ^ 14) := by
    unfold w104755 w409785 v641011 v132842
    field_simp
  rw [hE, w322123 (c 0) _ _ _ _ _ _ _ c0] at hdiff
  have hX : n746359 w c * w (w104755 D δ c - w409785 D δ c) =
      w (2 * ((c 2 ^ 7 * m768693 D δ c 0 / c 0 ^ 10) * ((c 1 * D (c 3) -
          c 3 * D (c 1)) / c 0 ^ 2) * (ρ / c 0 ^ 8) -
          (c 2 ^ 7 * m768693 D δ c 0 / c 0 ^ 10) * ((c 1 * D (c 3) -
          c 3 * D (c 1)) / c 0 ^ 2) * ((((c 0 ^ 4) / c 0 ^ 4) -
          ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) +
          (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4) -
          ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) +
          ((c 1 * D (c 3) -
              c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * (ρ / c 0 ^ 8) * ((((c 0 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) +
              (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4) -
              ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) -
          ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * ((((c 0 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4)) ^ 2 * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) ^ 2 +
              (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
              ((c 2 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4) +
            ((((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) + (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) -
                ((c 1 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4) ^ 2 +
            (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((((c 0 ^ 4) / c 0 ^ 4) -
                ((c 1 ^ 4) / c 0 ^ 4)) * ((c 2 ^ 4) / c 0 ^ 4) + (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 1 ^ 4) / c 0 ^ 4)) +
            2 * (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 1 ^ 4) / c 0 ^ 4) * ((c 2 ^ 4) / c 0 ^ 4))) -
        ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * (ρ / c 0 ^ 8) ^ 2) := by
    rw [hdiff, map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, h0, h2']
    have e1 : n746359 w c ^ 7 * n746359 w c ^ 14 = n746359 w c * n746359 w c ^ 20 := by
      rw [← pow_add, ← pow_succ']
    rw [e1, mul_div_assoc', ← mul_assoc, mul_comm (n746359 w c * n746359 w c ^ 20), mul_div_assoc,
      div_self (mul_ne_zero hnz (pow_ne_zero _ hnz)), mul_one]
  have w692786 : w (c 1 * D (c 3) - c 3 * D (c 1)) ≤ f670928 D w c * n746359 w c ^ 2 := by
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
      (Finset.mem_univ (1, 3))
    rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 hnz)]
    exact h
  have hmi : w (m768693 D δ c 0) ≤ f670928 D w c * n746359 w c ^ 3 := by
    have hmn : w544947 D w δ c 0 ≤ w874362 D w δ c := Finset.le_sup (f := w544947 D w δ c) (Finset.mem_univ 0)
    have e : w (m768693 D δ c 0) = w544947 D w δ c 0 * n746359 w c ^ 3 := by
      unfold w544947; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hnz)]
    rw [e]
    exact mul_le_mul' (hmn.trans hjm.le) le_rfl
  have ha' : w (c 2 ^ 7 * m768693 D δ c 0 / c 0 ^ 10) ≤ f670928 D w c := by
    rw [map_div₀, map_mul, map_pow, map_pow, h2', h0, div_le_iff₀ (pow_pos w143865 10)]
    calc n746359 w c ^ 7 * w (m768693 D δ c 0) ≤ n746359 w c ^ 7 * (f670928 D w c * n746359 w c ^ 3) :=
          mul_le_mul' le_rfl hmi
      _ = f670928 D w c * n746359 w c ^ 10 := by rw [mul_left_comm, ← pow_add]
  have hp' : w ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ≤ f670928 D w c := by
    rw [map_div₀, map_pow, h0, div_le_iff₀ (pow_pos w143865 2)]; exact w692786
  have w694965 : w (ρ / c 0 ^ 8) ≤ w 2 := by
    rw [map_div₀, map_pow, h0, div_le_iff₀ (pow_pos w143865 8)]; exact hρ
  have hW : ∀ i, w (c i ^ 4 / c 0 ^ 4) ≤ 1 := by
    intro i
    rw [map_div₀, map_pow, map_pow, h0, div_le_one₀ (pow_pos w143865 4)]
    exact pow_le_pow_left₀ zero_le (hle i) 4
  have w537358 : w (c 1 ^ 4 / c 0 ^ 4) = 1 := by
    rw [map_div₀, map_pow, map_pow, h0, h1, div_self (pow_ne_zero 4 hnz)]
  have hsum : (c 0 ^ 4 / c 0 ^ 4) ^ 2 + (c 3 ^ 4 / c 0 ^ 4) ^ 2 =
      (c 1 ^ 4 / c 0 ^ 4) ^ 2 + (c 2 ^ 4 / c 0 ^ 4) ^ 2 := by
    have key : ∀ x : F, (x ^ 4 / c 0 ^ 4) ^ 2 = x ^ 8 / (c 0 ^ 4) ^ 2 := fun x => by
      rw [div_pow, ← pow_mul]
    rw [key, key, key, key, ← add_div, ← add_div, heq]
  have w681963 := w981593 w _ _ _ _ hsum (hW 0) (hW 2) (hW 3)
  have hB := w605186 w _ _ _ _ _ _ _ (f670928 D w c) (max (w (c 0 ^ 4 / c 0 ^ 4 -
      c 1 ^ 4 / c 0 ^ 4)) (w 2)) ha' hp' w694965
    (hW 0) (hW 1) (hW 2) (hW 3) (le_max_left _ _) w681963 (le_max_right _ _)
    (max_le ((w.map_sub _ _).trans (max_le (hW 0) (hW 1))) h2.le)
  rw [hX]
  have hem : e721402 w c = 1 := by rw [e721402, w912459, div_self hnz]
  rcases le_or_gt (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) (w 2) with hc | hc
  · rw [max_eq_right hc] at hB
    refine (pow_le_pow_left₀ zero_le hB 2).trans ?_
    rw [mul_pow, mul_comm]
    exact mul_le_mul' le_rfl (le_max_right _ _)
  · rw [max_eq_left hc.le] at hB
    have hP0 : w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
    have hQ : w (c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4) = w (c 0 ^ 4 / c 0 ^ 4 -
        c 1 ^ 4 / c 0 ^ 4) := by
      have e : c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4 =
          (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) + 2 * (c 1 ^ 4 / c 0 ^ 4) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left]
      rw [map_mul, w537358, mul_one]; exact hc
    have w511058 : o097893 w c = (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) ^ 2 := by
      unfold o097893 v641011
      have e : c 0 ^ 8 - c 1 ^ 8 = c 0 ^ 8 *
          ((c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) * (c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4)) := by
        field_simp
        ring
      rw [e, map_mul, map_mul, hQ, map_pow, h0, mul_div_cancel_left₀ _ (pow_ne_zero 8 hnz),
        pow_two]
    have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
    have w056908 : p531163 D w c = f670928 D w c ^ 4 * (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) ^ 2 := by
      unfold p531163
      rw [hem, w511058, one_pow, one_pow, one_mul, mul_one, h4,
        max_eq_left (pow_le_pow_left₀ zero_le hc.le 2), pow_two ((w (c 0 ^ 4 / c 0 ^ 4 -
            c 1 ^ 4 / c 0 ^ 4)) ^ 2), ← mul_assoc,
        mul_div_assoc, div_self (pow_ne_zero 2 hP0), mul_one]
    refine (pow_le_pow_left₀ zero_le hB 2).trans ?_
    rw [w056908, mul_pow, mul_pow, ← pow_mul, mul_assoc]
    exact mul_le_mul' le_rfl (le_max_left _ _)

theorem w329974 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2)) :
    c 0 ^ 7 * m768693 D δ c 1 = c 1 ^ 7 * m768693 D δ c 0 + 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
      c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) * v132842 D c 2 3 := by
  have w931234 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have w341140 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have w824796 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have w614099 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have w704676 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have w278773 : (0 : Fin 4).succAbove 2 = 3 := rfl
  simp only [m768693, v015178, v132842, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Function.comp,
    w931234, w341140, w824796, w614099, w704676, w278773]
  linear_combination (4 * (D (c 2) * δ (c 3) - D (c 3) * δ (c 2))) * heq +
    (4 * (c 3 * δ (c 2) - c 2 * δ (c 3))) * hd

theorem w228285 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    w409785 D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * m768693 D δ c 1 ^ 2 + v132842 D c 2 3 *
      (c 1 ^ 8 * c 3 * v132842 D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * v132842 D c 2 3)) / c 1 ^ 14 := by
  have w638318 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have w240154 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have w810077 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have w931234 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have w341140 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have w824796 : (1 : Fin 4).succAbove 2 = 3 := rfl
  simp only [w409785, v641011, m768693, v015178, v132842, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Function.comp, w638318, w240154, w810077, w931234, w341140, w824796]

theorem w344353 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2))
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) :
    c 0 ^ 7 * c 1 ^ 14 * (w104755 D δ c - w409785 D δ ![c 0, c 2, c 1, c 3]) =
      -(v132842 D c 2 3 * (2 * c 1 ^ 7 * (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
        c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) * m768693 D δ c 0 + v132842 D c 2 3 *
        ((4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) ^ 2 +
          (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)))) := by
  have hm := w329974 D δ c heq hd
  rw [w228285, w104755]
  set H := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
  set m0 := m768693 D δ c 0
  set m1 := m768693 D δ c 1
  have hc : c 0 ^ 7 * c 1 ^ 14 * ((m0 ^ 2 + c 1 * c 2 * v132842 D c 1 3 * v132842 D c 2 3) / c 0 ^ 7 -
      (c 0 ^ 7 * m1 ^ 2 + v132842 D c 2 3 * (c 1 ^ 8 * c 3 * v132842 D c 0 2 +
        (c 0 ^ 8 - c 2 ^ 8) * c 0 * v132842 D c 2 3)) / c 1 ^ 14) =
      c 1 ^ 14 * (m0 ^ 2 + c 1 * c 2 * v132842 D c 1 3 * v132842 D c 2 3) - c 0 ^ 7 *
      (c 0 ^ 7 * m1 ^ 2 + v132842 D c 2 3 * (c 1 ^ 8 * c 3 * v132842 D c 0 2 +
        (c 0 ^ 8 - c 2 ^ 8) * c 0 * v132842 D c 2 3)) := by
    field_simp
  rw [hc]
  simp only [v132842] at hm ⊢
  linear_combination (-(c 0 ^ 7 * m1 + c 1 ^ 7 * m0 + H * (c 2 * D (c 3) - c 3 * D (c 2)))) * hm +
    (c 2 * D (c 3) - c 3 * D (c 2)) * c 1 ^ 8 * c 2 * c 3 * hd -
    (c 2 * D (c 3) - c 3 * D (c 2)) * c 1 ^ 8 * c 2 * D (c 3) * heq

theorem w634456 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  have w376869 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ w376869
  linear_combination h

theorem w737626 {F : Type} [Field F] [CharZero F] (w : Valuation F Γ) (a b e d H : F)
    (heq : a ^ 2 + d ^ 2 = b ^ 2 + e ^ 2) (u Q : Γ) (ha : w a ≤ u) (hb : w b ≤ u) (he : w e ≤ u)
    (hd : w d ≤ u) (h2 : w 2 ≤ 1) (hPQ : w (a - b) ≤ Q) (w268380 : w 2 * u ≤ Q) (w659561 : Q ≤ u)
    (hrel : w (H + (a + d - b - e) ^ 2 / 2) ≤ w 2 * (u * u)) :
    w H ≤ Q * u ∧ w (H ^ 2 + (a ^ 2 - b ^ 2) * (a ^ 2 - e ^ 2)) ≤ w 2 * (Q * u * u * u) := by
  have hG : (a + d - b - e) ^ 2 / 2 = (a - b) * (a - e) + (a + d - b - e) * d := by
    linear_combination (-1 / 2 : F) * heq
  have w238992 : (a + d - b - e) ^ 2 = 2 * ((a + d - b - e) ^ 2 / 2) := by ring
  generalize (a + d - b - e) ^ 2 / 2 = G at hG w238992 hrel
  have w577635 : w (a - b) ≤ u := Valuation.map_sub_le _ ha hb
  have w286941 : w (a - e) ≤ u := Valuation.map_sub_le _ ha he
  have w904687 : w (a + d - b - e) ≤ u :=
    Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ ha hd) hb) he
  have w089491 : w (a + d - b - e) ≤ Q := by
    by_contra hlt
    push Not at hlt
    have hEpos : 0 < w (a + d - b - e) := lt_of_le_of_lt zero_le hlt
    have hGE : w G ≤ w (a + d - b - e) * u := by
      rw [hG]
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul]; exact mul_le_mul' (hPQ.trans hlt.le) w286941
      · rw [map_mul]; exact mul_le_mul_right hd _
    have hsq : w (a + d - b - e) * w (a + d - b - e) ≤ w (a + d - b - e) * (w 2 * u) := by
      calc w (a + d - b - e) * w (a + d - b - e) = w 2 * w G := by
            rw [← map_mul, ← map_mul, ← sq, w238992]
        _ ≤ w 2 * (w (a + d - b - e) * u) := mul_le_mul_right hGE _
        _ = w (a + d - b - e) * (w 2 * u) := mul_left_comm _ _ _
    exact absurd ((le_of_mul_le_mul_left hsq hEpos).trans w268380) (not_le.mpr hlt)
  have w202065 : w G ≤ Q * u := by
    rw [hG]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]; exact mul_le_mul' hPQ w286941
    · rw [map_mul]; exact mul_le_mul' w089491 hd
  have w473012 : w 2 * (u * u) ≤ Q * u := by
    rw [← mul_assoc]; exact mul_le_mul_left w268380 u
  have hH : w H ≤ Q * u := by
    have h' : H = (H + G) - G := by ring
    rw [h']; exact Valuation.map_sub_le _ (hrel.trans w473012) w202065
  refine ⟨hH, ?_⟩
  have hK : H ^ 2 + (a ^ 2 - b ^ 2) * (a ^ 2 - e ^ 2) = (H + G) * (H + G - 2 * G) +
      2 * ((a - b) * (a - b) * (a - e) * (a - e) + (a - b) * (a - e) * (a + d - b - e) * d +
        G * d * d + (a - b) * a * a * (a - e) * 2 -
          (a - b) * a * (a - e) * ((a - b) + (a - e))) := by
    linear_combination (G + (a - b) * (a - e) + (a + d - b - e) * d) * hG + d * d * w238992
  rw [hK]
  have w119071 : w (2 * G) ≤ w 2 * (u * u) := by
    rw [map_mul]; exact mul_le_mul_right (w202065.trans (mul_le_mul_left w659561 u)) _
  have w728137 : w ((H + G) * (H + G - 2 * G)) ≤ w 2 * (Q * u * u * u) := by
    rw [map_mul]
    calc w (H + G) * w (H + G - 2 * G) ≤ (w 2 * (u * u)) * (w 2 * (u * u)) :=
          mul_le_mul' hrel (Valuation.map_sub_le _ hrel w119071)
      _ = w 2 * (w 2 * u * u * u * u) := by ac_rfl
      _ ≤ w 2 * (Q * u * u * u) :=
          mul_le_mul_right (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left w268380 u) u) u) _
  have w594884 : w ((a - b) * (a - b) * (a - e) * (a - e) + (a - b) * (a - e) * (a + d - b - e) * d +
        G * d * d + (a - b) * a * a * (a - e) * 2 - (a - b) * a * (a - e) * ((a - b) + (a - e)))
      ≤ Q * u * u * u := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_add_le _ ?_ ?_) ?_) ?_) ?_
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ w577635) w286941) w286941
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ w286941) w904687) hd
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' w202065 hd) hd
    · simp only [map_mul]
      calc w (a - b) * w a * w a * w (a - e) * w 2 ≤ Q * u * u * u * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ ha) ha) w286941) h2
        _ = Q * u * u * u := mul_one _
    · simp only [map_mul]
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ ha) w286941) (Valuation.map_add_le _ w577635 w286941)
  refine Valuation.map_add_le _ w728137 ?_
  rw [map_mul]; exact mul_le_mul_right w594884 _

theorem w736111 (a t q n : Γ) :
    a * n ^ 7 * (q * n ^ 4) * (t * n ^ 3) = a * t * q * n ^ 14 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem w027843 (a t q n : Γ) :
    t * n ^ 2 * (a * (q * n ^ 4 * n ^ 4 * n ^ 4)) = a * t * q * n ^ 14 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem w879087 (n x : Γ) : n ^ 16 * (n * x * n ^ 4) = n ^ 7 * n ^ 14 * x := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem w544130 (a t q n : Γ) :
    t * n ^ 2 * (a * t * q * n ^ 14) = n ^ 16 * (a * t * t * q) := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem w455773 (a t n : Γ) :
    (a * t * t * (a * n ^ 4)) ^ 2 = a ^ 2 * (a * t ^ 2) ^ 2 * n ^ 8 := by
  simp only [pow_succ, pow_zero, one_mul, mul_pow, mul_assoc, mul_comm, mul_left_comm]

theorem w746721 (a t p b n : Γ) (h : b * n ^ 8 = p * p) :
    (a * t * t * p) ^ 2 = a ^ 2 * (t ^ 4 * b) * n ^ 8 := by
  rw [show a ^ 2 * (t ^ 4 * b) * n ^ 8 = a ^ 2 * t ^ 4 * (b * n ^ 8) by simp only [mul_assoc], h]
  simp only [pow_succ, pow_zero, one_mul, mul_pow, mul_assoc, mul_comm, mul_left_comm]

theorem w352992 (a n : Γ) : a * a * n ^ 8 = a * n ^ 4 * (a * n ^ 4) := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem w337209 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (c : Fin 4 → F) (hs : w897359 D c) (hr : w022940 D w δ c) (he : ¬ e721402 w c < 1) :
    (n746359 w c * w (w104755 D δ c - w409785 D δ ![c 0, c 2, c 1, c 3])) ^ 2 ≤
      w 2 ^ 2 * max (p531163 D w c) ((w 2 * f670928 D w c ^ 2) ^ 2) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w713276 := hs.ne
  have heq := hs.eq
  have hd := w634456 D c heq
  have hk := w344353 D δ c heq hd (w713276 0) (w713276 1)
  have hrel := (hR K F w δ h2 hap).1 c heq
  rw [w022940, if_neg he] at hr
  obtain ⟨-, hnb, -, hjm⟩ := hr
  have hle : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hpos : ∀ i, 0 < w (c i) := fun i => by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (w713276 i)
  have w143865 : 0 < n746359 w c := (hpos 0).trans_le (hle 0)
  have hnk : ∀ k : ℕ, 0 < n746359 w c ^ k := fun k => zero_lt_iff.mpr (pow_ne_zero k w143865.ne')
  have w284416 : e721402 w c = 1 :=
    le_antisymm ((div_le_one₀ w143865).mpr (max_le (hle 0) (hle 1))) (not_lt.mp he)
  have hmax : max (w (c 0)) (w (c 1)) = n746359 w c := (div_eq_one_iff_eq w143865.ne').mp w284416
  have hbe : w (c 0 ^ 8 - c 1 ^ 8) < n746359 w c ^ 8 := by
    have h := hnb
    rwa [o097893, v641011, div_lt_one₀ (hnk 8)] at h
  have w729378 : w (c 0) = n746359 w c := by
    by_contra h
    have hlt : w (c 0) < n746359 w c := lt_of_le_of_ne (hle 0) h
    have h1 : w (c 1) = n746359 w c := by
      rcases max_choice (w (c 0)) (w (c 1)) with h' | h' <;> rw [h'] at hmax
      · exact absurd hmax h
      · exact hmax
    have w376869 : w (c 0 ^ 8 - c 1 ^ 8) = n746359 w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right, Valuation.map_pow, h1]
      rw [Valuation.map_pow, Valuation.map_pow, h1]
      exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    exact absurd w376869 hbe.ne
  have w709795 : w (c 1) = n746359 w c := by
    by_contra h
    have hlt : w (c 1) < n746359 w c := lt_of_le_of_ne (hle 1) h
    have w376869 : w (c 0 ^ 8 - c 1 ^ 8) = n746359 w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow, w729378]
      rw [Valuation.map_pow, Valuation.map_pow, w729378]
      exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    exact absurd w376869 hbe.ne
  have w618899 : ∀ i j, w (v132842 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by
    intro i j
    rw [f670928, div_mul_cancel₀ _ (hnk 2).ne']
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hm0 : w (m768693 D δ c 0) ≤ f670928 D w c * n746359 w c ^ 3 := by
    have h : w544947 D w δ c 0 ≤ f670928 D w c :=
      (Finset.le_sup (f := w544947 D w δ c) (Finset.mem_univ 0)).trans hjm.le
    rwa [w544947, div_le_iff₀ (hnk 3)] at h
  have w558977 : w 2 ≤ 1 := h2.le
  have w148024 : ∀ i, w (c i ^ 4) ≤ n746359 w c ^ 4 := fun i => by
    rw [Valuation.map_pow]; exact pow_le_pow_left' (hle i) 4
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max (w (c 0 ^ 4 - c 1 ^ 4)) (w 2 * n746359 w c ^ 4) := ⟨_, rfl⟩
  have hPQ : w (c 0 ^ 4 - c 1 ^ 4) ≤ Q := hQ ▸ le_max_left _ _
  have w268380 : w 2 * n746359 w c ^ 4 ≤ Q := hQ ▸ le_max_right _ _
  have w659561 : Q ≤ n746359 w c ^ 4 := by
    rw [hQ]
    refine max_le (Valuation.map_sub_le _ (w148024 0) (w148024 1)) ?_
    calc w 2 * n746359 w c ^ 4 ≤ 1 * n746359 w c ^ 4 := mul_le_mul_left w558977 _
      _ = n746359 w c ^ 4 := one_mul _
  have w881007 : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) ≤
      w 2 * (n746359 w c ^ 4 * n746359 w c ^ 4) := by
    rw [← pow_add]; exact hrel
  obtain ⟨hH, hX⟩ := w737626 w (c 0 ^ 4) (c 1 ^ 4) (c 2 ^ 4) (c 3 ^ 4) _
    (by linear_combination heq) _ _ (w148024 0) (w148024 1) (w148024 2) (w148024 3) w558977 hPQ w268380 w659561 w881007
  have w917417 : (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      ((c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2) * ((c 0 ^ 4) ^ 2 - (c 2 ^ 4) ^ 2) := by ring
  rw [w917417] at hk
  generalize 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
    c 2 ^ 7 * δ (c 2)) = H at hk hH hX
  obtain ⟨T, hT⟩ : ∃ T, T = f670928 D w c := ⟨_, rfl⟩
  rw [← hT] at w618899 hm0
  have hA : w (2 * c 1 ^ 7 * H * m768693 D δ c 0) ≤ w 2 * T * Q * n746359 w c ^ 14 := by
    rw [map_mul, map_mul, map_mul, Valuation.map_pow, w709795]
    calc w 2 * n746359 w c ^ 7 * w H * w (m768693 D δ c 0) ≤
          w 2 * n746359 w c ^ 7 * (Q * n746359 w c ^ 4) * (T * n746359 w c ^ 3) :=
          mul_le_mul' (mul_le_mul_right hH _) hm0
      _ = w 2 * T * Q * n746359 w c ^ 14 := w736111 _ _ _ _
  have hB : w (v132842 D c 2 3 * (H ^ 2 + ((c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2) *
      ((c 0 ^ 4) ^ 2 - (c 2 ^ 4) ^ 2))) ≤ w 2 * T * Q * n746359 w c ^ 14 := by
    rw [map_mul]
    calc _ ≤ T * n746359 w c ^ 2 * (w 2 * (Q * n746359 w c ^ 4 * n746359 w c ^ 4 * n746359 w c ^ 4)) :=
          mul_le_mul' (w618899 2 3) hX
      _ = w 2 * T * Q * n746359 w c ^ 14 := w027843 _ _ _ _
  have hY : w (c 0 ^ 7 * c 1 ^ 14 * (w104755 D δ c - w409785 D δ ![c 0, c 2, c 1, c 3])) ≤
      T * n746359 w c ^ 2 * (w 2 * T * Q * n746359 w c ^ 14) := by
    rw [hk, Valuation.map_neg, map_mul]
    exact mul_le_mul' (w618899 2 3) (Valuation.map_add_le _ hA hB)
  rw [map_mul, map_mul, Valuation.map_pow, Valuation.map_pow, w729378, w709795] at hY
  obtain ⟨x, hx⟩ : ∃ x, x = w (w104755 D δ c - w409785 D δ ![c 0, c 2, c 1, c 3]) := ⟨_, rfl⟩
  rw [← hx] at hY ⊢
  have hfin : n746359 w c * x * n746359 w c ^ 4 ≤ w 2 * T * T * Q := by
    refine le_of_mul_le_mul_left ?_ (hnk 16)
    calc n746359 w c ^ 16 * (n746359 w c * x * n746359 w c ^ 4) = n746359 w c ^ 7 * n746359 w c ^ 14 * x :=
          w879087 _ _
      _ ≤ T * n746359 w c ^ 2 * (w 2 * T * Q * n746359 w c ^ 14) := hY
      _ = n746359 w c ^ 16 * (w 2 * T * T * Q) := w544130 _ _ _ _
  have hsq : (n746359 w c * x) ^ 2 * n746359 w c ^ 8 ≤ (w 2 * T * T * Q) ^ 2 := by
    calc (n746359 w c * x) ^ 2 * n746359 w c ^ 8 = (n746359 w c * x * n746359 w c ^ 4) ^ 2 := by
          rw [mul_pow _ (n746359 w c ^ 4), ← pow_mul]
      _ ≤ _ := pow_le_pow_left' hfin 2
  refine le_of_mul_le_mul_right (hsq.trans ?_) (hnk 8)
  rw [← hT]
  rcases le_or_gt (w (c 0 ^ 4 - c 1 ^ 4)) (w 2 * n746359 w c ^ 4) with hc | hc
  · rw [hQ.trans (max_eq_right hc), w455773]
    exact mul_le_mul_left (mul_le_mul_right (le_max_right _ _) _) _
  · rw [hQ.trans (max_eq_left hc.le)]
    have w957186 : w (2 * c 1 ^ 4) < w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [map_mul, Valuation.map_pow, w709795]; exact hc
    have w155652 : w (c 0 ^ 8 - c 1 ^ 8) = w (c 0 ^ 4 - c 1 ^ 4) * w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [show c 0 ^ 8 - c 1 ^ 8 = (c 0 ^ 4 - c 1 ^ 4) * ((c 0 ^ 4 - c 1 ^ 4) + 2 * c 1 ^ 4) by
        ring, map_mul, w.map_add_eq_of_lt_left w957186]
    have w436856 : o097893 w c * n746359 w c ^ 8 = w (c 0 ^ 4 - c 1 ^ 4) * w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [o097893, v641011, div_mul_cancel₀ _ (hnk 8).ne', w155652]
    have hP0 : w (c 0 ^ 4 - c 1 ^ 4) ≠ 0 := (lt_of_le_of_lt zero_le hc).ne'
    have w942893 : o097893 w c ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at w436856
      exact mul_ne_zero hP0 hP0 w436856.symm
    have h4 : w (4 : F) = w 2 * w 2 := by rw [← map_mul]; norm_num
    have w974138 : w 4 ≤ o097893 w c := by
      rw [o097893, v641011, le_div_iff₀ (hnk 8), h4, w155652, w352992]
      exact mul_le_mul' hc.le hc.le
    have w056908 : p531163 D w c = T ^ 4 * o097893 w c := by
      rw [p531163, w284416, ← hT]
      simp only [one_pow, one_mul, mul_one]
      rw [max_eq_left w974138, pow_two, ← mul_assoc, mul_div_cancel_right₀ _ w942893]
    rw [w746721 _ _ _ _ _ w436856, ← w056908]
    exact mul_le_mul_left (mul_le_mul_right (le_max_left _ _) _) _

theorem w735803 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) : m768693 D δ (w023256 c) 0 = m768693 D δ c 2 := by
  unfold m768693
  congr 1
  simp [v015178, w023256, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem w444225 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hb : c 0 ≠ 0) : n746359 w c ≠ 0 :=
  (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))).ne'

theorem w765103 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hb : c 0 ≠ 0) :
    S.w579066 (m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) ≤
      S.w579066 8 * max (w153357 D S.w579066 c) (e721402 S.w579066 c * f670928 D S.w579066 c) * n746359 S.w579066 c ^ 3 := by
  have hn := w444225 S.w579066 c hb
  have hle : ∀ i, S.w579066 (c i) ≤ n746359 S.w579066 c := fun i =>
    Finset.le_sup (f := fun i => S.w579066 (c i)) (Finset.mem_univ i)
  have w618899 : ∀ i j, S.w579066 (v132842 D c i j) ≤ f670928 D S.w579066 c * n746359 S.w579066 c ^ 2 := by
    intro i j
    unfold f670928; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hpn : S.w579066 (v132842 D c 0 1) = w153357 D S.w579066 c * n746359 S.w579066 c ^ 2 := by
    unfold w153357; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  have hem : max (S.w579066 (c 0)) (S.w579066 (c 1)) = e721402 S.w579066 c * n746359 S.w579066 c := by
    unfold e721402; rw [div_mul_cancel₀ _ hn]
  have w694113 : n746359 S.w579066 c ^ 3 = n746359 S.w579066 c * n746359 S.w579066 c ^ 2 := pow_succ' (n746359 S.w579066 c) 2
  have small : ∀ i, i = 0 ∨ i = 1 → ∀ j l, S.w579066 (c i) * S.w579066 (v132842 D c j l) ≤
      max (w153357 D S.w579066 c) (e721402 S.w579066 c * f670928 D S.w579066 c) * n746359 S.w579066 c ^ 3 := by
    intro i hi j l
    have hc : S.w579066 (c i) ≤ e721402 S.w579066 c * n746359 S.w579066 c := by
      rw [← hem]
      rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    calc S.w579066 (c i) * S.w579066 (v132842 D c j l)
        ≤ (e721402 S.w579066 c * n746359 S.w579066 c) * (f670928 D S.w579066 c * n746359 S.w579066 c ^ 2) := mul_le_mul' hc (w618899 j l)
      _ = e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3 := by rw [w694113]; ac_rfl
      _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
  have w641148 : S.w579066 (c 3) * S.w579066 (v132842 D c 0 1) ≤
      max (w153357 D S.w579066 c) (e721402 S.w579066 c * f670928 D S.w579066 c) * n746359 S.w579066 c ^ 3 := by
    calc S.w579066 (c 3) * S.w579066 (v132842 D c 0 1) ≤ n746359 S.w579066 c * (w153357 D S.w579066 c * n746359 S.w579066 c ^ 2) := by
          rw [hpn]; exact mul_le_mul_left (hle 3) _
      _ = w153357 D S.w579066 c * n746359 S.w579066 c ^ 3 := by rw [w694113]; ac_rfl
      _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
  have h := w307399 S d c 2
  have s0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have s1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have s2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  rw [s0, s1, s2] at h
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right
    (max_le (max_le w641148 (small 1 (Or.inr rfl) 0 3)) (small 0 (Or.inl rfl) 1 3)) _

theorem w790202 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F) (E M : Γ) (h0 : S.w579066 (c 0) = n746359 S.w579066 c)
    (hu : S.w579066 (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) ≤ S.w579066 8 * E * n746359 S.w579066 c ^ 3)
    (hm : S.w579066 (m768693 D S.δ0 c 0) = M * n746359 S.w579066 c ^ 3) :
    n746359 S.w579066 c * S.w579066 (w104755 D (S.δ d) c - w104755 D S.δ0 c) ≤
      S.w579066 8 * E * max (S.w579066 8 * E) (S.w579066 2 * M) := by
  by_cases hn : n746359 S.w579066 c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : w104755 D (S.δ d) c - w104755 D S.δ0 c =
      (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) *
        ((m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) + 2 * m768693 D S.δ0 c 0) / c 0 ^ 7 := by
    unfold w104755; rw [← w439136]; ring
  have hp := w659437 S.w579066 _ _ _ _ _ hu hm
  rw [e, map_div₀, map_pow, h0]
  have hpos : (0 : Γ) < n746359 S.w579066 c ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  calc n746359 S.w579066 c * (S.w579066 ((m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) *
        ((m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) + 2 * m768693 D S.δ0 c 0)) / n746359 S.w579066 c ^ 7)
      ≤ n746359 S.w579066 c * (S.w579066 8 * E * max (S.w579066 8 * E) (S.w579066 2 * M) *
          (n746359 S.w579066 c ^ 3 * n746359 S.w579066 c ^ 3) / n746359 S.w579066 c ^ 7) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right hp (le_of_lt hpos)
    _ = _ := by
        have w586233 : n746359 S.w579066 c ^ 7 = n746359 S.w579066 c * (n746359 S.w579066 c ^ 3 * n746359 S.w579066 c ^ 3) := by
          rw [← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), w586233]
        ac_rfl

theorem w764573 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F) (E : Γ) (h2 : S.w579066 (c 2) = n746359 S.w579066 c)
    (hu : S.w579066 (m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) ≤ S.w579066 8 * E * n746359 S.w579066 c ^ 3) :
    n746359 S.w579066 c * S.w579066 (w409785 D (S.δ d) c - w409785 D S.δ0 c) ≤
      S.w579066 8 * E * max (S.w579066 8 * E) (S.w579066 2 * w544947 D S.w579066 S.δ0 c 2) := by
  by_cases hn : n746359 S.w579066 c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : w409785 D (S.δ d) c - w409785 D S.δ0 c = c 0 ^ 7 *
      ((m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) *
        ((m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) + 2 * m768693 D S.δ0 c 2)) / c 2 ^ 14 := by
    unfold w409785; rw [← w439136]; ring
  have hm : S.w579066 (m768693 D S.δ0 c 2) = w544947 D S.w579066 S.δ0 c 2 * n746359 S.w579066 c ^ 3 := by
    unfold w544947; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hp := w659437 S.w579066 _ _ _ _ _ hu hm
  have h0 : S.w579066 (c 0) ≤ n746359 S.w579066 c :=
    Finset.le_sup (f := fun j => S.w579066 (c j)) (Finset.mem_univ 0)
  rw [e, map_div₀, map_mul, map_pow, map_pow, h2]
  have hpos : (0 : Γ) < n746359 S.w579066 c ^ 14 := pow_pos (zero_lt_iff.mpr hn) 14
  calc n746359 S.w579066 c * (S.w579066 (c 0) ^ 7 * S.w579066 ((m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) *
        ((m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) + 2 * m768693 D S.δ0 c 2)) / n746359 S.w579066 c ^ 14)
      ≤ n746359 S.w579066 c * (n746359 S.w579066 c ^ 7 * (S.w579066 8 * E *
          max (S.w579066 8 * E) (S.w579066 2 * w544947 D S.w579066 S.δ0 c 2) *
          (n746359 S.w579066 c ^ 3 * n746359 S.w579066 c ^ 3)) / n746359 S.w579066 c ^ 14) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right (mul_le_mul' (pow_le_pow_left₀ zero_le h0 7) hp)
          (le_of_lt hpos)
    _ = _ := by
        have w155865 : n746359 S.w579066 c ^ 14 =
            n746359 S.w579066 c * (n746359 S.w579066 c ^ 7 * (n746359 S.w579066 c ^ 3 * n746359 S.w579066 c ^ 3)) := by
          rw [← pow_add, ← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), w155865]
        ac_rfl

theorem w826486 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : w897359 D c) (he : e721402 S.w579066 c < 1) (x0 : Γ)
    (h1 : S.w579066 64 * max (w153357 D S.w579066 c) (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 2 ≤ x0)
    (h2 : S.w579066 16 * max (w153357 D S.w579066 c) (e721402 S.w579066 c * f670928 D S.w579066 c) * w544947 D S.w579066 S.δ0 c 2 ≤ x0)
    (k : Fin 4) (hk : k = 0 ∨ k = 2) :
    w553964 (max (w743370 D (S.w d) (S.δ d) (w021641 k c)) x0) =
      w553964 (max (w743370 D S.w579066 S.δ0 (w021641 k c)) x0) := by
  have hb := hs.ne 0
  have hn := w444225 S.w579066 c hb
  obtain ⟨w702372, l1⟩ := w869117 S.w579066 c hb he
  obtain ⟨e2, w694113⟩ := w016318 S.w579066 c hs.eq 2 3 (by decide) fun m h2 h3 => by
    fin_cases m
    · exact w702372
    · exact l1
    · exact absurd rfl h2
    · exact absurd rfl h3
  have hu := w765103 S d c hb
  have t := w908367 S d c hs.eq hb he
  set E := max (w153357 D S.w579066 c) (e721402 S.w579066 c * f670928 D S.w579066 c) with hE
  have hfin : S.w579066 8 * E * max (S.w579066 8 * E) (S.w579066 2 * w544947 D S.w579066 S.δ0 c 2) ≤ x0 := by
    have w008945 : S.w579066 64 = S.w579066 8 * S.w579066 8 := by rw [← map_mul]; norm_num
    have w306891 : S.w579066 16 = S.w579066 8 * S.w579066 2 := by rw [← map_mul]; norm_num
    rcases le_total (S.w579066 8 * E) (S.w579066 2 * w544947 D S.w579066 S.δ0 c 2) with m | m
    · rw [max_eq_right m]; refine le_trans (le_of_eq ?_) h2; rw [w306891]; ac_rfl
    · rw [max_eq_left m]; refine le_trans (le_of_eq ?_) h1; rw [w008945, pow_two]; ac_rfl
  rcases hk with rfl | rfl
  · have w450000 : w021641 0 c = c := rfl
    have t0 := t 0 0
    have t2 := t 0 2
    rw [w450000] at t0 t2 ⊢
    refine w267073 S d c x0 t0 t2 (fun h => absurd h w702372.ne)
      (fun _ => (w764573 S d c E e2 hu).trans hfin) (fun _ h => absurd e2 h)
  · have w475049 : w021641 2 c = w023256 c := rfl
    have t0 := t 2 0
    have t2 := t 2 2
    rw [w475049] at t0 t2 ⊢
    have nb : n746359 S.w579066 (w023256 c) = n746359 S.w579066 c := w871702 S.w579066 c 2
    have w918091 : S.w579066 (w023256 c 0) = n746359 S.w579066 (w023256 c) := by rw [nb]; exact e2
    have hu' : S.w579066 (m768693 D (S.δ d) (w023256 c) 0 - m768693 D S.δ0 (w023256 c) 0) ≤
        S.w579066 8 * E * n746359 S.w579066 (w023256 c) ^ 3 := by
      rw [w735803, w735803, nb]; exact hu
    have hm' : S.w579066 (m768693 D S.δ0 (w023256 c) 0) =
        w544947 D S.w579066 S.δ0 c 2 * n746359 S.w579066 (w023256 c) ^ 3 := by
      rw [w735803, nb]; unfold w544947; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
    refine w267073 S d (w023256 c) x0 t0 t2
      (fun _ => (w790202 S d (w023256 c) E _ w918091 hu' hm').trans hfin)
      (fun h => absurd (h.trans nb) w702372.ne) (fun h _ => absurd w918091 h)

theorem w547210 (n : Γ) : n ^ 3 = n * n ^ 2 := by rw [← pow_succ']

theorem w933014 {x y A B X n : Γ} (hx : x ≤ A * n) (hy : y ≤ B * n ^ 2)
    (h : A * B ≤ X) : x * y ≤ X * n ^ 3 :=
  calc x * y ≤ A * n * (B * n ^ 2) := mul_le_mul' hx hy
    _ = A * B * n ^ 3 := by rw [w547210]; ac_rfl
    _ ≤ X * n ^ 3 := mul_le_mul' h le_rfl

theorem w944325 {a b : Γ} (h : a < b) : a * a < b * b :=
  lt_of_le_of_lt (mul_le_mul' le_rfl h.le)
    (mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h))

theorem w265930 {a E M x0 : Γ} (h3 : a * a * E ^ 4 ≤ x0 ^ 2) (h : x0 < a * E * M) :
    E < M := by
  by_contra hc
  push Not at hc
  have h' : x0 < a * E * E := h.trans_le (mul_le_mul' le_rfl hc)
  have hx := pow_lt_pow_left₀ h' zero_le two_ne_zero
  have e : (a * E * E) ^ 2 = a * a * E ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e] at hx
  exact lt_irrefl _ (h3.trans_lt hx)

theorem w726849 {a E M x0 mu r B : Γ} (w952903 : mu ≤ r)
    (h4 : a * a * r * B * E ^ 3 ≤ x0 ^ 2) (h : x0 < mu * (a * E * M)) : B * E < mu * M ^ 2 := by
  by_contra hc
  push Not at hc
  have hx := pow_lt_pow_left₀ h zero_le two_ne_zero
  have e : (mu * (a * E * M)) ^ 2 = a * a * E * E * mu * (mu * M ^ 2) := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have le : a * a * E * E * mu * (mu * M ^ 2) ≤ a * a * r * B * E ^ 3 :=
    calc a * a * E * E * mu * (mu * M ^ 2) ≤ a * a * E * E * mu * (B * E) :=
          mul_le_mul' le_rfl hc
      _ ≤ a * a * E * E * r * (B * E) := mul_le_mul' (mul_le_mul' le_rfl w952903) le_rfl
      _ = a * a * r * B * E ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e] at hx
  exact lt_irrefl _ ((hx.trans_le le).trans_le h4)

theorem w770722 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 ≤ 1)
    (q u m O t : F) (n E mu M x0 : Γ) (j : ℕ) (hn : n ≠ 0) (hq : v q = mu * n ^ j)
    (ht : v t = n ^ (j + 7)) (w952903 : mu ≤ 1) (hu : v u ≤ v 8 * E * n ^ 3)
    (hm : v m = M * n ^ 3) (h1 : v 64 * E ^ 2 ≤ x0)
    (hO : x0 < mu * (v 16 * E * M) → v O < v q * v m ^ 2) :
    n * v (q * (u * (u + 2 * m)) / t) ≤ x0 ∨
      v (q * (u * (u + 2 * m)) / t) < v ((q * m ^ 2 + O) / t) := by
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have htp : (0 : Γ) < v t := by rw [ht]; exact pow_pos (zero_lt_iff.mpr hn) _
  have w482186 : v 64 = v 8 * v 8 := by rw [← map_mul]; norm_num
  have w301197 : v 16 = v 8 * v 2 := by rw [← map_mul]; norm_num
  have w734877 : v 8 = v 2 * v 4 := by rw [← map_mul]; norm_num
  by_cases hA : mu * (v 16 * E * M) ≤ x0
  · left
    have hp := w659437 v u m (v 8 * E) M n hu hm
    have hmax : mu * (v 8 * E * max (v 8 * E) (v 2 * M)) ≤ x0 := by
      rcases le_total (v 8 * E) (v 2 * M) with hl | hl
      · rw [max_eq_right hl]
        calc mu * (v 8 * E * (v 2 * M)) = mu * (v 16 * E * M) := by rw [w301197]; ac_rfl
          _ ≤ x0 := hA
      · rw [max_eq_left hl]
        calc mu * (v 8 * E * (v 8 * E)) ≤ v 8 * E * (v 8 * E) :=
              mul_le_of_le_one_left zero_le w952903
          _ = v 64 * E ^ 2 := by rw [w482186, pow_two]; ac_rfl
          _ ≤ x0 := h1
    refine le_trans ?_ hmax
    rw [map_div₀, map_mul, hq, ht]
    have w586233 : n ^ (j + 7) = n ^ j * (n * (n ^ 3 * n ^ 3)) := by
      rw [pow_add]; congr 1; rw [← pow_add, ← pow_succ']
    calc n * (mu * n ^ j * v (u * (u + 2 * m)) / n ^ (j + 7))
        ≤ n * (mu * n ^ j * (v 8 * E * max (v 8 * E) (v 2 * M) * (n ^ 3 * n ^ 3)) /
            n ^ (j + 7)) :=
          mul_le_mul' le_rfl ((div_le_div_iff_of_pos_right (ht ▸ htp)).mpr
            (mul_le_mul' le_rfl hp))
      _ = mu * (v 8 * E * max (v 8 * E) (v 2 * M)) := by
          rw [mul_div_assoc', div_eq_iff (ne_of_gt (ht ▸ htp)), w586233]
          ac_rfl
  · right
    push Not at hA
    have w494166 := hO hA
    have w190203 : v q ≠ 0 := fun e => by
      rw [e, zero_mul] at w494166
      exact absurd w494166 (not_lt_of_ge zero_le)
    have w325834 : v 4 * E < M := by
      have w556110 : mu * (v 16 * E * M) ≤ v 16 * E * M := mul_le_of_le_one_left zero_le w952903
      have : v 16 * E * (v 4 * E) < v 16 * E * M := by
        calc v 16 * E * (v 4 * E) = v 64 * E ^ 2 := by
              rw [show v 64 = v 16 * v 4 by rw [← map_mul]; norm_num, pow_two]; ac_rfl
          _ ≤ x0 := h1
          _ < v 16 * E * M := hA.trans_le w556110
      exact lt_of_mul_lt_mul_left' this
    have hum : v u < v m := by
      calc v u ≤ v 8 * E * n ^ 3 := hu
        _ ≤ v 4 * E * n ^ 3 := by
            rw [w734877, mul_assoc (v 2)]
            exact mul_le_mul' (mul_le_of_le_one_left zero_le h2) le_rfl
        _ < M * n ^ 3 := mul_lt_mul_of_pos_right w325834 hn3
        _ = v m := hm.symm
    have hmp : (0 : Γ) < v m := lt_of_le_of_lt zero_le hum
    have w271595 : v (u + 2 * m) ≤ v m := by
      refine (v.map_add _ _).trans (max_le hum.le ?_)
      rw [map_mul]; exact mul_le_of_le_one_left zero_le h2
    have w062084 : v O < v (q * m ^ 2) := by rw [map_mul, map_pow]; exact w494166
    have hlt : v (q * (u * (u + 2 * m))) < v (q * m ^ 2 + O) := by
      rw [v.map_add_eq_of_lt_left w062084, map_mul, map_mul, map_mul, map_pow, pow_two]
      refine mul_lt_mul_of_pos_left ?_ (zero_lt_iff.mpr w190203)
      exact lt_of_le_of_lt (mul_le_mul' le_rfl w271595) (mul_lt_mul_of_pos_right hum hmp)
    rw [map_div₀, map_div₀]
    exact (div_lt_div_iff_of_pos_right htp).mpr hlt

theorem w283515 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ) (w452804 w425015 : F)
    (h : n746359 S.w579066 c * S.w579066 (w452804 - w425015) ≤ x0 ∨ S.w579066 (w452804 - w425015) < S.w579066 w425015) :
    w553964 (max (n746359 (S.w d) c * S.w d w452804) x0) = w553964 (max (n746359 S.w579066 c * S.w579066 w425015) x0) := by
  rcases h with h | h
  · exact w810870 S d c x0 _ _ h
  · rw [w503359 ((w031903 (w171405 S d) c).mul (w171405 S d w452804)),
      Valuation.map_eq_of_sub_lt S.w579066 h]

theorem w049755 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : w897359 D c) (he : e721402 w c < 1) :
    w (c 0) < n746359 w c ∧ w (c 1) < n746359 w c ∧ w (c 2) = n746359 w c ∧ w (c 3) = n746359 w c := by
  obtain ⟨w702372, l1⟩ := w869117 w c (hs.ne 0) he
  obtain ⟨e2, w694113⟩ := w016318 w c hs.eq 2 3 (by decide) fun m h2 h3 => by
    fin_cases m
    · exact w702372
    · exact l1
    · exact absurd rfl h2
    · exact absurd rfl h3
  exact ⟨w702372, l1, e2, w694113⟩

theorem w893597 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hn : n746359 w c ≠ 0) :
    (∀ i, w (c i) ≤ 1 * n746359 w c) ∧ w (c 0) ≤ e721402 w c * n746359 w c ∧ w (c 1) ≤ e721402 w c * n746359 w c ∧
    (∀ i j, w (v132842 D c i j) ≤ f670928 D w c * n746359 w c ^ 2) ∧
    w (v132842 D c 1 0) ≤ w153357 D w c * n746359 w c ^ 2 := by
  have hm : max (w (c 0)) (w (c 1)) = e721402 w c * n746359 w c := by
    unfold e721402; rw [div_mul_cancel₀ _ hn]
  refine ⟨fun i => ?_, (le_max_left _ _).trans hm.le, (le_max_right _ _).trans hm.le,
    fun i j => ?_, ?_⟩
  · rw [one_mul]; exact Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ i)
  · unfold f670928; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
      (Finset.mem_univ (i, j))
  · have e : v132842 D c 1 0 = -v132842 D c 0 1 := by unfold v132842; ring
    unfold w153357; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn), e, Valuation.map_neg]

theorem w214201 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : w897359 D c) (he : e721402 S.w579066 c < 1) (x0 : Γ)
    (h2 : S.w579066 2 < 1)
    (h1 : S.w579066 64 * max (w153357 D S.w579066 c) (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 2 ≤ x0)
    (h4 : S.w579066 256 * e721402 S.w579066 c ^ 7 * f670928 D S.w579066 c *
      max (w153357 D S.w579066 c) (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 3 ≤ x0 ^ 2) :
    n746359 S.w579066 (w021641 1 c) * S.w579066 (w409785 D (S.δ d) (w021641 1 c) - w409785 D S.δ0 (w021641 1 c)) ≤ x0 ∨
      S.w579066 (w409785 D (S.δ d) (w021641 1 c) - w409785 D S.δ0 (w021641 1 c)) <
        S.w579066 (w409785 D S.δ0 (w021641 1 c)) := by
  obtain ⟨w702372, -, -, w694113⟩ := w049755 S.w579066 c hs he
  have hn : n746359 S.w579066 c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le w702372)
  obtain ⟨w910061, w277002, w747348, bp, w238975⟩ := w893597 D S.w579066 c hn
  rw [w871702]
  obtain ⟨b, hb⟩ : ∃ b, b = w021641 1 c := ⟨_, rfl⟩
  rw [← hb]
  have w450000 : b 0 = c 1 := by rw [hb]; rfl
  have w456038 : b 1 = c 0 := by rw [hb]; rfl
  have w475049 : b 2 = c 3 := by rw [hb]; rfl
  have w303567 : b 3 = c 2 := by rw [hb]; rfl
  have w248954 : v132842 D b 0 1 = v132842 D c 1 0 := by rw [hb]; rfl
  have w061671 : v132842 D b 0 3 = v132842 D c 1 2 := by rw [hb]; rfl
  have w210787 : v132842 D b 1 3 = v132842 D c 0 2 := by rw [hb]; rfl
  set n := n746359 S.w579066 c with hnd
  set E := max (w153357 D S.w579066 c) (e721402 S.w579066 c * f670928 D S.w579066 c) with hE
  have T1 : S.w579066 (c 2) * S.w579066 (v132842 D c 1 0) ≤ E * n ^ 3 :=
    w933014 (w910061 2) w238975 (by rw [one_mul]; exact le_max_left _ _)
  have w074002 : S.w579066 (c 0) * S.w579066 (v132842 D c 1 2) ≤ E * n ^ 3 :=
    w933014 w277002 (bp 1 2) (le_max_right _ _)
  have w561525 : S.w579066 (c 1) * S.w579066 (v132842 D c 0 2) ≤ E * n ^ 3 :=
    w933014 w747348 (bp 0 2) (le_max_right _ _)
  have hdm := w307399 S d b 2
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  rw [s0, s1, s2, w303567, w248954, w456038, w061671, w450000, w210787] at hdm
  have hu : S.w579066 (m768693 D (S.δ d) b 2 - m768693 D S.δ0 b 2) ≤ S.w579066 8 * E * n ^ 3 := by
    rw [mul_assoc]
    exact hdm.trans (mul_le_mul' le_rfl (max_le (max_le T1 w074002) w561525))
  have w124154 : w409785 D (S.δ d) b - w409785 D S.δ0 b = b 0 ^ 7 *
      ((m768693 D (S.δ d) b 2 - m768693 D S.δ0 b 2) *
        ((m768693 D (S.δ d) b 2 - m768693 D S.δ0 b 2) + 2 * m768693 D S.δ0 b 2)) / b 2 ^ 14 := by
    unfold w409785; ring
  have w999366 : w409785 D S.δ0 b = (b 0 ^ 7 * m768693 D S.δ0 b 2 ^ 2 +
      v132842 D b 1 3 * (b 2 ^ 8 * b 3 * v132842 D b 0 1 + v641011 b * b 0 * v132842 D b 1 3)) / b 2 ^ 14 := rfl
  rw [w124154, w999366]
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have w284416 : e721402 S.w579066 c ≤ 1 := he.le
  have w910288 : (S.w579066 (c 1) / n) ^ 7 ≤ e721402 S.w579066 c ^ 7 :=
    pow_le_pow_left₀ zero_le ((div_le_iff₀ (zero_lt_iff.mpr hn)).mpr w747348) 7
  have hq : S.w579066 (b 0 ^ 7) = (S.w579066 (c 1) / n) ^ 7 * n ^ 7 := by
    rw [map_pow, w450000, div_pow, div_mul_cancel₀ _ (pow_ne_zero 7 hn)]
  have ht : S.w579066 (b 2 ^ 14) = n ^ (7 + 7) := by
    show _ = n ^ 14
    rw [map_pow, w475049, w694113]
  have hm : S.w579066 (m768693 D S.δ0 b 2) = S.w579066 (m768693 D S.δ0 b 2) / n ^ 3 * n ^ 3 :=
    (div_mul_cancel₀ _ (pow_ne_zero 3 hn)).symm
  refine w770722 S.w579066 h2.le _ _ _ _ _ n E _ _ x0 7 hn hq ht
    (w910288.trans (pow_le_one₀ zero_le w284416)) hu hm h1 fun hx => ?_
  have w949593 : S.w579066 16 * S.w579066 16 = S.w579066 256 := by rw [← map_mul]; norm_num
  have w110434 : S.w579066 16 * S.w579066 16 * e721402 S.w579066 c ^ 7 * f670928 D S.w579066 c * E ^ 3 ≤ x0 ^ 2 := by
    rw [w949593]; exact h4
  have hlt := w726849 w910288 w110434 hx
  have hbe : S.w579066 (v641011 b) ≤ n ^ 8 := by
    unfold v641011
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_pow, w450000]; exact pow_le_pow_left₀ zero_le ((w910061 _).trans (one_mul n).le) 8
    · rw [map_pow, w456038]; exact pow_le_pow_left₀ zero_le ((w910061 _).trans (one_mul n).le) 8
  have hsum : S.w579066 (b 2 ^ 8 * b 3 * v132842 D b 0 1 + v641011 b * b 0 * v132842 D b 1 3) ≤
      n ^ 8 * (E * n ^ 3) := by
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_mul, map_pow, w475049, w694113, w303567, w248954, mul_assoc]
      exact mul_le_mul' le_rfl T1
    · rw [map_mul, map_mul, w450000, w210787, mul_assoc]
      exact mul_le_mul' hbe w561525
  have hP : S.w579066 (v132842 D b 1 3 * (b 2 ^ 8 * b 3 * v132842 D b 0 1 + v641011 b * b 0 * v132842 D b 1 3)) ≤
      f670928 D S.w579066 c * E * n ^ 13 := by
    rw [map_mul]
    calc S.w579066 (v132842 D b 1 3) * S.w579066 (b 2 ^ 8 * b 3 * v132842 D b 0 1 + v641011 b * b 0 * v132842 D b 1 3)
        ≤ f670928 D S.w579066 c * n ^ 2 * (n ^ 8 * (E * n ^ 3)) :=
          mul_le_mul' (by rw [w210787]; exact bp 0 2) hsum
      _ = f670928 D S.w579066 c * E * n ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine lt_of_le_of_lt hP ?_
  have e : S.w579066 (b 0 ^ 7) * S.w579066 (m768693 D S.δ0 b 2) ^ 2 =
      (S.w579066 (c 1) / n) ^ 7 * (S.w579066 (m768693 D S.δ0 b 2) / n ^ 3) ^ 2 * n ^ 13 := by
    rw [hq]
    conv_lhs => rw [hm]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e]
  exact mul_lt_mul_of_pos_right hlt (pow_pos (zero_lt_iff.mpr hn) 13)

theorem w036572 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : w897359 D c)
    (he : e721402 S.w579066 c < 1) (x0 : Γ) (h2 : S.w579066 2 < 1)
    (h1 : S.w579066 64 * max (w153357 D S.w579066 c) (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 2 ≤ x0)
    (h3 : S.w579066 256 * max (w153357 D S.w579066 c) (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 4 ≤ x0 ^ 2) :
    n746359 S.w579066 (w021641 3 c) * S.w579066 (w104755 D (S.δ d) (w021641 3 c) - w104755 D S.δ0 (w021641 3 c)) ≤ x0 ∨
      S.w579066 (w104755 D (S.δ d) (w021641 3 c) - w104755 D S.δ0 (w021641 3 c)) <
        S.w579066 (w104755 D S.δ0 (w021641 3 c)) := by
  obtain ⟨w702372, -, -, w694113⟩ := w049755 S.w579066 c hs he
  have hn : n746359 S.w579066 c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le w702372)
  obtain ⟨w910061, w277002, w747348, bp, w238975⟩ := w893597 D S.w579066 c hn
  rw [w871702]
  obtain ⟨b, hb⟩ : ∃ b, b = w021641 3 c := ⟨_, rfl⟩
  rw [← hb]
  have w450000 : b 0 = c 3 := by rw [hb]; rfl
  have w456038 : b 1 = c 2 := by rw [hb]; rfl
  have w475049 : b 2 = c 1 := by rw [hb]; rfl
  have w303567 : b 3 = c 0 := by rw [hb]; rfl
  have w967918 : v132842 D b 1 2 = v132842 D c 2 1 := by rw [hb]; rfl
  have w210787 : v132842 D b 1 3 = v132842 D c 2 0 := by rw [hb]; rfl
  have w959590 : v132842 D b 2 3 = v132842 D c 1 0 := by rw [hb]; rfl
  set n := n746359 S.w579066 c with hnd
  set E := max (w153357 D S.w579066 c) (e721402 S.w579066 c * f670928 D S.w579066 c) with hE
  have T1 : S.w579066 (c 2) * S.w579066 (v132842 D c 1 0) ≤ E * n ^ 3 :=
    w933014 (w910061 2) w238975 (by rw [one_mul]; exact le_max_left _ _)
  have w074002 : S.w579066 (c 0) * S.w579066 (v132842 D c 2 1) ≤ E * n ^ 3 :=
    w933014 w277002 (bp 2 1) (le_max_right _ _)
  have w561525 : S.w579066 (c 1) * S.w579066 (v132842 D c 2 0) ≤ E * n ^ 3 :=
    w933014 w747348 (bp 2 0) (le_max_right _ _)
  have hdm := w307399 S d b 0
  have s0 : (0 : Fin 4).succAbove 0 = 1 := by decide
  have s1 : (0 : Fin 4).succAbove 1 = 2 := by decide
  have s2 : (0 : Fin 4).succAbove 2 = 3 := by decide
  rw [s0, s1, s2, w303567, w967918, w475049, w210787, w456038, w959590] at hdm
  have hu : S.w579066 (m768693 D (S.δ d) b 0 - m768693 D S.δ0 b 0) ≤ S.w579066 8 * E * n ^ 3 := by
    rw [mul_assoc]
    exact hdm.trans (mul_le_mul' le_rfl (max_le (max_le w074002 w561525) T1))
  have w124154 : w104755 D (S.δ d) b - w104755 D S.δ0 b = 1 *
      ((m768693 D (S.δ d) b 0 - m768693 D S.δ0 b 0) *
        ((m768693 D (S.δ d) b 0 - m768693 D S.δ0 b 0) + 2 * m768693 D S.δ0 b 0)) / b 0 ^ 7 := by
    unfold w104755; ring
  have w999366 : w104755 D S.δ0 b = (1 * m768693 D S.δ0 b 0 ^ 2 +
      b 1 * b 2 * v132842 D b 1 3 * v132842 D b 2 3) / b 0 ^ 7 := by
    unfold w104755; ring
  rw [w124154, w999366]
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have hq : S.w579066 (1 : F) = 1 * n ^ 0 := by rw [map_one, pow_zero, one_mul]
  have ht : S.w579066 (b 0 ^ 7) = n ^ (0 + 7) := by
    show _ = n ^ 7
    rw [map_pow, w450000, w694113]
  have hm : S.w579066 (m768693 D S.δ0 b 0) = S.w579066 (m768693 D S.δ0 b 0) / n ^ 3 * n ^ 3 :=
    (div_mul_cancel₀ _ (pow_ne_zero 3 hn)).symm
  refine w770722 S.w579066 h2.le _ _ _ _ _ n E 1 _ x0 0 hn hq ht le_rfl hu hm h1
    fun hx => ?_
  have w949593 : S.w579066 16 * S.w579066 16 = S.w579066 256 := by rw [← map_mul]; norm_num
  have w977972 : S.w579066 16 * S.w579066 16 * E ^ 4 ≤ x0 ^ 2 := by rw [w949593]; exact h3
  have w802460 := w265930 w977972 (by rwa [one_mul] at hx)
  have w052936 : E * n ^ 3 < S.w579066 (m768693 D S.δ0 b 0) / n ^ 3 * n ^ 3 :=
    mul_lt_mul_of_pos_right w802460 hn3
  rw [← hm] at w052936
  rw [map_one, one_mul, pow_two, map_mul, map_mul, map_mul, w456038, w475049, w210787, w959590]
  calc S.w579066 (c 2) * S.w579066 (c 1) * S.w579066 (v132842 D c 2 0) * S.w579066 (v132842 D c 1 0)
      = (S.w579066 (c 2) * S.w579066 (v132842 D c 1 0)) * (S.w579066 (c 1) * S.w579066 (v132842 D c 2 0)) := by ac_rfl
    _ ≤ (E * n ^ 3) * (E * n ^ 3) := mul_le_mul' T1 w561525
    _ < S.w579066 (m768693 D S.δ0 b 0) * S.w579066 (m768693 D S.δ0 b 0) := w944325 w052936

theorem w906915 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : w897359 D c) (he : e721402 S.w579066 c < 1) (x0 : Γ)
    (h1 : S.w579066 64 * max (w153357 D S.w579066 c) (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 2 ≤ x0)
    (h3 : S.w579066 256 * max (w153357 D S.w579066 c) (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 4 ≤ x0 ^ 2)
    (h4 : S.w579066 256 * e721402 S.w579066 c ^ 7 * f670928 D S.w579066 c *
      max (w153357 D S.w579066 c) (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 3 ≤ x0 ^ 2)
    (k : Fin 4) (hk : k = 1 ∨ k = 3) :
    w553964 (max (w743370 D (S.w d) (S.δ d) (w021641 k c)) x0) =
      w553964 (max (w743370 D S.w579066 S.δ0 (w021641 k c)) x0) := by
  have h2 : S.w579066 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  obtain ⟨-, l1, -, w694113⟩ := w049755 S.w579066 c hs he
  rcases hk with rfl | rfl
  · have t0 := w908367 S d c hs.eq (hs.ne 0) he 1 0
    have t2 := w908367 S d c hs.eq (hs.ne 0) he 1 2
    have n0 : ¬ S.w579066 (w021641 1 c 0) = n746359 S.w579066 (w021641 1 c) := by
      rw [w871702]; exact l1.ne
    have y2 : S.w579066 (w021641 1 c 2) = n746359 S.w579066 (w021641 1 c) := by
      rw [w871702]; exact w694113
    unfold w743370
    rw [if_neg n0, if_neg (mt t0.mp n0), if_pos y2, if_pos (t2.mpr y2)]
    exact w283515 S d _ x0 _ _ (w214201 S d c hs he x0 h2 h1 h4)
  · have t0 := w908367 S d c hs.eq (hs.ne 0) he 3 0
    have w253539 : S.w579066 (w021641 3 c 0) = n746359 S.w579066 (w021641 3 c) := by
      rw [w871702]; exact w694113
    unfold w743370
    rw [if_pos w253539, if_pos (t0.mpr w253539)]
    exact w283515 S d _ x0 _ _ (w036572 S d c hs he x0 h2 h1 h3)

theorem w391072 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · have hy : w y = N := by rw [← hm, max_eq_right h.le]
    have w376869 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w w376869, map_pow, hy] at hb
    exact absurd hb (lt_irrefl _)
  · have hx : w x = N := by rw [← hm, h, max_self]
    exact ⟨hx, h ▸ hx⟩
  · have hx : w x = N := by rw [← hm, max_eq_left h.le]
    have w376869 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w w376869, map_pow, hx] at hb
    exact absurd hb (lt_irrefl _)

theorem w515979 (x y : Γ) (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  not_lt.mp fun hlt => absurd h (not_le.mpr (pow_lt_pow_left₀ hlt zero_le two_ne_zero))

theorem w712941 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (v132842 D a j i) = w (v132842 D a i j) := by
  rw [show v132842 D a j i = -v132842 D a i j by unfold v132842; ring, Valuation.map_neg]

theorem w295672 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (c : Fin 4 → F) (hs : w897359 D c) (k : Fin 4) : w897359 D (w021641 k c) := by
  obtain ⟨heq, w713276, ⟨w802905, w538570, w179563⟩, hm⟩ := hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases k <;> simp [w021641, w023256] <;>
      first | linear_combination heq | linear_combination -heq
  · intro i; fin_cases k <;> fin_cases i <;> simp [w021641, w023256, w713276]
  · fin_cases k
    · exact ⟨w802905, w538570, w179563⟩
    · show c 1 ^ 8 ≠ c 0 ^ 8 ∧ c 1 ^ 8 ≠ c 3 ^ 8 ∧ c 1 ^ 8 + c 2 ^ 8 ≠ 0
      exact ⟨fun h => w802905 h.symm, fun h => w538570 (by linear_combination heq + h),
        fun h => w179563 (by linear_combination heq + h)⟩
    · show c 2 ^ 8 ≠ c 3 ^ 8 ∧ c 2 ^ 8 ≠ c 0 ^ 8 ∧ c 2 ^ 8 + c 1 ^ 8 ≠ 0
      exact ⟨fun h => w802905 (by linear_combination heq + h), fun h => w538570 h.symm,
        fun h => w179563 (by linear_combination heq + h)⟩
    · show c 3 ^ 8 ≠ c 2 ^ 8 ∧ c 3 ^ 8 ≠ c 1 ^ 8 ∧ c 3 ^ 8 + c 0 ^ 8 ≠ 0
      exact ⟨fun h => w802905 (by linear_combination heq - h),
        fun h => w538570 (by linear_combination heq - h),
        fun h => w179563 (by linear_combination h)⟩
  · intro i j hij
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [w021641, w023256] at hij ⊢ <;>
      exact hm _ _ (by decide)

theorem w266788 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (k : Fin 4) :
    w (v641011 (w021641 k c)) = w (v641011 c) := by
  fin_cases k
  · rfl
  · show w (c 1 ^ 8 - c 0 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 1 ^ 8 - c 0 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by ring, Valuation.map_neg]
  · show w (c 2 ^ 8 - c 3 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -heq]
  · show w (c 3 ^ 8 - c 2 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 3 ^ 8 - c 2 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by linear_combination heq,
      Valuation.map_neg]

theorem w317817 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) : o153732 D w (w021641 k c) = o153732 D w c := by
  unfold o153732
  rw [w871702]
  congr 1
  fin_cases k
  · rfl
  · show max (w (v132842 D c 1 0)) (w (v132842 D c 3 2)) = max (w (v132842 D c 0 1)) (w (v132842 D c 2 3))
    rw [w712941 D w c 0 1, w712941 D w c 2 3]
  · show max (w (v132842 D c 2 3)) (w (v132842 D c 0 1)) = max (w (v132842 D c 0 1)) (w (v132842 D c 2 3))
    exact max_comm _ _
  · show max (w (v132842 D c 3 2)) (w (v132842 D c 1 0)) = max (w (v132842 D c 0 1)) (w (v132842 D c 2 3))
    rw [w712941 D w c 2 3, w712941 D w c 0 1, max_comm]

theorem w044976 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (hs : w897359 D c) (hr : w022940 D S.w579066 S.δ0 c) (he : ¬ e721402 S.w579066 c < 1)
    (hnd : ¬ w262278 D S.w579066 S.δ0 c) (X : Γ) (hX : w211410 D S.w579066 S.δ0 c ≤ X ^ 2) (k : Fin 4) :
    w553964 (max (w743370 D (S.w d) (S.δ d) (w021641 k c)) (S.w579066 2 * X)) =
      w553964 (max (w743370 D S.w579066 S.δ0 (w021641 k c)) (S.w579066 2 * X)) := by
  have h2 : S.w579066 2 < 1 := S.small
  have heq := hs.eq
  have hc0 : c 0 ≠ 0 := hs.ne 0
  have hle : ∀ i, S.w579066 (c i) ≤ n746359 S.w579066 c := fun i =>
    Finset.le_sup (f := fun i => S.w579066 (c i)) (Finset.mem_univ i)
  have hnpos : 0 < n746359 S.w579066 c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc0)) (hle 0)
  have hn : n746359 S.w579066 c ≠ 0 := hnpos.ne'
  have hr' := hr
  unfold w022940 at hr'
  rw [if_neg he] at hr'
  obtain ⟨w532917, hnb, hnn, hjm⟩ := hr'
  have w912459 : max (S.w579066 (c 0)) (S.w579066 (c 1)) = n746359 S.w579066 c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) (not_lt.mp fun hlt => he ?_)
    unfold e721402; rw [div_lt_one₀ hnpos]; exact hlt
  have w728341 : n746359 S.w579066 (w023256 c) = n746359 S.w579066 c := w871702 S.w579066 c 2
  have w676891 : max (S.w579066 (c 2)) (S.w579066 (c 3)) = n746359 S.w579066 c := by
    unfold e721402 at w532917
    rw [w728341] at w532917
    exact (div_eq_one_iff_eq hn).mp w532917
  have w958878 : S.w579066 (c 0 ^ 8 - c 1 ^ 8) < n746359 S.w579066 c ^ 8 := by
    unfold o097893 at hnb
    rw [div_lt_one₀ (pow_pos hnpos 8)] at hnb
    exact hnb
  obtain ⟨e0, e1⟩ := w391072 S.w579066 _ _ _ w912459 w958878
  have w352078 : S.w579066 (c 2 ^ 8 - c 3 ^ 8) < n746359 S.w579066 c ^ 8 := by
    rwa [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -heq]
  obtain ⟨e2, w694113⟩ := w391072 S.w579066 _ _ _ w676891 w352078
  have w264725 : ∀ i, S.w579066 (c i) = n746359 S.w579066 c := by
    intro i; fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact w694113
  have hem : e721402 S.w579066 c = 1 := by unfold e721402; rw [w912459, div_self hn]
  have w845670 : (S.w579066 2 * f670928 D S.w579066 c ^ 2) ^ 2 < X ^ 2 := by
    unfold w262278 at hnd
    rw [hem, one_mul] at hnd
    exact (not_le.mp hnd).trans_le hX
  have w444966 : S.w579066 2 * f670928 D S.w579066 c ^ 2 ≤ X := w515979 _ _ w845670.le
  have w056908 : p531163 D S.w579066 c ≤ X ^ 2 := by
    refine le_trans ?_ hX
    unfold w211410
    exact (le_max_right _ _).trans (le_max_left _ _)
  have w178349 : S.w579066 8 ≤ S.w579066 2 := by
    have e : S.w579066 8 = S.w579066 2 * (S.w579066 2 * S.w579066 2) := by
      rw [← map_mul, ← map_mul]; norm_num
    rw [e]
    exact mul_le_one' le_rfl (mul_le_one' h2.le h2.le)
  obtain ⟨w503482, w128856, w960581⟩ := (w054794 D S.w579066 S.δ0 c).1 k
  have w942893 : n746359 S.w579066 (w021641 k c) ≠ 0 := by rw [w503482]; exact hn
  have w304446 : ∀ i, S.w579066 (w021641 k c i) = n746359 S.w579066 (w021641 k c) := by
    intro i
    rw [w503482]
    fin_cases k <;> fin_cases i <;> exact w264725 _
  have emb : e721402 S.w579066 (w021641 k c) = 1 := by
    unfold e721402; rw [w304446 0, w304446 1, max_self, div_self w942893]
  have w758808 : ¬ e721402 S.w579066 (w021641 k c) < 1 := by rw [emb]; exact lt_irrefl 1
  have w442123 : e721402 S.w579066 (w023256 (w021641 k c)) = 1 := by
    have hA : n746359 S.w579066 (w023256 (w021641 k c)) = n746359 S.w579066 (w021641 k c) :=
      w871702 S.w579066 (w021641 k c) 2
    have hM : max (S.w579066 (w023256 (w021641 k c) 0)) (S.w579066 (w023256 (w021641 k c) 1)) =
        n746359 S.w579066 (w021641 k c) := by
      show max (S.w579066 (w021641 k c 2)) (S.w579066 (w021641 k c 3)) = _
      rw [w304446 2, w304446 3, max_self]
    unfold e721402
    rw [hA, hM, div_self w942893]
  have w107317 : o097893 S.w579066 (w021641 k c) = o097893 S.w579066 c := by
    unfold o097893; rw [w266788 S.w579066 c heq k, w503482]
  have w877478 : w022940 D S.w579066 S.δ0 (w021641 k c) := by
    unfold w022940
    rw [if_neg w758808]
    refine ⟨w442123, w107317 ▸ hnb, ?_, ?_⟩
    · rw [w317817, w128856]; exact hnn
    · rw [w960581, w128856]; exact hjm
  have posb : p531163 D S.w579066 (w021641 k c) = p531163 D S.w579066 c := by
    unfold p531163; rw [w128856, w107317, emb, hem]
  have w718680 := w295672 c hs k
  have w155199 : S.w579066 8 * f670928 D S.w579066 (w021641 k c) *
      max (S.w579066 8 * f670928 D S.w579066 (w021641 k c)) (S.w579066 2 * w874362 D S.w579066 S.δ0 (w021641 k c)) ≤
      S.w579066 2 * X := by
    rw [w128856, w960581]
    calc S.w579066 8 * f670928 D S.w579066 c * max (S.w579066 8 * f670928 D S.w579066 c) (S.w579066 2 * w874362 D S.w579066 S.δ0 c)
        ≤ S.w579066 8 * f670928 D S.w579066 c * (S.w579066 2 * f670928 D S.w579066 c) :=
          mul_le_mul' le_rfl (max_le (mul_le_mul' w178349 le_rfl) (mul_le_mul' le_rfl hjm.le))
      _ = S.w579066 8 * (S.w579066 2 * f670928 D S.w579066 c ^ 2) := by rw [sq]; ac_rfl
      _ ≤ S.w579066 2 * X := mul_le_mul' w178349 w444966
  obtain ⟨w929975, w010438, w187691⟩ := w390117 S d (w021641 k c) (S.w579066 2 * X) w155199
  have w944547 : max (p531163 D S.w579066 (w021641 k c)) ((S.w579066 2 * f670928 D S.w579066 (w021641 k c) ^ 2) ^ 2) ≤
      X ^ 2 := by
    rw [posb, w128856]; exact max_le w056908 w845670.le
  have w001921 : n746359 S.w579066 (w021641 k c) *
      S.w579066 (w104755 D S.δ0 (w021641 k c) - w409785 D S.δ0 (w021641 k c)) ≤ S.w579066 2 * X := by
    refine w515979 _ _ ((w268461 hR D S.w579066 S.δ0 h2 S.w121116 _ w718680 w877478 w758808).trans ?_)
    rw [mul_pow (S.w579066 2) X]; exact mul_le_mul' le_rfl w944547
  have w055576 : n746359 S.w579066 (w021641 k c) * S.w579066 (w104755 D S.δ0 (w021641 k c) -
      w409785 D S.δ0 ![w021641 k c 0, w021641 k c 2, w021641 k c 1, w021641 k c 3]) ≤ S.w579066 2 * X := by
    refine w515979 _ _ ((w337209 hR D S.w579066 S.δ0 h2 S.w121116 _ w718680 w877478 w758808).trans ?_)
    rw [mul_pow (S.w579066 2) X]; exact mul_le_mul' le_rfl w944547
  exact w764287 S d (w021641 k c) w718680.eq (S.w579066 2 * X) (fun h => Or.inl (w929975 h))
    (fun h => Or.inl (w010438 h)) (fun h _ => Or.inl (w187691 h)) (fun _ _ => w001921) (fun _ _ _ => w055576)
    (fun h => absurd (w304446 0) h.ne)

theorem w079704 {M X : Γ} (h : M ^ 4 ≤ X ^ 2) : M ^ 2 ≤ X := by
  refine le_of_pow_le_pow_left₀ two_ne_zero zero_le ?_
  rw [← pow_mul]
  exact h

theorem w644469 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {c : Fin 4 → F} (hs : w897359 D c) (k : Fin 4) :
    (w021641 k c 0 ^ 8 + w021641 k c 3 ^ 8 = w021641 k c 1 ^ 8 + w021641 k c 2 ^ 8) ∧
      ∀ j, w021641 k c j ≠ 0 := by
  have e := hs.eq
  have n := hs.ne
  refine ⟨?_, fun j => ?_⟩
  · fin_cases k <;> simp [w021641, w023256] <;>
    first | linear_combination e | linear_combination (-1 : F) * e
  · fin_cases k <;> fin_cases j <;> simp [w021641, w023256, n]

theorem w886825 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (hs : w897359 D c) (X : Γ) (hX : max (f670928 D S.w579066 c) (w874362 D S.w579066 S.δ0 c) ^ 4 ≤ X ^ 2) (k : Fin 4) :
    w553964 (max (w743370 D (S.w d) (S.δ d) (w021641 k c)) (S.w579066 2 * X)) =
      w553964 (max (w743370 D S.w579066 S.δ0 (w021641 k c)) (S.w579066 2 * X)) := by
  obtain ⟨heq, w713276⟩ := w644469 hs k
  set c' := w021641 k c with hc'
  have hM := w079704 hX
  obtain ⟨hnA, hep, hjm⟩ := (w054794 D S.w579066 S.δ0 c).1 k
  obtain ⟨-, w999228, sep, w833186, w928183⟩ := w054794 D S.w579066 S.δ0 c'
  rw [← hc'] at hnA hep hjm
  have h21 : S.w579066 2 ≤ 1 := by
    have := S.small
    rw [Nat.cast_ofNat] at this
    exact this.le
  have w178349 : S.w579066 8 ≤ S.w579066 2 := by
    have w734877 : (8 : F) = 2 * (2 * 2) := by norm_num
    rw [w734877, map_mul, map_mul]
    exact mul_le_of_le_one_right' (mul_le_one' h21 h21)
  have w387345 : S.w579066 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  set M := max (f670928 D S.w579066 c) (w874362 D S.w579066 S.δ0 c) with w357003
  have hbound : ∀ y : Γ, y ≤ S.w579066 2 * max (f670928 D S.w579066 c') (w874362 D S.w579066 S.δ0 c') ^ 2 →
      y ≤ S.w579066 2 * X := by
    intro y hy
    rw [hep, hjm] at hy
    exact hy.trans (mul_le_mul_right hM _)
  have hC : S.w579066 8 * f670928 D S.w579066 c' * max (S.w579066 8 * f670928 D S.w579066 c') (S.w579066 2 * w874362 D S.w579066 S.δ0 c') ≤
      S.w579066 2 * X := by
    rw [hep, hjm]
    have a1 : S.w579066 8 * f670928 D S.w579066 c ≤ M :=
      (mul_le_of_le_one_left' (w178349.trans h21)).trans (le_max_left _ _)
    have a2 : max (S.w579066 8 * f670928 D S.w579066 c) (S.w579066 2 * w874362 D S.w579066 S.δ0 c) ≤ S.w579066 2 * M :=
      max_le ((mul_le_mul_left w178349 _).trans (mul_le_mul_right (le_max_left _ _) _))
        (mul_le_mul_right (le_max_right _ _) _)
    calc S.w579066 8 * f670928 D S.w579066 c * max (S.w579066 8 * f670928 D S.w579066 c) (S.w579066 2 * w874362 D S.w579066 S.δ0 c)
        ≤ M * (S.w579066 2 * M) := mul_le_mul' a1 a2
      _ = S.w579066 2 * M ^ 2 := by rw [sq]; exact mul_left_comm _ _ _
      _ ≤ S.w579066 2 * X := mul_le_mul_right hM _
  obtain ⟨w929975, w010438, w187691⟩ := w390117 S d c' _ hC
  have heq' : c' 0 ^ 8 + c' 3 ^ 8 = c' 2 ^ 8 + c' 1 ^ 8 := by rw [heq]; ring
  refine w764287 S d c' heq _ (fun h => Or.inl (w929975 h)) (fun h => Or.inl (w010438 h))
    (fun h _ => Or.inl (w187691 h)) ?_ ?_ ?_
  · intro h0 h2
    exact hbound _ (w499607 hR D S.w579066 S.δ0 w387345 S.w121116 c' heq w713276 h0 h2)
  · intro h0 h1 _
    have := w499607 hR D S.w579066 S.δ0 w387345 S.w121116 ![c' 0, c' 2, c' 1, c' 3]
      (by simpa using heq') (fun j => by fin_cases j <;> simp [w713276])
      (by simpa [w999228] using h0) (by simpa [w999228] using h1)
    rw [w999228, sep, w833186, w928183] at this
    exact hbound _ this
  · intro h0 h1 h2 _
    exact hbound _ (w201378 hR D S.w579066 S.δ0 w387345 S.w121116 c' heq w713276 h0 h1 h2)

theorem w837954 {x : Γ} (h : x ^ 8 = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hl | hl | hg
  · exact absurd h (pow_lt_one₀ zero_le hl (by norm_num)).ne
  · exact hl
  · exact absurd h (one_lt_pow₀ hg (by norm_num)).ne'

theorem w655205 {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc
  exact (not_lt.mpr h) (pow_lt_pow_left₀ (not_le.mp hc) zero_le (by norm_num))

theorem w570813 {x y : Γ} (h : x ^ 2 < y ^ 2) : x < y := by
  by_contra hc
  exact (not_le.mpr h) (pow_le_pow_left₀ zero_le (not_lt.mp hc) 2)

theorem w478451 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b u : Fin 4 → F) (σ : Fin 4 → Fin 4) (hσ : ∀ i, ∃ j, σ j = i)
    (hu : ∀ i, w (u i) = 1) (hD : ∀ i, D (u i) = 0) (hb : ∀ i, b i = u i * a (σ i)) :
    f670928 D w b = f670928 D w a := by
  have w618899 : ∀ i j, w (v132842 D b i j) = w (v132842 D a (σ i) (σ j)) := by
    intro i j
    have e : v132842 D b i j = u i * u j * v132842 D a (σ i) (σ j) := by
      simp only [v132842, hb, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]
      ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have w573381 : ∀ i, w (b i) = w (a (σ i)) := by
    intro i
    rw [hb, map_mul, hu, one_mul]
  have hn : n746359 w b = n746359 w a := by
    unfold n746359
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (w573381 i).le.trans
        (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _))
    · refine Finset.sup_le fun i _ => ?_
      obtain ⟨j, rfl⟩ := hσ i
      exact (w573381 j).symm.le.trans (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _))
  have hs : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2) := by
    apply le_antisymm
    · exact Finset.sup_le fun q _ => (w618899 q.1 q.2).le.trans
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2))
          (Finset.mem_univ (σ q.1, σ q.2)))
    · refine Finset.sup_le fun q _ => ?_
      obtain ⟨i, hi⟩ := hσ q.1
      obtain ⟨j, hj⟩ := hσ q.2
      have := w618899 i j
      rw [hi, hj] at this
      exact this.symm.le.trans (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
        (Finset.mem_univ (i, j)))
  unfold f670928
  rw [hn, hs]

theorem w112823 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hw : w ζ = 1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : f670928 D w (v157470 a ζ q) = f670928 D w a := by
  have u1 : ∀ i : Fin 4, w ((fun _ : Fin 4 => (1 : F)) i) = 1 := fun _ => map_one w
  have d1 : ∀ i : Fin 4, D ((fun _ : Fin 4 => (1 : F)) i) = 0 :=
    fun _ => D.map_one_eq_zero
  have w780697 : ∀ i, w (![1, ζ, 1, ζ] i) = 1 := by
    intro i; fin_cases i <;> simp [hw]
  have d2 : ∀ i, D (![1, ζ, 1, ζ] i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact w478451 D w a _ _ ![0, 1, 2, 3] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [v157470, v992182, w002935])
  · exact w478451 D w a _ _ ![2, 3, 0, 1] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [v157470, v992182, w002935, w023256])
  · exact w478451 D w a _ _ ![0, 2, 1, 3] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [v157470, v992182, w002935])
  · exact w478451 D w a _ _ ![1, 3, 0, 2] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [v157470, v992182, w002935, w023256])
  · exact w478451 D w a _ _ ![0, 3, 2, 1] (by decide) w780697 d2
      (by intro i; fin_cases i <;> simp [v157470, v992182, w002935])
  · exact w478451 D w a _ _ ![2, 1, 0, 3] (by decide) w780697 d2
      (by intro i; fin_cases i <;> simp [v157470, v992182, w002935, w023256])

theorem w433591 (t E m X e p : Γ) (ht : t ≤ 1) (h1 : t * E ^ 2 ≤ X)
    (h2 : t * (E * m) ≤ X) (he : e ≤ 1) (hp : e * p ≤ E) :
    t ^ 6 * E ^ 2 ≤ t * X ∧ t ^ 4 * E * m ≤ t * X ∧ t ^ 8 * E ^ 4 ≤ (t * X) ^ 2 ∧
      t ^ 8 * e ^ 7 * p * E ^ 3 ≤ (t * X) ^ 2 := by
  have w482155 : ∀ n : ℕ, t ^ n ≤ 1 := fun n => pow_le_one₀ zero_le ht
  have en : e ^ 6 ≤ 1 := pow_le_one₀ zero_le he
  have w731638 : t ^ 8 * E ^ 4 ≤ (t * X) ^ 2 := by
    calc t ^ 8 * E ^ 4 = t ^ 2 * (t ^ 4 * (t * E ^ 2) ^ 2) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ t ^ 2 * (1 * X ^ 2) :=
          mul_le_mul' le_rfl (mul_le_mul' (w482155 4) (pow_le_pow_left₀ zero_le h1 2))
      _ = (t * X) ^ 2 := by rw [one_mul, mul_pow]
  refine ⟨?_, ?_, w731638, ?_⟩
  · calc t ^ 6 * E ^ 2 = t * (t ^ 4 * (t * E ^ 2)) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ t * (1 * X) := mul_le_mul' le_rfl (mul_le_mul' (w482155 4) h1)
      _ = t * X := by rw [one_mul]
  · calc t ^ 4 * E * m = t * (t ^ 2 * (t * (E * m))) := by
          simp only [pow_succ, pow_zero, mul_assoc, mul_comm, mul_left_comm]
      _ ≤ t * (1 * X) := mul_le_mul' le_rfl (mul_le_mul' (w482155 2) h2)
      _ = t * X := by rw [one_mul]
  · have w586233 : e ^ 7 * p ≤ E := by
      calc e ^ 7 * p = e ^ 6 * (e * p) := by rw [pow_succ, mul_assoc]
        _ ≤ 1 * E := mul_le_mul' en hp
        _ = E := one_mul E
    calc t ^ 8 * e ^ 7 * p * E ^ 3 = t ^ 8 * (e ^ 7 * p) * E ^ 3 := by rw [mul_assoc (t ^ 8)]
      _ ≤ t ^ 8 * E * E ^ 3 := mul_le_mul' (mul_le_mul' le_rfl w586233) le_rfl
      _ = t ^ 8 * E ^ 4 := by rw [mul_assoc, ← pow_succ']
      _ ≤ (t * X) ^ 2 := w731638

theorem w213205 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a)
    (hX : w486531 D S.w579066 S.δ0 a (algebraMap K F z) ≤ X ^ 2) (q : Fin 3 × Bool)
    (he : e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1)
    (hq : (w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) ∧
        w486531 D S.w579066 S.δ0 a (algebraMap K F z) = w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) ∧
        ¬ w262278 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q)) ∨
      ¬ ∃ q', w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q')) :
    S.w579066 64 * max (w153357 D S.w579066 (v157470 a (algebraMap K F z) q))
        (e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) ^ 2 ≤
      S.w579066 2 * X ∧
    S.w579066 16 * max (w153357 D S.w579066 (v157470 a (algebraMap K F z) q))
        (e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) *
        w544947 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) 2 ≤ S.w579066 2 * X ∧
    S.w579066 256 * max (w153357 D S.w579066 (v157470 a (algebraMap K F z) q))
        (e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) ^ 4 ≤
      (S.w579066 2 * X) ^ 2 ∧
    S.w579066 256 * e721402 S.w579066 (v157470 a (algebraMap K F z) q) ^ 7 * f670928 D S.w579066 (v157470 a (algebraMap K F z) q) *
        max (w153357 D S.w579066 (v157470 a (algebraMap K F z) q))
          (e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) ^ 3 ≤
      (S.w579066 2 * X) ^ 2 := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw1 : S.w579066 (algebraMap K F z) = 1 :=
    w837954 (by rw [← map_pow, hζ, Valuation.map_neg, map_one])
  have hep := w112823 D S.w579066 a (algebraMap K F z) hw1 (D.map_algebraMap z) q
  have ht : S.w579066 2 ≤ 1 := by
    have := S.small
    rw [Nat.cast_ofNat] at this
    exact this.le
  have w008945 : S.w579066 64 = S.w579066 2 ^ 6 := by rw [← map_pow]; norm_num
  have w306891 : S.w579066 16 = S.w579066 2 ^ 4 := by rw [← map_pow]; norm_num
  have w907341 : S.w579066 256 = S.w579066 2 ^ 8 := by rw [← map_pow]; norm_num
  set b := v157470 a (algebraMap K F z) q with w860044
  have hpe : w153357 D S.w579066 b ≤ f670928 D S.w579066 b := by
    unfold w153357 f670928
    simp only [div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D b q.1 q.2))
      (Finset.mem_univ (0, 1))) le_rfl
  have core : S.w579066 2 * max (w153357 D S.w579066 b) (e721402 S.w579066 b * f670928 D S.w579066 b) ^ 2 ≤ X ∧
      S.w579066 2 * (max (w153357 D S.w579066 b) (e721402 S.w579066 b * f670928 D S.w579066 b) * w544947 D S.w579066 S.δ0 b 2) ≤ X := by
    rcases hq with ⟨hr, hxi, hnd⟩ | hno
    · unfold w022940 at hr
      rw [if_pos he] at hr
      have hE : max (w153357 D S.w579066 b) (e721402 S.w579066 b * f670928 D S.w579066 b) = e721402 S.w579066 b * f670928 D S.w579066 b :=
        max_eq_right hr.1.le
      unfold w262278 at hnd
      have hlt : S.w579066 2 * (e721402 S.w579066 b * f670928 D S.w579066 b) ^ 2 < X :=
        w570813 ((not_le.mp hnd).trans_le (by rw [← hxi]; exact hX))
      rw [hE]
      refine ⟨hlt.le, le_trans ?_ hlt.le⟩
      rw [sq]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hr.2.le)
    · have w713276 : ∃ q', e721402 S.w579066 (v157470 a (algebraMap K F z) q') < 1 := ⟨q, he⟩
      unfold w486531 at hX
      rw [dif_neg hno, dif_pos w713276] at hX
      have hc : w713276.choose = q := w088922 S.w579066 a _ hζ hs _ _ w713276.choose_spec he
      rw [hc] at hX
      change max (w153357 D S.w579066 b * f670928 D S.w579066 a) (w544947 D S.w579066 S.δ0 b 2 ^ 2) ^ 2 ≤ X ^ 2 at hX
      have hM := w655205 hX
      rw [← hep] at hM
      have hnr : ¬ w022940 D S.w579066 S.δ0 b := fun h => hno ⟨q, h⟩
      unfold w022940 at hnr
      rw [if_pos he] at hnr
      have hsq : max (w153357 D S.w579066 b) (e721402 S.w579066 b * f670928 D S.w579066 b) ^ 2 ≤ X := by
        rcases le_or_gt (e721402 S.w579066 b * f670928 D S.w579066 b) (w153357 D S.w579066 b) with h | h
        · rw [max_eq_left h, sq]
          exact (mul_le_mul' le_rfl hpe).trans ((le_max_left _ _).trans hM)
        · have hm : e721402 S.w579066 b * f670928 D S.w579066 b ≤ w544947 D S.w579066 S.δ0 b 2 :=
            not_lt.mp fun h' => hnr ⟨h, h'⟩
          rw [max_eq_right h.le]
          exact (pow_le_pow_left₀ zero_le hm 2).trans ((le_max_right _ _).trans hM)
      have hmn : w544947 D S.w579066 S.δ0 b 2 ^ 2 ≤ X := (le_max_right _ _).trans hM
      refine ⟨(mul_le_mul' ht le_rfl).trans ((one_mul _).le.trans hsq), ?_⟩
      refine (mul_le_mul' ht le_rfl).trans ((one_mul _).le.trans ?_)
      rcases le_total (max (w153357 D S.w579066 b) (e721402 S.w579066 b * f670928 D S.w579066 b)) (w544947 D S.w579066 S.δ0 b 2)
        with h | h
      · exact (mul_le_mul' h le_rfl).trans ((sq _).symm.le.trans hmn)
      · exact (mul_le_mul' le_rfl h).trans ((sq _).symm.le.trans hsq)
  rw [w008945, w306891, w907341]
  exact w433591 _ _ _ _ _ _ ht core.1 core.2 he.le (le_max_right _ _)

end w197509


theorem w476422 (hR : v667774) (hC : Choice) (hT : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a)
    (hB : v475981 S a (algebraMap K F z) X) (d : S.Dir) (q : Fin 3 × Bool)
    (hq : (∃ s, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (q.1, s))) ∨
      ((¬ ∃ q', w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q')) ∧
        (e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1 ∨
          (q = (0, false) ∧ ∀ q', ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q') < 1))))
    (hnd : ∀ q', w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q') →
      ¬ w262278 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q')) :
    w553964 (max (w130820 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)) (S.w579066 2 * X)) =
      w553964 (max (w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q)) (S.w579066 2 * X)) := by
  obtain ⟨i, t⟩ := q
  dsimp only at hq
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.w579066 2 < 1 := S.small
  have w819175 := hC K F D S.w579066 S.δ0 a (algebraMap K F z) h2 S.w121116 hζ hs
  have hx0 : S.w579066 2 * X ≠ 0 := mul_ne_zero ((S.w579066.ne_zero_iff).mpr two_ne_zero) hB.1
  have key : ∀ c : Fin 4 → F, (∀ k, w553964 (max (w743370 D (S.w d) (S.δ d) (w021641 k c)) (S.w579066 2 * X)) =
      w553964 (max (w743370 D S.w579066 S.δ0 (w021641 k c)) (S.w579066 2 * X))) →
      w553964 (max (w130820 D (S.w d) (S.δ d) c) (S.w579066 2 * X)) =
        w553964 (max (w130820 D S.w579066 S.δ0 c) (S.w579066 2 * X)) :=
    fun c h => w618796 D _ _ _ _ c hx0 h
  have split : ∀ k : Fin 4, (k = 0 ∨ k = 2) ∨ (k = 1 ∨ k = 3) := by
    intro k; fin_cases k <;> simp
  have w371520 : ∀ q' : Fin 3 × Bool, e721402 S.w579066 (v157470 a (algebraMap K F z) q') < 1 →
      ((w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q') ∧
        w486531 D S.w579066 S.δ0 a (algebraMap K F z) = w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q') ∧
        ¬ w262278 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q')) ∨
      ¬ ∃ q'', w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q'')) →
      w553964 (max (w130820 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q')) (S.w579066 2 * X)) =
        w553964 (max (w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q')) (S.w579066 2 * X)) := by
    intro q' he hc
    obtain ⟨l1, w079641, w166225, w285968⟩ := w197509.w213205 S a z X hz hs hB.2.2.1 q' he hc
    have w890153 := (w819175 q').1
    refine key _ fun k => ?_
    rcases split k with hk | hk
    · exact w197509.w826486 S d _ w890153 he _ l1 w079641 k hk
    · exact w197509.w906915 S d _ w890153 he _ l1 w166225 w285968 k hk
  rcases hq with ⟨s, hr⟩ | ⟨hno, he | ⟨w190203, w670016⟩⟩
  · have hG : ∀ (w : Valuation F Γ) (δ : F → F), w130820 D w δ (v157470 a (algebraMap K F z) (i, t)) =
        w130820 D w δ (v157470 a (algebraMap K F z) (i, s)) := fun w δ => by
      rw [w370056 D w δ a _ i t, w370056 D w δ a _ i s]
    rw [hG, hG]
    have hxz := ((w819175 (i, s)).2 hr).1
    have w005494 := hnd (i, s) hr
    by_cases he : e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) < 1
    · exact w371520 (i, s) he (Or.inl ⟨hr, hxz, w005494⟩)
    · have hz2 : w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) ≤ X ^ 2 := by
        rw [← hxz]; exact hB.2.2.1
      exact key _ fun k => w197509.w044976 hR S d _ (w819175 (i, s)).1 hr he w005494 X hz2 k
  · exact w371520 (i, t) he (Or.inr hno)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ w190203
    rw [w240262]
    have hx : w486531 D S.w579066 S.δ0 a (algebraMap K F z) =
        max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ^ 4 := by
      unfold w486531
      rw [dif_neg hno, dif_neg (fun ⟨q', h⟩ => w670016 q' h)]
    have w284504 : max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ^ 4 ≤ X ^ 2 := by
      rw [← hx]; exact hB.2.2.1
    exact key _ fun k => w197509.w886825 hR S d a hs X w284504 k

theorem w562941 {ι : Type*} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    (Finset.univ.sup fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun j => f (e j)) (Finset.mem_univ (e.symm i))
    simpa using h

def w557529 : Equiv.Perm (Fin 4) := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

theorem w396240 {F : Type} (b : Fin 4 → F) :
    w023256 b = fun i => b (w557529 i) := by
  funext i; fin_cases i <;> rfl

theorem w429400 {F : Type} (b : Fin 4 → F) : w023256 (w023256 b) = b := by
  funext i; fin_cases i <;> rfl

theorem w960109 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w (w023256 b) = n746359 w b := by
  rw [w396240]
  exact w562941 w557529 (fun i => w (b i))

theorem w136559 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    f670928 D w (w023256 b) = f670928 D w b := by
  unfold f670928
  rw [w960109, w396240]
  congr 1
  exact w562941 (Equiv.prodCongr w557529 w557529)
    (fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))

theorem w983066 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    f670928 D w (v992182 s b) = f670928 D w b := by
  cases s
  · simp [v992182]
  · simpa [v992182] using w136559 D w b

theorem w092985 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (i : Fin 3) (t t' : Bool) :
    f670928 D w (v157470 a ζ (i, t)) = f670928 D w (v157470 a ζ (i, t')) :=
  (w983066 D w (w002935 ζ i a) t).trans (w983066 D w (w002935 ζ i a) t').symm

theorem w421982 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (t t' : Bool) (h : t ≠ t') : v157470 a ζ (i, t') = w023256 (v157470 a ζ (i, t)) := by
  cases t <;> cases t' <;> simp_all [v157470, v992182, w429400]

theorem w328434 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    e721402 w b ≤ 1 := by
  unfold e721402
  refine div_le_one_of_le₀ (max_le ?_ ?_) zero_le
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)

theorem w771239 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : b 0 ≠ 0) : n746359 w b ≠ 0 := by
  have h1 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr h
  have h2 : w (b 0) ≤ n746359 w b := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
  exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)

theorem w982234 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : b 0 ≠ 0) : e721402 w b ≠ 0 := by
  unfold e721402
  refine div_ne_zero ?_ (w771239 w b h)
  have h1 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr h
  exact fun e => h1 (le_antisymm (e ▸ le_max_left _ _) zero_le)

theorem w273918 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (h : b 0 ≠ 0) (hp : v132842 D b 0 1 ≠ 0) :
    f670928 D w b ≠ 0 := by
  unfold f670928
  refine div_ne_zero ?_ (pow_ne_zero 2 (w771239 w b h))
  have h1 : w (v132842 D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr hp
  have h2 : w (v132842 D b 0 1) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) (Finset.mem_univ (0, 1))
  exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)

theorem w351936 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : w553964 x = w553964 y) : w249114 x y :=
  ⟨iff_of_false hx hy, h⟩

theorem w256893 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : w897359 D a)
    (i : Fin 3) (t t' : Bool) (w654578 : t ≠ t') (h : w022940 D w δ (v157470 a ζ (i, t)))
    (h' : w022940 D w δ (v157470 a ζ (i, t'))) : e721402 w (v157470 a ζ (i, t)) = 1 := by
  have fl : v157470 a ζ (i, t') = w023256 (v157470 a ζ (i, t)) := w421982 a ζ i t t' w654578
  by_cases hl : e721402 w (v157470 a ζ (i, t)) < 1
  · exfalso
    by_cases hl' : e721402 w (v157470 a ζ (i, t')) < 1
    · exact w654578 (congrArg Prod.snd (w088922 w a ζ hζ hs (i, t) (i, t') hl hl'))
    · rw [w022940, if_neg hl', fl, w429400] at h'
      rw [h'.1] at hl
      exact lt_irrefl 1 hl
  · rw [w022940, if_neg hl, ← fl] at h
    rw [w022940, if_neg (by rw [h.1]; exact lt_irrefl 1), fl, w429400] at h'
    exact h'.1

theorem w536495 (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (w : Valuation F Γ) (δ : F → F)
    (a : Fin 4 → F) (ζ : F) (h2 : w 2 < 1) (hap : v090508 2 w δ) (hζ : ζ ^ 8 = -1)
    (hs : w897359 D a) (i : Fin 3) (t : Bool) (h : w022940 D w δ (v157470 a ζ (i, t))) :
    (∃ q, w022940 D w δ (v157470 a ζ q) ∧ w262278 D w δ (v157470 a ζ q)) ↔ w262278 D w δ (v157470 a ζ (i, t)) := by
  have w524708 := hC K F D w δ a ζ h2 hap hζ hs
  constructor
  · rintro ⟨⟨i', t'⟩, hr, hd⟩
    have hi : i' = i := ((w524708 (i, t)).2 h).2.2 (i', t') hr
    rw [hi] at hr hd
    have hz : w211410 D w δ (v157470 a ζ (i, t')) = w211410 D w δ (v157470 a ζ (i, t)) :=
      ((w524708 (i, t')).2 hr).1.symm.trans ((w524708 (i, t)).2 h).1
    have hep : f670928 D w (v157470 a ζ (i, t')) = f670928 D w (v157470 a ζ (i, t)) := w092985 D w a ζ i t' t
    have hem : e721402 w (v157470 a ζ (i, t')) = e721402 w (v157470 a ζ (i, t)) := by
      by_cases w654578 : t' = t
      · rw [w654578]
      · rw [w256893 w δ a ζ hζ hs i t' t w654578 hr h,
          w256893 w δ a ζ hζ hs i t t' (Ne.symm w654578) h hr]
    unfold w262278 at hd ⊢
    rwa [hz, hep, hem] at hd
  · exact fun hd => ⟨(i, t), h, hd⟩

theorem w750607 {x y : Γ} (hx : w875373 x = 0) (hy : w875373 y = 0) : w875373 (x * y) = 0 := by
  by_cases h1 : x = 0
  · rw [h1, zero_mul]; simp [w875373]
  by_cases h2 : y = 0
  · rw [h2, mul_zero]; simp [w875373]
  rw [w295601 h1 h2, hx, hy, add_zero]

theorem w984154 {x : Γ} (hx : w875373 x = 0) : w875373 x⁻¹ = 0 := by
  by_cases h1 : x = 0
  · rw [h1, inv_zero]; simp [w875373]
  rw [w234412 h1, hx, neg_zero]

theorem w682092 {x y : Γ} (hx : w875373 x = 0) (hy : w875373 y = 0) : w875373 (x / y) = 0 := by
  rw [div_eq_mul_inv]; exact w750607 hx (w984154 hy)

theorem w300184 {x : Γ} (hx : w875373 x = 0) (n : ℕ) : w875373 (x ^ n) = 0 := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := w295601 h1 h1
    rw [mul_one] at this
    rw [pow_zero]; linarith
  | succ n ih => rw [pow_succ]; exact w750607 ih hx

theorem w766770 {x y : Γ} (hx : w875373 x = 0) (hy : w875373 y = 0) : w875373 (max x y) = 0 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem w764591 {ι : Type*} (s : Finset ι) {f : ι → Γ} (h : ∀ i ∈ s, w875373 (f i) = 0) :
    w875373 (s.sup f) = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp [w875373]
  | cons i s hi ih =>
    rw [Finset.sup_cons]
    exact w766770 (h i (Finset.mem_cons_self i s))
      (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem w863164 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (h : b 0 ≠ 0) (hp : v132842 D b 0 1 ≠ 0) :
    o153732 D w b ≠ 0 := by
  unfold o153732
  refine div_ne_zero ?_ (pow_ne_zero 2 (w771239 w b h))
  have h1 : w (v132842 D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr hp
  exact fun e => h1 (le_antisymm (e ▸ le_max_left _ _) zero_le)

theorem w431100 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (S : v895175 2 K F D) (b : Fin 4 → F) (hb : w897359 D b)
    (h : w553964 (w211410 D S.w579066 S.δ0 b) = w553964 ((S.w579066 2 * (e721402 S.w579066 b * f670928 D S.w579066 b) ^ 2) ^ 2)) :
    w211410 D S.w579066 S.δ0 b = (S.w579066 2 * (e721402 S.w579066 b * f670928 D S.w579066 b) ^ 2) ^ 2 := by
  have hw := S.w342915
  have hA : w875373 (n746359 S.w579066 b) = 0 := w764591 _ fun i _ => hw _
  have hnn : w875373 (o153732 D S.w579066 b) = 0 :=
    w682092 (w766770 (hw _) (hw _)) (w300184 hA 2)
  have hep : w875373 (f670928 D S.w579066 b) = 0 :=
    w682092 (w764591 _ fun i _ => hw _) (w300184 hA 2)
  have hem : w875373 (e721402 S.w579066 b) = 0 := w682092 (w766770 (hw _) (hw _)) hA
  have hnb : w875373 (o097893 S.w579066 b) = 0 := w682092 (hw _) (w300184 hA 8)
  have hpos : w875373 (p531163 D S.w579066 b) = 0 :=
    w682092 (w750607 (w300184 hep 4) (w300184 hnb 2))
      (w750607 (w300184 hem 4)
        (w766770 hnb (w750607 (hw _) (w300184 hem 8))))
  have hz : w875373 (w211410 D S.w579066 S.δ0 b) = 0 := by
    unfold w211410
    refine w766770 (w766770 (w300184
      (w750607 hnn hep) 2) hpos) ?_
    split_ifs
    · exact w300184 (hw _) 2
    · simp [w875373]
  have hr : w875373 ((S.w579066 2 * (e721402 S.w579066 b * f670928 D S.w579066 b) ^ 2) ^ 2) = 0 :=
    w300184 (w750607 (hw _) (w300184
      (w750607 hem hep) 2)) 2
  have hp : v132842 D b 0 1 ≠ 0 := hb.w727026 0 1 (by decide)
  have nz : w211410 D S.w579066 S.δ0 b ≠ 0 := by
    have h1 : (o153732 D S.w579066 b * f670928 D S.w579066 b) ^ 2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (w863164 D _ b (hb.ne 0) hp)
        (w273918 D _ b (hb.ne 0) hp))
    have h2 : (o153732 D S.w579066 b * f670928 D S.w579066 b) ^ 2 ≤ w211410 D S.w579066 S.δ0 b := by
      unfold w211410; exact le_max_of_le_left (le_max_left _ _)
    exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)
  have w962180 : (S.w579066 2 * (e721402 S.w579066 b * f670928 D S.w579066 b) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero ((Valuation.ne_zero_iff _).mpr two_ne_zero)
      (pow_ne_zero _ (mul_ne_zero (w982234 _ b (hb.ne 0))
        (w273918 D _ b (hb.ne 0) hp))))
  exact w214285 nz w962180 h (hz.trans hr.symm)

def w417845 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (d : S.Dir) (q : Fin 3 × Bool) (t0 : Bool), v667774 → Choice → v108580 → z ^ 8 = -1 →
    w897359 D a → v475981 S a (algebraMap K F z) X →
    w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (q.1, t0)) →
    w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (q.1, t0)) =
      (S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) (q.1, t0)) *
        f670928 D S.w579066 (v157470 a (algebraMap K F z) (q.1, t0))) ^ 2) ^ 2 →
    w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) →
    ¬ w262278 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) →
    w553964 (w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)) =
      w553964 ((S.w d 2 * (e721402 (S.w d) (v157470 a (algebraMap K F z) q) *
        f670928 D (S.w d) (v157470 a (algebraMap K F z) q)) ^ 2) ^ 2) →
    w553964 (max (w130820 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)) (S.w579066 2 * X)) =
      w553964 (max (o153732 D (S.w d) (v157470 a (algebraMap K F z) q) *
        f670928 D (S.w d) (v157470 a (algebraMap K F z) q)) (S.w579066 2 * X))

theorem w321398 (w359813 : w417845) (hR : v667774) (hC : Choice) (hT : v108580)
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (hB : v475981 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w257099 : ¬ ((∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) ∧
        w262278 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q)) ↔
      (∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) ∧
        w262278 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)))) :
    w553964 (max (v676901 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.w579066 2 * X)) =
      w553964 (max (v676901 D S.w579066 S.δ0 a (algebraMap K F z)) (S.w579066 2 * X)) := by
  set ζ := algebraMap K F z with w629573
  have hζ : ζ ^ 8 = -1 := by rw [w629573, ← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w682118 : S.w d 2 < 1 := by rw [w263880 S d]; exact S.small
  have w819175 := hC K F D S.w579066 S.δ0 a ζ S.small S.w121116 hζ hs
  have w742565 := hC K F D (S.w d) (S.δ d) a ζ w682118 (S.ap d) hζ hs
  have w404670 := hT K F D S a z X hz hs
  obtain ⟨⟨i0, t0⟩, w190203⟩ := h0
  obtain ⟨s1, hs1⟩ := (w404670.2 d).2.2 i0 ⟨t0, w190203⟩
  have e0 := ((w819175 (i0, t0)).2 w190203).2.1
  have w644468 := ((w742565 (i0, s1)).2 hs1).2.1
  have x0 := ((w819175 (i0, t0)).2 w190203).1
  have w868890 := ((w742565 (i0, s1)).2 hs1).1
  rw [w536495 hC S.w579066 S.δ0 a ζ S.small S.w121116 hζ hs i0 t0 w190203,
    w536495 hC (S.w d) (S.δ d) a ζ w682118 (S.ap d) hζ hs i0 s1 hs1] at w257099
  unfold w262278 at w257099
  have w863007 : w897359 D (v157470 a ζ (i0, t0)) := (w819175 (i0, t0)).1
  have w365841 : w897359 D (v157470 a ζ (i0, s1)) := (w742565 (i0, s1)).1
  have w957407 : w553964 (w211410 D (S.w d) (S.δ d) (v157470 a ζ (i0, s1))) =
      w553964 (w211410 D S.w579066 S.δ0 (v157470 a ζ (i0, t0))) := by
    rw [← x0, ← w868890]; exact (w404670.2 d).2.1
  have w226368 : w211410 D S.w579066 S.δ0 (v157470 a ζ (i0, t0)) ≠ 0 := x0 ▸ w404670.1
  have w242928 : w211410 D (S.w d) (S.δ d) (v157470 a ζ (i0, s1)) ≠ 0 := w868890 ▸ (w404670.2 d).1
  have sZ := w351936 w242928 w226368 w957407
  have lem : w553964 (e721402 (S.w d) (v157470 a ζ (i0, s1))) = w553964 (e721402 S.w579066 (v157470 a ζ (i0, t0))) := by
    by_cases hst : s1 = t0
    · rw [hst]; exact (w944429 (w171405 S d) _).2
    · have w775123 : v157470 a ζ (i0, s1) = w023256 (v157470 a ζ (i0, t0)) :=
        w421982 a ζ i0 t0 s1 (Ne.symm hst)
      have w387315 : v157470 a ζ (i0, t0) = w023256 (v157470 a ζ (i0, s1)) :=
        w421982 a ζ i0 s1 t0 hst
      have key : e721402 S.w579066 (v157470 a ζ (i0, t0)) = 1 ∧ e721402 S.w579066 (v157470 a ζ (i0, s1)) = 1 := by
        by_cases hl : e721402 S.w579066 (v157470 a ζ (i0, t0)) < 1
        · exfalso
          have w760782 := w502708 S d _ hl
          by_cases hl' : e721402 (S.w d) (v157470 a ζ (i0, s1)) < 1
          · exact hst (congrArg Prod.snd (w088922 (S.w d) a ζ hζ hs (i0, s1) (i0, t0) hl' w760782))
          · have r := hs1
            rw [w022940, if_neg hl', ← w387315] at r
            rw [r.1] at w760782
            exact lt_irrefl 1 w760782
        · have r := w190203
          rw [w022940, if_neg hl, ← w775123] at r
          exact ⟨le_antisymm (w328434 _ _) (not_lt.mp hl), r.1⟩
      rw [(w944429 (w171405 S d) _).2, key.1, key.2]
  have w481435 : w553964 (f670928 D (S.w d) (v157470 a ζ (i0, s1))) = w553964 (f670928 D S.w579066 (v157470 a ζ (i0, t0))) := by
    rw [(w515370 D (w171405 S d) _).2, w092985 D S.w579066 a ζ i0 s1 t0]
  have w993342 := w982234 S.w579066 _ (w863007.ne 0)
  have w773153 := w982234 (S.w d) _ (w365841.ne 0)
  have w932848 := w273918 D S.w579066 _ (w863007.ne 0) (w863007.w727026 0 1 (by decide))
  have w254199 := w273918 D (S.w d) _ (w365841.ne 0) (w365841.w727026 0 1 (by decide))
  have w946284 : S.w579066 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have s2 : w249114 (S.w d 2) (S.w579066 2) := by rw [w263880 S d]; exact w249114.v419109 _
  have w980156 := (s2.mul (((w351936 w773153 w993342 lem).mul
    (w351936 w254199 w932848 w481435)).pow 2)).pow 2
  have w593740 : (S.w579066 2 * (e721402 S.w579066 (v157470 a ζ (i0, t0)) * f670928 D S.w579066 (v157470 a ζ (i0, t0))) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero w946284 (pow_ne_zero _ (mul_ne_zero w993342 w932848)))
  have w537612 : w553964 (w211410 D S.w579066 S.δ0 (v157470 a ζ (i0, t0))) =
      w553964 ((S.w579066 2 * (e721402 S.w579066 (v157470 a ζ (i0, t0)) * f670928 D S.w579066 (v157470 a ζ (i0, t0))) ^ 2) ^ 2) := by
    rcases lt_trichotomy (w553964 (w211410 D S.w579066 S.δ0 (v157470 a ζ (i0, t0))))
      (w553964 ((S.w579066 2 * (e721402 S.w579066 (v157470 a ζ (i0, t0)) * f670928 D S.w579066 (v157470 a ζ (i0, t0))) ^ 2) ^ 2)) with
      l | l | l
    · exact absurd (iff_of_true (w982526 w593740 l).le (w977517 sZ.symm w980156.symm w593740 l).le) w257099
    · exact l
    · exact absurd (iff_of_false (not_le.mpr (w982526 w226368 l))
        (not_le.mpr (w977517 w980156.symm sZ.symm w226368 l))) w257099
  have w723285 : w553964 (w211410 D (S.w d) (S.δ d) (v157470 a ζ (i0, s1))) =
      w553964 ((S.w d 2 * (e721402 (S.w d) (v157470 a ζ (i0, s1)) * f670928 D (S.w d) (v157470 a ζ (i0, s1))) ^ 2) ^ 2) := by
    rw [w957407, w537612, w980156.2]
  have w085608 : w553964 (max (v676901 D S.w579066 S.δ0 a ζ) (S.w579066 2 * X)) =
      w553964 (max (o153732 D S.w579066 (v157470 a ζ (i0, t0)) * f670928 D S.w579066 (v157470 a ζ (i0, t0))) (S.w579066 2 * X)) := by
    rw [e0, w049026]
    split_ifs with hd
    · rfl
    · exact absurd (le_of_eq (w431100 S _ w863007 w537612)) hd
  have fd : w553964 (max (v676901 D (S.w d) (S.δ d) a ζ) (S.w579066 2 * X)) =
      w553964 (max (o153732 D (S.w d) (v157470 a ζ (i0, s1)) * f670928 D (S.w d) (v157470 a ζ (i0, s1))) (S.w579066 2 * X)) := by
    rw [w644468, w049026]
    split_ifs with hd
    · rfl
    · exact w359813 K F D S a z X d (i0, s1) t0 hR hC hT hz hs hB w190203
        (w431100 S _ w863007 w537612) hs1 hd w723285
  rw [fd, w085608]
  exact w503359 (w144864 S a ζ d i0 s1 t0)

namespace w248978

def w125853 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : Fin 3 → F :=
  ![w104755 D δ b, w409785 D δ ![b 0, b 2, b 1, b 3], w409785 D δ b]

def w123163 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : Prop :=
  w897359 D b ∧ (∀ i, w (b i) = n746359 w b) ∧ o097893 w b ≤ w 4 ∧ o153732 D w b ≤ w 2 * f670928 D w b ∧
    w874362 D w δ b ≤ w 2 * f670928 D w b

theorem w942620 {x y x' y' : Γ} (hx : w249114 x x') (hy : w249114 y y') (h0x : w875373 x' = 0)
    (w285138 : w875373 y' = 0) (h : x ≤ y) : x' ≤ y' := by
  by_cases hx0 : x = 0
  · rw [hx.1.mp hx0]; exact zero_le
  have hy0 : y ≠ 0 := fun e => hx0 (le_antisymm (e ▸ h) zero_le)
  have w961844 : x' ≠ 0 := mt hx.1.mpr hx0
  have w049452 : y' ≠ 0 := mt hy.1.mpr hy0
  have l : w553964 x' ≤ w553964 y' := by rw [← hx.2, ← hy.2]; exact w599189 hx0 h
  rcases lt_or_eq_of_le l with l | l
  · exact (w982526 w049452 l).le
  · exact (w214285 w961844 w049452 l (h0x.trans w285138.symm)).le

theorem w015885 {x : Γ} (hx : x ≠ 0) (n : ℕ) : w553964 (x ^ n) = n * w553964 x := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := w309752 h1 h1
    rw [mul_one] at this
    rw [pow_zero]; push_cast; linarith
  | succ n ih => rw [pow_succ, w309752 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem w755125 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w553964 (x / y) = w553964 x - w553964 y := by
  rw [div_eq_mul_inv, w309752 hx (inv_ne_zero hy), w012748 hy]; ring

theorem w270891 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (b : Fin 4 → F) (hs : w897359 D b)
    (w039105 : w553964 (w211410 D (S.w d) (S.δ d) b) =
      w553964 ((S.w d 2 * (e721402 (S.w d) b * f670928 D (S.w d) b) ^ 2) ^ 2)) :
    v090508 2 S.w579066 (S.δ d) ∧ w262278 D S.w579066 (S.δ d) b := by
  have hw := S.w342915
  have w051283 := w171405 S d
  have ap := S.ap d
  refine ⟨⟨fun g h => ?_, fun g h => ?_, ?_⟩, ?_⟩
  · exact w942620 (w051283 _) ((w051283 _).mul ((w051283 g).max (w051283 h))) (hw _)
      (w750607 (hw _) (w766770 (hw _) (hw _))) (ap.add g h)
  · exact w942620 (w051283 _) ((w051283 _).mul ((w051283 g).mul (w051283 h))) (hw _)
      (w750607 (hw _) (w750607 (hw _) (hw _))) (ap.mul g h)
  · exact w942620 (w051283 _) ((w051283 _).mul (w051283 _)) (hw _)
      (w750607 (hw _) (hw _)) ap.prime
  have hp : v132842 D b 0 1 ≠ 0 := hs.w727026 0 1 (by decide)
  have he : e721402 S.w579066 b ≠ 0 := w982234 _ b (hs.ne 0)
  have hpz : f670928 D S.w579066 b ≠ 0 := w273918 D _ b (hs.ne 0) hp
  have hnA : n746359 S.w579066 b ≠ 0 := w771239 _ b (hs.ne 0)
  have hn : o097893 S.w579066 b ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hs.off.1)) (pow_ne_zero _ hnA)
  have w503105 : S.w579066 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have w972570 : w553964 (1 : Γ) = 0 := by
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := w309752 h1 h1
    rw [mul_one] at this; linarith
  have w802905 : w875373 (1 : Γ) = 0 := by simpa using hw 1
  have w070838 : w553964 (S.w579066 2) < 0 := w972570 ▸ w425041 w503105 (hw _) w802905 h2
  have w392929 : S.w579066 4 = S.w579066 2 * S.w579066 2 := by rw [← map_mul]; norm_num
  have w336380 : S.w579066 4 ≠ 0 := w392929 ▸ mul_ne_zero w503105 w503105
  have w462266 : w553964 (S.w579066 4) = 2 * w553964 (S.w579066 2) := by rw [w392929, w309752 w503105 w503105]; ring
  have w669172 : e721402 S.w579066 b ^ 8 ≠ 0 := pow_ne_zero _ he
  have hep : e721402 S.w579066 b * f670928 D S.w579066 b ≠ 0 := mul_ne_zero he hpz
  have w980156 : w249114 ((S.w d 2 * (e721402 (S.w d) b * f670928 D (S.w d) b) ^ 2) ^ 2)
      ((S.w579066 2 * (e721402 S.w579066 b * f670928 D S.w579066 b) ^ 2) ^ 2) :=
    ((w051283 2).mul (((w944429 w051283 b).mul (w515370 D w051283 b)).pow 2)).pow 2
  have w962180 : (S.w579066 2 * (e721402 S.w579066 b * f670928 D S.w579066 b) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero w503105 (pow_ne_zero _ hep))
  have w713276 : w553964 (o097893 S.w579066 b) ≠ w553964 (e721402 S.w579066 b ^ 8) := by
    intro e
    have w704089 : max (o097893 S.w579066 b) (S.w579066 4 * e721402 S.w579066 b ^ 8) ≠ 0 :=
      fun z => hn (le_antisymm (z ▸ le_max_left _ _) zero_le)
    have w978027 : w553964 (max (o097893 S.w579066 b) (S.w579066 4 * e721402 S.w579066 b ^ 8)) = w553964 (o097893 S.w579066 b) := by
      rw [w313055 hn (mul_ne_zero w336380 w669172), w309752 w336380 w669172, w462266, ← e]
      exact max_eq_left (by linarith)
    have w179763 : p531163 D S.w579066 b ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ hpz) (pow_ne_zero _ hn))
        (mul_ne_zero (pow_ne_zero _ he) w704089)
    have w794754 : w553964 (p531163 D S.w579066 b) = 4 * w553964 (e721402 S.w579066 b) + 4 * w553964 (f670928 D S.w579066 b) := by
      unfold p531163
      rw [w755125 (mul_ne_zero (pow_ne_zero _ hpz) (pow_ne_zero _ hn))
          (mul_ne_zero (pow_ne_zero _ he) w704089),
        w309752 (pow_ne_zero _ hpz) (pow_ne_zero _ hn), w309752 (pow_ne_zero _ he) w704089, w978027,
        w015885 hpz, w015885 hn, w015885 he]
      rw [w015885 he] at e
      push_cast at e ⊢; linarith
    have lR : w553964 ((S.w579066 2 * (e721402 S.w579066 b * f670928 D S.w579066 b) ^ 2) ^ 2) =
        2 * w553964 (S.w579066 2) + 4 * w553964 (e721402 S.w579066 b) + 4 * w553964 (f670928 D S.w579066 b) := by
      rw [w015885 (mul_ne_zero w503105 (pow_ne_zero _ hep)),
        w309752 w503105 (pow_ne_zero _ hep),
        w015885 hep, w309752 he hpz]
      push_cast; ring
    have w785456 := w885683 D w051283 b
    have w513159 : p531163 D (S.w d) b ≤ w211410 D (S.w d) (S.δ d) b := by
      unfold w211410; exact le_max_of_le_left (le_max_right _ _)
    have l := w599189 (mt w785456.1.mp w179763) w513159
    rw [w785456.2, w039105, w980156.2, w794754, lR] at l
    linarith
  have hE : w249114 (if o097893 (S.w d) b < e721402 (S.w d) b ^ 8 then S.w d (w163276 D (S.δ d) b) ^ 2 else 0)
      (if o097893 S.w579066 b < e721402 S.w579066 b ^ 8 then S.w579066 (w163276 D (S.δ d) b) ^ 2 else 0) := by
    have w669737 := w459457 w051283 b
    have w302158 := (w944429 w051283 b).pow 8
    rcases lt_or_gt_of_ne w713276 with l | l
    · rw [if_pos (w977517 w669737.symm w302158.symm w669172 l), if_pos (w982526 w669172 l)]
      exact (w051283 _).pow 2
    · rw [if_neg (not_lt.mpr (w977517 w302158.symm w669737.symm hn l).le),
        if_neg (not_lt.mpr (w982526 hn l).le)]
      exact w249114.v419109 0
  have sZ : w249114 (w211410 D (S.w d) (S.δ d) b) (w211410 D S.w579066 (S.δ d) b) := by
    unfold w211410
    exact ((((w779996 D w051283 b).mul (w515370 D w051283 b)).pow 2).max (w885683 D w051283 b)).max hE
  have hA : w875373 (n746359 S.w579066 b) = 0 := w764591 _ fun i _ => hw _
  have hnn : w875373 (o153732 D S.w579066 b) = 0 :=
    w682092 (w766770 (hw _) (hw _)) (w300184 hA 2)
  have w371983 : w875373 (f670928 D S.w579066 b) = 0 :=
    w682092 (w764591 _ fun i _ => hw _) (w300184 hA 2)
  have hem : w875373 (e721402 S.w579066 b) = 0 := w682092 (w766770 (hw _) (hw _)) hA
  have hnb : w875373 (o097893 S.w579066 b) = 0 := w682092 (hw _) (w300184 hA 8)
  have hpos : w875373 (p531163 D S.w579066 b) = 0 :=
    w682092 (w750607 (w300184 w371983 4) (w300184 hnb 2))
      (w750607 (w300184 hem 4)
        (w766770 hnb (w750607 (hw _) (w300184 hem 8))))
  have hz : w875373 (w211410 D S.w579066 (S.δ d) b) = 0 := by
    unfold w211410
    refine w766770 (w766770 (w300184
      (w750607 hnn w371983) 2) hpos) ?_
    split_ifs
    · exact w300184 (hw _) 2
    · simp [w875373]
  have hr : w875373 ((S.w579066 2 * (e721402 S.w579066 b * f670928 D S.w579066 b) ^ 2) ^ 2) = 0 :=
    w300184 (w750607 (hw _) (w300184
      (w750607 hem w371983) 2)) 2
  have nz : w211410 D S.w579066 (S.δ d) b ≠ 0 := by
    have h1 : (o153732 D S.w579066 b * f670928 D S.w579066 b) ^ 2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (w863164 D _ b (hs.ne 0) hp) hpz)
    have h3 : (o153732 D S.w579066 b * f670928 D S.w579066 b) ^ 2 ≤ w211410 D S.w579066 (S.δ d) b := by
      unfold w211410; exact le_max_of_le_left (le_max_left _ _)
    exact fun e => h1 (le_antisymm (e ▸ h3) zero_le)
  unfold w262278
  exact le_of_eq (w214285 nz w962180 (by rw [← sZ.2, w039105, w980156.2]) (hz.trans hr.symm))

theorem w659055 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    [CharZero F] (S : v895175 2 K F D) (d : S.Dir) (b : Fin 4 → F) (hs : w897359 D b)
    (w039105 : w553964 (w211410 D (S.w d) (S.δ d) b) =
      w553964 ((S.w d 2 * (e721402 (S.w d) b * f670928 D (S.w d) b) ^ 2) ^ 2)) :
    v090508 2 S.w579066 (S.δ d) ∧ w262278 D S.w579066 (S.δ d) b :=
  w270891 S d b hs w039105

theorem w489740 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    v015178 D (w023256 b) (δ ∘ w023256 b) k = v015178 D b (δ ∘ b) (w557529 k) := by
  fin_cases k <;>
    simp [v015178, Matrix.det_fin_three, w023256, w557529, Fin.succAbove] <;> ring

theorem w358220 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    w874362 D w δ (w023256 b) = w874362 D w δ b := by
  have h : w544947 D w δ (w023256 b) = fun k => w544947 D w δ b (w557529 k) := by
    funext k
    unfold w544947 m768693
    rw [w960109, w489740]
  unfold w874362
  rw [h]
  exact w562941 w557529 (w544947 D w δ b)

theorem w617946 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : o097893 w (w023256 b) = o097893 w b := by
  have h : v641011 (w023256 b) = v641011 b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination -hb
  unfold o097893
  rw [w960109, h]

theorem w740850 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    o153732 D w (w023256 b) = o153732 D w b := by
  unfold o153732
  rw [w960109, max_comm]
  rfl

theorem w016793 {x y : Γ} (hy : y ≠ 0) (w224943 : w875373 x = 0) (w529526 : w875373 y = 0)
    (h : w553964 x ≤ w553964 y) : x ≤ y := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_le
  rcases h.lt_or_eq with l | l
  · exact (w982526 hy l).le
  · exact (w214285 hx hy l (w224943.trans w529526.symm)).le

theorem w759614 (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (z : K)
    (d : S.Dir) (q : Fin 3 × Bool) (t0 : Bool) (hz : z ^ 8 = -1) (hs : w897359 D a)
    (h0 : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (q.1, t0)))
    (hd : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)) :
    (e721402 S.w579066 (v157470 a (algebraMap K F z) q) = 1 ∧
             w022940 D S.w579066 (S.δ d) (v157470 a (algebraMap K F z) q)) ∨
      (e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1 ∧
        w153357 D S.w579066 (v157470 a (algebraMap K F z) q) <
          e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q) ∧
        w544947 D S.w579066 (S.δ d) (v157470 a (algebraMap K F z) q) 2 ≤
          e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) := by
  set ζ := algebraMap K F z with w629573
  have hζ : ζ ^ 8 = -1 := by rw [w629573, ← map_pow, hz, map_neg, map_one]
  obtain ⟨i, t⟩ := q
  dsimp only at h0 ⊢
  have w819175 := hC K F D S.w579066 S.δ0 a ζ S.small S.w121116 hζ hs
  have w718680 : w897359 D (v157470 a ζ (i, t)) := (w819175 (i, t)).1
  have w990466 : w897359 D (v157470 a ζ (i, t0)) := (w819175 (i, t0)).1
  have w671926 : w875373 (n746359 S.w579066 (v157470 a ζ (i, t))) = 0 := w764591 _ fun j _ => S.w342915 _
  have w993342 := w982234 S.w579066 _ (w718680.ne 0)
  have w932848 := w273918 D S.w579066 _ (w718680.ne 0) (w718680.w727026 0 1 (by decide))
  have w371131 := w771239 S.w579066 _ (w718680.ne 0)
  by_cases hl : e721402 S.w579066 (v157470 a ζ (i, t)) < 1
  · right
    have w654578 : t = t0 := by
      by_contra w654578
      have fl : v157470 a ζ (i, t0) = w023256 (v157470 a ζ (i, t)) := w421982 a ζ i t t0 w654578
      by_cases w308160 : e721402 S.w579066 (v157470 a ζ (i, t0)) < 1
      · exact w654578 (congrArg Prod.snd (w088922 S.w579066 a ζ hζ hs (i, t) (i, t0) hl w308160))
      · have r := h0
        rw [w022940, if_neg w308160, fl, w429400] at r
        rw [r.1] at hl
        exact lt_irrefl 1 hl
    subst w654578
    have w575353 := h0
    rw [w022940, if_pos hl] at w575353
    have w760782 := w502708 S d _ hl
    have w293067 := hd
    rw [w022940, if_pos w760782] at w293067
    refine ⟨hl, w575353.1, ?_⟩
    by_cases hm : w544947 D S.w579066 (S.δ d) (v157470 a ζ (i, t)) 2 = 0
    · rw [hm]; exact zero_le
    have w942729 := w950245 D (w171405 S d) (S.δ d) (v157470 a ζ (i, t)) 2
    have w302158 := (w944429 (w171405 S d) (v157470 a ζ (i, t))).mul
      (w515370 D (w171405 S d) (v157470 a ζ (i, t)))
    have w424745 : w544947 D (S.w d) (S.δ d) (v157470 a ζ (i, t)) 2 ≠ 0 := mt w942729.1.mp hm
    have l := w599189 w424745 w293067.2.le
    rw [w942729.2, w302158.2] at l
    exact w016793 (mul_ne_zero w993342 w932848)
      (w682092 (S.w342915 _) (w300184 w671926 3))
      (w750607 (w682092 (w766770 (S.w342915 _) (S.w342915 _)) w671926)
        (w682092 (w764591 _ fun j _ => S.w342915 _) (w300184 w671926 2)))
      l
  · left
    have he : e721402 S.w579066 (v157470 a ζ (i, t)) = 1 := le_antisymm (w328434 _ _) (not_lt.mp hl)
    refine ⟨he, ?_⟩
    have w308160 : ¬ e721402 S.w579066 (v157470 a ζ (i, t0)) < 1 := by
      by_cases w654578 : t = t0
      · rw [← w654578]; exact hl
      intro w308160
      have fl : v157470 a ζ (i, t0) = w023256 (v157470 a ζ (i, t)) := w421982 a ζ i t t0 w654578
      have w760782 := w502708 S d _ w308160
      by_cases hl' : e721402 (S.w d) (v157470 a ζ (i, t)) < 1
      · exact w654578 (congrArg Prod.snd (w088922 (S.w d) a ζ hζ hs (i, t) (i, t0) hl' w760782))
      · have r := hd
        rw [w022940, if_neg hl', ← fl] at r
        rw [r.1] at w760782
        exact lt_irrefl 1 w760782
    have w575353 := h0
    rw [w022940, if_neg w308160] at w575353
    have P : e721402 S.w579066 (w023256 (v157470 a ζ (i, t))) = 1 ∧ o097893 S.w579066 (v157470 a ζ (i, t)) < 1 ∧
        o153732 D S.w579066 (v157470 a ζ (i, t)) < f670928 D S.w579066 (v157470 a ζ (i, t)) ∧
        w874362 D S.w579066 S.δ0 (v157470 a ζ (i, t)) < f670928 D S.w579066 (v157470 a ζ (i, t)) := by
      by_cases w654578 : t = t0
      · rw [w654578]; exact w575353
      have fl : v157470 a ζ (i, t) = w023256 (v157470 a ζ (i, t0)) :=
        w421982 a ζ i t0 t (Ne.symm w654578)
      rw [fl, w429400, w617946 _ _ w990466.eq, w740850,
        w136559, w358220]
      exact ⟨le_antisymm (w328434 _ _) (not_lt.mp w308160), w575353.2.1, w575353.2.2.1, w575353.2.2.2⟩
    rw [w022940, if_neg hl]
    refine ⟨P.1, P.2.1, P.2.2.1, ?_⟩
    have w321113 : 0 < n746359 S.w579066 (v157470 a ζ (i, t)) ^ 3 :=
      lt_of_le_of_ne zero_le (Ne.symm (pow_ne_zero 3 w371131))
    have hN : 0 < f670928 D S.w579066 (v157470 a ζ (i, t)) * n746359 S.w579066 (v157470 a ζ (i, t)) ^ 3 :=
      lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero w932848 (pow_ne_zero 3 w371131)))
    have w376869 : S.w579066 8 < 1 := by
      have e : (8 : F) = 2 ^ 3 := by norm_num
      rw [e, map_pow]
      exact pow_lt_one₀ zero_le S.small (by norm_num)
    unfold w874362
    refine (Finset.sup_lt_iff (lt_of_le_of_lt bot_le (lt_of_le_of_ne zero_le (Ne.symm w932848)))).mpr
      fun k _ => ?_
    have w532320 : w544947 D S.w579066 S.δ0 (v157470 a ζ (i, t)) k < f670928 D S.w579066 (v157470 a ζ (i, t)) :=
      lt_of_le_of_lt (Finset.le_sup (f := w544947 D S.w579066 S.δ0 (v157470 a ζ (i, t))) (Finset.mem_univ k))
        P.2.2.2
    unfold w544947 at w532320 ⊢
    rw [div_lt_iff₀ w321113] at w532320 ⊢
    have hsplit : m768693 D (S.δ d) (v157470 a ζ (i, t)) k =
        (m768693 D (S.δ d) (v157470 a ζ (i, t)) k - m768693 D S.δ0 (v157470 a ζ (i, t)) k) +
          m768693 D S.δ0 (v157470 a ζ (i, t)) k := (sub_add_cancel _ _).symm
    rw [hsplit]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ w532320)
    exact lt_of_le_of_lt (w975373 S d _ k) (mul_lt_of_lt_one_left hN w376869)

theorem w755226 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : max (w x) (w y) = N)
    (hlt : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_or_eq_of_le hx with hx' | hx'
  · exfalso
    have hy' : w y = N := by
      rcases max_choice (w x) (w y) with h | h
      · rw [h] at hm; exact absurd hm (ne_of_lt hx')
      · rw [h] at hm; exact hm
    have hl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, hy']; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    have he := Valuation.map_sub_eq_of_lt_right w hl
    rw [he, map_pow, hy'] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨hx', ?_⟩
    rcases lt_or_eq_of_le hy with hy' | hy'
    · exfalso
      have hl : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
      have he := Valuation.map_sub_eq_of_lt_left w hl
      rw [he, map_pow, hx'] at hlt
      exact lt_irrefl _ hlt
    · exact hy'

theorem w865464 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · have h : ∀ i, w (b i) ≤ n746359 w b := fun i =>
      Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem w692144 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : w897359 D b) (w845670 : w262278 D w δ b) :
    o153732 D w b ≤ w 2 * e721402 w b ^ 2 * f670928 D w b ∧ o097893 w b ≤ w 4 * e721402 w b ^ 8 ∧
      (e721402 w b < 1 → w (b 2) = n746359 w b ∧ w (b 3) = n746359 w b) ∧
      (e721402 w b = 1 → e721402 w (w023256 b) = 1 → o097893 w b < 1 → ∀ i, w (b i) = n746359 w b) := by
  have hA : n746359 w b ≠ 0 := w771239 w b (hs.ne 0)
  have w626069 : 0 < n746359 w b := lt_of_le_of_ne zero_le (Ne.symm hA)
  have hem : e721402 w b ≠ 0 := w982234 w b (hs.ne 0)
  have hep : f670928 D w b ≠ 0 := w273918 D w b (hs.ne 0) (hs.w727026 0 1 (by decide))
  have hbe : v641011 b ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hnb : o097893 w b ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff w).mpr hbe) (pow_ne_zero 8 hA)
  have hN := w865464 w b
  have hle : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have w772833 : v641011 b = b 2 ^ 8 - b 3 ^ 8 := by
    unfold v641011; linear_combination hs.eq
  have h4 : w 4 = w 2 ^ 2 := by
    rw [← map_pow]; norm_num
  have w922698 : (o153732 D w b * f670928 D w b) ^ 2 ≤ w211410 D w δ b := by
    unfold w211410; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hz2 : p531163 D w b ≤ w211410 D w δ b := by
    unfold w211410; exact le_trans (le_max_right _ _) (le_max_left _ _)
  unfold w262278 at w845670
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (o153732 D w b * f670928 D w b) ^ 2 ≤ (w 2 * e721402 w b ^ 2 * f670928 D w b * f670928 D w b) ^ 2 := by
      have e : (w 2 * (e721402 w b * f670928 D w b) ^ 2) ^ 2 =
          (w 2 * e721402 w b ^ 2 * f670928 D w b * f670928 D w b) ^ 2 := by
        rw [mul_pow (e721402 w b), pow_two (f670928 D w b)]; simp only [mul_assoc]
      rw [← e]; exact le_trans w922698 w845670
    rw [pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero] at h1
    exact (mul_le_mul_iff_of_pos_right (lt_of_le_of_ne zero_le (Ne.symm hep))).mp h1
  · by_cases hc : w 4 * e721402 w b ^ 8 ≤ o097893 w b
    · have hp := le_trans hz2 w845670
      unfold p531163 at hp
      rw [max_eq_left hc] at hp
      have hpos : 0 < e721402 w b ^ 4 * o097893 w b :=
        lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero (pow_ne_zero 4 hem) hnb))
      rw [div_le_iff₀ hpos] at hp
      have hq : 0 < f670928 D w b ^ 4 * o097893 w b :=
        lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero (pow_ne_zero 4 hep) hnb))
      refine (mul_le_mul_iff_of_pos_right hq).mp ?_
      have e1 : o097893 w b * (f670928 D w b ^ 4 * o097893 w b) = f670928 D w b ^ 4 * o097893 w b ^ 2 := by
        rw [mul_left_comm, ← pow_two]
      have e2 : w 4 * e721402 w b ^ 8 * (f670928 D w b ^ 4 * o097893 w b) =
          (w 2 * (e721402 w b * f670928 D w b) ^ 2) ^ 2 * (e721402 w b ^ 4 * o097893 w b) := by
        have w734877 : e721402 w b ^ 8 = e721402 w b ^ 4 * e721402 w b ^ 4 := by rw [← pow_add]
        rw [h4, w734877]
        simp only [mul_pow, ← pow_mul, Nat.reduceMul, mul_comm, mul_left_comm, mul_assoc]
      rw [e1, e2]; exact hp
    · exact le_of_lt (not_le.mp hc)
  · intro h1
    unfold e721402 at h1
    rw [div_lt_one₀ w626069] at h1
    have hm : max (w (b 2)) (w (b 3)) = n746359 w b := by
      rw [hN] at h1 ⊢
      rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h | h
      · rw [h] at h1; exact absurd h1 (lt_irrefl _)
      · rw [h]
    have hlt : w (b 2 ^ 8 - b 3 ^ 8) < n746359 w b ^ 8 := by
      rw [← w772833]
      unfold v641011
      refine lt_of_le_of_lt (Valuation.map_sub w _ _) ?_
      rw [map_pow, map_pow]
      exact max_lt (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) h1) zero_le (by norm_num))
        (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) h1) zero_le (by norm_num))
    exact w755226 w (hle 2) (hle 3) hm hlt
  · intro h1 h2 h3
    unfold e721402 at h1 h2
    rw [div_eq_one_iff_eq hA] at h1
    rw [w960109, div_eq_one_iff_eq hA] at h2
    change max (w (b 2)) (w (b 3)) = n746359 w b at h2
    unfold o097893 at h3
    rw [div_lt_one₀ (pow_pos w626069 8)] at h3
    have p1 := w755226 w (hle 0) (hle 1) h1 h3
    rw [w772833] at h3
    have p2 := w755226 w (hle 2) (hle 3) h2 h3
    intro i
    fin_cases i
    · exact p1.1
    · exact p1.2
    · exact p2.1
    · exact p2.2

def w391481 : Γ →*₀ ℝ where
  toFun x := if x = 0 then 0 else Real.exp (w553964 x)
  map_zero' := if_pos rfl
  map_one' := by
    rw [if_neg one_ne_zero]
    have : w553964 (1 : Γ) = 0 := by
      rw [show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, w627241]; rfl
    rw [this, Real.exp_zero]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [if_neg (mul_ne_zero hx hy), if_neg hx, if_neg hy, w309752 hx hy, Real.exp_add]

theorem w035833 (x : Γ) : 0 ≤ w391481 x := by
  show 0 ≤ (if x = 0 then 0 else Real.exp (w553964 x))
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem w363844 {x : Γ} (hx : x ≠ 0) : 0 < w391481 x := by
  show 0 < (if x = 0 then 0 else Real.exp (w553964 x))
  rw [if_neg hx]; exact Real.exp_pos _

theorem w046255 {x y : Γ} (h : x ≤ y) : w391481 x ≤ w391481 y := by
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact w035833 y
  have hy : y ≠ 0 := fun e => hx (le_antisymm (e ▸ h) zero_le)
  show (if x = 0 then 0 else Real.exp (w553964 x)) ≤ (if y = 0 then 0 else Real.exp (w553964 y))
  rw [if_neg hx, if_neg hy]
  exact Real.exp_le_exp.mpr (w599189 hx h)

theorem w270379 (x y : Γ) :
    w391481 (max x y) = max (w391481 x) (w391481 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (w046255 h)]
  · rw [max_eq_left h, max_eq_left (w046255 h)]

theorem w225759 {x y : Γ} (hx : w875373 x = 0) (hy : w875373 y = 0)
    (h : w391481 x ≤ w391481 y) : x ≤ y := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact zero_le
  by_cases hy0 : y = 0
  · exact absurd (h.trans_eq (by rw [hy0, map_zero])) (not_le.mpr (w363844 hx0))
  have h' : Real.exp (w553964 x) ≤ Real.exp (w553964 y) := by
    have e1 : w391481 x = Real.exp (w553964 x) := if_neg hx0
    have e2 : w391481 y = Real.exp (w553964 y) := if_neg hy0
    rw [← e1, ← e2]; exact h
  rcases lt_or_eq_of_le (Real.exp_le_exp.mp h') with hl | hl
  · exact (w982526 hy0 hl).le
  · exact (w214285 hx0 hy0 hl (hx.trans hy.symm)).le

theorem w381565 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    w391481 (w (x + y)) ≤ max (w391481 (w x)) (w391481 (w y)) := by
  rw [← w270379]; exact w046255 (Valuation.map_add _ _ _)

theorem w524987 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    w391481 (w (x - y)) ≤ max (w391481 (w x)) (w391481 (w y)) := by
  rw [← w270379]; exact w046255 (Valuation.map_sub _ _ _)

theorem w907468 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) := by field_simp; ring
  have hw : w (x * y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hx hy)
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw), map_mul]
  exact hap.mul x y

theorem w942629 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) {x : F} (hx : x ≠ 0) (k : ℕ) :
    w (δ (x ^ k) / x ^ k - k * (δ x / x)) ≤ w 2 := by
  induction k with
  | zero =>
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, map_one, pow_zero, div_one, Nat.cast_zero, zero_mul,
      sub_zero] at h ⊢
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at h
  | succ k ih =>
    have e : δ (x ^ (k + 1)) / x ^ (k + 1) - ((k + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ k * x) / (x ^ k * x) - δ (x ^ k) / x ^ k - δ x / x) +
          (δ (x ^ k) / x ^ k - k * (δ x / x)) := by
      rw [← pow_succ]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _ (w907468 w δ hap (pow_ne_zero k hx) hx) ih

theorem w016317 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h0 : b 0 ≠ 0) (h1 : b 1 ≠ 0)
    (h3 : b 3 ≠ 0) :
    m768693 D δ b 2 = b 0 * b 1 * b 3 * (-(4 * symbol D δ (b 0 / b 1) (b 1 / b 3)) +
      4 * (v132842 D b 1 0 / (b 0 * b 1) *
          (δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3) -
        lam D b * (δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1))) := by
  unfold m768693 v015178 symbol lam v132842
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Function.comp_apply, Derivation.leibniz_div, smul_eq_mul]
  have s0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have s1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have s2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp only [s0, s1, s2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  generalize δ (b 0 / b 1) = dA
  generalize δ (b 1 / b 3) = w117276
  field_simp
  ring

theorem w794906 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h1 : b 1 ≠ 0)
    (h3 : b 3 ≠ 0) (w279899 : (2 : F) ≠ 0) (w297025 : b 0 ^ 8 - b 1 ^ 8 ≠ 0) :
    w163276 D δ b = (b 1 / b 3) ^ 4 * lam D b * (b 0 / b 1) ^ 8 *
            (4 * symbol D δ (b 0 / b 1) (b 1 / b 3)) +
      (b 1 / b 3) ^ 4 * lam D b ^ 2 * ((b 0 / b 1) ^ 4 - 1 +
        (δ ((b 0 / b 1) ^ 8 - 1) / 2 - 4 * (b 0 / b 1) ^ 7 * δ (b 0 / b 1) - ((b 0 / b 1) ^ 4 - 1))
            +
        ((b 0 / b 1) ^ 8 - 1) * (δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) /
            ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) - 8 * (δ (b 1 / b 3) / (b 1 / b 3)) -
          δ ((b 0 / b 1) ^ 8 - 1) / ((b 0 / b 1) ^ 8 - 1)) / 2) := by
  have hX : (b 0 / b 1) ^ 8 - 1 ≠ 0 := by
    rw [div_pow, div_sub_one (pow_ne_zero 8 h1)]; exact div_ne_zero w297025 (pow_ne_zero 8 h1)
  have hg : v641011 b / b 3 ^ 8 = (b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1) := by
    unfold v641011; field_simp
  have hbe : v641011 b = b 3 ^ 8 * ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) := by
    rw [← hg]; field_simp
  unfold w163276
  rw [hg, hbe]
  unfold symbol lam v132842
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
    Derivation.leibniz_div, smul_eq_mul]
  generalize δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) = dg
  generalize δ ((b 0 / b 1) ^ 8 - 1) = dX
  generalize δ (b 0 / b 1) = dA
  generalize δ (b 1 / b 3) = w117276
  have hX' : (b 0 / b 1) ^ 8 - 1 = (b 0 ^ 8 - b 1 ^ 8) / b 1 ^ 8 := by field_simp
  rw [hX']
  simp only [nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
  field_simp
  ring

theorem w524633 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (h2 : w 2 < 1)
    (w088828 : ∀ g, w875373 (w g) = 0) (hs : w897359 D b) (hb2 : w (b 2) = n746359 w b) (w924906 : w (b 3) = n746359 w b)
    (hnn : o153732 D w b ≤ w 2 * e721402 w b ^ 2 * f670928 D w b)
    (hm : w391481 (w (b 1)) = w391481 (w (b 0))) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) = w (v132842 D b 3 1) := by
  have w713276 := hs.ne
  have w055743 := w713276 0
  have hb1 := w713276 1
  have w421219 := w713276 3
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).mpr hx
  have hnon : ∀ x : Γ, 0 ≤ w391481 x := w035833
  have w038255 : w391481 (w 2) < 1 := by
    by_contra hc
    have h := w225759 (w088828 1) (w088828 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have w846707 : 0 ≤ w391481 (w 2) := hnon _
  have hn : 0 < w391481 (w (b 3)) := w363844 (hw w421219)
  have hm0 : 0 < w391481 (w (b 0)) := w363844 (hw w055743)
  have w635673 : w391481 (w (b 0)) ≤ w391481 (w (b 3)) := by
    rw [w924906]
    exact w046255 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))

  have hanti : ∀ i j, w391481 (w (v132842 D b j i)) = w391481 (w (v132842 D b i j)) := by
    intro i j
    rw [show v132842 D b j i = -v132842 D b i j by unfold v132842; ring, Valuation.map_neg]
  have hdiag : ∀ i, v132842 D b i i = 0 := fun i => by unfold v132842; ring
  have w443210 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (hw (hs.w727026 0 1 (by decide))))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
        (Finset.mem_univ (0, 1)))).ne'
  have w403388 := w363844 w443210
  have w613414 : max (w391481 (w (v132842 D b 0 1))) (w391481 (w (v132842 D b 2 3))) ≤
      w391481 (w 2) * (w391481 (w (b 0)) / w391481 (w (b 3))) ^ 2 *
          w391481 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) := by
    have h := w046255 hnn
    unfold o153732 e721402 f670928 at h
    rw [← w924906] at h
    simp only [map_div₀, map_mul, map_pow, w270379, hm, max_self] at h
    rw [div_le_iff₀ (pow_pos hn 2)] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  have w297604 : w391481 (w (b 0)) / w391481 (w (b 3)) ≤ 1 := div_le_one_of_le₀ w635673
      hn.le
  have hmn0 : 0 < w391481 (w (b 0)) / w391481 (w (b 3)) := div_pos hm0 hn
  have w298922 : w391481 (w (v132842 D b 0 1)) ≤ w391481 (w 2) * w391481
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) := by
    refine (le_max_left _ _).trans (w613414.trans ?_)
    have : (w391481 (w (b 0)) / w391481 (w (b 3))) ^ 2 ≤ 1 := pow_le_one₀ hmn0.le
        w297604
    calc _ = w391481 (w 2) * w391481 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w
        (v132842 D b q.1 q.2)) *
          (w391481 (w (b 0)) / w391481 (w (b 3))) ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg w846707 w403388.le) this
  have w237631 : w391481 (w (v132842 D b 2 3)) ≤ w391481 (w 2) * w391481
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) := by
    refine (le_max_right _ _).trans (w613414.trans ?_)
    have : (w391481 (w (b 0)) / w391481 (w (b 3))) ^ 2 ≤ 1 := pow_le_one₀ hmn0.le
        w297604
    calc _ = w391481 (w 2) * w391481 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w
        (v132842 D b q.1 q.2)) *
          (w391481 (w (b 0)) / w391481 (w (b 3))) ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg w846707 w403388.le) this
  have w860297 : w391481 (w (b 3)) / w391481 (w (b 0)) * w391481 (w (v132842 D
      b 0 1)) ≤
      w391481 (w 2) * w391481 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b
          q.1 q.2)) := by
    have h := (le_max_left _ _).trans w613414
    have e : w391481 (w (b 3)) / w391481 (w (b 0)) * (w391481 (w 2) *
        (w391481 (w (b 0)) / w391481 (w (b 3))) ^ 2 * w391481
            (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))) =
        w391481 (w 2) * w391481 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D
            b q.1 q.2)) * (w391481 (w (b 0)) / w391481 (w (b 3))) := by
      field_simp
    calc _ ≤ w391481 (w (b 3)) / w391481 (w (b 0)) * (w391481 (w 2) *
          (w391481 (w (b 0)) / w391481 (w (b 3))) ^ 2 * w391481
              (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))) :=
          mul_le_mul_of_nonneg_left h (div_pos hn hm0).le
      _ = _ := e
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg w846707 w403388.le) w297604
  have w865380 : w391481 (w (b 2)) = w391481 (w (b 3)) := by rw [hb2, w924906]
  have w903376 : w391481 (w (v132842 D b 1 2)) ≤ max (w391481 (w (v132842 D b 3 1)))
      (w391481 (w 2) * w391481 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D
      b q.1 q.2))) := by
    have e : v132842 D b 1 2 = b 1 / b 3 * v132842 D b 3 2 + b 2 / b 3 * v132842 D b 1 3 := by
      unfold v132842; field_simp; ring
    have u := w381565 w (b 1 / b 3 * v132842 D b 3 2) (b 2 / b 3 * v132842 D b 1 3)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, w865380, div_self hn.ne', one_mul] at u
    rw [hanti 2 3, hanti 3 1] at u
    refine u.trans (max_le ?_ (le_max_left _ _))
    refine le_max_of_le_right ((mul_le_of_le_one_left (hnon _) w297604).trans w237631)
  have w177847 : w391481 (w (v132842 D b 0 3)) ≤ max (w391481 (w (v132842 D b 3 1)))
      (w391481 (w 2) * w391481 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D
      b q.1 q.2))) := by
    have e : v132842 D b 0 3 = b 0 / b 1 * v132842 D b 1 3 + b 3 / b 1 * v132842 D b 0 1 := by
      unfold v132842; field_simp; ring
    have u := w381565 w (b 0 / b 1 * v132842 D b 1 3) (b 3 / b 1 * v132842 D b 0 1)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, div_self hm0.ne', one_mul] at u
    rw [hanti 3 1] at u
    exact u.trans (max_le (le_max_left _ _) (le_max_of_le_right w860297))
  have w058862 : w391481 (w (v132842 D b 0 2)) ≤ max (w391481 (w (v132842 D b 3 1)))
      (w391481 (w 2) * w391481 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D
      b q.1 q.2))) := by
    have e : v132842 D b 0 2 = b 0 / b 1 * v132842 D b 1 2 + b 2 / b 1 * v132842 D b 0 1 := by
      unfold v132842; field_simp; ring
    have u := w381565 w (b 0 / b 1 * v132842 D b 1 2) (b 2 / b 1 * v132842 D b 0 1)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, w865380, div_self hm0.ne', one_mul] at u
    exact u.trans (max_le w903376 (le_max_of_le_right w860297))
  have w986290 : w391481 (w (v132842 D b 0 1)) ≤ max (w391481 (w (v132842 D b 3 1)))
      (w391481 (w 2) * w391481 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D
      b q.1 q.2))) :=
    le_max_of_le_right w298922
  have w480103 : w391481 (w (v132842 D b 2 3)) ≤ max (w391481 (w (v132842 D b 3 1)))
      (w391481 (w 2) * w391481 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D
      b q.1 q.2))) :=
    le_max_of_le_right w237631
  have w605400 : w391481 (w (v132842 D b 3 1)) ≤ max (w391481 (w (v132842 D b 3 1)))
      (w391481 (w 2) * w391481 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D
      b q.1 q.2))) :=
    le_max_left _ _
  have hfin : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have key : ∀ i j : Fin 4,
      w391481 (w (v132842 D b i j)) ≤ max (w391481 (w (v132842 D b 3 1))) (w391481
          (w 2) * w391481 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)))
          := by
    intro i j
    rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl
    all_goals first
      | (rw [hdiag, map_zero, map_zero]; exact le_max_of_le_left (hnon _))
      | assumption
      | (rw [hanti]; assumption)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
  have w704251 : w391481 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) ≤
      w391481 (w (v132842 D b 3 1)) := by
    have h := key q.1 q.2
    rw [show w (v132842 D b q.1 q.2) = (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
        from hq.symm] at h
    rcases le_max_iff.mp h with h | h
    · exact h
    · linarith [mul_lt_mul_of_pos_right w038255 w403388]
  exact
    le_antisymm (Finset.sup_le fun q _ => w225759 (w088828 _) (w088828 _)
      ((w046255 (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
        (Finset.mem_univ q))).trans w704251))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) (Finset.mem_univ (3, 1)))

theorem w806052 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (w088828 : ∀ g, w875373 (w g) = 0) (A : F) (w657713 : w391481 (w A) = 1)
    (w106899 : w391481 (w (A ^ 8 - 1)) ≤ w391481 (w 2) ^ 2) :
    w391481 (w (A ^ 4 - 1)) ≤ w391481 (w 2) ∧
      w391481 (w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) ≤ w391481
          (w 2) := by
  have hnon : ∀ x : Γ, 0 ≤ w391481 x := w035833
  have w038255 : w391481 (w 2) < 1 := by
    by_contra hc
    have h := w225759 (w088828 1) (w088828 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have w846707 : 0 ≤ w391481 (w 2) := hnon _
  have w404545 : w391481 (w 4) = w391481 (w 2) ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, map_mul, sq]
  have hA1 : w (A - 1) < 1 := by
    by_contra hc
    have ha : 1 ≤ w391481 (w (A - 1)) := by
      have h := w046255 (not_lt.mp hc); rwa [map_one] at h
    have u1 := w524987 w (A + 1) 2
    rw [show A + 1 - 2 = A - 1 by ring] at u1
    have p1 : 1 ≤ w391481 (w (A + 1)) := by
      rcases le_max_iff.mp u1 with h | h <;> linarith
    have w780697 := w524987 w (A ^ 2 + 1) (2 * A)
    rw [show A ^ 2 + 1 - 2 * A = (A - 1) ^ 2 by ring,
      map_pow, map_pow, map_mul, map_mul, w657713, mul_one] at w780697
    have p2 : 1 ≤ w391481 (w (A ^ 2 + 1)) := by
      rcases le_max_iff.mp w780697 with h | h <;> nlinarith
    have u4 := w524987 w (A ^ 4 + 1) (2 * A ^ 2)
    rw [show A ^ 4 + 1 - 2 * A ^ 2 =
        ((A - 1) * (A + 1)) ^ 2 by ring] at u4
    simp only [map_pow, map_mul, w657713, one_pow, mul_one] at u4
    have w182631 : 1 ≤ w391481 (w (A ^ 4 + 1)) := by
      have : 1 ≤ (w391481 (w (A - 1)) *
          w391481 (w (A + 1))) ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le ha p1)
      rcases le_max_iff.mp u4 with h | h <;> nlinarith
    have w734877 : A ^ 8 - 1 = (A - 1) * (A + 1) * (A ^ 2 + 1) *
        (A ^ 4 + 1) := by ring
    rw [w734877, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at w106899
    have w087246 := one_le_mul_of_one_le_of_one_le ha p1
    have w105579 := one_le_mul_of_one_le_of_one_le w087246 p2
    have w358612 := one_le_mul_of_one_le_of_one_le w105579 w182631
    nlinarith
  have w888057 : w391481 (w (A - 1)) ≤ 1 := by
    have h := w046255 hA1.le; rwa [map_one] at h
  have w453164 : w391481 (w (A + 1)) ≤ 1 := by
    have u := w381565 w (A - 1) 2
    rw [show A - 1 + 2 = A + 1 by ring] at u
    exact u.trans (max_le w888057 w038255.le)
  have hy : w391481 (w (A ^ 4 - 1)) ≤ w391481 (w 2) := by
    by_contra hc
    rw [not_le] at hc
    have u := w524987 w (A ^ 4 - 1 + 2) 2
    rw [show A ^ 4 - 1 + 2 - 2 = A ^ 4 - 1 by ring] at u
    have p := (le_max_iff.mp u).resolve_right (not_le.mpr hc)
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 - 1 + 2) by ring,
      map_mul, map_mul] at w106899
    nlinarith
  have hE := (hR K F w δ h2 hap).2 A hA1
  have w120792 : w391481 (w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A -
      (A ^ 4 - 1))) ≤ w391481 (w 2) := by
    have h := w046255 hE
    rw [w270379, w270379, w404545,
      show A ^ 2 - 1 = (A - 1) * (A + 1) by ring,
      map_mul, map_mul, map_mul, map_mul] at h
    refine h.trans (max_le ?_ (max_le ?_ ?_))
    · have := mul_le_one₀ w888057 (hnon _) w453164
      nlinarith [hnon (w 2)]
    · nlinarith
    · nlinarith
  exact ⟨hy, w120792⟩

theorem w267788 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x ^ 8 * y) / (x ^ 8 * y) - 8 * (δ x / x) - δ y / y) ≤ w 2 := by
  have u := w907468 w δ hap (pow_ne_zero 8 hx) hy
  have v := w942629 w δ hap hx 8
  have e : δ (x ^ 8 * y) / (x ^ 8 * y) - 8 * (δ x / x) - δ y / y =
      (δ (x ^ 8 * y) / (x ^ 8 * y) - δ (x ^ 8) / x ^ 8 - δ y / y) +
        (δ (x ^ 8) / x ^ 8 - ((8 : ℕ) : F) * (δ x / x)) := by
    push_cast; ring
  rw [e]
  exact Valuation.map_add_le _ u v

theorem w072190 {t m n p s w855738 r a w248954 e2 w694113 Q : ℝ} (w846707 : 0 < t) (w038255 : t < 1)
    (hm : 0 < m) (hn : 0 < n) (hmn : m ≤ n) (hp : 0 < p) (hr : r ≤ t)
    (hpe : w855738 ≤ t * (m / n * (p / n ^ 2)) ^ 2)
    (w512847 : (m / n) ^ 4 * (p / (m * n)) * s ≤ max w855738 ((m / n) ^ 4 * (p / (m * n)) ^ 2 * r))
    (w298922 : w248954 ≤ t * (m / n) ^ 2 * p) (ha : a = w248954 / (m * m)) (w441559 : e2 ≤ t) (w166399 : w694113 ≤ t)
    (w782798 : 0 ≤ e2) (w962917 : 0 ≤ w694113)
    (hQ : Q ≤ max s (t ^ 2 * max (a * w694113) (p / (m * n) * e2))) :
    m * m * n * Q / n ^ 3 ≤ t * (m / n) * (p / n ^ 2) := by
  have hl : 0 < p / (m * n) := by positivity
  have hμ : 0 < m / n := by positivity
  have e1 : t * (m / n * (p / n ^ 2)) ^ 2 = (m / n) ^ 4 * (p / (m * n)) * (t * (p / (m * n))) := by
    field_simp
  have hs' : s ≤ t * (p / (m * n)) := by
    have hpos : 0 < (m / n) ^ 4 * (p / (m * n)) := by positivity
    refine le_of_mul_le_mul_left (w512847.trans (max_le (hpe.trans e1.le) ?_)) hpos
    have : (m / n) ^ 4 * (p / (m * n)) ^ 2 * r = (m / n) ^ 4 * (p / (m * n)) * (p / (m * n) * r) :=
        by
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hr hl.le)
      hpos.le
  have ha' : a ≤ t * (p / (m * n)) := by
    rw [ha, div_le_iff₀ (by positivity)]
    refine w298922.trans (le_of_sub_nonneg ?_)
    have e : t * (p / (m * n)) * (m * m) - t * (m / n) ^ 2 * p = t * p * m * (n - m) / n ^ 2 := by
      field_simp
    rw [e]
    have : 0 ≤ n - m := by linarith
    positivity
  have w326185 : 0 ≤ t * (p / (m * n)) := by positivity
  have h1 : a * w694113 ≤ t * (p / (m * n)) :=
    (mul_le_mul ha' w166399 w962917 w326185).trans (mul_le_of_le_one_right w326185 w038255.le)
  have h2 : p / (m * n) * e2 ≤ t * (p / (m * n)) := by
    rw [mul_comm t]; exact mul_le_mul_of_nonneg_left w441559 hl.le
  have h3 : t ^ 2 ≤ 1 := by nlinarith
  have hQ' : Q ≤ t * (p / (m * n)) := by
    refine hQ.trans (max_le hs' ?_)
    calc t ^ 2 * max (a * w694113) (p / (m * n) * e2) ≤ 1 * (t * (p / (m * n))) :=
          mul_le_mul h3 (max_le h1 h2) (le_max_of_le_right (mul_nonneg hl.le w782798)) zero_le_one
      _ = _ := one_mul _
  calc m * m * n * Q / n ^ 3 ≤ m * m * n * (t * (p / (m * n))) / n ^ 3 := by gcongr
    _ = t * (m / n) * (p / n ^ 2) := by field_simp

theorem w236011 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (h2 : w 2 < 1) (hap : v090508 2 w δ) (w088828 : ∀ g, w875373 (w g) = 0)
    (hs : w897359 D b) (hb2 : w (b 2) = n746359 w b) (w924906 : w (b 3) = n746359 w b) (w845670 : w262278 D w δ b) :
    w544947 D w δ b 2 ≤ w 2 * e721402 w b * f670928 D w b := by
  have w713276 := hs.ne
  have w055743 := w713276 0
  have hb1 := w713276 1
  have w382481 := w713276 2
  have w421219 := w713276 3
  have w279899 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  obtain ⟨hnn, hnb, -, -⟩ := w692144 D w δ b hs w845670
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).mpr hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < w391481 (w x) :=
    fun hx => w363844 (hw hx)
  have hnon : ∀ x : Γ, 0 ≤ w391481 x := w035833
  have w038255 : w391481 (w 2) < 1 := by
    by_contra hc
    have h := w225759 (w088828 1) (w088828 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have w846707 : 0 < w391481 (w 2) := hpos w279899
  have w404545 : w391481 (w 4) = w391481 (w 2) ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, map_mul, sq]
  have hn : 0 < w391481 (w (b 3)) := hpos w421219
  have hm0 : 0 < w391481 (w (b 0)) := hpos w055743
  have hm1 : 0 < w391481 (w (b 1)) := hpos hb1
  have w635673 : w391481 (w (b 0)) ≤ w391481 (w (b 3)) := by
    rw [w924906]
    exact w046255 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  have w304012 : e721402 w b ≠ 0 := w982234 w b w055743
  have w209696 : w391481 (w (v641011 b)) ≤ w391481 (w 2) ^ 2 *
      max (w391481 (w (b 0))) (w391481 (w (b 1))) ^ 8 := by
    have h := w046255 hnb
    unfold o097893 e721402 at h
    rw [← w924906] at h
    simp only [map_div₀, map_mul, map_pow, w270379, w404545] at h
    rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos hn 8)] at h
    exact h
  have hm : w391481 (w (b 1)) = w391481 (w (b 0)) := by
    have e1 : b 1 ^ 8 = b 0 ^ 8 - v641011 b := by unfold v641011; ring
    have e0 : b 0 ^ 8 = b 1 ^ 8 + v641011 b := by unfold v641011; ring
    have u1 := w524987 w (b 0 ^ 8) (v641011 b)
    have u0 := w381565 w (b 1 ^ 8) (v641011 b)
    rw [← e1] at u1
    rw [← e0] at u0
    simp only [map_pow] at u1 u0
    rcases lt_trichotomy (w391481 (w (b 0))) (w391481 (w (b 1))) with h | h | h
    · exfalso
      have p := pow_lt_pow_left₀ h hm0.le (by norm_num : (8 : ℕ) ≠ 0)
      have q := (le_max_iff.mp u1).resolve_left (not_le.mpr p)
      rw [max_eq_right h.le] at w209696
      have : w391481 (w 2) ^ 2 < 1 := by nlinarith
      nlinarith [pow_pos hm1 8]
    · exact h.symm
    · exfalso
      have p := pow_lt_pow_left₀ h hm1.le (by norm_num : (8 : ℕ) ≠ 0)
      have q := (le_max_iff.mp u0).resolve_left (not_le.mpr p)
      rw [max_eq_left h.le] at w209696
      have : w391481 (w 2) ^ 2 < 1 := by nlinarith
      nlinarith [pow_pos hm0 8]
  rw [hm, max_self] at w209696

  have w657713 : w391481 (w (b 0 / b 1)) = 1 := by
    rw [map_div₀, map_div₀, hm, div_self hm0.ne']
  have w297025 : b 0 ^ 8 - b 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  have w417174 : (b 0 / b 1) ^ 8 - 1 = v641011 b / b 1 ^ 8 := by unfold v641011; field_simp
  have w966046 : (b 0 / b 1) ^ 8 - 1 ≠ 0 := by
    rw [w417174]; exact div_ne_zero w297025 (pow_ne_zero 8 hb1)
  have w106899 : w391481 (w ((b 0 / b 1) ^ 8 - 1)) ≤ w391481 (w 2) ^ 2 := by
    rw [w417174, map_div₀, map_div₀, map_pow, map_pow, hm, div_le_iff₀ (pow_pos hm0 8)]
    exact w209696
  obtain ⟨hy, w120792⟩ := w806052 (K := K) hR w δ h2 hap w088828 (b 0 / b 1) w657713 w106899
  have w767044 : b 1 / b 3 ≠ 0 := div_ne_zero hb1 w421219
  have he1 := w267788 w δ hap w767044 w966046
  have w441559 : w (δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1) ≤ w 2 := by
    have u := w907468 w δ hap (div_ne_zero w055743 hb1) hb1
    rwa [div_mul_cancel₀ _ hb1] at u
  have w166399 : w (δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3) ≤ w 2 := by
    have u := w907468 w δ hap w767044 w421219
    rwa [div_mul_cancel₀ _ w421219] at u

  have hsup := w524633 D w b h2 w088828 hs hb2 w924906 hnn hm
  have w401539 : 0 < w391481 (w (v132842 D b 3 1)) := hpos (hs.w727026 3 1 (by decide))
  have hlt : o097893 w b < e721402 w b ^ 8 := by
    by_contra hc
    have h := w046255 ((not_lt.mp hc).trans hnb)
    rw [map_mul, map_pow, w404545] at h
    have hp := pow_pos (w363844 w304012) 8
    have : w391481 (w 2) ^ 2 < 1 := by nlinarith
    linarith [mul_lt_mul_of_pos_right this hp]
  unfold w262278 at w845670
  have hz : w (w163276 D δ b) ^ 2 ≤ (w 2 * (e721402 w b * f670928 D w b) ^ 2) ^ 2 :=
    le_trans (by unfold w211410; rw [if_pos hlt]; exact le_max_right _ _) w845670
  have hem : w391481 (e721402 w b) = w391481 (w (b 0)) / w391481 (w (b 3)) :=
      by
    unfold e721402; rw [← w924906, map_div₀, w270379, hm, max_self]
  have hep : w391481 (f670928 D w b) = w391481 (w (v132842 D b 3 1)) / w391481 (w
      (b 3)) ^ 2 := by
    unfold f670928; rw [hsup, ← w924906, map_div₀, map_pow]
  have w890580 : w391481 (w (w163276 D δ b)) ≤ w391481 (w 2) * (w391481 (w (b
      0)) / w391481 (w (b 3)) *
      (w391481 (w (v132842 D b 3 1)) / w391481 (w (b 3)) ^ 2)) ^ 2 := by
    have h := w046255 hz
    simp only [map_pow, map_mul, hem, hep] at h
    exact (pow_le_pow_iff_left₀ (hnon _) (mul_nonneg w846707.le (sq_nonneg _)) two_ne_zero).mp h
  have w613414 : w391481 (w (v132842 D b 0 1)) ≤ w391481 (w 2) * (w391481 (w (b
      0)) / w391481 (w (b 3))) ^ 2 *
      w391481 (w (v132842 D b 3 1)) := by
    have h := w046255 hnn
    unfold o153732 e721402 f670928 at h
    rw [hsup, ← w924906] at h
    simp only [map_div₀, map_mul, map_pow, w270379, hm, max_self] at h
    rw [div_le_iff₀ (pow_pos hn 2)] at h
    refine (le_max_left _ _).trans (h.trans (le_of_eq ?_))
    field_simp
  have hL : w391481 (w (lam D b)) = w391481 (w (v132842 D b 3 1)) / (w391481
      (w (b 0)) * w391481 (w (b 3))) := by
    unfold lam; simp only [map_div₀, map_mul, hm]
  have hα : w391481 (w (v132842 D b 1 0 / (b 0 * b 1))) =
      w391481 (w (v132842 D b 0 1)) / (w391481 (w (b 0)) * w391481 (w (b 0)))
          := by
    rw [show v132842 D b 1 0 = -v132842 D b 0 1 by unfold v132842; ring]
    simp only [map_div₀, Valuation.map_neg, map_mul, hm]
  have w552669 := w046255 he1
  have w711373 := w046255 w441559
  have w490914 := w046255 w166399
  have hI2 := w794906 D δ b hb1 w421219 w279899 w297025
  have hI1 := w016317 D δ b w055743 hb1 w421219
  generalize 4 * symbol D δ (b 0 / b 1) (b 1 / b 3) = w005260 at hI1 hI2
  generalize δ ((b 0 / b 1) ^ 8 - 1) / 2 - 4 * (b 0 / b 1) ^ 7 * δ (b 0 / b 1) -
      ((b 0 / b 1) ^ 4 - 1) = E at hI2 w120792
  generalize δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) /
      ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) - 8 * (δ (b 1 / b 3) / (b 1 / b 3)) -
      δ ((b 0 / b 1) ^ 8 - 1) / ((b 0 / b 1) ^ 8 - 1) = e1 at hI2 w552669
  generalize δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1 = e2 at hI1 w711373
  generalize δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3 = w694113 at hI1 w490914
  have w512847 : w391481 (w ((b 1 / b 3) ^ 4 * lam D b * (b 0 / b 1) ^ 8 * w005260)) ≤
      max (w391481 (w (w163276 D δ b))) (w391481 (w ((b 1 / b 3) ^ 4 * lam D b ^ 2 *
        ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2)))) := by
    have u := w524987 w (w163276 D δ b) ((b 1 / b 3) ^ 4 * lam D b ^ 2 *
        ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2))
    rw [hI2, add_sub_cancel_right] at u
    rwa [← hI2] at u
  have hRb : w391481 (w ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2)) ≤
      w391481 (w 2) := by
    have u := w381565 w ((b 0 / b 1) ^ 4 - 1 + E) (((b 0 / b 1) ^ 8 - 1) * e1 / 2)
    have v := w381565 w ((b 0 / b 1) ^ 4 - 1) E
    have x : w391481 (w (((b 0 / b 1) ^ 8 - 1) * e1 / 2)) ≤ w391481 (w 2) := by
      rw [map_div₀, map_mul, map_div₀, map_mul, div_le_iff₀ w846707]
      have := mul_le_mul w106899 w552669 (hnon _) (sq_nonneg _)
      nlinarith
    exact u.trans (max_le (v.trans (max_le hy w120792)) x)
  simp only [map_mul, map_pow, map_div₀, hm, hL, div_self hm0.ne', one_pow, mul_one] at w512847

  have hM : w391481 (w (-w005260 + 4 * (v132842 D b 1 0 / (b 0 * b 1) * w694113 - lam D b * e2))) ≤
      max (w391481 (w w005260)) (w391481 (w 2) ^ 2 * max (w391481 (w (v132842 D b
          1 0 / (b 0 * b 1))) *
        w391481 (w w694113)) (w391481 (w (lam D b)) * w391481 (w e2))) := by
    have u := w381565 w (-w005260) (4 * (v132842 D b 1 0 / (b 0 * b 1) * w694113 - lam D b * e2))
    have v := w524987 w (v132842 D b 1 0 / (b 0 * b 1) * w694113) (lam D b * e2)
    simp only [Valuation.map_neg, map_mul, w404545] at u
    simp only [map_mul] at v
    exact u.trans (max_le_max le_rfl (mul_le_mul_of_nonneg_left v (sq_nonneg _)))
  rw [hα, hL] at hM
  unfold w544947 e721402 f670928
  rw [hsup, ← w924906]
  refine w225759 (w682092 (w088828 _) (w300184 (w088828 _) 3))
    (w750607 (w750607 (w088828 2) (w682092
      (w766770 (w088828 _) (w088828 _)) (w088828 _))) (w682092 (w088828 _)
        (w300184 (w088828 _) 2))) ?_
  rw [hI1]
  simp only [map_div₀, map_mul, map_pow, w270379, hm, max_self]
  exact w072190 w846707 w038255 hm0 hn w635673 w401539 hRb w890580 w512847 w613414 rfl w711373 w490914
    (hnon _) (hnon _) hM

theorem w792414 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (w088828 : ∀ g, w875373 (w g) = 0) (hs : w897359 D b)
    (hb2 : w (b 2) = n746359 w b) (w924906 : w (b 3) = n746359 w b) (w845670 : w262278 D w δ b) :
    w544947 D w δ b 2 ≤ w 2 * e721402 w b * f670928 D w b := by
  exact w236011 hR D w δ b h2 hap w088828 hs hb2 w924906 w845670

theorem w875428 {F : Type} [Field F] (w : Valuation F Γ) {s t r x y z : F} {c : Γ}
    (hc : c ≠ 0) (h : s * x = t * y + r * z) (hs : w s = c) (ht : w t = c) (hr : w r = c) :
    w x ≤ max (w y) (w z) := by
  have h1 := w.map_add (t * y) (r * z)
  rw [← h, w.map_mul, w.map_mul, w.map_mul, hs, ht, hr, ← mul_max] at h1
  exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr hc)).mp h1

theorem w843765 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (hs : w897359 D b)
    (hu : ∀ i, w (b i) = n746359 w b) (h2 : w 2 < 1) (hnn : o153732 D w b ≤ w 2 * f670928 D w b) :
    w (v132842 D b 3 1) = f670928 D w b * n746359 w b ^ 2 := by
  have w143865 : n746359 w b ≠ 0 := w771239 w b (hs.ne 0)
  have hn2 : n746359 w b ^ 2 ≠ 0 := pow_ne_zero 2 w143865
  obtain ⟨M, hM⟩ : ∃ M, M = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2) :=
    ⟨_, rfl⟩
  have hE : f670928 D w b * n746359 w b ^ 2 = M := by rw [f670928, div_mul_cancel₀ _ hn2, hM]
  rw [hE]
  have w646646 : M ≠ 0 := by
    rw [← hE]
    exact mul_ne_zero (w273918 D w b (hs.ne 0) (hs.w727026 0 1 (by decide))) hn2
  have hle : ∀ i j, w (v132842 D b i j) ≤ M := fun i j => by
    rw [hM]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) (Finset.mem_univ (i, j))
  refine le_antisymm (hle 3 1) ?_
  by_contra w262220
  have hlt := not_le.mp w262220
  have w387345 : max (w (v132842 D b 0 1)) (w (v132842 D b 2 3)) ≤ w 2 * M := by
    have h := hnn
    rw [o153732, div_le_iff₀ (zero_lt_iff.mpr hn2), mul_assoc, hE] at h
    exact h
  have w889174 : w 2 * M < M := mul_lt_of_lt_one_left (zero_lt_iff.mpr w646646) h2
  have w254759 : w (v132842 D b 0 1) < M := lt_of_le_of_lt (le_trans (le_max_left _ _) w387345) w889174
  have h23 : w (v132842 D b 2 3) < M := lt_of_le_of_lt (le_trans (le_max_right _ _) w387345) w889174
  have w221939 : ∀ i j, w (v132842 D b j i) = w (v132842 D b i j) := fun i j => by
    rw [show v132842 D b j i = -v132842 D b i j by unfold v132842; ring, w.map_neg]
  have hQ : b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8 = 0 := by linear_combination hs.eq
  have hS : b 0 ^ 7 * D (b 0) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) + b 3 ^ 7 * D (b 3) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h
    norm_num at h
    have w376869 : (8 : F) ≠ 0 := by norm_num
    have h' : (8 : F) * (b 0 ^ 7 * D (b 0) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) +
        b 3 ^ 7 * D (b 3)) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left w376869
  have hc : ∀ i, w (b i ^ 7) = n746359 w b ^ 7 := fun i => by rw [w.map_pow, hu i]
  have w621878 : ∀ i, w (-(b i ^ 7)) = n746359 w b ^ 7 := fun i => by rw [w.map_neg, hc i]
  have w610931 : n746359 w b ^ 7 ≠ 0 := pow_ne_zero 7 w143865
  have w687945 : w (v132842 D b 3 0) < M := by
    have e : b 0 ^ 7 * v132842 D b 3 0 = b 1 ^ 7 * v132842 D b 3 1 + b 2 ^ 7 * v132842 D b 3 2 := by
      unfold v132842; linear_combination b 3 * hS - D (b 3) * hQ
    refine lt_of_le_of_lt (w875428 w w610931 e (hc 0) (hc 1) (hc 2)) (max_lt hlt ?_)
    rw [w221939]; exact h23
  have w574193 : w (v132842 D b 0 2) < M := by
    have e : b 2 ^ 7 * v132842 D b 0 2 = b 3 ^ 7 * v132842 D b 0 3 + -(b 1 ^ 7) * v132842 D b 0 1 := by
      unfold v132842; linear_combination -(b 0) * hS + D (b 0) * hQ
    refine lt_of_le_of_lt (w875428 w w610931 e (hc 2) (hc 3) (w621878 1)) (max_lt ?_ w254759)
    rw [w221939]; exact w687945
  have h12 : w (v132842 D b 1 2) < M := by
    have e : b 2 ^ 7 * v132842 D b 1 2 = b 3 ^ 7 * v132842 D b 1 3 + b 0 ^ 7 * v132842 D b 1 0 := by
      unfold v132842; linear_combination -(b 1) * hS + D (b 1) * hQ
    refine lt_of_le_of_lt (w875428 w w610931 e (hc 2) (hc 3) (hc 0)) (max_lt ?_ ?_)
    · rw [w221939]; exact hlt
    · rw [w221939]; exact w254759
  have hdiag : ∀ i, w (v132842 D b i i) < M := fun i => by
    rw [show v132842 D b i i = 0 by unfold v132842; ring, w.map_zero]; exact zero_lt_iff.mpr w646646
  have w264725 : ∀ i j, w (v132842 D b i j) < M := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _ | exact w254759 | exact w574193 | exact h12 | exact h23 | exact w687945 | exact hlt
      | (rw [w221939]; exact w254759) | (rw [w221939]; exact w574193) | (rw [w221939]; exact h12)
      | (rw [w221939]; exact h23) | (rw [w221939]; exact w687945) | (rw [w221939]; exact hlt)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
  have := w264725 q.1 q.2
  rw [← hq, ← hM] at this
  exact lt_irrefl _ this


theorem w436567 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (w088828 : ∀ g, w875373 (w g) = 0) (hs : w897359 D b)
    (hu : ∀ i, w (b i) = n746359 w b) (w845670 : w262278 D w δ b) :
    w544947 D w δ b 0 ≤ w 2 * f670928 D w b := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨w521818, w372937, -, -⟩ := w692144 D w δ b hs w845670
  have w143865 : n746359 w b ≠ 0 := w771239 w b (hs.ne 0)
  have hem : e721402 w b = 1 := by rw [e721402, hu 0, hu 1, max_self, div_self w143865]
  simp only [hem, one_pow, mul_one] at w521818 w372937
  have hP := w843765 D w b hs hu h2 w521818
  have w076856 : f670928 D w b ≠ 0 := w273918 D w b (hs.ne 0) (hs.w727026 0 1 (by decide))
  obtain ⟨n, hn⟩ : ∃ n, n746359 w b = n := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, f670928 D w b = E := ⟨_, rfl⟩
  have hw : ∀ i, w (b i) = n := fun i => (hu i).trans hn
  rw [hn] at w143865
  rw [hE] at w076856 w521818 hP
  rw [hn] at hP
  have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 w143865
  have w739633 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have h21 : w 2 ≤ 1 := h2.le
  have h4 : w 4 = w 2 ^ 2 := by rw [← w.map_pow]; norm_num
  have w376869 : w 8 = w 2 ^ 3 := by rw [← w.map_pow]; norm_num
  have h42 : w 4 ≤ w 2 := by rw [h4, sq]; exact mul_le_of_le_one_left zero_le h21
  have w455072 : w 4 < 1 := lt_of_le_of_lt h42 h2
  have w883556 : w (v132842 D b 3 2) ≤ w 2 * E * n ^ 2 := by
    have h := w521818
    rw [o153732, hn, div_le_iff₀ (zero_lt_iff.mpr hn2)] at h
    rw [show v132842 D b 3 2 = -v132842 D b 2 3 by unfold v132842; ring, w.map_neg]
    exact le_trans (le_max_right _ _) h
  obtain ⟨u, hu'⟩ : ∃ u, u = b 1 / b 3 := ⟨_, rfl⟩
  obtain ⟨v, hv'⟩ : ∃ v, v = b 2 / b 3 := ⟨_, rfl⟩
  have w924906 : b 3 ≠ 0 := hs.ne 3
  have hwu : w u = 1 := by rw [hu', w.map_div, hw 1, hw 3, div_self w143865]
  have hwv : w v = 1 := by rw [hv', w.map_div, hw 2, hw 3, div_self w143865]
  have w575570 : D u = v132842 D b 3 1 / b 3 ^ 2 := by
    rw [hu', Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, v132842]
    field_simp
  have w675665 : D v = v132842 D b 3 2 / b 3 ^ 2 := by
    rw [hv', Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, v132842]
    field_simp
  have w326686 : w (D u) = E := by
    rw [w575570, w.map_div, w.map_pow, hP, hw 3, mul_div_cancel_right₀ _ hn2]
  have w197171 : w (D v) ≤ w 2 * E := by
    rw [w675665, w.map_div, w.map_pow, hw 3, div_le_iff₀ (zero_lt_iff.mpr hn2)]
    exact w883556
  obtain ⟨W, hW'⟩ : ∃ W, W = v ^ 8 - 1 := ⟨_, rfl⟩
  have hbe : v641011 b = W * b 3 ^ 8 := by
    rw [v641011, hW', hv', div_pow, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 8 w924906), one_mul]
    linear_combination hs.eq
  have w547309 : W ≠ 0 := by
    have h : v641011 b ≠ 0 := sub_ne_zero.mpr hs.off.1
    rw [hbe] at h
    exact left_ne_zero_of_mul h
  have w293587 : w W ≤ w 4 := by
    have h := w372937
    rw [o097893, hbe, w.map_mul, w.map_pow, hw 3, hn, mul_div_cancel_right₀ _ (pow_ne_zero 8 w143865)] at h
    exact h
  have w499620 : w (w163276 D δ b) ≤ w 2 * E ^ 2 := by
    have hd := w845670
    unfold w262278 w211410 at hd
    have w654022 : o097893 w b < e721402 w b ^ 8 := by rw [hem, one_pow]; exact lt_of_le_of_lt w372937 w455072
    rw [if_pos w654022, hem, one_mul, hE] at hd
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans (le_max_right _ _) hd)
  obtain ⟨Y, hY'⟩ : ∃ Y, Y = δ W * D u - δ u * D W := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [← (Valuation.ne_zero_iff w), hwu]; exact one_ne_zero
  have w108786 : b 1 = u * b 3 := by rw [hu', div_mul_cancel₀ _ w924906]
  have w267033 : w163276 D δ b = v132842 D b 3 1 * Y / (2 * u ^ 6 * b 3 ^ 2) := by
    have hg : v641011 b / b 3 ^ 8 = W := by rw [hbe, mul_div_cancel_right₀ _ (pow_ne_zero 8 w924906)]
    rw [w163276, hg, ← hu', symbol, lam, hbe, hY', w108786]
    field_simp
  have w381114 : w Y ≤ w 2 ^ 2 * E := by
    have h := w499620
    rw [w267033, w.map_div, w.map_mul, w.map_mul, w.map_mul, w.map_pow, w.map_pow, hwu, hP, hw 3,
      one_pow, mul_one, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero w739633 hn2))] at h
    have key : (E * n ^ 2) * w Y ≤ (E * n ^ 2) * (w 2 ^ 2 * E) := by
      calc (E * n ^ 2) * w Y = E * n ^ 2 * w Y := rfl
        _ ≤ w 2 * E ^ 2 * (w 2 * n ^ 2) := h
        _ = (E * n ^ 2) * (w 2 ^ 2 * E) := by simp only [sq]; ac_rfl
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (mul_ne_zero w076856 hn2))).mp key
  have hv1 : w (v - 1) < 1 := by
    by_contra hc0
    have hc := not_lt.mp hc0
    have h1 : w (v - 1) = 1 := by
      refine le_antisymm ?_ hc
      have := w.map_sub v 1
      rwa [hwv, w.map_one, max_self] at this
    have ha : w (v + 1) = 1 := by
      rw [show v + 1 = (v - 1) + 2 by ring, w.map_add_eq_of_lt_left (by rw [h1]; exact h2), h1]
    have hb : w (v ^ 2 + 1) = 1 := by
      rw [show v ^ 2 + 1 = (v - 1) * (v + 1) + 2 by ring,
        w.map_add_eq_of_lt_left (by rw [w.map_mul, h1, ha, one_mul]; exact h2), w.map_mul, h1, ha,
        one_mul]
    have w148024 : w (v ^ 4 + 1) = 1 := by
      rw [show v ^ 4 + 1 = (v - 1) * (v + 1) * (v ^ 2 + 1) + 2 by ring,
        w.map_add_eq_of_lt_left
          (by rw [w.map_mul, w.map_mul, h1, ha, hb, one_mul, one_mul]; exact h2),
        w.map_mul, w.map_mul, h1, ha, hb, one_mul, one_mul]
    have h' : w W = 1 := by
      rw [hW', show v ^ 8 - 1 = (v - 1) * (v + 1) * (v ^ 2 + 1) * (v ^ 4 + 1) by ring, w.map_mul,
        w.map_mul, w.map_mul, h1, ha, hb, w148024, one_mul, one_mul, one_mul]
    rw [h'] at w293587
    exact absurd w293587 (not_le.mpr w455072)
  have w085552 : w (v ^ 4 - 1) ≤ w 2 := by
    by_contra hc0
    have hc := not_le.mp hc0
    have hp : w (v ^ 4 + 1) = w (v ^ 4 - 1) := by
      rw [show v ^ 4 + 1 = (v ^ 4 - 1) + 2 by ring]
      exact w.map_add_eq_of_lt_left hc
    have h' : w W = w (v ^ 4 - 1) ^ 2 := by
      rw [hW', show v ^ 8 - 1 = (v ^ 4 - 1) * (v ^ 4 + 1) by ring, w.map_mul, hp, sq]
    have hlt : w 2 ^ 2 < w (v ^ 4 - 1) ^ 2 := pow_lt_pow_left₀ hc zero_le two_ne_zero
    rw [← h', ← h4] at hlt
    exact absurd w293587 (not_le.mpr hlt)
  obtain ⟨-, w544230⟩ := hR K F w δ h2 hap
  have hr := w544230 v hv1
  rw [← hW'] at hr
  obtain ⟨r, hr'⟩ : ∃ r, r = δ W / 2 - 4 * v ^ 7 * δ v - (v ^ 4 - 1) := ⟨_, rfl⟩
  rw [← hr'] at hr
  have hwr : w r ≤ w 2 := by
    refine le_trans hr (max_le ?_ (max_le h42 (le_trans w293587 h42)))
    rw [w.map_mul]
    refine mul_le_of_le_one_right zero_le ?_
    have := w.map_sub (v ^ 2) 1
    rwa [w.map_pow, hwv, one_pow, w.map_one, max_self] at this
  have hsum : w (v ^ 4 - 1 + r) ≤ w 2 := w.map_add_le w085552 hwr
  obtain ⟨X, hX'⟩ : ∃ X, X = D u * δ v - D v * δ u := ⟨_, rfl⟩
  have w633439 : δ W = 2 * (r + 4 * v ^ 7 * δ v + (v ^ 4 - 1)) := by
    rw [hr']; field_simp; ring
  have w102958 : D W = 8 * v ^ 7 * D v := by
    rw [hW', map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    norm_num
    ring
  have w759487 : 8 * v ^ 7 * X = Y - 2 * (v ^ 4 - 1 + r) * D u := by
    rw [hX', hY', w633439, w102958]; ring
  have w167091 : w 2 * w X ≤ E := by
    have h := w.map_sub Y (2 * (v ^ 4 - 1 + r) * D u)
    rw [← w759487, w.map_mul, w.map_mul, w.map_pow, hwv, one_pow, mul_one, w376869, w.map_mul, w.map_mul,
      w326686] at h
    have h' : w 2 ^ 2 * (w 2 * w X) ≤ w 2 ^ 2 * E := by
      calc w 2 ^ 2 * (w 2 * w X) = w 2 ^ 3 * w X := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ max (w Y) (w 2 * w (v ^ 4 - 1 + r) * E) := h
        _ ≤ w 2 ^ 2 * E := by
          refine max_le w381114 ?_
          rw [sq]
          exact mul_le_mul' (mul_le_mul' le_rfl hsum) le_rfl
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 w739633))).mp h'
  obtain ⟨e1, w689903⟩ : ∃ e, e = δ (b 1) - u * δ (b 3) - b 3 * δ u := ⟨_, rfl⟩
  obtain ⟨e2, w855628⟩ : ∃ e, e = δ (b 2) - v * δ (b 3) - b 3 * δ v := ⟨_, rfl⟩
  have w758365 : w e1 ≤ w 2 * n := by
    have h := hap.mul u (b 3)
    rw [← w108786, ← w689903, hwu, hw 3, one_mul] at h
    exact h
  have hvb : b 2 = v * b 3 := by rw [hv', div_mul_cancel₀ _ w924906]
  have w539069 : w e2 ≤ w 2 * n := by
    have h := hap.mul v (b 3)
    rw [← hvb, ← w855628, hwv, hw 3, one_mul] at h
    exact h
  have w159613 : v015178 D b (δ ∘ b) 0 = b 3 ^ 3 * X + b 3 ^ 2 * (D u * e2 - D v * e1) := by
    rw [hX', w689903, w855628, w575570, w675665]
    subst hu' hv'
    unfold v015178 v132842
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.succAbove_zero, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl]
    field_simp
    ring
  have w238992 : w 2 * E * (w 2 * n) ≤ E * (w 2 * n) := by
    rw [mul_assoc]
    exact mul_le_of_le_one_left zero_le h21
  have w944431 : w (D u * e2 - D v * e1) ≤ E * (w 2 * n) := by
    refine w.map_sub_le ?_ ?_
    · rw [w.map_mul, w326686]; exact mul_le_mul' le_rfl w539069
    · rw [w.map_mul]
      exact le_trans (mul_le_mul' w197171 w758365) w238992
  rw [hE]
  unfold w544947 m768693
  rw [hn, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 w143865)), w159613, w.map_mul]
  have hmax := w.map_add (b 3 ^ 3 * X) (b 3 ^ 2 * (D u * e2 - D v * e1))
  refine le_trans (mul_le_mul' le_rfl hmax) ?_
  rw [mul_max]
  refine max_le ?_ ?_
  · rw [w.map_mul, w.map_pow, hw 3, h4]
    calc w 2 ^ 2 * (n ^ 3 * w X) = w 2 * n ^ 3 * (w 2 * w X) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * n ^ 3 * E := mul_le_mul' le_rfl w167091
      _ = w 2 * E * n ^ 3 := by ac_rfl
  · rw [w.map_mul, w.map_pow, hw 3, h4]
    calc w 2 ^ 2 * (n ^ 2 * w (D u * e2 - D v * e1)) ≤ w 2 ^ 2 * (n ^ 2 * (E * (w 2 * n))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl w944431)
      _ = w 2 ^ 2 * (w 2 * E * n ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * E * n ^ 3 := mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le h21)

theorem w677001 {F : Type} [Field F] (w : Valuation F Γ) {p q r X Y Z : F}
    (hp : w p ≠ 0) (hq : w q ≤ w p) (hr : w r ≤ w p) (h : p * X = q * Y + r * Z) :
    w X ≤ max (w Y) (w Z) := by
  have h1 : w p * w X ≤ w p * max (w Y) (w Z) := by
    rw [← map_mul, h]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_mul' hq (le_max_left _ _)
    · rw [map_mul]; exact mul_le_mul' hr (le_max_right _ _)
  have h2 := mul_le_mul' (le_refl (w p)⁻¹) h1
  rwa [inv_mul_cancel_left₀ hp, inv_mul_cancel_left₀ hp] at h2

theorem w611163 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (v132842 D b j i) = w (v132842 D b i j) := by
  have e : v132842 D b j i = -v132842 D b i j := by simp only [v132842]; ring
  rw [e, Valuation.map_neg]

theorem w171730 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b c : Fin 4 → F) :
    v132842 D b 3 1 * v015178 D b c 1 = v132842 D b 3 0 * v015178 D b c 0 + v132842 D b 3 2 * v015178 D b c 2 ∧
      v132842 D b 1 3 * v015178 D b c 3 = v132842 D b 1 0 * v015178 D b c 0 + v132842 D b 1 2 * v015178 D b c 2 := by
  simp only [v132842, v015178, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove]
  constructor <;> ring

theorem w334423 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (i j k : Fin 4)
    (h : w (v015178 D b (δ ∘ b) k) ≤
      max (w (v015178 D b (δ ∘ b) i)) (w (v015178 D b (δ ∘ b) j))) :
    w544947 D w δ b k ≤ max (w544947 D w δ b i) (w544947 D w δ b j) := by
  have key : ∀ l, w544947 D w δ b l = w 4 * w (v015178 D b (δ ∘ b) l) * (n746359 w b ^ 3)⁻¹ := fun l => by
    simp only [w544947, m768693, map_mul, div_eq_mul_inv]
  rw [key, key, key]
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (mul_le_mul' (mul_le_mul' (le_refl _) h) (le_refl _))
  · exact le_max_of_le_right (mul_le_mul' (mul_le_mul' (le_refl _) h) (le_refl _))

theorem w526828 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : w897359 D b)
    (hu : ∀ i, w (b i) = n746359 w b) (hnn : o153732 D w b < f670928 D w b) :
    w544947 D w δ b 1 ≤ max (w544947 D w δ b 0) (w544947 D w δ b 2) ∧
      w544947 D w δ b 3 ≤ max (w544947 D w δ b 0) (w544947 D w δ b 2) := by
  have hu0 : n746359 w b ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hbu : ∀ i j, w (b i) ≤ w (b j) := fun i j => by rw [hu i, hu j]
  have w872332 : ∀ i, w (b i) ≠ 0 := fun i => by rw [hu i]; exact hu0
  have w169351 := w611163 D w b
  set s := max (w (v132842 D b 0 1)) (w (v132842 D b 2 3)) with w333378
  set S := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2) with w457018
  have hsS : s < S := by
    by_contra c
    rw [not_lt] at c
    have : f670928 D w b ≤ o153732 D w b := by
      simp only [f670928, o153732, div_eq_mul_inv]
      exact mul_le_mul' c (le_refl _)
    exact absurd hnn (not_lt.mpr this)
  have w214862 : w (v132842 D b 0 3) ≤ max (w (v132842 D b 1 3)) s := by
    refine (w677001 w (w872332 1) (hbu 0 1) (hbu 3 1) (q := b 0) (r := b 3)
      (Y := v132842 D b 1 3) (Z := v132842 D b 0 1) (by simp only [v132842]; ring)).trans ?_
    exact max_le_max (le_refl _) (le_max_left _ _)
  have h12 : w (v132842 D b 1 2) ≤ max (w (v132842 D b 1 3)) s := by
    refine (w677001 w (w872332 3) (hbu 2 3) (hbu 1 3) (q := b 2) (r := b 1)
      (Y := v132842 D b 1 3) (Z := v132842 D b 3 2) (by simp only [v132842]; ring)).trans ?_
    rw [w169351 2 3]
    exact max_le_max (le_refl _) (le_max_right _ _)
  have w574193 : w (v132842 D b 0 2) ≤ max (w (v132842 D b 1 3)) s := by
    refine (w677001 w (w872332 3) (hbu 2 3) (hbu 0 3) (q := b 2) (r := b 0)
      (Y := v132842 D b 0 3) (Z := v132842 D b 3 2) (by simp only [v132842]; ring)).trans ?_
    rw [w169351 2 3]
    exact max_le w214862 (le_max_of_le_right (le_max_right _ _))
  have w254759 : w (v132842 D b 0 1) ≤ max (w (v132842 D b 1 3)) s :=
    le_max_of_le_right (le_max_left _ _)
  have h23 : w (v132842 D b 2 3) ≤ max (w (v132842 D b 1 3)) s :=
    le_max_of_le_right (le_max_right _ _)
  have h13 : w (v132842 D b 1 3) ≤ max (w (v132842 D b 1 3)) s := le_max_left _ _
  have hdiag : ∀ i, w (v132842 D b i i) = 0 := fun i => by simp [v132842]
  have w264725 : ∀ i j, w (v132842 D b i j) ≤ max (w (v132842 D b 1 3)) s := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
      first
      | exact w254759 | exact h23 | exact h13 | exact w214862 | exact h12 | exact w574193
      | (rw [w169351]; first | exact w254759 | exact h23 | exact h13 | exact w214862 | exact h12 | exact w574193)
      | (rw [hdiag]; exact zero_le)
  have w886785 : S ≤ max (w (v132842 D b 1 3)) s := Finset.sup_le fun q _ => w264725 q.1 q.2
  have w575649 : S ≤ w (v132842 D b 1 3) := by
    rcases le_max_iff.mp w886785 with h | h
    · exact h
    · exact absurd (hsS.trans_le h) (lt_irrefl _)
  have hle : ∀ i j, w (v132842 D b i j) ≤ w (v132842 D b 1 3) := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
      (Finset.mem_univ (i, j))).trans w575649
  have hP0 : w (v132842 D b 1 3) ≠ 0 := ((zero_le.trans_lt hsS).trans_le w575649).ne'
  obtain ⟨e1, w694113⟩ := w171730 D b (δ ∘ b)
  have m1 := w677001 w (by rw [w169351]; exact hP0) (by rw [w169351 1 3]; exact hle 3 0)
    (by rw [w169351 1 3]; exact hle 3 2) e1
  have w894543 := w677001 w hP0 (hle 1 0) (hle 1 2) w694113
  exact ⟨w334423 D w δ b 0 2 1 m1, w334423 D w δ b 0 2 3 w894543⟩

theorem w657686 {F : Type} [Field F] (w : Valuation F Γ) {x y u v : F} {P N : Γ}
    (hx : w x ≤ P) (hy : w y = P) (hu : w u = N) (w573381 : w v = N) (hN : N ≠ 0)
    (hz : w (u * x - v * y) < N * P) : w x = P := by
  by_contra w713276
  have hlt : w x < P := lt_of_le_of_ne hx w713276
  have h1 : w (u * x) < w (v * y) := by
    rw [map_mul, map_mul, hu, w573381, hy]
    exact mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr hN)
  rw [w.map_sub_eq_of_lt_right h1, map_mul, w573381, hy] at hz
  exact lt_irrefl _ hz

theorem w895764 {F : Type} [Field F] (w : Valuation F Γ) {z y : F} {E : Γ}
    (hz : w z ≤ E) : max (w (z + y)) E = max (w y) E := by
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    exact (w.map_add z y).trans (max_le (hz.trans (le_max_right _ _)) (le_max_left _ _))
  · refine max_le ?_ (le_max_right _ _)
    have : w y = w ((z + y) - z) := by rw [add_sub_cancel_left]
    rw [this]
    exact (w.map_sub _ _).trans (max_le (le_max_left _ _) (hz.trans (le_max_right _ _)))

theorem w927493 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hs : w897359 D b) (h2 : (2 : F) ≠ 0) :
    b 1 * b 2 ^ 7 * v132842 D b 2 3 - b 0 ^ 7 * b 3 * v132842 D b 0 1 = v641011 b * v132842 D b 1 3 := by
  have hd := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hd
  norm_num at hd
  have w376869 : (8 : F) ≠ 0 := by
    have e : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [e]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hQ : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) :=
    mul_left_cancel₀ w376869 (by linear_combination hd)
  unfold v132842 v641011
  linear_combination (b 1 * b 3) * hQ - (b 1 * D (b 3)) * hs.eq

theorem w031911 (a b c : Γ) : max a b * c = max (a * c) (b * c) :=
  Monotone.map_max (f := fun x => x * c) fun _ _ h => mul_le_mul_left h c

theorem w227757 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : w 2 < 1)
    (hg : w123163 D w δ b) :
    max (n746359 w b * w (w104755 D δ b)) (w 4 * f670928 D w b ^ 2) =
      max (o153732 D w b * f670928 D w b) (w 4 * f670928 D w b ^ 2) := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hN : n746359 w b ≠ 0 := w771239 w b (hs.ne 0)
  have w595136 : 0 < n746359 w b := zero_lt_iff.mpr hN
  have w876976 : ∀ i j,
      w (v132842 D b i j) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2) :=
    fun i j => Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
      (Finset.mem_univ (i, j))
  set N := n746359 w b with w902749
  set P := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2) with w799076
  have hep : f670928 D w b = P / N ^ 2 := rfl
  have w681201 : f670928 D w b * N ^ 2 = P := by rw [hep]; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have w413429 : 0 < w (v132842 D b 0 1) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.w727026 0 1 (by decide)))
  have hP0 : 0 < P := lt_of_lt_of_le w413429 (w876976 0 1)
  have hM : max (w (v132842 D b 0 1)) (w (v132842 D b 2 3)) ≤ w 2 * P := by
    have h := hnn
    unfold o153732 at h
    rw [div_le_iff₀ (pow_pos w595136 2), mul_assoc, w681201] at h
    exact h
  have w376289 : (2 : F) ≠ 0 := by
    intro e
    have : w (v132842 D b 0 1) ≤ 0 := by
      have := (le_max_left _ _).trans hM
      rwa [e, map_zero, zero_mul] at this
    exact absurd w413429 (not_lt.mpr this)
  have w369010 : w 2 * P < P := mul_lt_of_lt_one_left hP0 h2
  have w254759 : w (v132842 D b 0 1) < P := ((le_max_left _ _).trans hM).trans_lt w369010
  have h23 : w (v132842 D b 2 3) < P := ((le_max_right _ _).trans hM).trans_lt w369010
  have hsym : ∀ i j, w (v132842 D b j i) = w (v132842 D b i j) := by
    intro i j
    rw [show v132842 D b j i = -v132842 D b i j by unfold v132842; ring, Valuation.map_neg]
  have w745081 : ∀ i j k, b i * v132842 D b j k - b j * v132842 D b i k = -(b k * v132842 D b i j) := by
    intro i j k; unfold v132842; ring
  have w740289 : ∀ i j k, w (v132842 D b i j) < P → w (-(b k * v132842 D b i j)) < N * P := by
    intro i j k h
    rw [Valuation.map_neg, map_mul, hu k]
    exact mul_lt_mul_of_pos_left h w595136
  have h13 : w (v132842 D b 1 3) = P := by
    by_contra w713276
    have w698251 : w (v132842 D b 1 3) < P := lt_of_le_of_ne (w876976 1 3) w713276
    have w329449 : w (v132842 D b 0 3) < P := by
      refine lt_of_le_of_ne (w876976 0 3) fun e => w713276 ?_
      refine w657686 w (w876976 1 3) e (hu 0) (hu 1) hN ?_
      rw [w745081 0 1 3]; exact w740289 0 1 3 w254759
    have w223906 : w (v132842 D b 0 2) < P := by
      refine lt_of_le_of_ne (w876976 0 2) fun e => ?_
      have e' : w (v132842 D b 2 0) = P := by rwa [hsym]
      have := w657686 w (w876976 3 0) e' (hu 2) (hu 3) hN
        (by rw [w745081 2 3 0]; exact w740289 2 3 0 h23)
      rw [hsym] at this
      exact absurd this (ne_of_lt w329449)
    have w225285 : w (v132842 D b 1 2) < P := by
      refine lt_of_le_of_ne (w876976 1 2) fun e => ?_
      have e' : w (v132842 D b 2 1) = P := by rwa [hsym]
      have := w657686 w (w876976 3 1) e' (hu 2) (hu 3) hN
        (by rw [w745081 2 3 1]; exact w740289 2 3 1 h23)
      rw [hsym] at this
      exact w713276 this
    have w264725 : ∀ q : Fin 4 × Fin 4, w (v132842 D b q.1 q.2) < P := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp only
      all_goals first
        | assumption
        | (rwa [hsym])
        | (simp only [v132842, sub_self, map_zero]; exact hP0)
    exact lt_irrefl P ((Finset.sup_lt_iff hP0).mpr fun q _ => w264725 q)
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hmi : w (m768693 D δ b 0) ≤ w 2 * f670928 D w b * N ^ 3 := by
    have h := (Finset.le_sup (f := w544947 D w δ b) (Finset.mem_univ 0)).trans hjm
    unfold w544947 at h
    rwa [div_le_iff₀ (pow_pos w595136 3)] at h
  have hbe : w (v641011 b) ≤ w 4 * N ^ 8 := by
    have h := hnb
    unfold o097893 at h
    rwa [div_le_iff₀ (pow_pos w595136 8)] at h
  have w036682 : w (v132842 D b 2 3) < w (v132842 D b 0 1) → w (v132842 D b 0 1) ≤ w 4 * P := by
    intro hlt
    by_contra hc'
    have hc := not_le.mp hc'
    have g1 : w (b 1 * b 2 ^ 7 * v132842 D b 2 3) < N ^ 8 * w (v132842 D b 0 1) := by
      rw [map_mul, map_mul, map_pow, hu 1, hu 2, ← pow_succ' N 7]
      exact mul_lt_mul_of_pos_left hlt (pow_pos w595136 8)
    have g2 : w (v641011 b * v132842 D b 1 3) < N ^ 8 * w (v132842 D b 0 1) := by
      rw [map_mul, h13]
      calc w (v641011 b) * P ≤ w 4 * N ^ 8 * P := mul_le_mul_left hbe P
        _ = N ^ 8 * (w 4 * P) := by rw [mul_assoc, mul_left_comm]
        _ < N ^ 8 * w (v132842 D b 0 1) := mul_lt_mul_of_pos_left hc (pow_pos w595136 8)
    have w731638 := Valuation.map_sub_lt w g1 g2
    have e : b 1 * b 2 ^ 7 * v132842 D b 2 3 - v641011 b * v132842 D b 1 3 = b 0 ^ 7 * b 3 * v132842 D b 0 1 := by
      rw [← w927493 D b hs w376289]; ring
    rw [e, map_mul, map_mul, map_pow, hu 0, hu 3, ← pow_succ N 7] at w731638
    exact lt_irrefl _ w731638
  apply mul_right_cancel₀ (pow_ne_zero 6 hN)
  rw [w031911, w031911]
  have eA : N * w (w104755 D δ b) * N ^ 6 =
      w (m768693 D δ b 0 ^ 2 + b 1 * b 2 * v132842 D b 1 3 * v132842 D b 2 3) := by
    unfold w104755
    rw [map_div₀, map_pow, hu 0, mul_comm N, mul_assoc, ← pow_succ' N 6]
    exact div_mul_cancel₀ _ (pow_ne_zero 7 hN)
  have w038366 : w 4 * f670928 D w b ^ 2 * N ^ 6 = (w 4 * f670928 D w b * N ^ 2) * (f670928 D w b * N ^ 4) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  have eB : o153732 D w b * f670928 D w b * N ^ 6 =
      max (w (v132842 D b 0 1)) (w (v132842 D b 2 3)) * (f670928 D w b * N ^ 4) := by
    unfold o153732
    calc max (w (v132842 D b 0 1)) (w (v132842 D b 2 3)) / N ^ 2 * f670928 D w b * N ^ 6
        = max (w (v132842 D b 0 1)) (w (v132842 D b 2 3)) / N ^ 2 * N ^ 2 * (f670928 D w b * N ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
      _ = max (w (v132842 D b 0 1)) (w (v132842 D b 2 3)) * (f670928 D w b * N ^ 4) := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
  rw [eA, w038366, eB]
  have hz : w (m768693 D δ b 0 ^ 2) ≤ w 4 * f670928 D w b * N ^ 2 * (f670928 D w b * N ^ 4) := by
    rw [map_pow]
    calc w (m768693 D δ b 0) ^ 2 ≤ (w 2 * f670928 D w b * N ^ 3) ^ 2 := pow_le_pow_left₀ zero_le hmi 2
      _ = w 4 * f670928 D w b * N ^ 2 * (f670928 D w b * N ^ 4) := by
          rw [h4]; simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  rw [w895764 w hz]
  have hY : w (b 1 * b 2 * v132842 D b 1 3 * v132842 D b 2 3) = w (v132842 D b 2 3) * (f670928 D w b * N ^ 4) := by
    rw [map_mul, map_mul, map_mul, hu 1, hu 2, h13, ← w681201]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  rw [hY]
  rcases le_or_gt (w (v132842 D b 0 1)) (w (v132842 D b 2 3)) with hle | hlt
  · rw [max_eq_right hle]
  · have hA : w (v132842 D b 0 1) * (f670928 D w b * N ^ 4) ≤
        w 4 * f670928 D w b * N ^ 2 * (f670928 D w b * N ^ 4) := by
      calc w (v132842 D b 0 1) * (f670928 D w b * N ^ 4) ≤ w 4 * P * (f670928 D w b * N ^ 4) :=
            mul_le_mul_left (w036682 hlt) _
        _ = w 4 * f670928 D w b * N ^ 2 * (f670928 D w b * N ^ 4) := by
          rw [← w681201]; simp only [mul_assoc]
    rw [max_eq_left hlt.le, max_eq_right hA,
      max_eq_right ((mul_le_mul_left hlt.le _).trans hA)]

theorem w216930 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (w376869 : (8 : F) ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  norm_num at h
  apply mul_left_cancel₀ w376869
  linear_combination h

theorem w743566 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h0 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (h1 : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 0 ^ 7 * v132842 D b 0 1 + b 2 ^ 7 * v132842 D b 1 2 - b 3 ^ 7 * v132842 D b 1 3 = 0 ∧
      b 0 ^ 7 * v132842 D b 0 2 - b 1 ^ 7 * v132842 D b 1 2 - b 3 ^ 7 * v132842 D b 2 3 = 0 ∧
      b 1 ^ 7 * v132842 D b 0 1 + b 2 ^ 7 * v132842 D b 0 2 - b 3 ^ 7 * v132842 D b 0 3 = 0 ∧
      b 0 ^ 7 * v132842 D b 0 3 - b 1 ^ 7 * v132842 D b 1 3 - b 2 ^ 7 * v132842 D b 2 3 = 0 ∧
      b 1 * b 2 ^ 7 * v132842 D b 2 3 - b 0 ^ 7 * b 3 * v132842 D b 0 1 = v641011 b * v132842 D b 1 3 := by
  simp only [v132842, v641011]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination D (b 1) * h0 - b 1 * h1
  · linear_combination D (b 2) * h0 - b 2 * h1
  · linear_combination D (b 0) * h0 - b 0 * h1
  · linear_combination D (b 3) * h0 - b 3 * h1
  · linear_combination b 1 * b 3 * h1 - b 1 * D (b 3) * h0

theorem w761049 (f : Fin 4 → Fin 4 → Γ) {m : Γ} (hs : ∀ i j, f j i = f i j)
    (hd : ∀ i, f i i ≤ m) (w254759 : f 0 1 ≤ m) (w574193 : f 0 2 ≤ m) (w214862 : f 0 3 ≤ m)
    (h12 : f 1 2 ≤ m) (h13 : f 1 3 ≤ m) (h23 : f 2 3 ≤ m) : ∀ i j, f i j ≤ m := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact hd _ | assumption | rwa [hs]

theorem w257576 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {C : Γ}
    (hy : w y ≤ C) : max (w (x + y)) C = max (w x) C := by
  apply le_antisymm
  · exact max_le ((w.map_add x y).trans (max_le_max le_rfl hy)) (le_max_right _ _)
  · have h := w.map_add (x + y) (-y)
    rw [add_neg_cancel_right, Valuation.map_neg] at h
    exact max_le (h.trans (max_le_max le_rfl hy)) (le_max_right _ _)

theorem w241317 {x y c : Γ} (hc : c ≠ 0) (h : x ≤ y) : x / c ≤ y / c := by
  rw [div_le_iff₀ (zero_lt_iff.mpr hc), div_mul_cancel₀ _ hc]
  exact h

theorem w035647 {a a' E N c : Γ} (hN : N ≠ 0) (h : a' ≤ max a (c * E)) :
    max (E / N ^ 2 * (a / N ^ 2)) (c * (E / N ^ 2) ^ 2) =
      max (max a a' / N ^ 2 * (E / N ^ 2)) (c * (E / N ^ 2) ^ 2) := by
  have key : ∀ x, x ≤ c * E → x / N ^ 2 * (E / N ^ 2) ≤ c * (E / N ^ 2) ^ 2 := by
    intro x hx
    calc x / N ^ 2 * (E / N ^ 2) ≤ c * E / N ^ 2 * (E / N ^ 2) :=
          mul_le_mul_left (w241317 (pow_ne_zero 2 hN) hx) _
      _ = c * (E / N ^ 2) ^ 2 := by rw [mul_div_assoc, mul_assoc, ← sq]
  rcases le_total a' a with h' | h'
  · rw [max_eq_left h', mul_comm]
  · rcases le_max_iff.mp h with h1 | h1
    · rw [max_eq_left h1, mul_comm]
    · have ha : a ≤ c * E := h'.trans h1
      rw [max_eq_right (by rw [mul_comm]; exact key a ha),
        max_eq_right (key _ (max_le ha h1))]

theorem w536623 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : w 2 < 1)
    (hg : w123163 D w δ b) :
    max (n746359 w b * w (w409785 D δ b)) (w 4 * f670928 D w b ^ 2) =
        max (o153732 D w b * f670928 D w b) (w 4 * f670928 D w b ^ 2) ∧
      max (n746359 w b * w (w409785 D δ ![b 0, b 2, b 1, b 3])) (w 4 * f670928 D w b ^ 2) =
        max (o153732 D w b * f670928 D w b) (w 4 * f670928 D w b ^ 2) := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hb : ∀ i, b i ≠ 0 := hs.ne
  have hN : n746359 w b ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hb 0)
  have w291740 : 0 < n746359 w b := zero_lt_iff.mpr hN
  have hr : ∀ i j, w (b i / b j) = 1 := fun i j => by rw [map_div₀, hu, hu, div_self hN]
  have w336380 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  obtain ⟨E, hE⟩ : ∃ E, E = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2) :=
    ⟨_, rfl⟩
  have hep : f670928 D w b = E / n746359 w b ^ 2 := by rw [hE]; rfl
  have w602362 : o153732 D w b = max (w (v132842 D b 0 1)) (w (v132842 D b 2 3)) / n746359 w b ^ 2 := rfl
  have hle : ∀ i j, w (v132842 D b i j) ≤ E := fun i j => hE ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) (Finset.mem_univ (i, j))
  have w076856 : E ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.w727026 0 1 (by decide)))) (hle 0 1))
  have hlt : w 2 * E < E := mul_lt_of_lt_one_left (zero_lt_iff.mpr w076856) h2
  have w387345 : max (w (v132842 D b 0 1)) (w (v132842 D b 2 3)) ≤ w 2 * E := by
    have h := hnn
    rw [w602362, hep, div_le_iff₀ (pow_pos w291740 2), ← mul_div_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at h
    exact h
  have w254759 : w (v132842 D b 0 1) ≤ w 2 * E := (le_max_left _ _).trans w387345
  have h23 : w (v132842 D b 2 3) ≤ w 2 * E := (le_max_right _ _).trans w387345
  have w297025 : v641011 b ≠ 0 := sub_ne_zero.mpr hs.off.1
  have w117899 : w (v641011 b) / n746359 w b ^ 8 ≤ w 4 := hnb
  have w376289 : (2 : F) ≠ 0 := by
    intro h
    apply w297025
    rw [← Valuation.zero_iff w]
    have h' : w (v641011 b) ≤ w 4 * n746359 w b ^ 8 := (div_le_iff₀ (pow_pos w291740 8)).mp w117899
    rw [w336380, h, map_zero, zero_pow two_ne_zero, zero_mul] at h'
    exact le_antisymm h' zero_le
  have w376869 : (8 : F) ≠ 0 := by
    have w820765 : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [w820765]; exact mul_ne_zero (mul_ne_zero w376289 w376289) w376289
  obtain ⟨w365380, w769371, w373212, w362988, w111573⟩ :=
    w743566 D b hs.eq (w216930 D b w376869 hs.eq)
  have w081924 : ∀ (i j k l : Fin 4) (x y : F),
      w ((b i / b j) ^ 7 * x + (b k / b l) ^ 7 * y) ≤ max (w x) (w y) := by
    intro i j k l x y
    refine (Valuation.map_add _ _ _).trans (le_of_eq ?_)
    rw [map_mul, map_mul, map_pow, map_pow, hr, hr, one_pow, one_mul, one_mul]
  have hanti : ∀ i j, w (v132842 D b j i) = w (v132842 D b i j) := by
    intro i j
    rw [show v132842 D b j i = -v132842 D b i j by simp only [v132842]; ring, Valuation.map_neg]
  have hdiag : ∀ i, w (v132842 D b i i) = 0 := by
    intro i; rw [show v132842 D b i i = 0 by simp only [v132842]; ring, map_zero]
  have w277002 := hb 0
  have w747348 := hb 1
  have w583709 := hb 2
  have w462446 := hb 3
  have eA : v132842 D b 1 3 = (b 0 / b 3) ^ 7 * v132842 D b 0 1 + (b 2 / b 3) ^ 7 * v132842 D b 1 2 := by
    field_simp
    linear_combination -w365380
  have w062442 : v132842 D b 1 2 = (b 3 / b 2) ^ 7 * v132842 D b 1 3 + (b 0 / b 2) ^ 7 * -v132842 D b 0 1 := by
    field_simp
    linear_combination w365380
  have eB : v132842 D b 0 2 = (b 1 / b 0) ^ 7 * v132842 D b 1 2 + (b 3 / b 0) ^ 7 * v132842 D b 2 3 := by
    field_simp
    linear_combination w769371
  have w760373 : v132842 D b 1 2 = (b 0 / b 1) ^ 7 * v132842 D b 0 2 + (b 3 / b 1) ^ 7 * -v132842 D b 2 3 := by
    field_simp
    linear_combination -w769371
  have w164545 : v132842 D b 0 3 = (b 1 / b 3) ^ 7 * v132842 D b 0 1 + (b 2 / b 3) ^ 7 * v132842 D b 0 2 := by
    field_simp
    linear_combination -w373212
  have w121947 : v132842 D b 0 3 = (b 1 / b 0) ^ 7 * v132842 D b 1 3 + (b 2 / b 0) ^ 7 * v132842 D b 2 3 := by
    field_simp
    linear_combination w362988
  have w191004 : w (v132842 D b 1 3) ≤ max (w (v132842 D b 0 1)) (w (v132842 D b 1 2)) := eA ▸ w081924 _ _ _ _ _ _
  have w250143 : w (v132842 D b 1 2) ≤ max (w (v132842 D b 1 3)) (w (v132842 D b 0 1)) := by
    have h := w081924 3 2 0 2 (v132842 D b 1 3) (-v132842 D b 0 1)
    rwa [Valuation.map_neg, ← w062442] at h
  have pB : w (v132842 D b 0 2) ≤ max (w (v132842 D b 1 2)) (w (v132842 D b 2 3)) := eB ▸ w081924 _ _ _ _ _ _
  have w987587 : w (v132842 D b 1 2) ≤ max (w (v132842 D b 0 2)) (w (v132842 D b 2 3)) := by
    have h := w081924 0 1 3 1 (v132842 D b 0 2) (-v132842 D b 2 3)
    rwa [Valuation.map_neg, ← w760373] at h
  have w919333 : w (v132842 D b 0 3) ≤ max (w (v132842 D b 0 1)) (w (v132842 D b 0 2)) := w164545 ▸ w081924 _ _ _ _ _ _
  have w184345 : w (v132842 D b 0 3) ≤ max (w (v132842 D b 1 3)) (w (v132842 D b 2 3)) := w121947 ▸ w081924 _ _ _ _ _ _
  have top : ∀ i j, w (v132842 D b i j) ≤ max (w (v132842 D b i j)) (w 2 * E) ∧ (w (v132842 D b 0 1) ≤
      max (w (v132842 D b i j)) (w 2 * E)) ∧ w (v132842 D b 2 3) ≤ max (w (v132842 D b i j)) (w 2 * E) :=
    fun i j => ⟨le_max_left _ _, w254759.trans (le_max_right _ _), h23.trans (le_max_right _ _)⟩
  have w631490 : w (v132842 D b 1 3) = E := by
    obtain ⟨t1, w520238, w601984⟩ := top 1 3
    have w082367 := w250143.trans (max_le t1 w520238)
    have w575055 := pB.trans (max_le w082367 w601984)
    have w955894 := w184345.trans (max_le t1 w601984)
    have w132949 : E ≤ max (w (v132842 D b 1 3)) (w 2 * E) := by
      have h : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) ≤
          max (w (v132842 D b 1 3)) (w 2 * E) := Finset.sup_le fun q _ =>
        w761049 (fun i j => w (v132842 D b i j)) hanti
          (fun i => (hdiag i).symm ▸ zero_le) w520238 w575055 w955894 w082367 t1 w601984 q.1 q.2
      rwa [← hE] at h
    rcases le_max_iff.mp w132949 with h | h
    · exact le_antisymm (hle 1 3) h
    · exact absurd h (not_le.mpr hlt)
  have w106725 : w (v132842 D b 0 2) = E := by
    obtain ⟨t2, w520238, w601984⟩ := top 0 2
    have w082367 := w987587.trans (max_le t2 w601984)
    have w117642 := w191004.trans (max_le w520238 w082367)
    have w955894 := w919333.trans (max_le w520238 t2)
    have w132949 : E ≤ max (w (v132842 D b 0 2)) (w 2 * E) := by
      have h : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) ≤
          max (w (v132842 D b 0 2)) (w 2 * E) := Finset.sup_le fun q _ =>
        w761049 (fun i j => w (v132842 D b i j)) hanti
          (fun i => (hdiag i).symm ▸ zero_le) w520238 t2 w955894 w082367 w117642 w601984 q.1 q.2
      rwa [← hE] at h
    rcases le_max_iff.mp w132949 with h | h
    · exact le_antisymm (hle 0 2) h
    · exact absurd h (not_le.mpr hlt)

  have w169171 : w (v641011 b / b 1 ^ 8) ≤ w 4 := by rw [map_div₀, map_pow, hu]; exact w117899
  have w393347 : w (v641011 b / b 0 ^ 8) ≤ w 4 := by rw [map_div₀, map_pow, hu]; exact w117899
  have w790517 : v132842 D b 2 3 = (b 0 / b 2) ^ 7 * (b 3 / b 1) * v132842 D b 0 1 +
      v641011 b / b 1 ^ 8 * (b 1 / b 2) ^ 7 * v132842 D b 1 3 := by
    field_simp
    linear_combination w111573
  have w840148 : v132842 D b 0 1 = (b 2 / b 0) ^ 7 * (b 1 / b 3) * v132842 D b 2 3 +
      -(v641011 b / b 0 ^ 8 * (b 0 / b 3)) * v132842 D b 1 3 := by
    field_simp
    linear_combination -w111573
  have w953979 : w (v132842 D b 2 3) ≤ max (w (v132842 D b 0 1)) (w 4 * E) := by
    rw [w790517]
    refine (Valuation.map_add _ _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [map_mul, map_mul, map_pow, hr, hr, one_pow, one_mul, one_mul]
    · rw [map_mul, map_mul, map_pow, hr, one_pow, mul_one, w631490]
      exact mul_le_mul_left w169171 _
  have w485853 : w (v132842 D b 0 1) ≤ max (w (v132842 D b 2 3)) (w 4 * E) := by
    rw [w840148]
    refine (Valuation.map_add _ _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [map_mul, map_mul, map_pow, hr, hr, one_pow, one_mul, one_mul]
    · rw [map_mul, Valuation.map_neg, map_mul, hr, mul_one, w631490]
      exact mul_le_mul_left w393347 _
  have hq : ∀ i j, w (v132842 D b i j / b 0 ^ 2) = w (v132842 D b i j) / n746359 w b ^ 2 := by
    intro i j; rw [map_div₀, map_pow, hu]
  have hmn : ∀ k, w (m768693 D δ b k / b 0 ^ 3) ≤ w 2 * f670928 D w b := by
    intro k
    rw [map_div₀, map_pow, hu]
    exact (Finset.le_sup (f := w544947 D w δ b) (Finset.mem_univ k)).trans hjm
  have hsq : ∀ x : Γ, x ≤ w 2 * f670928 D w b → x ^ 2 ≤ w 4 * f670928 D w b ^ 2 := by
    intro x hx
    rw [w336380, ← mul_pow]
    exact pow_le_pow_left₀ (zero_le) hx 2
  have w054849 : w (v132842 D b 2 3 / b 0 ^ 2) ≤ w 2 * f670928 D w b := by
    rw [hq, hep, ← mul_div_assoc]
    exact w241317 (pow_ne_zero 2 hN) h23
  have w661335 : ∀ i j, w ((b i / b j) ^ 14) = 1 := fun i j => by rw [map_pow, hr, one_pow]
  have w714222 : ∀ i j k, w ((b i / b j) ^ 5 * (b k / b j)) = 1 := fun i j k => by
    rw [map_mul, map_pow, hr, hr, one_pow, one_mul]
  constructor
  · have w554030 : b 0 * w409785 D δ b = v132842 D b 1 3 / b 0 ^ 2 * (v132842 D b 0 1 / b 0 ^ 2) *
        ((b 0 / b 2) ^ 5 * (b 3 / b 2)) + ((m768693 D δ b 2 / b 0 ^ 3) ^ 2 * (b 0 / b 2) ^ 14 +
        (v132842 D b 1 3 / b 0 ^ 2) ^ 2 * (v641011 b / b 0 ^ 8) * (b 0 / b 2) ^ 14) := by
      unfold w409785
      field_simp
      ring
    have w740289 : w ((m768693 D δ b 2 / b 0 ^ 3) ^ 2 * (b 0 / b 2) ^ 14 +
        (v132842 D b 1 3 / b 0 ^ 2) ^ 2 * (v641011 b / b 0 ^ 8) * (b 0 / b 2) ^ 14) ≤
        w 4 * f670928 D w b ^ 2 := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul, w661335, mul_one, map_pow]
        exact hsq _ (hmn 2)
      · rw [map_mul, w661335, mul_one, map_mul, map_pow, hq, w631490, ← hep, mul_comm]
        exact mul_le_mul_left (by rwa [map_div₀, map_pow, hu]) _
    rw [show n746359 w b * w (w409785 D δ b) = w (b 0 * w409785 D δ b) by rw [map_mul, hu], w554030,
      w257576 w w740289, map_mul, map_mul, w714222, mul_one, hq, hq, w631490, w602362, hep]
    exact w035647 hN w953979
  · have hmi : m768693 D δ ![b 0, b 2, b 1, b 3] 2 = m768693 D δ b 1 := by
      have key : ∀ i : Fin 3,
          ![b 0, b 2, b 1, b 3] ((2 : Fin 4).succAbove i) = b ((1 : Fin 4).succAbove i) := by
        intro i; fin_cases i <;> rfl
      simp only [m768693, v015178, Function.comp_def, key]
    have w344415 : w409785 D δ ![b 0, b 2, b 1, b 3] = (b 0 ^ 7 * m768693 D δ ![b 0, b 2, b 1, b 3] 2 ^ 2 +
        v132842 D b 2 3 * (b 1 ^ 8 * b 3 * v132842 D b 0 2 + (b 0 ^ 8 - b 2 ^ 8) * b 0 * v132842 D b 2 3)) /
        b 1 ^ 14 := rfl
    have w554030 : b 0 * w409785 D δ ![b 0, b 2, b 1, b 3] = v132842 D b 0 2 / b 0 ^ 2 *
        (v132842 D b 2 3 / b 0 ^ 2) * ((b 0 / b 1) ^ 5 * (b 3 / b 1)) +
        ((m768693 D δ b 1 / b 0 ^ 3) ^ 2 * (b 0 / b 1) ^ 14 +
        (v132842 D b 2 3 / b 0 ^ 2) ^ 2 * ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8)) := by
      rw [w344415, hmi]
      field_simp
      ring
    have w740289 : w ((m768693 D δ b 1 / b 0 ^ 3) ^ 2 * (b 0 / b 1) ^ 14 +
        (v132842 D b 2 3 / b 0 ^ 2) ^ 2 * ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8)) ≤
        w 4 * f670928 D w b ^ 2 := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul, w661335, mul_one, map_pow]
        exact hsq _ (hmn 1)
      · have w313712 : w ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8) ≤ 1 := by
          refine Valuation.map_sub_le _ (le_of_eq (w661335 0 1)) (le_of_eq ?_)
          rw [map_mul, map_pow, map_pow, hr, hr, one_pow, one_pow, one_mul]
        rw [map_mul, map_pow]
        calc w (v132842 D b 2 3 / b 0 ^ 2) ^ 2 *
              w ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8) ≤
              w (v132842 D b 2 3 / b 0 ^ 2) ^ 2 * 1 := mul_le_mul_right w313712 _
          _ ≤ w 4 * f670928 D w b ^ 2 := by rw [mul_one]; exact hsq _ w054849
    rw [show n746359 w b * w (w409785 D δ ![b 0, b 2, b 1, b 3]) =
        w (b 0 * w409785 D δ ![b 0, b 2, b 1, b 3]) by rw [map_mul, hu], w554030,
      w257576 w w740289, map_mul, map_mul, w714222, mul_one, hq, hq, w106725, w602362, hep,
      max_comm (w (v132842 D b 0 1))]
    exact w035647 hN w485853

def w584376 (k : Fin 4) : Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] k

theorem w202052 (k i : Fin 4) : w584376 k (w584376 k i) = i := by
  fin_cases k <;> fin_cases i <;> rfl

def w646656 (k : Fin 4) : Equiv.Perm (Fin 4) :=
  ⟨w584376 k, w584376 k, w202052 k, w202052 k⟩

theorem w193697 {F : Type} (k : Fin 4) (b : Fin 4 → F) :
    w021641 k b = fun i => b (w584376 k i) := by
  funext i; fin_cases k <;> fin_cases i <;> rfl

theorem w461715 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

theorem w212417 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) :
    n746359 w (w021641 k b) = n746359 w b := by
  rw [w193697]
  exact w562941 (w646656 k) (fun i => w (b i))

theorem w930862 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) : f670928 D w (w021641 k b) = f670928 D w b := by
  unfold f670928
  rw [w212417, w193697]
  congr 1
  exact w562941 (Equiv.prodCongr (w646656 k) (w646656 k))
    (fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))

theorem w564209 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (v132842 D b i j) = w (v132842 D b j i) := by
  rw [← Valuation.map_neg]
  refine congrArg w ?_
  unfold v132842
  ring

theorem w520589 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) : o153732 D w (w021641 k b) = o153732 D w b := by
  unfold o153732
  rw [w212417]
  rcases w461715 k with rfl | rfl | rfl | rfl
  · rfl
  · show max (w (v132842 D b 1 0)) (w (v132842 D b 3 2)) / n746359 w b ^ 2 = _
    rw [w564209 D w b 1 0, w564209 D w b 3 2]
  · show max (w (v132842 D b 2 3)) (w (v132842 D b 0 1)) / n746359 w b ^ 2 = _
    rw [max_comm]
  · show max (w (v132842 D b 3 2)) (w (v132842 D b 1 0)) / n746359 w b ^ 2 = _
    rw [w564209 D w b 3 2, w564209 D w b 1 0, max_comm]

theorem w506403 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (k : Fin 4) :
    w (v641011 (w021641 k b)) = w (v641011 b) := by
  rcases w461715 k with rfl | rfl | rfl | rfl
  · rfl
  · show w (b 1 ^ 8 - b 0 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    rw [← Valuation.map_neg]
    refine congrArg w ?_
    ring
  · show w (b 2 ^ 8 - b 3 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    refine congrArg w ?_
    linear_combination (-1 : F) * heq
  · show w (b 3 ^ 8 - b 2 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    rw [← Valuation.map_neg]
    refine congrArg w ?_
    linear_combination (-1 : F) * heq

theorem w718772 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (k : Fin 4) :
    o097893 w (w021641 k b) = o097893 w b := by
  unfold o097893
  rw [w506403 w b heq, w212417]

def w950556 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) (i j l : Fin 4) : F :=
  a i * D (a j) * c l - a i * c j * D (a l) - D (a i) * a j * c l + D (a i) * c j * a l +
    c i * a j * D (a l) - c i * D (a j) * a l

theorem w552019 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : v015178 D a c 0 = w950556 D a c 1 2 3 := by
  rw [v015178, Matrix.det_fin_three]; rfl

theorem w440667 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : v015178 D a c 1 = w950556 D a c 0 2 3 := by
  rw [v015178, Matrix.det_fin_three]; rfl

theorem w217861 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : v015178 D a c 2 = w950556 D a c 0 1 3 := by
  rw [v015178, Matrix.det_fin_three]; rfl

theorem w334070 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : v015178 D a c 3 = w950556 D a c 0 1 2 := by
  rw [v015178, Matrix.det_fin_three]; rfl

theorem w245244 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (k j : Fin 4) :
    w (m768693 D δ (w021641 k b) j) = w (m768693 D δ b (w584376 k j)) := by
  rcases w461715 k with rfl | rfl | rfl | rfl <;>
  rcases w461715 j with rfl | rfl | rfl | rfl <;>
  simp only [w584376, Matrix.cons_val] <;>
  simp only [m768693, w552019, w440667, w217861, w334070] <;>
  simp only [w950556, w021641, w023256, Function.comp_apply, Matrix.cons_val] <;>
  first
  | (refine congrArg w ?_; ring1)
  | (rw [← Valuation.map_neg]; refine congrArg w ?_; ring1)

theorem w400611 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    w874362 D w δ (w021641 k b) = w874362 D w δ b := by
  have e : w544947 D w δ (w021641 k b) = fun j => w544947 D w δ b (w584376 k j) := by
    funext j
    unfold w544947
    rw [w245244, w212417]
  unfold w874362
  rw [e]
  exact w562941 (w646656 k) (w544947 D w δ b)

theorem w611630 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hs : w897359 D b) (k : Fin 4) : w897359 D (w021641 k b) := by
  obtain ⟨heq, w713276, ⟨w802905, w538570, w179563⟩, w495259⟩ := hs
  refine ⟨?_, fun i => ?_, ?_, fun i j hij => ?_⟩
  · rcases w461715 k with rfl | rfl | rfl | rfl
    · exact heq
    · show b 1 ^ 8 + b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8
      linear_combination (-1 : F) * heq
    · show b 2 ^ 8 + b 1 ^ 8 = b 3 ^ 8 + b 0 ^ 8
      linear_combination (-1 : F) * heq
    · show b 3 ^ 8 + b 0 ^ 8 = b 2 ^ 8 + b 1 ^ 8
      linear_combination heq
  · rw [w193697]
    exact w713276 _
  · rcases w461715 k with rfl | rfl | rfl | rfl
    · exact ⟨w802905, w538570, w179563⟩
    · show b 1 ^ 8 ≠ b 0 ^ 8 ∧ b 1 ^ 8 ≠ b 3 ^ 8 ∧ b 1 ^ 8 + b 2 ^ 8 ≠ 0
      exact ⟨Ne.symm w802905, fun h => w538570 (by linear_combination heq + h),
        fun h => w179563 (by linear_combination heq + h)⟩
    · show b 2 ^ 8 ≠ b 3 ^ 8 ∧ b 2 ^ 8 ≠ b 0 ^ 8 ∧ b 2 ^ 8 + b 1 ^ 8 ≠ 0
      exact ⟨fun h => w802905 (by linear_combination heq + h), Ne.symm w538570,
        fun h => w179563 (by linear_combination heq + h)⟩
    · show b 3 ^ 8 ≠ b 2 ^ 8 ∧ b 3 ^ 8 ≠ b 1 ^ 8 ∧ b 3 ^ 8 + b 0 ^ 8 ≠ 0
      exact ⟨fun h => w802905 (by linear_combination heq - h),
        fun h => w538570 (by linear_combination heq - h), fun h => w179563 (by linear_combination h)⟩
  · rw [w193697]
    exact w495259 _ _ fun h => hij ((w646656 k).injective h)

theorem w193892 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hg : w123163 D w δ b) (k : Fin 4) :
    w123163 D w δ (w021641 k b) ∧ n746359 w (w021641 k b) = n746359 w b ∧
      f670928 D w (w021641 k b) = f670928 D w b ∧ o153732 D w (w021641 k b) = o153732 D w b := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hA := w212417 w b k
  have hep := w930862 D w b k
  have hN := w520589 D w b k
  refine ⟨⟨w611630 D b hs k, fun i => ?_, ?_, ?_, ?_⟩, hA, hep, hN⟩
  · rw [hA, w193697]
    exact hu _
  · rw [w718772 w b hs.eq k]
    exact hnb
  · rw [hN, hep]
    exact hnn
  · rw [w400611, hep]
    exact hjm

theorem w918648 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hc : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (E : F)
    (hE : E = b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) :
    (-b 2 ^ 7) * m768693 D δ b 0 = b 0 ^ 7 * m768693 D δ b 2 - 4 * E * v132842 D b 1 3 ∧
      -((-b 2 ^ 7) * m768693 D δ b 1) = (-b 1 ^ 7) * m768693 D δ b 2 + 4 * E * v132842 D b 0 3 ∧
      -((-b 2 ^ 7) * m768693 D δ b 3) = b 3 ^ 7 * m768693 D δ b 2 - 4 * E * v132842 D b 0 1 := by
  subst hE
  simp only [m768693, v015178, v132842, Matrix.det_fin_three, Matrix.of_apply, Function.comp]
  simp [Fin.succAbove, Fin.lt_def]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-4 * (D (b 1) * δ (b 3) - D (b 3) * δ (b 1))) * hb +
      (4 * (b 1 * δ (b 3) - b 3 * δ (b 1))) * hc
  · linear_combination (4 * (D (b 0) * δ (b 3) - D (b 3) * δ (b 0))) * hb +
      (-4 * (b 0 * δ (b 3) - b 3 * δ (b 0))) * hc
  · linear_combination (-4 * (D (b 0) * δ (b 1) - D (b 1) * δ (b 0))) * hb +
      (4 * (b 0 * δ (b 1) - b 1 * δ (b 0))) * hc

theorem w505885 {F : Type} [Field F] (w : Valuation F Γ) (x c : F) (R : Γ)
    (hc : w c ≤ w 2 * R) (he : w (x * (x + c)) ≤ w 4 * R ^ 2) : w x ≤ w 2 * R := by
  by_contra h
  replace h := lt_of_not_ge h
  have h1 : w (x + c) = w x := Valuation.map_add_eq_of_lt_left w (lt_of_le_of_lt hc h)
  have h4 : w (4 : F) * R ^ 2 = (w 2 * R) ^ 2 := by
    rw [mul_pow, ← map_pow]; norm_num
  rw [map_mul, h1, h4, ← pow_two] at he
  exact absurd he (not_le.mpr (pow_lt_pow_left₀ h zero_le two_ne_zero))

theorem w177286 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hs : w897359 D b) (hem : e721402 w b < 1) :
    w (b 2) = n746359 w b := by
  have w595136 : n746359 w b ≠ 0 := w771239 w b (hs.ne 0)
  have hle : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have w254759 : max (w (b 0)) (w (b 1)) < n746359 w b := by
    unfold e721402 at hem
    rwa [div_lt_one₀ (zero_lt_iff.mpr w595136)] at hem
  by_contra h2
  have h2' : w (b 2) < n746359 w b := lt_of_le_of_ne (hle 2) h2
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => w (b i)
  have hi' : n746359 w b = w (b i) := hi
  have h3 : w (b 3) = n746359 w b := by
    fin_cases i
    · exact absurd (hi' ▸ le_max_left _ _ : n746359 w b ≤ _) (not_le.mpr w254759)
    · exact absurd (hi' ▸ le_max_right _ _ : n746359 w b ≤ _) (not_le.mpr w254759)
    · exact absurd hi'.symm (ne_of_lt h2')
    · exact hi'.symm
  have heq : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by linear_combination hs.eq
  have hlt : ∀ j, w (b j) < n746359 w b → w (b j ^ 8) < n746359 w b ^ 8 := fun j hj => by
    rw [map_pow]; exact pow_lt_pow_left₀ hj zero_le (by norm_num)
  have hA : w (b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8) < n746359 w b ^ 8 :=
    lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _)
      (max_lt (hlt 1 (lt_of_le_of_lt (le_max_right _ _) w254759)) (hlt 2 h2')))
      (hlt 0 (lt_of_le_of_lt (le_max_left _ _) w254759)))
  rw [← heq, map_pow, h3] at hA
  exact lt_irrefl _ hA

theorem w989241 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : w897359 D b) (w845670 : w262278 D w δ b) :
    w (v641011 b) ≤ w 4 * n746359 w b ^ 8 := by
  have hp : v132842 D b 0 1 ≠ 0 := hs.w727026 0 1 (by decide)
  have w595136 : n746359 w b ≠ 0 := w771239 w b (hs.ne 0)
  have w646646 : e721402 w b ≠ 0 := w982234 w b (hs.ne 0)
  have w404670 : f670928 D w b ≠ 0 := w273918 D w b (hs.ne 0) hp
  have hM1 : e721402 w b ≤ 1 := w328434 w b
  have hpos : p531163 D w b ≤ (w 2 * (e721402 w b * f670928 D w b) ^ 2) ^ 2 :=
    le_trans (le_max_of_le_left (le_max_right _ _)) w845670
  have hnb : o097893 w b ≤ w 4 * e721402 w b ^ 8 := by
    by_contra hc
    replace hc := lt_of_not_ge hc
    have w942893 : o097893 w b ≠ 0 := ne_zero_of_lt hc
    unfold p531163 at hpos
    rw [max_eq_left (le_of_lt hc)] at hpos
    have hd : 0 < e721402 w b ^ 4 * o097893 w b :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ w646646) w942893)
    rw [div_le_iff₀ hd] at hpos
    have e1 : f670928 D w b ^ 4 * o097893 w b ^ 2 = o097893 w b * (f670928 D w b ^ 4 * o097893 w b) := by
      rw [pow_two]; ac_rfl
    have e2 : (w 2 * (e721402 w b * f670928 D w b) ^ 2) ^ 2 * (e721402 w b ^ 4 * o097893 w b) =
        (w 4 * e721402 w b ^ 8) * (f670928 D w b ^ 4 * o097893 w b) := by
      have : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
      rw [this]
      simp only [mul_pow, ← pow_mul]
      rw [show e721402 w b ^ 8 = e721402 w b ^ 4 * e721402 w b ^ 4 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1, e2] at hpos
    have hq : 0 < f670928 D w b ^ 4 * o097893 w b :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ w404670) w942893)
    exact absurd ((mul_le_mul_iff_left₀ hq).mp hpos) (not_le.mpr hc)
  have w958878 : o097893 w b ≤ w 4 :=
    le_trans hnb (mul_le_of_le_one_right' (pow_le_one₀ zero_le hM1))
  unfold o097893 at w958878
  rwa [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ w595136))] at w958878

theorem w247976 {F : Type} [Field F] (w : Valuation F Γ) (N T : Γ) (m w066881 u v e p : F)
    (hN : N ≠ 0) (h2 : w 2 < 1) (hu : w u = N ^ 7) (w573381 : w v ≤ N ^ 7) (w304552 : w w066881 ≤ T * N ^ 3)
    (he : w e ≤ w 2 * N ^ 8) (hp : w p ≤ T * N ^ 2)
    (h : w (u * m) ≤ max (w (v * w066881)) (w (e * p))) : w m ≤ T * N ^ 3 := by
  rw [map_mul, map_mul, map_mul, hu] at h
  have h1 : w v * w w066881 ≤ N ^ 7 * (T * N ^ 3) := mul_le_mul' w573381 w304552
  have h3 : w e * w p ≤ N ^ 7 * (T * N ^ 3) :=
    calc w e * w p ≤ (w 2 * N ^ 8) * (T * N ^ 2) := mul_le_mul' he hp
      _ ≤ N ^ 8 * (T * N ^ 2) := mul_le_mul' (mul_le_of_le_one_left' h2.le) le_rfl
      _ = N ^ 7 * (T * N ^ 3) := by
        rw [show N ^ 8 = N ^ 7 * N by rw [pow_succ], show N ^ 3 = N ^ 2 * N by rw [pow_succ]]
        ac_rfl
  exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 7 hN))).mp
    (le_trans h (max_le h1 h3))

theorem w974026 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (w088828 : ∀ g, w875373 (w g) = 0) (hs : w897359 D b)
    (hem : e721402 w b < 1) (hpn : w153357 D w b < e721402 w b * f670928 D w b)
    (hmn : w544947 D w δ b 2 ≤ e721402 w b * f670928 D w b) (w845670 : w262278 D w δ b) :
    w874362 D w δ b ≤ f670928 D w b := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w595136 : n746359 w b ≠ 0 := w771239 w b (hs.ne 0)
  have w360284 : 0 < n746359 w b ^ 3 := zero_lt_iff.mpr (pow_ne_zero 3 w595136)
  have hle : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hb2 : w (b 2) = n746359 w b := w177286 w b hs hem
  have hbe := w989241 w δ b hs w845670
  have hsq : ∀ i, w (2 * b i ^ 4) ≤ w 2 * n746359 w b ^ 4 := fun i => by
    rw [map_mul, map_pow]; exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (hle i) 4)
  have w376869 : w 4 * (n746359 w b ^ 4) ^ 2 = w 4 * n746359 w b ^ 8 := by rw [← pow_mul]
  have hy : w (b 0 ^ 4 - b 1 ^ 4) ≤ w 2 * n746359 w b ^ 4 :=
    w505885 w _ (2 * b 1 ^ 4) _ (hsq 1) (by
      rw [w376869, show (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 1 ^ 4 + 2 * b 1 ^ 4) = v641011 b by
        unfold v641011; ring]
      exact hbe)
  have hz : w (b 2 ^ 4 - b 3 ^ 4) ≤ w 2 * n746359 w b ^ 4 :=
    w505885 w _ (2 * b 3 ^ 4) _ (hsq 3) (by
      rw [w376869, show (b 2 ^ 4 - b 3 ^ 4) * (b 2 ^ 4 - b 3 ^ 4 + 2 * b 3 ^ 4) = v641011 b by
        unfold v641011; linear_combination (-1 : F) * hs.eq]
      exact hbe)
  have hQ : w (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ w 2 * n746359 w b ^ 4 := by
    rw [show b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 = (b 0 ^ 4 - b 1 ^ 4) - (b 2 ^ 4 - b 3 ^ 4) by
      ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le hy hz)
  have w503105 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have w376242 : w ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * n746359 w b ^ 8 := by
    rw [map_div₀, map_pow, div_le_iff₀ (zero_lt_iff.mpr w503105)]
    calc _ ≤ (w 2 * n746359 w b ^ 4) ^ 2 := pow_le_pow_left₀ zero_le hQ 2
      _ = w 2 * n746359 w b ^ 8 * w 2 := by
        rw [show n746359 w b ^ 8 = (n746359 w b ^ 4) ^ 2 by rw [← pow_mul], mul_pow, pow_two, pow_two]
        ac_rfl
  have w831082 := (hR K F w δ h2 hap).1 b hs.eq
  have w325834 : w (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ≤ w 2 * n746359 w b ^ 8 := by
    rw [← add_sub_cancel_right (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2)]
    exact le_trans (Valuation.map_sub w _ _) (max_le w831082 w376242)
  have hc : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have hd := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub] at hd
    linear_combination (1 / 8 : F) * hd
  obtain ⟨c0, c1, w915672⟩ := w918648 D δ b hs.eq hc _ rfl
  have hP : ∀ k l, w (v132842 D b k l) ≤ f670928 D w b * n746359 w b ^ 2 := fun k l => by
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
      (Finset.mem_univ (k, l))
    unfold f670928; rw [div_mul_cancel₀ _ (pow_ne_zero 2 w595136)]; exact this
  have w304552 : w (m768693 D δ b 2) ≤ f670928 D w b * n746359 w b ^ 3 := by
    have := le_trans hmn (mul_le_of_le_one_left' (w328434 w b))
    unfold w544947 at this; rwa [div_le_iff₀ w360284] at this
  have hu : w (-b 2 ^ 7) = n746359 w b ^ 7 := by rw [Valuation.map_neg, map_pow, hb2]
  have w573381 : ∀ i, w (b i ^ 7) ≤ n746359 w b ^ 7 := fun i => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle i) 7
  have w085608 : w (m768693 D δ b 0) ≤ f670928 D w b * n746359 w b ^ 3 :=
    w247976 w _ _ _ _ _ _ _ _ w595136 h2 hu (w573381 0) w304552 w325834 (hP 1 3)
      (by rw [c0]; exact Valuation.map_sub w _ _)
  have f1 : w (m768693 D δ b 1) ≤ f670928 D w b * n746359 w b ^ 3 :=
    w247976 w _ _ _ _ _ _ _ _ w595136 h2 hu (by rw [Valuation.map_neg]; exact w573381 1) w304552
      w325834 (hP 0 3) (by rw [← Valuation.map_neg w (-b 2 ^ 7 * m768693 D δ b 1), c1]
                           exact Valuation.map_add w _ _)
  have w207706 : w (m768693 D δ b 3) ≤ f670928 D w b * n746359 w b ^ 3 :=
    w247976 w _ _ _ _ _ _ _ _ w595136 h2 hu (w573381 3) w304552 w325834 (hP 0 1)
      (by rw [← Valuation.map_neg w (-b 2 ^ 7 * m768693 D δ b 3), w915672]; exact Valuation.map_sub w _ _)
  have w242643 : ∀ j, w544947 D w δ b j ≤ f670928 D w b := by
    intro j
    have hj : w (m768693 D δ b j) ≤ f670928 D w b * n746359 w b ^ 3 := by
      fin_cases j
      · exact w085608
      · exact f1
      · exact w304552
      · exact w207706
    unfold w544947; rw [div_le_iff₀ w360284]; exact hj
  exact Finset.sup_le fun j _ => w242643 j

theorem w495380 {F : Type} [Field F] (w : Valuation F Γ) (y e : F) {c : Γ}
    (he : w e ≤ c) : max (w (y + e)) c = max (w y) c := by
  apply le_antisymm
  · exact max_le ((w.map_add y e).trans (max_le_max le_rfl he)) (le_max_right _ _)
  · refine max_le ?_ (le_max_right _ _)
    have h := w.map_sub (y + e) e
    rw [add_sub_cancel_right] at h
    exact h.trans (max_le_max le_rfl he)

theorem w121355 (x y k : Γ) : max x y * k = max (x * k) (y * k) :=
  Monotone.map_max (f := fun z : Γ => z * k) fun _ _ h => mul_le_mul_left h k

theorem w747331 {x c : Γ} (hx : x < 1) (hc : c ≠ 0) : x * c < c := by
  by_contra h
  rw [not_lt] at h
  have h2 := mul_le_mul_left h c⁻¹
  rw [mul_inv_cancel_right₀ hc, mul_inv_cancel₀ hc] at h2
  exact absurd hx (not_lt.mpr h2)

theorem w183177 {a x y : Γ} (ha : a ≠ 0) (h : a * x ≤ a * y) : x ≤ y := by
  have h2 := mul_le_mul_right h a⁻¹
  rwa [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ ha] at h2

theorem w086882 {F : Type} [Field F] (w : Valuation F Γ) {p q r X Y Z : F}
    {A B : Γ} (hp : w p ≠ 0) (h : p * X = q * Y + r * Z) (hq : w q * w Y ≤ w p * A)
    (hr : w r * w Z ≤ w p * B) : w X ≤ max A B := by
  refine w183177 hp ?_
  rw [← map_mul, h, show w p * max A B = max (w p * A) (w p * B) from
    Monotone.map_max (f := fun z : Γ => w p * z) fun _ _ hz => mul_le_mul_right hz _]
  refine (w.map_add _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul]; exact hq
  · rw [map_mul]; exact hr

theorem w085931 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (v132842 D b j i) = w (v132842 D b i j) := by
  have e : v132842 D b j i = -v132842 D b i j := by simp only [v132842]; ring
  rw [e, Valuation.map_neg]

theorem w281948 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {E P N : Γ}
    (hN : N ≠ 0) (hE : E ≤ 1) (h2 : w (a 2) = N) (h3 : w (a 3) = N) (h0 : w (a 0) ≤ E * N)
    (hmi : w (m768693 D δ a 2) ≤ w 2 * E * P * N ^ 3) (hbe : w (v641011 a) ≤ w 2 * w 2 * E ^ 8 * N ^ 8)
    (h13 : w (v132842 D a 1 3) = P * N ^ 2) :
    max (w (w409785 D δ a) * N ^ 14) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) =
      max (w (v132842 D a 0 1) * P * N ^ 11) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) := by
  have hnum : w (w409785 D δ a) * N ^ 14 = w (a 0 ^ 7 * m768693 D δ a 2 ^ 2 +
      v132842 D a 1 3 * (a 2 ^ 8 * a 3 * v132842 D a 0 1 + v641011 a * a 0 * v132842 D a 1 3)) := by
    rw [w409785, map_div₀, map_pow, h2, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hsplit : a 0 ^ 7 * m768693 D δ a 2 ^ 2 +
      v132842 D a 1 3 * (a 2 ^ 8 * a 3 * v132842 D a 0 1 + v641011 a * a 0 * v132842 D a 1 3) =
      v132842 D a 1 3 * (a 2 ^ 8 * a 3 * v132842 D a 0 1) +
        (a 0 ^ 7 * m768693 D δ a 2 ^ 2 + v641011 a * a 0 * v132842 D a 1 3 ^ 2) := by ring
  have w137697 : w (v132842 D a 1 3 * (a 2 ^ 8 * a 3 * v132842 D a 0 1)) =
      w (v132842 D a 0 1) * P * N ^ 11 := by
    simp only [map_mul, map_pow, h13, h2, h3]
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  have w953941 : E ^ 9 ≤ E ^ 2 := pow_le_pow_right_of_le_one' hE (by norm_num)
  have w037412 : w (a 0 ^ 7 * m768693 D δ a 2 ^ 2) ≤ w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13 := by
    rw [map_mul, map_pow, map_pow]
    calc w (a 0) ^ 7 * w (m768693 D δ a 2) ^ 2 ≤ (E * N) ^ 7 * (w 2 * E * P * N ^ 3) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' h0 7) (pow_le_pow_left' hmi 2)
      _ = w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 9 := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 2 := mul_le_mul_right w953941 _
      _ = _ := by simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
  have w138878 : w (v641011 a * a 0 * v132842 D a 1 3 ^ 2) ≤ w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13 := by
    rw [map_mul, map_mul, map_pow, h13]
    calc w (v641011 a) * w (a 0) * (P * N ^ 2) ^ 2 ≤
          w 2 * w 2 * E ^ 8 * N ^ 8 * (E * N) * (P * N ^ 2) ^ 2 :=
          mul_le_mul_left (mul_le_mul' hbe h0) _
      _ = w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 9 := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 2 := mul_le_mul_right w953941 _
      _ = _ := by simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
  rw [hnum, hsplit, w495380 w _ _ ((w.map_add _ _).trans (max_le w037412 w138878)),
    w137697]

theorem w373294 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (w088828 : ∀ g, w875373 (w g) = 0) (hs : w897359 D b)
    (hem : e721402 w b < 1) (hpn : w153357 D w b < e721402 w b * f670928 D w b)
    (hmn : w544947 D w δ b 2 ≤ w 2 * e721402 w b * f670928 D w b) (hjm : w874362 D w δ b ≤ f670928 D w b)
    (hnn : o153732 D w b ≤ w 2 * e721402 w b ^ 2 * f670928 D w b) (hnb : o097893 w b ≤ w 4 * e721402 w b ^ 8)
    (hb2 : w (b 2) = n746359 w b) (w924906 : w (b 3) = n746359 w b) (w845670 : w262278 D w δ b) :
    max (max (n746359 w b * w (w409785 D δ b)) (n746359 w b * w (w409785 D δ (w021641 1 b))))
        (w 4 * (e721402 w b * f670928 D w b) ^ 2) =
      max (o153732 D w b * f670928 D w b) (w 4 * (e721402 w b * f670928 D w b) ^ 2) := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w055743 : b 0 ≠ 0 := hs.ne 0
  have hN : n746359 w b ≠ 0 := w771239 w b w055743
  have w076856 : e721402 w b ≠ 0 := w982234 w b w055743
  have w336380 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have hm : max (w (b 0)) (w (b 1)) = e721402 w b * n746359 w b := by
    rw [e721402, div_mul_cancel₀ _ hN]
  have ht : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) =
      f670928 D w b * n746359 w b ^ 2 := by
    rw [f670928, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have w411156 : max (w (v132842 D b 0 1)) (w (v132842 D b 2 3)) = o153732 D w b * n746359 w b ^ 2 := by
    rw [o153732, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have w885564 : ∀ k, w (m768693 D δ b k) = w544947 D w δ b k * n746359 w b ^ 3 := fun k => by
    rw [w544947, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have w117899 : w (v641011 b) = o097893 w b * n746359 w b ^ 8 := by
    rw [o097893, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have w209007 : ∀ k, w544947 D w δ b k ≤ f670928 D w b := fun k =>
    (Finset.le_sup (f := w544947 D w δ b) (Finset.mem_univ k)).trans hjm
  refine mul_right_cancel₀ (pow_ne_zero 13 hN) ?_
  have w155865 : ∀ x, n746359 w b * x * n746359 w b ^ 13 = x * n746359 w b ^ 14 := fun x => by
    rw [show n746359 w b ^ 14 = n746359 w b ^ 13 * n746359 w b from pow_succ _ _]; ac_rfl
  have w382967 : w 4 * (e721402 w b * f670928 D w b) ^ 2 * n746359 w b ^ 13 =
      w 2 * w 2 * e721402 w b ^ 2 * f670928 D w b ^ 2 * n746359 w b ^ 13 := by
    rw [w336380, mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have w163276 : o153732 D w b * f670928 D w b * n746359 w b ^ 13 =
      max (w (v132842 D b 0 1) * f670928 D w b * n746359 w b ^ 11) (w (v132842 D b 2 3) * f670928 D w b * n746359 w b ^ 11) := by
    rw [show n746359 w b ^ 13 = n746359 w b ^ 2 * n746359 w b ^ 11 by rw [← pow_add],
      show o153732 D w b * f670928 D w b * (n746359 w b ^ 2 * n746359 w b ^ 11) =
        o153732 D w b * n746359 w b ^ 2 * f670928 D w b * n746359 w b ^ 11 by ac_rfl,
      ← w411156, w121355, w121355]
  rw [w121355, w121355, w121355, w155865, w155865, w382967, w163276]
  clear w155865 w382967 w163276 w845670 hpn
  generalize n746359 w b = N at *
  generalize e721402 w b = E at *
  generalize f670928 D w b = P at *
  have hE : E ≤ 1 := hem.le
  have w530810 : E * N ≠ 0 := mul_ne_zero w076856 hN
  have w169351 := w085931 D w b
  have w618899 : ∀ i j, w (v132842 D b i j) ≤ P * N ^ 2 := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
      (Finset.mem_univ (i, j))).trans ht.le
  have w226290 : w (m768693 D δ b 2) ≤ w 2 * E * P * N ^ 3 := by
    rw [w885564]; exact mul_le_mul_left hmn _
  have w968160 : ∀ k, w (m768693 D δ b k) ≤ P * N ^ 3 := fun k => by
    rw [w885564]; exact mul_le_mul_left (w209007 k) _
  have w298922 : w (v132842 D b 0 1) ≤ w 2 * E ^ 2 * P * N ^ 2 :=
    (le_max_left _ _).trans (w411156.le.trans (mul_le_mul_left hnn _))
  have w237631 : w (v132842 D b 2 3) ≤ w 2 * E ^ 2 * P * N ^ 2 :=
    (le_max_right _ _).trans (w411156.le.trans (mul_le_mul_left hnn _))
  have hbe : w (v641011 b) ≤ w 2 * w 2 * E ^ 8 * N ^ 8 := by
    rw [w117899, ← w336380]; exact mul_le_mul_left hnb _
  have hlt : w (v641011 b) < (E * N) ^ 8 := by
    refine hbe.trans_lt ?_
    rw [show w 2 * w 2 * E ^ 8 * N ^ 8 = w 2 * w 2 * (E * N) ^ 8 by rw [mul_pow]; ac_rfl]
    exact w747331 (mul_lt_one' h2 h2) (pow_ne_zero 8 w530810)
  have w917417 : w (b 0) = w (b 1) := by
    by_contra w713276
    rcases lt_or_gt_of_ne w713276 with l | l
    · have e : w (v641011 b) = w (b 1) ^ 8 := by
        rw [v641011, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ l zero_le (by norm_num)
      rw [e, ← hm, max_eq_right l.le] at hlt
      exact lt_irrefl _ hlt
    · have e : w (v641011 b) = w (b 0) ^ 8 := by
        rw [v641011, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ l zero_le (by norm_num)
      rw [e, ← hm, max_eq_left l.le] at hlt
      exact lt_irrefl _ hlt
  have w367399 : w (b 0) = E * N := by rw [← hm, ← w917417, max_self]
  have w936841 : w (b 1) = E * N := by rw [← w917417, w367399]
  have w404670 : P * N ^ 2 ≠ 0 := fun h0 =>
    ((Valuation.ne_zero_iff w).mpr (hs.w727026 0 1 (by decide)))
      (le_antisymm ((w618899 0 1).trans h0.le) zero_le)
  have w940100 : w 2 * E * P * N ^ 2 < P * N ^ 2 := by
    have := w747331 (mul_lt_one_of_lt_of_le h2 hE) w404670
    simpa only [mul_assoc] using this
  have w238992 : w 2 * E ^ 2 * P * N ^ 2 ≤ w 2 * E * P * N ^ 2 := by
    calc w 2 * E ^ 2 * P * N ^ 2 = w 2 * E * P * N ^ 2 * E := by rw [pow_two]; ac_rfl
      _ ≤ w 2 * E * P * N ^ 2 * 1 := mul_le_mul_right hE _
      _ = _ := mul_one _
  have w550909 : N * w (v132842 D b 0 1) ≤ E * N * (w 2 * E * P * N ^ 2) :=
    (mul_le_mul_right w298922 N).trans (le_of_eq (by rw [pow_two]; ac_rfl))
  have w504127 : E * N * w (v132842 D b 2 3) ≤ N * (w 2 * E * P * N ^ 2) := by
    calc E * N * w (v132842 D b 2 3) ≤ E * (N * (w 2 * E * P * N ^ 2)) := by
          rw [mul_assoc]; exact mul_le_mul_right (mul_le_mul_right (w237631.trans w238992) _) _
      _ ≤ 1 * (N * (w 2 * E * P * N ^ 2)) := mul_le_mul_left hE _
      _ = _ := one_mul _
  have w382481 : w (b 2) ≠ 0 := by rw [hb2]; exact hN
  have w421219 : w (b 3) ≠ 0 := by rw [w924906]; exact hN
  have w697743 : w (b 1) ≠ 0 := by rw [w936841]; exact w530810
  have w142326 : w (b 0) ≠ 0 := by rw [w367399]; exact w530810
  have h12 : w (v132842 D b 1 2) ≤ max (w (v132842 D b 1 3)) (w 2 * E * P * N ^ 2) :=
    w086882 w w421219 (q := b 2) (r := b 1) (Y := v132842 D b 1 3) (Z := v132842 D b 3 2)
      (by simp only [v132842]; ring) (by rw [hb2, w924906]) (by rw [w936841, w924906, w169351]; exact w504127)
  have w574193 : w (v132842 D b 0 2) ≤ max (w (v132842 D b 1 3)) (w 2 * E * P * N ^ 2) := by
    refine (w086882 w w697743 (q := b 2) (r := b 0) (Y := v132842 D b 0 1)
      (Z := v132842 D b 1 2) (A := w 2 * E * P * N ^ 2)
      (B := max (w (v132842 D b 1 3)) (w 2 * E * P * N ^ 2)) (by simp only [v132842]; ring)
      (by rw [hb2, w936841]; exact w550909)
      (by rw [w367399, w936841]; exact mul_le_mul_right h12 _)).trans ?_
    exact max_le (le_max_right _ _) le_rfl
  have w214862 : w (v132842 D b 0 3) ≤ max (w (v132842 D b 1 3)) (w 2 * E * P * N ^ 2) := by
    refine (w086882 w w697743 (q := b 3) (r := b 0) (Y := v132842 D b 0 1)
      (Z := v132842 D b 1 3) (A := w 2 * E * P * N ^ 2) (B := w (v132842 D b 1 3))
      (by simp only [v132842]; ring) (by rw [w924906, w936841]; exact w550909)
      (by rw [w367399, w936841])).trans ?_
    exact max_le (le_max_right _ _) (le_max_left _ _)
  have w254759 : w (v132842 D b 0 1) ≤ max (w (v132842 D b 1 3)) (w 2 * E * P * N ^ 2) :=
    le_max_of_le_right (w298922.trans w238992)
  have h23 : w (v132842 D b 2 3) ≤ max (w (v132842 D b 1 3)) (w 2 * E * P * N ^ 2) :=
    le_max_of_le_right (w237631.trans w238992)
  have h13 : w (v132842 D b 1 3) ≤ max (w (v132842 D b 1 3)) (w 2 * E * P * N ^ 2) := le_max_left _ _
  have hdiag : ∀ i, w (v132842 D b i i) = 0 := fun i => by simp [v132842]
  have w264725 : ∀ i j, w (v132842 D b i j) ≤ max (w (v132842 D b 1 3)) (w 2 * E * P * N ^ 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
      first
      | exact w254759 | exact h23 | exact h13 | exact w214862 | exact h12 | exact w574193
      | (rw [w169351]; first | exact w254759 | exact h23 | exact h13 | exact w214862 | exact h12 | exact w574193)
      | (rw [hdiag]; exact zero_le)
  have w438916 : P * N ^ 2 ≤ max (w (v132842 D b 1 3)) (w 2 * E * P * N ^ 2) := by
    rw [← ht]; exact Finset.sup_le fun q _ => w264725 q.1 q.2
  have w297672 : w (v132842 D b 1 3) = P * N ^ 2 := by
    refine le_antisymm (w618899 1 3) ?_
    rcases le_max_iff.mp w438916 with h | h
    · exact h
    · exact absurd (w940100.trans_le h) (lt_irrefl _)
  have w776349 : w (v132842 D b 1 2) ≤ max (w 2 * E * P * N ^ 2) (w (v132842 D b 0 2)) :=
    w086882 w w142326 (q := b 2) (r := b 1) (Y := v132842 D b 1 0) (Z := v132842 D b 0 2)
      (by simp only [v132842]; ring) (by rw [hb2, w367399, w169351]; exact w550909) (by rw [w936841, w367399])
  have w909425 : w (v132842 D b 1 3) ≤ max (max (w 2 * E * P * N ^ 2) (w (v132842 D b 0 2)))
      (w 2 * E * P * N ^ 2) :=
    w086882 w w382481 (q := b 3) (r := b 1) (Y := v132842 D b 1 2) (Z := v132842 D b 2 3)
      (by simp only [v132842]; ring) (by rw [w924906, hb2]; exact mul_le_mul_right w776349 _)
      (by rw [w936841, hb2]; exact w504127)
  have w747384 : w (v132842 D b 0 2) = P * N ^ 2 := by
    refine le_antisymm (w618899 0 2) ?_
    have hT : P * N ^ 2 ≤ max (w (v132842 D b 0 2)) (w 2 * E * P * N ^ 2) := by
      rw [← w297672]
      exact w909425.trans (max_le (max_le (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
    rcases le_max_iff.mp hT with h | h
    · exact h
    · exact absurd (w940100.trans_le h) (lt_irrefl _)
  have hmid : v132842 D b 1 3 * m768693 D δ b 3 = v132842 D b 1 0 * m768693 D δ b 0 + v132842 D b 1 2 * m768693 D δ b 2 := by
    simp only [v132842, m768693, v015178, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  have w722614 : w (m768693 D δ b 3) ≤ w 2 * E * P * N ^ 3 := by
    have hq : w (v132842 D b 1 0) * w (m768693 D δ b 0) ≤ w (v132842 D b 1 3) * (w 2 * E * P * N ^ 3) := by
      rw [w169351, w297672]
      calc w (v132842 D b 0 1) * w (m768693 D δ b 0) ≤ w 2 * E ^ 2 * P * N ^ 2 * (P * N ^ 3) :=
            mul_le_mul' w298922 (w968160 0)
        _ = P * N ^ 2 * (w 2 * E * P * N ^ 3) * E := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ P * N ^ 2 * (w 2 * E * P * N ^ 3) * 1 := mul_le_mul_right hE _
        _ = _ := mul_one _
    have hr : w (v132842 D b 1 2) * w (m768693 D δ b 2) ≤ w (v132842 D b 1 3) * (w 2 * E * P * N ^ 3) := by
      rw [w297672]; exact mul_le_mul' (w618899 1 2) w226290
    have := w086882 w (by rw [w297672]; exact w404670) hmid hq hr
    rwa [max_self] at this
  have hkmi : m768693 D δ (w021641 1 b) 2 = -m768693 D δ b 3 := by
    simp only [m768693, v015178, w021641, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  have w947663 : v641011 (w021641 1 b) = -v641011 b := by
    simp only [v641011]
    show b 1 ^ 8 - b 0 ^ 8 = -(b 0 ^ 8 - b 1 ^ 8)
    ring
  have w347413 : v132842 D (w021641 1 b) 1 3 = v132842 D b 0 2 := by simp only [v132842]; rfl
  have w750992 : v132842 D (w021641 1 b) 0 1 = v132842 D b 1 0 := by simp only [v132842]; rfl
  have hA := w281948 D w δ b hN hE hb2 w924906 w367399.le w226290 hbe w297672
  have hB := w281948 D w δ (w021641 1 b) hN hE (w924906 : w (w021641 1 b 2) = N)
    (hb2 : w (w021641 1 b 3) = N) (w936841.le : w (w021641 1 b 0) ≤ E * N)
    (by rw [hkmi, Valuation.map_neg]; exact w722614) (by rw [w947663, Valuation.map_neg]; exact hbe)
    (by rw [w347413]; exact w747384)
  rw [w750992, w169351] at hB
  have hd : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have w376869 := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      show (8 - 1 : ℕ) = 7 from rfl] at w376869
    have w702333 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ w702333
    linear_combination w376869
  have w759487 : b 2 ^ 8 * b 0 * b 1 * v132842 D b 2 3 =
      b 0 ^ 8 * b 2 * b 3 * v132842 D b 0 1 + v641011 b * b 0 * b 2 * v132842 D b 1 3 := by
    simp only [v641011, v132842]
    linear_combination (b 0 * b 1 * b 2 * b 3) * hd - (b 0 * b 1 * b 2 * D (b 3)) * hs.eq
  have hz : w (v132842 D b 2 3) ≤ max (w (v132842 D b 0 1)) (w 2 * w 2 * E ^ 2 * P * N ^ 2) := by
    have hpz : w (b 2 ^ 8 * b 0 * b 1) ≠ 0 := by
      simp only [map_mul, map_pow]
      rw [hb2, w367399, w936841]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hN) w530810) w530810
    refine w086882 w hpz w759487 ?_ ?_
    · simp only [map_mul, map_pow]
      rw [w367399, w936841, hb2, w924906]
      refine mul_le_mul_left ?_ _
      calc (E * N) ^ 8 * N * N = N ^ 8 * (E * N) * (E * N) * E ^ 6 := by
            simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 8 * (E * N) * (E * N) * 1 := mul_le_mul_right (pow_le_one' hE 6) _
        _ = _ := mul_one _
    · simp only [map_mul, map_pow]
      rw [w367399, hb2, w936841, w297672]
      calc w (v641011 b) * (E * N) * N * (P * N ^ 2) ≤
            w 2 * w 2 * E ^ 8 * N ^ 8 * (E * N) * N * (P * N ^ 2) :=
            mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hbe _) _) _
        _ = N ^ 8 * (E * N) * (E * N) * (w 2 * w 2 * E ^ 2 * P * N ^ 2) * E ^ 5 := by
            simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 8 * (E * N) * (E * N) * (w 2 * w 2 * E ^ 2 * P * N ^ 2) * 1 :=
            mul_le_mul_right (pow_le_one' hE 5) _
        _ = _ := mul_one _
  have w512847 : w (v132842 D b 2 3) * P * N ^ 11 ≤
      max (w (v132842 D b 0 1) * P * N ^ 11) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) := by
    refine (mul_le_mul_left (mul_le_mul_left hz _) _).trans (le_of_eq ?_)
    rw [w121355, w121355]
    congr 1
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hdist : ∀ x y z : Γ, max (max x y) z = max (max x z) (max y z) := fun x y z =>
    le_antisymm
      (max_le (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _)))
        (le_max_of_le_left (le_max_right _ _)))
      (max_le (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _))
        (max_le (le_max_of_le_left (le_max_right _ _)) (le_max_right _ _)))
  rw [hdist, hA, hB, max_self]
  apply le_antisymm
  · exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _)
  · exact max_le (max_le (le_max_left _ _) w512847) (le_max_right _ _)

theorem w966062 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {Z : Γ}
    (hx : w x ≤ Z) (hy : w y ≤ Z) : w (x + y) ≤ Z :=
  (Valuation.map_add w x y).trans (max_le hx hy)

theorem w292474 {F : Type} [Field F] (w : Valuation F Γ) {x c : F} {B : Γ}
    (hc : w c ≤ B) (he : w (x * (x + 2 * c)) ≤ w 4 * B ^ 2) : w x ≤ w 2 * B := by
  by_contra h
  rw [not_le] at h
  have w957186 : w (2 * c) < w x := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul' le_rfl hc) h
  have hy : w (x + 2 * c) = w x := Valuation.map_add_eq_of_lt_left w w957186
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  rw [map_mul, hy, h4, ← mul_pow, ← sq] at he
  exact absurd he (not_le.mpr (pow_lt_pow_left₀ h zero_le (by norm_num)))

theorem w792471 {A N Y : Γ} (n : ℕ) (hA : A ≠ 0) (h : N ≤ Y * A ^ n) :
    A * (N / A ^ (n + 1)) ≤ Y := by
  have hp : (0 : Γ) < A ^ (n + 1) := pow_pos (zero_lt_iff.mpr hA) _
  rw [← mul_div_assoc, div_le_iff₀ hp, pow_succ, mul_comm A N, ← mul_assoc]
  exact mul_le_mul' h le_rfl

theorem w592104 {x y c : Γ} (hc : c ≠ 0) (h : c * x ≤ c * y) : x ≤ y := by
  have := mul_le_mul' (le_refl c⁻¹) h
  rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, one_mul] at this

theorem w036636 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (w055743 : b 0 ≠ 0) (h : e721402 w b < 1) : w (b 0) < n746359 w b ∧ w (b 1) < n746359 w b := by
  have hle : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hn : n746359 w b ≠ 0 := w771239 w b w055743
  constructor
  · refine lt_of_le_of_ne (hle 0) fun e => ?_
    have : e721402 w b = 1 := by
      unfold e721402; rw [max_eq_left ((hle 1).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)
  · refine lt_of_le_of_ne (hle 1) fun e => ?_
    have : e721402 w b = 1 := by
      unfold e721402; rw [max_eq_right ((hle 0).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)

theorem w898596 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (h2 : w 2 < 1) (hap : v090508 2 w δ) (hs : w897359 D b)
    (hpn : w153357 D w b < e721402 w b * f670928 D w b) (hmn : w544947 D w δ b 2 ≤ w 2 * e721402 w b * f670928 D w b)
    (hnb : o097893 w b ≤ w 4 * e721402 w b ^ 8) (hb2 : w (b 2) = n746359 w b) (w924906 : w (b 3) = n746359 w b) :
    w (m768693 D δ b 3) ≤ w 2 * e721402 w b * f670928 D w b * n746359 w b ^ 3 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hA : n746359 w b ≠ 0 := w771239 w b (hs.ne 0)
  have hp : ∀ n : ℕ, (0 : Γ) < n746359 w b ^ n := fun n => pow_pos (zero_lt_iff.mpr hA) n
  have hle : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have w284416 := w328434 w b
  have w739633 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have hbe : w (v641011 b) ≤ w 4 * n746359 w b ^ 8 := by
    have h := hnb
    unfold o097893 at h
    refine ((div_le_iff₀ (hp 8)).mp h).trans (mul_le_mul' ?_ le_rfl)
    exact mul_le_of_le_one_right' (pow_le_one' w284416 8)
  have w618899 : w (v132842 D b 0 1) ≤ e721402 w b * f670928 D w b * n746359 w b ^ 2 := by
    have h := hpn.le
    unfold w153357 at h
    exact (div_le_iff₀ (hp 2)).mp h
  have w304552 : w (m768693 D δ b 2) ≤ w 2 * e721402 w b * f670928 D w b * n746359 w b ^ 3 := by
    have h := hmn
    unfold w544947 at h
    exact (div_le_iff₀ (hp 3)).mp h
  have hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    norm_num at h
    linear_combination h / 8
  have w759487 : b 2 ^ 7 * m768693 D δ b 3 = b 3 ^ 7 * m768693 D δ b 2 -
      4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) *
        v132842 D b 0 1 := by
    simp only [m768693, v015178, Matrix.det_fin_three, v132842, Fin.succAbove, Matrix.of_apply,
      Function.comp_apply]
    simp
    linear_combination (4 * (δ (b 0) * D (b 1) - δ (b 1) * D (b 0))) * hs.eq +
      (4 * (b 0 * δ (b 1) - b 1 * δ (b 0))) * hD
  have hI := (hR K F w δ h2 hap).1 b hs.eq
  have hB : ∀ i, w (b i ^ 4) ≤ n746359 w b ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 4
  have w166571 : w 4 * n746359 w b ^ 8 = w 4 * (n746359 w b ^ 4) ^ 2 := by rw [← pow_mul]
  have e1 : w (b 0 ^ 4 - b 1 ^ 4) ≤ w 2 * n746359 w b ^ 4 := by
    refine w292474 w (hB 1) ?_
    have e : (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 1 ^ 4 + 2 * b 1 ^ 4) = v641011 b := by
      unfold v641011; ring
    rw [e, ← w166571]; exact hbe
  have e2 : w (b 3 ^ 4 - b 2 ^ 4) ≤ w 2 * n746359 w b ^ 4 := by
    refine w292474 w (hB 2) ?_
    have e : (b 3 ^ 4 - b 2 ^ 4) * (b 3 ^ 4 - b 2 ^ 4 + 2 * b 2 ^ 4) = -v641011 b := by
      unfold v641011; linear_combination hs.eq
    rw [e, Valuation.map_neg, ← w166571]; exact hbe
  have w122819 : w (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ w 2 * n746359 w b ^ 4 := by
    have e : b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 =
        (b 0 ^ 4 - b 1 ^ 4) + (b 3 ^ 4 - b 2 ^ 4) := by ring
    rw [e]; exact w966062 w e1 e2
  have hsq : w ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * n746359 w b ^ 8 := by
    rw [map_div₀, map_pow, div_le_iff₀ (zero_lt_iff.mpr w739633)]
    calc _ ≤ (w 2 * n746359 w b ^ 4) ^ 2 := pow_le_pow_left' w122819 2
      _ = w 2 * n746359 w b ^ 8 * w 2 := by
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have w251704 : w (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ≤ w 2 * n746359 w b ^ 8 := by
    rw [← add_sub_cancel_right (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) -
      b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2))) ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2)]
    exact (Valuation.map_sub w _ _).trans (max_le hI hsq)
  have w483523 : w (b 2 ^ 7) = n746359 w b ^ 7 := by rw [map_pow, hb2]
  apply w592104 (pow_ne_zero 7 hA)
  rw [← w483523, ← map_mul, w759487]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_pow, w924906, w483523]
    exact mul_le_mul' le_rfl w304552
  · rw [map_mul, w483523]
    calc _ ≤ w 2 * n746359 w b ^ 8 * (e721402 w b * f670928 D w b * n746359 w b ^ 2) := mul_le_mul' w251704 w618899
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem w202163 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (w088828 : ∀ g, w875373 (w g) = 0) (hs : w897359 D b)
    (hem : e721402 w b < 1) (hpn : w153357 D w b < e721402 w b * f670928 D w b)
    (hmn : w544947 D w δ b 2 ≤ w 2 * e721402 w b * f670928 D w b) (hjm : w874362 D w δ b ≤ f670928 D w b)
    (hnn : o153732 D w b ≤ w 2 * e721402 w b ^ 2 * f670928 D w b) (hnb : o097893 w b ≤ w 4 * e721402 w b ^ 8)
    (hb2 : w (b 2) = n746359 w b) (w924906 : w (b 3) = n746359 w b) (w845670 : w262278 D w δ b)
    (k : Fin 4) (hk : k = 2 ∨ k = 3) (c : Fin 3) (hc : w (w021641 k b (Fin.castSucc c)) = n746359 w b) :
    n746359 w b * w (w125853 D δ (w021641 k b) c) ≤
      max (o153732 D w b * f670928 D w b) (w 4 * (e721402 w b * f670928 D w b) ^ 2) := by
  have hA : n746359 w b ≠ 0 := w771239 w b (hs.ne 0)
  have hp : ∀ n : ℕ, (0 : Γ) < n746359 w b ^ n := fun n => pow_pos (zero_lt_iff.mpr hA) n
  have hle : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have w078760 := w898596 hR D w δ b h2 hap hs hpn hmn hnb hb2 w924906
  have w304552 : w (m768693 D δ b 2) ≤ w 2 * e721402 w b * f670928 D w b * n746359 w b ^ 3 := by
    have h := hmn
    unfold w544947 at h
    exact (div_le_iff₀ (hp 3)).mp h
  have hpe : ∀ i j, w (v132842 D b i j) ≤ f670928 D w b * n746359 w b ^ 2 := fun i j => by
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
      (Finset.mem_univ (i, j))
    refine h.trans (le_of_eq ?_)
    unfold f670928
    exact (div_mul_cancel₀ _ (pow_ne_zero 2 hA)).symm
  have w020070 : w (v132842 D b 0 1) ≤ o153732 D w b * n746359 w b ^ 2 := by
    unfold o153732
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hA)]
    exact le_max_left _ _
  have w159595 : w (v132842 D b 1 0) ≤ o153732 D w b * n746359 w b ^ 2 := by
    have e : v132842 D b 1 0 = -v132842 D b 0 1 := by unfold v132842; ring
    rw [e, Valuation.map_neg]; exact w020070
  have w857782 : ∀ x : F, w x ≤ w 2 * e721402 w b * f670928 D w b * n746359 w b ^ 3 →
      w (x ^ 2) ≤ max (o153732 D w b * f670928 D w b) (w 4 * (e721402 w b * f670928 D w b) ^ 2) * n746359 w b ^ 6 := by
    intro x hx
    rw [map_pow]
    calc w x ^ 2 ≤ (w 2 * e721402 w b * f670928 D w b * n746359 w b ^ 3) ^ 2 := pow_le_pow_left' hx 2
      _ = w 4 * (e721402 w b * f670928 D w b) ^ 2 * n746359 w b ^ 6 := by
        rw [h4]; simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl
  have w944431 : ∀ u v p q : F, w u ≤ n746359 w b → w v ≤ n746359 w b → w p ≤ f670928 D w b * n746359 w b ^ 2 →
      w q ≤ o153732 D w b * n746359 w b ^ 2 → w (u * v * p * q) ≤
        max (o153732 D w b * f670928 D w b) (w 4 * (e721402 w b * f670928 D w b) ^ 2) * n746359 w b ^ 6 := by
    intro u v p q hu w573381 hp' hq
    rw [map_mul, map_mul, map_mul]
    calc _ ≤ n746359 w b * n746359 w b * (f670928 D w b * n746359 w b ^ 2) * (o153732 D w b * n746359 w b ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' hu w573381) hp') hq
      _ = o153732 D w b * f670928 D w b * n746359 w b ^ 6 := by
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have w828013 : ∀ s u p : F, w s ≤ n746359 w b ^ 8 → w u ≤ n746359 w b → w p ≤ f670928 D w b * n746359 w b ^ 2 →
      w (s * u * p) ≤ f670928 D w b * n746359 w b ^ 11 := by
    intro s u p hs' hu hp'
    rw [map_mul, map_mul]
    calc _ ≤ n746359 w b ^ 8 * n746359 w b * (f670928 D w b * n746359 w b ^ 2) :=
          mul_le_mul' (mul_le_mul' hs' hu) hp'
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have w331214 : ∀ i, w (b i ^ 8) ≤ n746359 w b ^ 8 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 8
  have w714929 : ∀ i j, w (b i ^ 8 - b j ^ 8) ≤ n746359 w b ^ 8 := fun i j =>
    (Valuation.map_sub w _ _).trans (max_le (w331214 i) (w331214 j))
  have hB : ∀ (x q t : F) (i : Fin 4), w (b i) = n746359 w b → w (x ^ 2) ≤
      max (o153732 D w b * f670928 D w b) (w 4 * (e721402 w b * f670928 D w b) ^ 2) * n746359 w b ^ 6 →
      w q ≤ o153732 D w b * n746359 w b ^ 2 → w t ≤ f670928 D w b * n746359 w b ^ 11 →
      w (b i ^ 7 * x ^ 2 + q * t) ≤
        max (o153732 D w b * f670928 D w b) (w 4 * (e721402 w b * f670928 D w b) ^ 2) * n746359 w b ^ 13 := by
    intro x q t i hi hx hq ht
    refine w966062 w ?_ ?_
    · rw [map_mul, map_pow, hi]
      calc _ ≤ n746359 w b ^ 7 * (max (o153732 D w b * f670928 D w b) (w 4 * (e721402 w b * f670928 D w b) ^ 2) *
            n746359 w b ^ 6) := mul_le_mul' le_rfl hx
        _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul]
      calc _ ≤ o153732 D w b * n746359 w b ^ 2 * (f670928 D w b * n746359 w b ^ 11) := mul_le_mul' hq ht
        _ = o153732 D w b * f670928 D w b * n746359 w b ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
        _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  obtain ⟨w702372, l1⟩ := w036636 w b (hs.ne 0) hem
  have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) c
  rcases hk with rfl | rfl <;> rcases hc3 with rfl | rfl | rfl
  · have e : w125853 D δ (w021641 2 b) 0 =
        (m768693 D δ b 2 ^ 2 + b 3 * b 0 * v132842 D b 3 1 * v132842 D b 0 1) / b 2 ^ 7 := by
      simp only [w125853, w021641, w023256, w104755, m768693, v015178, v132842, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, hb2]
    exact w792471 6 hA (w966062 w (w857782 _ w304552)
      (w944431 _ _ _ _ (hle 3) (hle 0) (hpe 3 1) w020070))
  · have e : w125853 D δ (w021641 2 b) 1 =
        (b 2 ^ 7 * m768693 D δ b 3 ^ 2 + v132842 D b 0 1 * (b 3 ^ 8 * b 1 * v132842 D b 2 0 +
          (b 2 ^ 8 - b 0 ^ 8) * b 2 * v132842 D b 0 1)) / b 3 ^ 14 := by
      simp only [w125853, w021641, w023256, w409785, v641011, m768693, v015178, v132842, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, w924906]
    exact w792471 13 hA (hB _ _ _ 2 hb2 (w857782 _ w078760) w020070
      (w966062 w (w828013 _ _ _ (w331214 3) (hle 1) (hpe 2 0))
        (w828013 _ _ _ (w714929 2 0) (hle 2) (hpe 0 1))))
  · exfalso
    have h := hc
    simp [w021641, w023256] at h
    exact absurd h (ne_of_lt w702372)
  · have e : w125853 D δ (w021641 3 b) 0 =
        (m768693 D δ b 3 ^ 2 + b 2 * b 1 * v132842 D b 2 0 * v132842 D b 1 0) / b 3 ^ 7 := by
      simp only [w125853, w021641, w104755, m768693, v015178, v132842, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, w924906]
    exact w792471 6 hA (w966062 w (w857782 _ w078760)
      (w944431 _ _ _ _ (hle 2) (hle 1) (hpe 2 0) w159595))
  · have e : w125853 D δ (w021641 3 b) 1 =
        (b 3 ^ 7 * m768693 D δ b 2 ^ 2 + v132842 D b 1 0 * (b 2 ^ 8 * b 0 * v132842 D b 3 1 +
          (b 3 ^ 8 - b 1 ^ 8) * b 3 * v132842 D b 1 0)) / b 2 ^ 14 := by
      simp only [w125853, w021641, w409785, v641011, m768693, v015178, v132842, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, hb2]
    exact w792471 13 hA (hB _ _ _ 3 w924906 (w857782 _ w304552) w159595
      (w966062 w (w828013 _ _ _ (w331214 2) (hle 0) (hpe 3 1))
        (w828013 _ _ _ (w714929 3 1) (hle 3) (hpe 1 0))))
  · exfalso
    have h := hc
    simp [w021641] at h
    exact absurd h (ne_of_lt l1)

def w826740 : Equiv.Perm (Fin 4) := ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩

def w356162 : Equiv.Perm (Fin 4) := ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩

theorem w403744 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (k : Fin 4) : n746359 w (w021641 k b) = n746359 w b := by
  fin_cases k
  · rfl
  · show n746359 w (w021641 1 b) = n746359 w b
    have e : w021641 1 b = fun i => b (w826740 i) := by funext i; fin_cases i <;> rfl
    rw [e]; exact w562941 w826740 (fun i => w (b i))
  · show n746359 w (w023256 b) = n746359 w b
    exact w960109 w b
  · show n746359 w (w021641 3 b) = n746359 w b
    have e : w021641 3 b = fun i => b (w356162 i) := by funext i; fin_cases i <;> rfl
    rw [e]; exact w562941 w356162 (fun i => w (b i))

theorem w209866 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) : w125853 D δ b 0 = w104755 D δ b :=
  rfl

theorem w655590 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    w125853 D δ b 1 = w409785 D δ ![b 0, b 2, b 1, b 3] :=
  rfl

theorem w519879 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) : w125853 D δ b 2 = w409785 D δ b :=
  rfl

theorem w004640 : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide

theorem w940755 {x y : Γ} (h : x < y) : x ^ 8 < y ^ 8 := by
  exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem w742779 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    ∃ c : Fin 3, w (b (Fin.castSucc c)) = n746359 w b ∧
      w743370 D w δ b = n746359 w b * w (w125853 D δ b c) := by
  have hle : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  by_cases h0 : w (b 0) = n746359 w b
  · exact ⟨0, h0, by rw [w743370, if_pos h0]; rfl⟩
  by_cases h2 : w (b 2) = n746359 w b
  · exact ⟨2, h2, by rw [w743370, if_neg h0, if_pos h2]; rfl⟩
  refine ⟨1, ?_, by rw [w743370, if_neg h0, if_neg h2]; rfl⟩
  show w (b 1) = n746359 w b
  by_contra h1
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (b i))
  have w702372 := lt_of_le_of_ne (hle 0) h0
  have l1 := lt_of_le_of_ne (hle 1) h1
  have w079641 := lt_of_le_of_ne (hle 2) h2
  have h3 : w (b 3) = n746359 w b := by
    fin_cases i
    · exact absurd hi.symm h0
    · exact absurd hi.symm h1
    · exact absurd hi.symm h2
    · exact hi.symm
  have e : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by rw [← hb]; ring
  have hlt : ∀ j, w (b j) < n746359 w b → w (b j ^ 8) < n746359 w b ^ 8 := fun j hj => by
    rw [map_pow]; exact w940755 hj
  have : w (b 3 ^ 8) < n746359 w b ^ 8 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt
      (Valuation.map_add _ _ _) (max_lt (hlt 1 l1) (hlt 2 w079641))) (hlt 0 w702372))
  rw [map_pow, h3] at this
  exact lt_irrefl _ this

theorem w776971 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (b : Fin 4 → F) (i : Fin 4)
    (hb : ∀ j, b j ≠ 0) (h : S.w d (b i) = n746359 (S.w d) b) : S.w579066 (b i) = n746359 S.w579066 b := by
  have hA : w875373 (n746359 S.w579066 b) = 0 := w764591 _ fun j _ => S.w342915 _
  have n1 : S.w579066 (b i) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hb i)
  have w570428 : n746359 S.w579066 b ≠ 0 := w771239 S.w579066 b (hb 0)
  refine w214285 n1 w570428 ?_ (by rw [S.w342915, hA])
  rw [← S.size d, h]; exact (w031903 (w171405 S d) b).2

theorem w534647 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (w055743 : b 0 ≠ 0) (h : e721402 w b < 1) : w (b 0) < n746359 w b ∧ w (b 1) < n746359 w b := by
  have hle : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hn : n746359 w b ≠ 0 := w771239 w b w055743
  constructor
  · refine lt_of_le_of_ne (hle 0) fun e => ?_
    have : e721402 w b = 1 := by
      unfold e721402; rw [max_eq_left ((hle 1).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)
  · refine lt_of_le_of_ne (hle 1) fun e => ?_
    have : e721402 w b = 1 := by
      unfold e721402; rw [max_eq_right ((hle 0).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)

theorem w518123 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h0x : w875373 x = 0) (w285138 : w875373 y = 0)
    (h : w553964 x ≤ w553964 y) : x ≤ y := by
  rcases lt_or_eq_of_le h with h | h
  · exact (w982526 hy h).le
  · exact (w214285 hx hy h (h0x.trans w285138.symm)).le

theorem w186725 {A B E C : Γ} (h : max A E = max B E) (hc : E ≤ C) :
    max A C = max B C :=
  calc max A C = max (max A E) C := by rw [max_assoc, max_eq_right hc]
    _ = max (max B E) C := by rw [h]
    _ = max B C := by rw [max_assoc, max_eq_right hc]

theorem w409028 (f : Fin 4 → Γ) {Y E : Γ} (h : ∀ k, max (f k) E = max Y E) :
    max (Finset.univ.sup f) E = max Y E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    rw [← h k]; exact le_max_left _ _
  · rw [← h 0]; exact max_le_max (Finset.le_sup (Finset.mem_univ 0)) le_rfl

theorem w307108 (f : Fin 4 → Γ) {Y E : Γ} (h : max (max (f 0) (f 1)) E = max Y E)
    (h2 : f 2 ≤ max Y E) (h3 : f 3 ≤ max Y E) : max (Finset.univ.sup f) E = max Y E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    fin_cases k
    · rw [← h]; exact le_max_of_le_left (le_max_left _ _)
    · rw [← h]; exact le_max_of_le_left (le_max_right _ _)
    · exact h2
    · exact h3
  · rw [← h]
    exact max_le_max (max_le (Finset.le_sup (Finset.mem_univ 0))
      (Finset.le_sup (Finset.mem_univ 1))) le_rfl

theorem w407173 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir)
    (b : Fin 4 → F) (X : Γ) (w718680 : w897359 D b) (hX : w875373 X = 0) (w966046 : X ≠ 0)
    (w663348 : w211410 D (S.w d) (S.δ d) b ≤ X ^ 2) (w333658 : w211410 D (S.w d) (S.δ d) b ≠ 0)
    (w039105 : w553964 (w211410 D (S.w d) (S.δ d) b) =
      w553964 ((S.w d 2 * (e721402 (S.w d) b * f670928 D (S.w d) b) ^ 2) ^ 2))
    (w869464 : (e721402 S.w579066 b = 1 ∧ w022940 D S.w579066 (S.δ d) b) ∨
      (e721402 S.w579066 b < 1 ∧ w153357 D S.w579066 b < e721402 S.w579066 b * f670928 D S.w579066 b ∧
        w544947 D S.w579066 (S.δ d) b 2 ≤ e721402 S.w579066 b * f670928 D S.w579066 b)) :
    w553964 (max (w130820 D (S.w d) (S.δ d) b) (S.w579066 2 * X)) =
      w553964 (max (o153732 D (S.w d) b * f670928 D (S.w d) b) (S.w579066 2 * X)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨w185276, w712088⟩ := w659055 S d b w718680 w039105
  have w145475 : ∀ k : Fin 4,
      w021641 k b 0 ^ 8 + w021641 k b 3 ^ 8 = w021641 k b 1 ^ 8 + w021641 k b 2 ^ 8 := by
    intro k; have e := w718680.eq
    fin_cases k
    · exact e
    · show b 1 ^ 8 + b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8; exact e.symm
    · show b 2 ^ 8 + b 1 ^ 8 = b 3 ^ 8 + b 0 ^ 8; linear_combination (-1 : F) * e
    · show b 3 ^ 8 + b 0 ^ 8 = b 2 ^ 8 + b 1 ^ 8; linear_combination e
  have w895601 : ∀ k j, w021641 k b j ≠ 0 := by
    intro k j
    fin_cases k <;> fin_cases j <;>
      first | exact w718680.ne 0 | exact w718680.ne 1 | exact w718680.ne 2 | exact w718680.ne 3
  choose c w144612 hcf using fun k => w742779 D (S.w d) (S.δ d) (w021641 k b) (w145475 k)
  have w986022 : ∀ k, S.w579066 (w021641 k b (Fin.castSucc (c k))) = n746359 S.w579066 (w021641 k b) := fun k =>
    w776971 S d (w021641 k b) _ (w895601 k) (w144612 k)
  have sV : w249114 (w130820 D (S.w d) (S.δ d) b) (Finset.univ.sup fun k =>
      n746359 S.w579066 (w021641 k b) * S.w579066 (w125853 D (S.δ d) (w021641 k b) (c k))) := by
    unfold w130820
    refine w249114.v479243 _ fun k _ => ?_
    rw [hcf k]
    exact (w031903 (w171405 S d) _).mul (w171405 S d _)
  have hp : v132842 D b 0 1 ≠ 0 := w718680.w727026 0 1 (by decide)
  have w432098 : S.w579066 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have w993342 := w982234 S.w579066 b (w718680.ne 0)
  have w932848 := w273918 D S.w579066 b (w718680.ne 0) hp
  obtain ⟨w669257, w221876⟩ : ∃ w669257, w669257 = S.w579066 2 * (e721402 S.w579066 b * f670928 D S.w579066 b) ^ 2 := ⟨_, rfl⟩
  have w940028 : w669257 ≠ 0 := w221876 ▸ mul_ne_zero w432098 (pow_ne_zero _ (mul_ne_zero w993342 w932848))
  have hA : w875373 (n746359 S.w579066 b) = 0 := w764591 _ fun i _ => S.w342915 _
  have w364605 : w875373 (f670928 D S.w579066 b) = 0 :=
    w682092 (w764591 _ fun i _ => S.w342915 _) (w300184 hA 2)
  have w995944 : w875373 (e721402 S.w579066 b) = 0 := w682092 (w766770 (S.w342915 _) (S.w342915 _)) hA
  have w830212 : w875373 w669257 = 0 := w221876 ▸ w750607 (S.w342915 _)
    (w300184 (w750607 w995944 w364605) 2)
  have w980156 : w249114 (S.w d 2 * (e721402 (S.w d) b * f670928 D (S.w d) b) ^ 2) w669257 := by
    rw [w221876, w263880 S d]
    exact (w249114.v419109 _).mul (((w944429 (w171405 S d) b).mul (w515370 D (w171405 S d) b)).pow 2)
  have l1 : w553964 (w669257 ^ 2) ≤ w553964 (X ^ 2) := by
    rw [← (w980156.pow 2).2, ← w039105]; exact w599189 w333658 w663348
  have w079641 : w553964 w669257 ≤ w553964 X := by
    rw [sq, sq, w309752 w940028 w940028, w309752 w966046 w966046] at l1; linarith
  have w365658 : w669257 ≤ X := w518123 w940028 w966046 w830212 hX w079641
  have w669738 : S.w579066 4 * (e721402 S.w579066 b * f670928 D S.w579066 b) ^ 2 ≤ S.w579066 2 * X := by
    have w033666 : S.w579066 4 = S.w579066 2 * S.w579066 2 := by rw [← map_mul]; norm_num
    rw [w033666, mul_assoc, ← w221876]
    exact mul_le_mul' le_rfl w365658
  have hV : max (Finset.univ.sup fun k =>
      n746359 S.w579066 (w021641 k b) * S.w579066 (w125853 D (S.δ d) (w021641 k b) (c k)))
        (S.w579066 4 * (e721402 S.w579066 b * f670928 D S.w579066 b) ^ 2) =
      max (o153732 D S.w579066 b * f670928 D S.w579066 b) (S.w579066 4 * (e721402 S.w579066 b * f670928 D S.w579066 b) ^ 2) := by
    rcases w869464 with ⟨w284416, w062432⟩ | ⟨hem, hpn, hmn⟩
    ·
      have hr := w062432
      rw [w022940, if_neg (by rw [w284416]; exact lt_irrefl 1)] at hr
      obtain ⟨w868604, hnb, hnn, -⟩ := hr
      obtain ⟨w521818, w372937, -, hunit⟩ := w692144 D S.w579066 (S.δ d) b w718680 w712088
      have hu := hunit w284416 w868604 hnb
      rw [w284416, one_pow, mul_one] at w521818 w372937
      have hD := w792414 hR D S.w579066 (S.δ d) b S.small w185276 S.w342915 w718680 (hu 2) (hu 3) w712088
      rw [w284416, mul_one] at hD
      have hE := w436567 hR D S.w579066 (S.δ d) b S.small w185276 S.w342915 w718680 hu w712088
      have hF := w526828 D S.w579066 (S.δ d) b w718680 hu hnn
      have hm : max (w544947 D S.w579066 (S.δ d) b 0) (w544947 D S.w579066 (S.δ d) b 2) ≤
          S.w579066 2 * f670928 D S.w579066 b := max_le hE hD
      have hjm : w874362 D S.w579066 (S.δ d) b ≤ S.w579066 2 * f670928 D S.w579066 b := by
        unfold w874362
        refine Finset.sup_le fun k _ => ?_
        fin_cases k
        · exact hE
        · exact hF.1.trans hm
        · exact hD
        · exact hF.2.trans hm
      have hg : w123163 D S.w579066 (S.δ d) b := ⟨w718680, hu, w372937, w521818, hjm⟩
      rw [w284416, one_mul]
      refine w409028 _ fun k => ?_
      obtain ⟨hg', -, w358315, hnn'⟩ := w193892 D S.w579066 (S.δ d) b hg k
      have hG := w227757 D S.w579066 (S.δ d) (w021641 k b) S.small hg'
      have hH := w536623 D S.w579066 (S.δ d) (w021641 k b) S.small hg'
      rw [w358315, hnn'] at hG hH
      rcases w004640 (c k) with h | h | h <;> rw [h]
      · rw [w209866]; exact hG
      · rw [w655590]; exact hH.2
      · rw [w519879]; exact hH.1
    ·
      obtain ⟨w521818, w372937, h23, -⟩ := w692144 D S.w579066 (S.δ d) b w718680 w712088
      obtain ⟨hb2, w924906⟩ := h23 hem
      have w818222 := w792414 hR D S.w579066 (S.δ d) b S.small w185276 S.w342915 w718680 hb2 w924906 w712088
      have hjm := w974026 hR D S.w579066 (S.δ d) b S.small w185276 S.w342915 w718680 hem hpn hmn w712088
      have hK := w373294 hR D S.w579066 (S.δ d) b S.small w185276 S.w342915 w718680 hem hpn w818222 hjm
        w521818 w372937 hb2 w924906 w712088
      obtain ⟨w702372, l1⟩ := w534647 S.w579066 b (w718680.ne 0) hem
      have hc0 : c 0 = 2 := by
        have v := w986022 0
        rcases w004640 (c 0) with h | h | h
        · rw [h] at v; exact absurd v (ne_of_lt w702372)
        · rw [h] at v; exact absurd v (ne_of_lt l1)
        · exact h
      have hc1 : c 1 = 2 := by
        have v := w986022 1
        rw [w403744] at v
        rcases w004640 (c 1) with h | h | h
        · rw [h] at v; exact absurd v (ne_of_lt l1)
        · rw [h] at v; exact absurd v (ne_of_lt w702372)
        · exact h
      have hL : ∀ k, k = 2 ∨ k = 3 →
          n746359 S.w579066 (w021641 k b) * S.w579066 (w125853 D (S.δ d) (w021641 k b) (c k)) ≤
            max (o153732 D S.w579066 b * f670928 D S.w579066 b) (S.w579066 4 * (e721402 S.w579066 b * f670928 D S.w579066 b) ^ 2) := by
        intro k hk
        have v := w986022 k
        rw [w403744] at v ⊢
        exact w202163 hR D S.w579066 (S.δ d) b S.small w185276 S.w342915 w718680 hem hpn w818222 hjm w521818
          w372937 hb2 w924906 w712088 k hk (c k) v
      refine w307108 _ ?_ (hL 2 (Or.inl rfl)) (hL 3 (Or.inr rfl))
      show max (max (n746359 S.w579066 (w021641 0 b) * S.w579066 (w125853 D (S.δ d) (w021641 0 b) (c 0)))
        (n746359 S.w579066 (w021641 1 b) * S.w579066 (w125853 D (S.δ d) (w021641 1 b) (c 1)))) _ = _
      rw [hc0, hc1, w519879, w519879, w403744,
        w403744]
      exact hK
  rw [w503359 sV,
    w503359 ((w779996 D (w171405 S d) b).mul (w515370 D (w171405 S d) b)),
    w186725 hV w669738]

theorem w063993 : w417845 := by
  intro K F _ _ _ _ _ D S a z X d q t0 hR hC hT hz hs hB h0 _ hd _ w039105
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w682118 : S.w d 2 < 1 := by rw [w263880 S d]; exact S.small
  have w742565 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) w682118 (S.ap d) hζ hs
  have w404670 := hT K F D S a z X hz hs
  have hx := ((w742565 q).2 hd).1
  refine w407173 hR S d _ X (w742565 q).1 hB.2.1 hB.1 ?_ ?_ w039105
    (w759614 hC S a z d q t0 hz hs h0 hd)
  · rw [← hx]; exact hB.2.2.2 d
  · rw [← hx]; exact (w404670.2 d).1

end w248978


theorem w656358 (hR : v667774) (hC : Choice) (hT : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a)
    (hB : v475981 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w257099 : ¬ ((∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) ∧
        w262278 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q)) ↔
      (∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) ∧
        w262278 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)))) :
    w553964 (max (v676901 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.w579066 2 * X)) =
      w553964 (max (v676901 D S.w579066 S.δ0 a (algebraMap K F z)) (S.w579066 2 * X)) := by
  exact w321398 w248978.w063993 hR hC hT S a z X hz hs hB d h0 w257099

def w556313 (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.1 = 0 then (if q.2 then ![2, 3, 0, 1] else ![0, 1, 2, 3])
  else if q.1 = 1 then (if q.2 then ![1, 3, 0, 2] else ![0, 2, 1, 3])
  else (if q.2 then ![2, 1, 0, 3] else ![0, 3, 2, 1])

def w558922 {F : Type} [Field F] (ζ : F) (q : Fin 3 × Bool) (j : Fin 4) : F :=
  if q.1 = 2 ∧ (j = 1 ∨ j = 3) then ζ else 1

theorem w854905 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (j : Fin 4) : v157470 a ζ q j = w558922 ζ q j * a (w556313 q j) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [v157470, v992182, w002935, w023256, w558922, w556313]

theorem w898415 : ∀ (q : Fin 3 × Bool) (i : Fin 4), ∃ j, w556313 q j = i := by
  decide

theorem w007279 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (pow_lt_one₀ zero_le h1 (by norm_num)).ne
  · exact h1
  · exact absurd h (one_lt_pow₀ h1 (by norm_num)).ne'

theorem w691937 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) (j : Fin 4) :
    w (v157470 a ζ q j) = w (a (w556313 q j)) := by
  have hc : w (w558922 ζ q j) = 1 := by
    unfold w558922; split_ifs
    · exact w007279 w hζ
    · exact w.map_one
  rw [w854905, w.map_mul, hc, one_mul]

theorem w722681 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) : n746359 w (v157470 a ζ q) = n746359 w a := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    rw [w691937 w a hζ]
    exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, rfl⟩ := w898415 q i
    rw [← w691937 w a hζ]
    exact Finset.le_sup (f := fun j => w (v157470 a ζ q j)) (Finset.mem_univ j)

theorem w790719 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) {ζ : F} (hD : D ζ = 0) (q : Fin 3 × Bool) (i j : Fin 4) :
    v132842 D (v157470 a ζ q) i j =
      w558922 ζ q i * w558922 ζ q j * v132842 D a (w556313 q i) (w556313 q j) := by
  have hc : ∀ k, D (w558922 ζ q k) = 0 := by
    intro k; unfold w558922; split_ifs
    · exact hD
    · exact D.map_one_eq_zero
  simp only [v132842, w854905, D.leibniz, hc, smul_eq_mul]
  ring

theorem w357909 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : f670928 D w (v157470 a ζ q) = f670928 D w a := by
  have h1 : ∀ k, w (w558922 ζ q k) = 1 := by
    intro k; unfold w558922; split_ifs
    · exact w007279 w hζ
    · exact w.map_one
  have w573381 : ∀ i j, w (v132842 D (v157470 a ζ q) i j) =
      w (v132842 D a (w556313 q i) (w556313 q j)) := by
    intro i j
    rw [w790719 D a hD, w.map_mul, w.map_mul, h1, h1, one_mul, one_mul]
  unfold f670928
  rw [w722681 w a hζ]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    rw [w573381]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (v132842 D a p.1 p.2))
      (Finset.mem_univ (w556313 q p.1, w556313 q p.2))
  · refine Finset.sup_le fun p _ => ?_
    obtain ⟨i, hi⟩ := w898415 q p.1
    obtain ⟨j, hj⟩ := w898415 q p.2
    have : w (v132842 D a p.1 p.2) = w (v132842 D (v157470 a ζ q) i j) := by rw [w573381, hi, hj]
    rw [this]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (v132842 D (v157470 a ζ q) p.1 p.2))
      (Finset.mem_univ (i, j))

theorem w082733 {F : Type} [Field F] (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1)
    (ha : ∀ i, a i ≠ 0) (q : Fin 3 × Bool) (j : Fin 4) : v157470 a ζ q j ≠ 0 := by
  rw [w854905]
  refine mul_ne_zero ?_ (ha _)
  unfold w558922; split_ifs
  · rintro rfl; norm_num at hζ
  · exact one_ne_zero

theorem w702809 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : 0 < n746359 w b :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))

theorem w105503 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : e721402 w b ≤ 1 := by
  unfold e721402
  rw [div_le_one₀ (w702809 w b hb)]
  exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))

theorem w051783 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : e721402 w b ≠ 0 := by
  unfold e721402
  refine div_ne_zero ?_ (w702809 w b hb).ne'
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb)) (le_max_left _ _))

theorem w402923 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hs : w897359 D a) : f670928 D w a ≠ 0 := by
  unfold f670928
  refine div_ne_zero ?_ (pow_ne_zero 2 (w702809 w a (hs.ne 0)).ne')
  refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr
    (hs.w727026 0 1 (by decide)))) ?_)
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2)) (Finset.mem_univ (0, 1))

theorem w140153 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) (hm : max (w (b 0)) (w (b 1)) = n746359 w b)
    (hl : w (b 0) < n746359 w b ∨ w (b 1) < n746359 w b) : o097893 w b = 1 := by
  have hn := (w702809 w b hb).ne'
  unfold o097893 v641011
  rw [div_eq_one_iff_eq (pow_ne_zero 8 hn)]
  rcases hl with hl | hl
  · have h1 : w (b 1) = n746359 w b := by
      rcases le_total (w (b 0)) (w (b 1)) with h | h
      · rwa [max_eq_right h] at hm
      · rw [max_eq_left h] at hm; exact absurd hm hl.ne
    rw [w.map_sub_eq_of_lt_right, w.map_pow, h1]
    rw [w.map_pow, w.map_pow, h1]
    exact pow_lt_pow_left₀ hl zero_le (by norm_num)
  · have h0 : w (b 0) = n746359 w b := by
      rcases le_total (w (b 0)) (w (b 1)) with h | h
      · rw [max_eq_right h] at hm; exact absurd hm hl.ne
      · rwa [max_eq_left h] at hm
    rw [w.map_sub_eq_of_lt_left, w.map_pow, h0]
    rw [w.map_pow, w.map_pow, h0]
    exact pow_lt_pow_left₀ hl zero_le (by norm_num)

theorem w592645 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (s : Bool) : w023256 (v157470 a ζ (i, !s)) = v157470 a ζ (i, s) := by
  funext j
  cases s <;> fin_cases j <;> simp [v157470, v992182, w023256]

theorem w949942 : ∀ q c : Fin 3 × Bool, q ≠ c → q ≠ (c.1, !c.2) →
    ∃ j j' : Fin 4, (j = 0 ∨ j = 1) ∧ (j' = 0 ∨ j' = 1) ∧
      w556313 q j = w556313 c j' := by
  decide

theorem w872869 : w553964 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, w627241]; rfl

theorem w924602 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hs : w897359 D a) (d : S.Dir)
    (c q : Fin 3 × Bool) (hc : e721402 S.w579066 (v157470 a ζ c) < 1)
    (hq : w022940 D (S.w d) (S.δ d) (v157470 a ζ q)) : q = c := by
  have hcd : e721402 (S.w d) (v157470 a ζ c) < 1 := w502708 S d _ hc
  by_cases h : e721402 (S.w d) (v157470 a ζ q) < 1
  · exact w088922 (S.w d) a ζ hζ hs q c h hcd
  exfalso
  unfold w022940 at hq
  rw [if_neg h] at hq
  obtain ⟨hx, hnb, -, -⟩ := hq
  by_cases e : q = (c.1, !c.2)
  · rw [e, w592645] at hx
    exact absurd hx hcd.ne
  by_cases e' : q = c
  · exact h (e' ▸ hcd)
  obtain ⟨j, j', hj0, hj'0, hj⟩ := w949942 q c e' e
  have w055743 : v157470 a ζ q 0 ≠ 0 := w082733 a hζ hs.ne q 0
  have hc0 : v157470 a ζ c 0 ≠ 0 := w082733 a hζ hs.ne c 0
  have w284416 : e721402 (S.w d) (v157470 a ζ q) = 1 :=
    le_antisymm (w105503 _ _ w055743) (not_lt.mp h)
  have hnd := (w702809 (S.w d) _ w055743).ne'
  have hm : max (S.w d (v157470 a ζ q 0)) (S.w d (v157470 a ζ q 1)) = n746359 (S.w d) (v157470 a ζ q) :=
    (div_eq_one_iff_eq hnd).mp w284416
  have w740289 : S.w579066 (v157470 a ζ c j') < n746359 S.w579066 (v157470 a ζ c) := by
    have hcc := hc
    unfold e721402 at hcc
    rw [div_lt_one₀ (w702809 _ _ hc0)] at hcc
    rcases hj'0 with rfl | rfl
    · exact lt_of_le_of_lt (le_max_left _ _) hcc
    · exact lt_of_le_of_lt (le_max_right _ _) hcc
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.w579066 (a i))
  have hk' : n746359 S.w579066 a = S.w579066 (a k) := hk
  rw [w722681 S.w579066 a hζ, hk'] at w740289
  have e1 : w553964 (n746359 (S.w d) a) = w553964 (n746359 S.w579066 a) := (w031903 (fun g => w171405 S d g) a).2
  have hlt : w553964 (S.w d (v157470 a ζ q j)) < w553964 (n746359 (S.w d) (v157470 a ζ q)) := by
    rw [S.size d, w691937 S.w579066 a hζ q j, hj, ← w691937 S.w579066 a hζ c j',
      w722681 (S.w d) a hζ q, e1, hk']
    exact w425041 ((S.w579066.ne_zero_iff).mpr (w082733 a hζ hs.ne c j')) (S.w342915 _)
      (S.w342915 _) w740289
  have hlt' : S.w d (v157470 a ζ q j) < n746359 (S.w d) (v157470 a ζ q) := w982526 hnd hlt
  have h1 := w140153 (S.w d) _ w055743 hm
    (by rcases hj0 with rfl | rfl; exacts [Or.inl hlt', Or.inr hlt'])
  exact absurd h1 hnb.ne

theorem w900986 (hC : Choice) (hT : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (d : S.Dir)
    (q : Fin 3 × Bool) (hq : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q))
    (w800715 : (e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 a) ^ 4 ≤
      w486531 D S.w579066 S.δ0 a (algebraMap K F z)) :
    ¬ w262278 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) := by
  intro w845670
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w682118 : S.w d 2 < 1 := by rw [w263880 S d]; exact S.small
  have w742565 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) w682118 (S.ap d) hζ hs
  have w868890 := ((w742565 q).2 hq).1
  obtain ⟨-, w416322⟩ := hT K F D S a z X hz hs
  obtain ⟨hxd, hlg, -⟩ := w416322 d
  have hw : ∀ g, w249114 (S.w d g) (S.w579066 g) := fun g => w171405 S d g
  have w055743 := w082733 a hζ hs.ne q 0
  have hR := ((hw 2).mul (((w944429 hw (v157470 a (algebraMap K F z) q)).mul
    (w515370 D hw (v157470 a (algebraMap K F z) q))).pow 2)).pow 2
  rw [w357909 D S.w579066 a hζ hD q] at hR
  have h2 : S.w579066 2 ≠ 0 := (S.w579066.ne_zero_iff).mpr two_ne_zero
  have hL : (e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 a) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (mul_ne_zero (w051783 S.w579066 _ w055743) (w402923 S.w579066 a hs))
  have w316332 : (S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 a) ^ 2) ^ 2 =
      (S.w579066 2 * S.w579066 2) * (e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 a) ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have l1 : w553964 (w486531 D S.w579066 S.δ0 a (algebraMap K F z)) ≤
      w553964 ((S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 a) ^ 2) ^ 2) := by
    rw [← hlg, w868890, ← hR.2]
    exact w599189 (by rw [← w868890]; exact hxd) w845670
  have w079641 := w599189 hL w800715
  rw [w316332, w309752 (mul_ne_zero h2 h2) hL, w309752 h2 h2] at l1
  have w166225 : w553964 (S.w579066 2) < 0 := by
    have := w425041 h2 (S.w342915 2) (S.w342915 1) (by rw [S.w579066.map_one]; exact S.small)
    rwa [S.w579066.map_one, w872869] at this
  linarith

theorem w806107 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : w104755 D δ ![c 0, c 2, c 1, c 3] = w104755 D δ c := by
  simp [w104755, m768693, v015178, Matrix.det_fin_three, v132842, Fin.succAbove]
  ring

theorem w166397 {F : Type} [Field F] (x0 x1 w838305 w862646 m1 w066881 H w248954 w308836 w061671 w210787 w959590 : F)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : w838305 ≠ 0) (h3 : w862646 ≠ 0)
    (w221876 : x0 ^ 7 * w061671 = x1 ^ 7 * w210787 + w838305 ^ 7 * w959590)
    (w146387 : x0 ^ 7 * w862646 * w248954 = x1 * w838305 ^ 7 * w959590 - (x0 ^ 8 - x1 ^ 8) * w210787)
    (w376242 : x0 ^ 7 * w862646 * w308836 = w838305 * x1 ^ 7 * w210787 - (x0 ^ 8 - w838305 ^ 8) * w959590)
    (hM : x1 ^ 7 * w066881 + w838305 ^ 7 * m1 = H * w061671) :
    (x0 ^ 7 * w066881 ^ 2 + w210787 * (w838305 ^ 8 * w862646 * w248954 + (x0 ^ 8 - x1 ^ 8) * x0 * w210787)) / w838305 ^ 14 -
      (x0 ^ 7 * m1 ^ 2 + w959590 * (x1 ^ 8 * w862646 * w308836 + (x0 ^ 8 - w838305 ^ 8) * x0 * w959590)) / x1 ^ 14 =
      ((H ^ 2 - (x0 ^ 8 - x1 ^ 8) * (x0 ^ 8 - w838305 ^ 8)) * w061671 * (w838305 ^ 7 * w959590 - x1 ^ 7 * w210787) +
        2 * H * (w066881 * w210787 * x1 ^ 14 - m1 * w959590 * w838305 ^ 14)) / (x1 ^ 14 * w838305 ^ 14) := by
  have e1 : m1 = (H * w061671 - x1 ^ 7 * w066881) / w838305 ^ 7 := by
    field_simp
    linear_combination hM
  have w973938 : w061671 = (x1 ^ 7 * w210787 + w838305 ^ 7 * w959590) / x0 ^ 7 := by
    field_simp
    linear_combination w221876
  have w704676 : w248954 = (x1 * w838305 ^ 7 * w959590 - (x0 ^ 8 - x1 ^ 8) * w210787) / (x0 ^ 7 * w862646) := by
    field_simp
    linear_combination w146387
  have w278773 : w308836 = (w838305 * x1 ^ 7 * w210787 - (x0 ^ 8 - w838305 ^ 8) * w959590) / (x0 ^ 7 * w862646) := by
    field_simp
    linear_combination w376242
  subst e1
  subst w973938
  subst w704676
  subst w278773
  field_simp
  ring

theorem w140015 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {a b : Γ}
    (hx : w x ≤ a) (hy : w y ≤ b) : w (x * y) ≤ a * b := by
  rw [map_mul]
  exact mul_le_mul' hx hy

theorem w210311 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {a : Γ}
    (hx : w x ≤ a) (n : ℕ) : w (x ^ n) ≤ a ^ n := by
  rw [map_pow]
  exact pow_le_pow_left' hx n

theorem w190768 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (w713276 : ∀ j, c j ≠ 0) (h0 : w (c 0) < n746359 w c) (h1 : w (c 1) = n746359 w c)
    (h2' : w (c 2) = n746359 w c) :
    n746359 w c * w (w409785 D δ c - w409785 D δ ![c 0, c 2, c 1, c 3]) ≤
      w 2 * max (f670928 D w c) (w874362 D w δ c) ^ 2 := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN : n746359 w c ≠ 0 := by rw [← h1]; exact (map_ne_zero w).mpr (w713276 1)
  have w558977 : w 2 ≤ 1 := h2.le
  have hci : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have w148024 : ∀ i, w (c i ^ 4) ≤ n746359 w c ^ 4 := fun i => w210311 w (hci i) 4
  have w618899 : ∀ i j, w (v132842 D c i j) ≤ max (f670928 D w c) (w874362 D w δ c) * n746359 w c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : f670928 D w c * n746359 w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2) := by
      simp only [f670928]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
    calc w (v132842 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by rw [e]; exact h
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have hmi : ∀ k, w (m768693 D δ c k) ≤ max (f670928 D w c) (w874362 D w δ c) * n746359 w c ^ 3 := by
    intro k
    have h : w544947 D w δ c k ≤ w874362 D w δ c := Finset.le_sup (f := w544947 D w δ c) (Finset.mem_univ k)
    have e : w544947 D w δ c k * n746359 w c ^ 3 = w (m768693 D δ c k) := by
      simp only [w544947]
      exact div_mul_cancel₀ _ (pow_ne_zero 3 hN)
    rw [← e]
    exact mul_le_mul' (h.trans (le_max_right _ _)) le_rfl
  have w881168 : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have w376869 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ w376869
    norm_num at h
    linear_combination h
  have w221876 : c 0 ^ 7 * v132842 D c 0 3 = c 1 ^ 7 * v132842 D c 1 3 + c 2 ^ 7 * v132842 D c 2 3 := by
    simp only [v132842]
    linear_combination D (c 3) * heq - c 3 * w881168
  have w146387 : c 0 ^ 7 * c 3 * v132842 D c 0 1 =
      c 1 * c 2 ^ 7 * v132842 D c 2 3 - (c 0 ^ 8 - c 1 ^ 8) * v132842 D c 1 3 := by
    simp only [v132842]
    linear_combination (c 1 * D (c 3)) * heq - (c 1 * c 3) * w881168
  have w376242 : c 0 ^ 7 * c 3 * v132842 D c 0 2 =
      c 2 * c 1 ^ 7 * v132842 D c 1 3 - (c 0 ^ 8 - c 2 ^ 8) * v132842 D c 2 3 := by
    simp only [v132842]
    linear_combination (c 2 * D (c 3)) * heq - (c 2 * c 3) * w881168
  have hM : c 1 ^ 7 * m768693 D δ c 2 + c 2 ^ 7 * m768693 D δ c 1 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        v132842 D c 0 3 := by
    simp only [m768693, v015178, v132842, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (c 0) * δ (c 3) - D (c 3) * δ (c 0))) * heq -
      (4 * (c 0 * δ (c 3) - c 3 * δ (c 0))) * w881168
  obtain ⟨H, hH⟩ : ∃ H : F, H =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) :=
    ⟨_, rfl⟩
  rw [← hH] at hM
  have w831082 := (hR K F w δ h2 hap).1 c heq
  rw [← hH] at w831082
  have key : w409785 D δ c - w409785 D δ ![c 0, c 2, c 1, c 3] =
      ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * v132842 D c 0 3 *
          (c 2 ^ 7 * v132842 D c 2 3 - c 1 ^ 7 * v132842 D c 1 3) +
        2 * H * (m768693 D δ c 2 * v132842 D c 1 3 * c 1 ^ 14 - m768693 D δ c 1 * v132842 D c 2 3 * c 2 ^ 14)) /
        (c 1 ^ 14 * c 2 ^ 14) := by
    have e1 : w409785 D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * m768693 D δ c 1 ^ 2 + v132842 D c 2 3 *
        (c 1 ^ 8 * c 3 * v132842 D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * v132842 D c 2 3)) / c 1 ^ 14 := rfl
    have e2 : w409785 D δ c = (c 0 ^ 7 * m768693 D δ c 2 ^ 2 + v132842 D c 1 3 *
        (c 2 ^ 8 * c 3 * v132842 D c 0 1 + (c 0 ^ 8 - c 1 ^ 8) * c 0 * v132842 D c 1 3)) / c 2 ^ 14 := rfl
    rw [e1, e2]
    exact w166397 (c 0) (c 1) (c 2) (c 3) (m768693 D δ c 1) (m768693 D δ c 2) H (v132842 D c 0 1)
      (v132842 D c 0 2) (v132842 D c 0 3) (v132842 D c 1 3) (v132842 D c 2 3) (w713276 0) (w713276 1) (w713276 2) (w713276 3)
      w221876 w146387 w376242 hM
  rw [key, map_div₀, map_mul, map_pow, map_pow, h1, h2']
  have hY : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [div_eq_iff two_ne_zero]
    linear_combination (-1 : F) * heq
  rw [hY] at w831082
  have het : H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) ^ 2 -
      2 * (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) *
        ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) +
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) *
          c 3 ^ 4 + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) * (c 3 ^ 4) ^ 2 -
        (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
          (c 1 ^ 4 * (c 0 ^ 4 - c 2 ^ 4) + c 2 ^ 4 * (c 0 ^ 4 - c 1 ^ 4)) -
        2 * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * c 1 ^ 4 * c 2 ^ 4) := by
    linear_combination (-(c 3 ^ 4) ^ 2) * heq
  generalize w070265 : n746359 w c = N at *
  generalize w416322 : max (f670928 D w c) (w874362 D w δ c) = T at *
  generalize w513159 : c 0 ^ 4 - c 1 ^ 4 = P at *
  generalize w308868 : c 0 ^ 4 - c 2 ^ 4 = Q at *
  generalize w779249 : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 = G at *
  have hP : w P ≤ N ^ 4 := w513159 ▸ w.map_sub_le (w148024 0) (w148024 1)
  have hQ : w Q ≤ N ^ 4 := w308868 ▸ w.map_sub_le (w148024 0) (w148024 2)
  have hG : w G ≤ N ^ 4 :=
    w779249 ▸ w.map_sub_le (w.map_sub_le (w.map_add_le (w148024 0) (w148024 3)) (w148024 1)) (w148024 2)
  have w099323 : w (P * Q + G * c 3 ^ 4) ≤ N ^ 8 :=
    w.map_add_le ((w140015 w hP hQ).trans_eq (by rw [← pow_add]))
      ((w140015 w hG (w148024 3)).trans_eq (by rw [← pow_add]))
  generalize w948063 : P * Q + G * c 3 ^ 4 = Y at *
  have hr : w (H + Y) ≤ w 2 * N ^ 8 := w831082
  have w954584 : w H ≤ N ^ 8 := by
    have e : H = (H + Y) - Y := by ring
    rw [e]
    exact w.map_sub_le (hr.trans (mul_le_of_le_one_left' w558977)) w099323
  have w512847 : w (P * Q * G * c 3 ^ 4 + Y * (c 3 ^ 4) ^ 2 - P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P) -
      2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 := by
    have a1 : w (P * Q * G * c 3 ^ 4) ≤ N ^ 16 :=
      (w140015 w (w140015 w (w140015 w hP hQ) hG) (w148024 3)).trans_eq
        (by simp only [← pow_add])
    have a2 : w (Y * (c 3 ^ 4) ^ 2) ≤ N ^ 16 :=
      (w140015 w w099323 (w210311 w (w148024 3) 2)).trans_eq
        (by simp only [← pow_add, ← pow_mul])
    have a3 : w (P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P)) ≤ N ^ 16 :=
      (w140015 w (w140015 w hP hQ)
        (w.map_add_le (w140015 w (w148024 1) hQ) (w140015 w (w148024 2) hP))).trans_eq
        (by simp only [← pow_add])
    have w560602 : w (2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 :=
      (w140015 w (w140015 w (w140015 w
        (w140015 w w558977 hP) hQ) (w148024 1)) (w148024 2)).trans_eq
        (by simp only [one_mul, ← pow_add])
    exact w.map_sub_le (w.map_sub_le (w.map_add_le a1 a2) a3) w560602
  have w965158 : w (H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) ≤ w 2 * N ^ 16 := by
    rw [het]
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_
    · calc w ((H + Y) ^ 2) ≤ (w 2 * N ^ 8) ^ 2 := w210311 w hr 2
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_pow, pow_two (w 2), ← pow_mul, mul_assoc]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' w558977)
    · calc w (2 * (H + Y) * Y) ≤ w 2 * (w 2 * N ^ 8) * N ^ 8 :=
            w140015 w (w140015 w le_rfl hr) w099323
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' w558977)
    · exact w140015 w le_rfl w512847
  have hD : w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * v132842 D c 0 3 *
          (c 2 ^ 7 * v132842 D c 2 3 - c 1 ^ 7 * v132842 D c 1 3) +
        2 * H * (m768693 D δ c 2 * v132842 D c 1 3 * c 1 ^ 14 - m768693 D δ c 1 * v132842 D c 2 3 * c 2 ^ 14)) ≤
      w 2 * T ^ 2 * N ^ 27 := by
    refine w.map_add_le ?_ ?_
    · refine (w140015 w (w140015 w w965158 (w618899 0 3))
        (w.map_sub_le (w140015 w (w210311 w (hci 2) 7) (w618899 2 3))
          (w140015 w (w210311 w (hci 1) 7) (w618899 1 3)))).trans_eq ?_
      rw [show (27 : ℕ) = 16 + 2 + 7 + 2 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    · refine (w140015 w (w140015 w le_rfl w954584)
        (w.map_sub_le
          (w140015 w (w140015 w (hmi 2) (w618899 1 3))
            (w210311 w (hci 1) 14))
          (w140015 w (w140015 w (hmi 1) (w618899 2 3))
            (w210311 w (hci 2) 14)))).trans_eq ?_
      rw [show (27 : ℕ) = 8 + 3 + 2 + 14 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
  calc N * (w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * v132842 D c 0 3 *
          (c 2 ^ 7 * v132842 D c 2 3 - c 1 ^ 7 * v132842 D c 1 3) +
        2 * H * (m768693 D δ c 2 * v132842 D c 1 3 * c 1 ^ 14 - m768693 D δ c 1 * v132842 D c 2 3 * c 2 ^ 14)) /
        (N ^ 14 * N ^ 14)) ≤ N * (w 2 * T ^ 2 * N ^ 27 / (N ^ 14 * N ^ 14)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' le_rfl (mul_le_mul' hD le_rfl)
    _ = w 2 * T ^ 2 * (N ^ 27 * (N ^ 27)⁻¹) * (N * N⁻¹) := by
        rw [← pow_add, show 14 + 14 = 27 + 1 from rfl, pow_succ N 27, div_eq_mul_inv, mul_inv]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = w 2 * T ^ 2 := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hN), mul_inv_cancel₀ hN, mul_one, mul_one]

theorem w373330 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : w (c 0) ≠ n746359 w c)
    (h1 : w (c 1) ≠ n746359 w c) : w (c 2) = n746359 w c := by
  by_contra h2
  have hle : ∀ j, w (c j) ≤ n746359 w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => w (c i))
  have hi' : n746359 w c = w (c i) := hi
  have h3 : w (c 3) = n746359 w c := by
    fin_cases i
    · exact absurd hi'.symm h0
    · exact absurd hi'.symm h1
    · exact absurd hi'.symm h2
    · exact hi'.symm
  have hlt : ∀ j, w (c j) ≠ n746359 w c → w (c j) ^ 8 < n746359 w c ^ 8 := fun j hj =>
    pow_lt_pow_left₀ (lt_of_le_of_ne (hle j) hj) zero_le (by norm_num)
  have hL : w (c 0 ^ 8 + c 3 ^ 8) = n746359 w c ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, h3]
    rw [map_pow, map_pow, h3]
    exact hlt 0 h0
  have hR : w (c 1 ^ 8 + c 2 ^ 8) < n746359 w c ^ 8 := by
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact hlt 1 h1
    · rw [map_pow]; exact hlt 2 h2
  rw [heq] at hL
  exact absurd hL (ne_of_lt hR)

theorem w060176 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) :
    m768693 D δ a 0 = 4 * (a 1 * D (a 2) * δ (a 3) - a 1 * δ (a 2) * D (a 3) - D (a 1) * a 2 * δ (a 3)
      + D (a 1) * δ (a 2) * a 3 + δ (a 1) * a 2 * D (a 3) - δ (a 1) * D (a 2) * a 3) := by
  simp only [m768693, v015178, Matrix.det_fin_three, Matrix.of_apply, Function.comp]
  simp [Fin.succAbove]

theorem w440815 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hap.mul 0 0
    simpa using h
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simpa using h
  have hm := hap.add 1 (-1)
  simp only [Nat.cast_ofNat, add_neg_cancel, h0, w.map_one, w.map_neg, max_self, mul_one] at hm
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  refine ⟨h0, h1, ?_⟩
  rw [e]
  exact w.map_sub_le (by rwa [w.map_neg]) h1

theorem w937558 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have hw := w007279 w hζ
  have sq : ∀ y : F, w (y ^ 2) < 1 → w y < 1 := by
    intro y hy
    rw [w.map_pow] at hy
    by_contra hc
    exact absurd hy (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))
  have w256324 : ∀ n : ℕ, w (2 * ζ ^ n) < 1 := by
    intro n
    rw [w.map_mul, w.map_pow, hw, one_pow, mul_one]
    exact h2
  have w560602 : w (ζ ^ 4 + 1) < 1 := by
    apply sq
    have : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
    rw [this]
    exact w256324 4
  have a2 : w (ζ ^ 2 + 1) < 1 := by
    apply sq
    have : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [this]
    exact w.map_add_lt w560602 (w256324 2)
  have a1 : w (ζ + 1) < 1 := by
    apply sq
    have : (ζ + 1) ^ 2 = (ζ ^ 2 + 1) + 2 * ζ ^ 1 := by ring
    rw [this]
    exact w.map_add_lt a2 (w256324 1)
  have : ζ - 1 = (ζ + 1) + -(2 * ζ ^ 0) := by ring
  rw [this]
  exact w.map_add_lt a1 (by rw [w.map_neg]; exact w256324 0)

theorem w363633 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) : w (4 * ζ * δ ζ - ζ ^ 6) ≤ w 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hw := w007279 w hζ
  have w376289 : (2 : F) ≠ 0 := two_ne_zero
  have w503105 : w 2 ≠ 0 := (w.ne_zero_iff).mpr w376289
  have w558977 : w 2 ≤ 1 := h2.le
  obtain ⟨-, -, hm1⟩ := w440815 w δ hap
  have hB := (hR K F w δ h2 hap).2 ζ (w937558 w h2 hζ)
  have w734877 : ζ ^ 8 - 1 = -2 := by rw [hζ]; norm_num
  rw [w734877] at hB
  have hmax : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [w.map_mul]
      have : w (ζ ^ 2 - 1) ≤ 1 :=
        w.map_sub_le (by rw [w.map_pow, hw, one_pow]) (by rw [w.map_one])
      calc w 2 * w (ζ ^ 2 - 1) ≤ w 2 * 1 := mul_le_mul' le_rfl this
        _ = w 2 := mul_one _
    · have : (4 : F) = 2 * 2 := by norm_num
      rw [this, w.map_mul]
      calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl w558977
        _ = w 2 := mul_one _
    · rw [w.map_neg]
  have hA := le_trans hB hmax
  have hmul := hap.mul (-1) 2
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at hmul hpr
  rw [w.map_neg, w.map_one, one_mul] at hmul
  have hsum : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have e : δ (-2) + 2 = (δ (-1 * 2) - -1 * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) := by
      rw [show (-1 : F) * 2 = -2 by norm_num]
      ring
    rw [e]
    refine w.map_add_le (w.map_sub_le hmul hpr) ?_
    rw [w.map_mul]
    exact mul_le_mul' le_rfl hm1
  have w117673 : w ((δ (-2) + 2) / 2) ≤ w 2 := by
    rw [w.map_div, div_le_iff₀ (zero_lt_iff.mpr w503105)]
    exact hsum
  have key : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
    have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
        (δ (-2) + 2) / 2 - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by
      rw [add_div, div_self w376289]
      ring
    rw [e]
    exact w.map_sub_le w117673 hA
  have w727708 : ζ ^ 6 * (4 * ζ * δ ζ - ζ ^ 6) = 4 * ζ ^ 7 * δ ζ + ζ ^ 4 := by
    linear_combination (-ζ ^ 4) * hζ
  rw [← w727708, w.map_mul, w.map_pow, hw, one_pow, one_mul] at key
  exact key

theorem w049800 {F : Type} [Field F] (w : Valuation F Γ) (N Q : Γ) (h2 : w 2 < 1)
    (z t M c1 c2 w210787 w959590 w615672 w437705 e1 w694113 : F) (hz : w z = 1) (ht : w (t - z ^ 6) ≤ w 2)
    (hc1 : w c1 ≤ N) (w009678 : w c2 ≤ N) (h13 : w w210787 ≤ Q * N ^ 2) (h23 : w w959590 ≤ Q * N ^ 2)
    (h21 : w w615672 ≤ Q * N ^ 2) (h32 : w w437705 ≤ Q * N ^ 2) (hM : w M ≤ Q * N ^ 3)
    (he1 : w e1 ≤ w 2 * N) (w166399 : w w694113 ≤ w 2 * N) :
    w ((4 * z * (w694113 * w615672 + e1 * w437705)) *
        (2 * (-(z ^ 2 * M) - t * (c2 * w210787)) + 4 * z * (w694113 * w615672 + e1 * w437705)) +
      2 * z ^ 2 * t * M * (c2 * w210787) + (t - z ^ 6) * (t - z ^ 6 + 2 * z ^ 6) * (c2 * w210787) ^ 2 -
      2 * z ^ 4 * c1 * c2 * w210787 * w959590) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
  have w558977 : w 2 ≤ 1 := h2.le
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
    exact mul_le_one' w558977 w558977
  have w007056 : w (z ^ 6) = 1 := by rw [w.map_pow, hz, one_pow]
  have w669565 : w t ≤ 1 := by
    have : t = (t - z ^ 6) + z ^ 6 := by ring
    rw [this]
    exact w.map_add_le (ht.trans w558977) w007056.le
  have w238992 : w (t - z ^ 6 + 2 * z ^ 6) ≤ 1 :=
    w.map_add_le (ht.trans w558977) (by rw [w.map_mul, w007056, mul_one]; exact w558977)
  have hP : w (c2 * w210787) ≤ Q * N ^ 3 := by
    rw [w.map_mul]
    calc w c2 * w w210787 ≤ N * (Q * N ^ 2) := mul_le_mul' w009678 h13
      _ = Q * N ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : w (4 * z * (w694113 * w615672 + e1 * w437705)) ≤ w 2 * (Q * N ^ 3) := by
    have hs : w (w694113 * w615672 + e1 * w437705) ≤ w 2 * (Q * N ^ 3) := by
      apply w.map_add_le
      · rw [w.map_mul]
        calc w w694113 * w w615672 ≤ (w 2 * N) * (Q * N ^ 2) := mul_le_mul' w166399 h21
          _ = w 2 * (Q * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [w.map_mul]
        calc w e1 * w w437705 ≤ (w 2 * N) * (Q * N ^ 2) := mul_le_mul' he1 h32
          _ = w 2 * (Q * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [w.map_mul, w.map_mul, hz, mul_one]
    calc w 4 * w (w694113 * w615672 + e1 * w437705) ≤ 1 * (w 2 * (Q * N ^ 3)) := mul_le_mul' h4 hs
      _ = w 2 * (Q * N ^ 3) := one_mul _
  have hY : w (2 * (-(z ^ 2 * M) - t * (c2 * w210787)) + 4 * z * (w694113 * w615672 + e1 * w437705)) ≤
      Q * N ^ 3 := by
    apply w.map_add_le
    · have w660186 : w (-(z ^ 2 * M) - t * (c2 * w210787)) ≤ Q * N ^ 3 := by
        apply w.map_sub_le
        · rw [w.map_neg, w.map_mul, w.map_pow, hz, one_pow, one_mul]
          exact hM
        · rw [w.map_mul]
          calc w t * w (c2 * w210787) ≤ 1 * (Q * N ^ 3) := mul_le_mul' w669565 hP
            _ = Q * N ^ 3 := one_mul _
      rw [w.map_mul]
      calc w 2 * w (-(z ^ 2 * M) - t * (c2 * w210787)) ≤ 1 * (Q * N ^ 3) := mul_le_mul' w558977 w660186
        _ = Q * N ^ 3 := one_mul _
    · calc w (4 * z * (w694113 * w615672 + e1 * w437705)) ≤ w 2 * (Q * N ^ 3) := hR
        _ ≤ 1 * (Q * N ^ 3) := mul_le_mul' w558977 le_rfl
        _ = Q * N ^ 3 := one_mul _
  have t1 : w ((4 * z * (w694113 * w615672 + e1 * w437705)) *
      (2 * (-(z ^ 2 * M) - t * (c2 * w210787)) + 4 * z * (w694113 * w615672 + e1 * w437705))) ≤
      w 2 * (Q ^ 2 * N ^ 6) := by
    rw [w.map_mul]
    calc _ ≤ (w 2 * (Q * N ^ 3)) * (Q * N ^ 3) := mul_le_mul' hR hY
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have t2 : w (2 * z ^ 2 * t * M * (c2 * w210787)) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
    have e : w (2 * z ^ 2 * t * M * (c2 * w210787)) = w 2 * w t * w M * w (c2 * w210787) := by
      rw [w.map_mul (2 * z ^ 2 * t * M), w.map_mul (2 * z ^ 2 * t), w.map_mul (2 * z ^ 2),
        w.map_mul 2, w.map_pow, hz, one_pow, mul_one]
    rw [e]
    calc _ ≤ w 2 * 1 * (Q * N ^ 3) * (Q * N ^ 3) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl w669565) hM) hP
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
  have w823203 : w ((t - z ^ 6) * (t - z ^ 6 + 2 * z ^ 6) * (c2 * w210787) ^ 2) ≤
      w 2 * (Q ^ 2 * N ^ 6) := by
    rw [w.map_mul, w.map_mul, w.map_pow]
    calc _ ≤ w 2 * 1 * (Q * N ^ 3) ^ 2 :=
          mul_le_mul' (mul_le_mul' ht w238992) (pow_le_pow_left' hP 2)
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have w748634 : w (2 * z ^ 4 * c1 * c2 * w210787 * w959590) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
    have e : w (2 * z ^ 4 * c1 * c2 * w210787 * w959590) = w 2 * w c1 * w c2 * w w210787 * w w959590 := by
      simp only [w.map_mul, w.map_pow, hz, one_pow, mul_one]
    rw [e]
    calc _ ≤ w 2 * N * N * (Q * N ^ 2) * (Q * N ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hc1) w009678) h13) h23
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
  exact w.map_sub_le (w.map_add_le (w.map_add_le t1 t2) w823203) w748634

theorem w329834 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (w713276 : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) (h0 : w (c 0) = n746359 w c) :
    ∃ u : F, w u = 1 ∧ n746359 w c * w (w104755 D δ (w002935 (algebraMap K F y) 2 c) - u * w104755 D δ c) ≤
      w 2 * max (f670928 D w c) (w874362 D w δ c) ^ 2 := by
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have w339700 : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have ht := w363633 (K := K) hR w δ h2 hap hζ
  generalize algebraMap K F y = ζ at hζ w339700 ht ⊢
  have hw := w007279 w hζ
  have w866059 : ∀ x, D (ζ * x) = ζ * D x := by
    intro x
    rw [D.leibniz, w339700, smul_zero, add_zero, smul_eq_mul]
  refine ⟨ζ ^ 4, by rw [w.map_pow, hw, one_pow], ?_⟩
  have hc0 : c 0 ≠ 0 := w713276 0
  have w595136 : n746359 w c ≠ 0 := by rw [← h0]; exact (w.ne_zero_iff).mpr hc0
  have hci : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have w618899 : ∀ i j, w (v132842 D c i j) ≤ max (f670928 D w c) (w874362 D w δ c) * n746359 w c ^ 2 := by
    intro i j
    have h1 : w (v132842 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by
      unfold f670928
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 w595136)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : w (m768693 D δ c 0) ≤ max (f670928 D w c) (w874362 D w δ c) * n746359 w c ^ 3 := by
    have h1 : w544947 D w δ c 0 ≤ w874362 D w δ c := Finset.le_sup (f := w544947 D w δ c) (Finset.mem_univ 0)
    have h3 : w (m768693 D δ c 0) = w544947 D w δ c 0 * n746359 w c ^ 3 := by
      unfold w544947
      rw [div_mul_cancel₀ _ (pow_ne_zero 3 w595136)]
    rw [h3]
    exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  rw [w060176] at hmi
  have he : ∀ i, w (δ (ζ * c i) - ζ * δ (c i) - c i * δ ζ) ≤ w 2 * n746359 w c := by
    intro i
    have h := hap.mul ζ (c i)
    simp only [Nat.cast_ofNat] at h
    rw [hw, one_mul] at h
    exact h.trans (mul_le_mul' le_rfl (hci i))
  have w085608 : w002935 ζ 2 c 0 = c 0 := rfl
  have f1 : w002935 ζ 2 c 1 = ζ * c 3 := rfl
  have f2 : w002935 ζ 2 c 2 = c 2 := rfl
  have w207706 : w002935 ζ 2 c 3 = ζ * c 1 := rfl
  have h7 : c 0 ^ 7 ≠ 0 := pow_ne_zero 7 hc0
  have w759487 : w104755 D δ (w002935 ζ 2 c) * c 0 ^ 7 - ζ ^ 4 * (w104755 D δ c * c 0 ^ 7) =
      (4 * ζ * ((δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * (c 2 * D (c 1) - c 1 * D (c 2)) +
          (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * (c 3 * D (c 2) - c 2 * D (c 3)))) *
        (2 * (-(ζ ^ 2 * (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) -
            D (c 1) * c 2 * δ (c 3) + D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) -
            δ (c 1) * D (c 2) * c 3))) - 4 * ζ * δ ζ * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1)))) +
          4 * ζ * ((δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * (c 2 * D (c 1) - c 1 * D (c 2)) +
            (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * (c 3 * D (c 2) - c 2 * D (c 3)))) +
      2 * ζ ^ 2 * (4 * ζ * δ ζ) * (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) -
          D (c 1) * c 2 * δ (c 3) + D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) -
          δ (c 1) * D (c 2) * c 3)) * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) +
      (4 * ζ * δ ζ - ζ ^ 6) * (4 * ζ * δ ζ - ζ ^ 6 + 2 * ζ ^ 6) *
        (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) ^ 2 -
      2 * ζ ^ 4 * c 1 * c 2 * (c 1 * D (c 3) - c 3 * D (c 1)) *
        (c 2 * D (c 3) - c 3 * D (c 2)) := by
    simp only [w104755, w060176, w085608, f1, f2, w207706, v132842, w866059]
    rw [div_mul_cancel₀ _ h7, div_mul_cancel₀ _ h7]
    linear_combination (ζ ^ 4 * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) ^ 2) * hζ
  have hT := w049800 w (n746359 w c) (max (f670928 D w c) (w874362 D w δ c)) h2 ζ (4 * ζ * δ ζ)
    (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) - D (c 1) * c 2 * δ (c 3) +
      D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) - δ (c 1) * D (c 2) * c 3))
    (c 1) (c 2) (c 1 * D (c 3) - c 3 * D (c 1)) (c 2 * D (c 3) - c 3 * D (c 2))
    (c 2 * D (c 1) - c 1 * D (c 2)) (c 3 * D (c 2) - c 2 * D (c 3))
    (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ)
    hw ht (hci 1) (hci 2) (w618899 1 3) (w618899 2 3) (w618899 2 1) (w618899 3 2) hmi (he 1) (he 3)
  rw [← w759487] at hT
  have e : w104755 D δ (w002935 ζ 2 c) * c 0 ^ 7 - ζ ^ 4 * (w104755 D δ c * c 0 ^ 7) =
      (w104755 D δ (w002935 ζ 2 c) - ζ ^ 4 * w104755 D δ c) * c 0 ^ 7 := by ring
  rw [e, w.map_mul, w.map_pow, h0] at hT
  have w911673 : (0 : Γ) < n746359 w c ^ 6 := zero_lt_iff.mpr (pow_ne_zero 6 w595136)
  have e2 : n746359 w c * w (w104755 D δ (w002935 ζ 2 c) - ζ ^ 4 * w104755 D δ c) =
      w (w104755 D δ (w002935 ζ 2 c) - ζ ^ 4 * w104755 D δ c) * n746359 w c ^ 7 / n746359 w c ^ 6 := by
    rw [eq_div_iff (pow_ne_zero 6 w595136)]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  rw [e2, div_le_iff₀ w911673]
  calc _ ≤ w 2 * (max (f670928 D w c) (w874362 D w δ c) ^ 2 * n746359 w c ^ 6) := hT
    _ = w 2 * max (f670928 D w c) (w874362 D w δ c) ^ 2 * n746359 w c ^ 6 := (mul_assoc _ _ _).symm

theorem w753071 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (h2 : w 2 < 1) (w739633 : (2 : F) ≠ 0) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
  have hz := w007279 w hζ
  have hii : ζ ^ 4 * ζ ^ 4 = -1 := by linear_combination hζ
  have hwi : w (ζ ^ 4) = 1 := by rw [w.map_pow, hz, one_pow]
  have w503105 : w 2 ≠ 0 := (w.ne_zero_iff).mpr w739633
  have w126279 : w 2 ≤ 1 := h2.le
  have w081924 := hap.add
  have hmul := hap.mul
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at w081924 hmul hpr
  have d0 : δ 0 = 0 := by
    have := hmul 0 0
    simp only [mul_zero, zero_mul, sub_zero, w.map_zero] at this
    exact (w.zero_iff).mp (le_antisymm this zero_le)
  have d1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, w.map_one] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, w.map_neg] at this
  have w918407 : w (δ (-1)) ≤ w 2 := by
    have := w081924 1 (-1)
    rw [add_neg_cancel, d0, w.map_one, w.map_neg, w.map_one, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rwa [w.map_neg]) d1
  have w845117 : w (δ (ζ ^ 4)) ≤ 1 := by
    have := hmul (ζ ^ 4) (ζ ^ 4)
    rw [hii, hwi, mul_one, mul_one] at this
    have e : 2 * ζ ^ 4 * δ (ζ ^ 4) =
        δ (-1) - (δ (-1) - ζ ^ 4 * δ (ζ ^ 4) - ζ ^ 4 * δ (ζ ^ 4)) := by ring
    have h : w (2 * ζ ^ 4 * δ (ζ ^ 4)) ≤ w 2 := by rw [e]; exact w.map_sub_le w918407 this
    rw [w.map_mul, w.map_mul, hwi, mul_one] at h
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr w503105)).mp (by rwa [mul_one])
  have w573381 : (1 + ζ ^ 4) * (1 + ζ ^ 4) = 2 * ζ ^ 4 := by linear_combination hii
  have hwv : w (1 + ζ ^ 4) ≤ 1 := by
    have := w.map_add 1 (ζ ^ 4)
    rwa [w.map_one, hwi, max_self] at this
  have w778853 := hmul (1 + ζ ^ 4) (1 + ζ ^ 4)
  rw [← w.map_mul, w573381, w.map_mul, hwi, mul_one] at w778853
  have w468464 := w081924 1 (ζ ^ 4)
  rw [w.map_one, hwi, max_self, mul_one] at w468464
  have w441309 := hmul 2 (ζ ^ 4)
  rw [hwi, mul_one] at w441309
  have w033666 : 2 * ζ ^ 4 * (1 - δ (ζ ^ 4)) =
      (δ (2 * ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4)) +
      2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) + 2 * (1 + ζ ^ 4) * δ 1 -
      (δ (2 * ζ ^ 4) - 2 * δ (ζ ^ 4) - ζ ^ 4 * δ 2) - ζ ^ 4 * (δ 2 - 2) := by ring
  have w583709 : ∀ x : F, w x ≤ w 2 → w (2 * (1 + ζ ^ 4) * x) ≤ w 2 * w 2 := by
    intro x hx
    rw [w.map_mul, w.map_mul]
    calc w 2 * w (1 + ζ ^ 4) * w x ≤ w 2 * 1 * w 2 := by gcongr
      _ = w 2 * w 2 := by rw [mul_one]
  have h4 : w (2 * ζ ^ 4 * (1 - δ (ζ ^ 4))) ≤ w 2 * w 2 := by
    rw [w033666]
    refine w.map_sub_le (w.map_sub_le (w.map_add_le (w.map_add_le w778853 (w583709 _ w468464))
      (w583709 _ (d1.trans (le_of_eq rfl)))) w441309) ?_
    rw [w.map_mul, hwi, one_mul]; exact hpr
  have hi1 : w (1 - δ (ζ ^ 4)) ≤ w 2 := by
    rw [w.map_mul, w.map_mul, hwi, mul_one] at h4
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr w503105)).mp h4
  have w590009 := hmul ζ ζ
  rw [hz, mul_one, mul_one] at w590009
  have w916073 := hmul (ζ * ζ) (ζ * ζ)
  rw [w.map_mul, hz, mul_one, mul_one, mul_one] at w916073
  have w188328 : ζ * ζ * (ζ * ζ) = ζ ^ 4 := by ring
  rw [w188328] at w916073
  have h5 : w (δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ) ≤ w 2 := by
    have e : δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ =
        (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) +
        2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) := by ring
    rw [e]
    refine w.map_add_le w916073 ?_
    rw [w.map_mul, w.map_mul, w.map_mul, hz, mul_one, mul_one]
    calc w 2 * w (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) ≤ 1 * w 2 := by gcongr
      _ = w 2 := one_mul _
  have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
      ζ ^ 4 * (-(δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ) - (1 - δ (ζ ^ 4)) + 2) := by ring
  rw [e, w.map_mul, hwi, one_mul]
  exact w.map_add_le (w.map_sub_le (by rwa [w.map_neg]) hi1) le_rfl

theorem w847853 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) :
    v015178 D a b 2 = a 0 * D (a 1) * b 3 - a 0 * b 1 * D (a 3) - D (a 0) * a 1 * b 3 +
      D (a 0) * b 1 * a 3 + b 0 * a 1 * D (a 3) - b 0 * D (a 1) * a 3 := by
  rw [v015178, Matrix.det_fin_three]
  rfl

theorem w644753 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (w713276 : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) (h0 : w (c 0) < n746359 w c)
    (h2' : w (c 2) = n746359 w c) :
    ∃ u : F, w u = 1 ∧ n746359 w c * w (w409785 D δ (w002935 (algebraMap K F y) 2 c) - u * w409785 D δ c) ≤
      w 2 * max (f670928 D w c) (w874362 D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w739633 : (2 : F) ≠ 0 := two_ne_zero
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have w339700 : D (algebraMap K F y) = 0 := D.map_algebraMap y
  generalize algebraMap K F y = ζ at hζ w339700 ⊢
  have w232765 := w007279 w hζ
  have w866059 : ∀ x, D (ζ * x) = ζ * D x := by
    intro x; rw [D.leibniz, w339700, smul_zero, add_zero, smul_eq_mul]
  refine ⟨ζ ^ 4, by rw [w.map_pow, w232765, one_pow], ?_⟩
  have hmul := hap.mul
  simp only [Nat.cast_ofNat] at hmul
  have w595136 : n746359 w c ≠ 0 := by rw [← h2']; exact (w.ne_zero_iff).mpr (w713276 2)
  have hc : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hP : ∀ i j, w (v132842 D c i j) ≤ max (f670928 D w c) (w874362 D w δ c) * n746359 w c ^ 2 := by
    intro i j
    have h1 : w (v132842 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by
      unfold f670928
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 w595136)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have w304552 : w (m768693 D δ c 2) ≤ max (f670928 D w c) (w874362 D w δ c) * n746359 w c ^ 3 := by
    have h1 : w544947 D w δ c 2 ≤ w874362 D w δ c :=
      Finset.le_sup (f := w544947 D w δ c) (Finset.mem_univ 2)
    have h3 : w (m768693 D δ c 2) = w544947 D w δ c 2 * n746359 w c ^ 3 := by
      unfold w544947; rw [div_mul_cancel₀ _ (pow_ne_zero 3 w595136)]
    rw [h3]; exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  have he : ∀ i, w (δ (ζ * c i) - ζ * δ (c i) - c i * δ ζ) ≤ w 2 * n746359 w c := by
    intro i
    have := hmul ζ (c i)
    rw [w232765, one_mul] at this
    exact this.trans (mul_le_mul' le_rfl (hc i))
  have hs := w753071 w δ hap h2 w739633 hζ
  have w126279 : w 2 ≤ 1 := h2.le
  have hc0 := hc 0
  have hc1 := hc 1
  have w009678 := hc 2
  have hc3 := hc 3
  have w631490 := hP 1 3
  have w330189 := hP 0 3
  have w848036 := hP 0 1
  have he1 := he 1
  have w166399 := he 3
  have w887369 : w002935 ζ 2 c = ![c 0, ζ * c 3, c 2, ζ * c 1] := rfl
  rw [w887369]
  have w277002 : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 0 = c 0 := rfl
  have w747348 : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 1 = ζ * c 3 := rfl
  have w583709 : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 2 = c 2 := rfl
  have w462446 : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 3 = ζ * c 1 := rfl
  have w340903 : v132842 D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3 = -(ζ ^ 2 * v132842 D c 1 3) := by
    simp only [v132842, w747348, w462446, w866059]; ring
  have w081496 : v132842 D ![c 0, ζ * c 3, c 2, ζ * c 1] 0 1 = ζ * v132842 D c 0 3 := by
    simp only [v132842, w277002, w747348, w866059]; ring
  have hbe : v641011 ![c 0, ζ * c 3, c 2, ζ * c 1] = c 1 ^ 8 + c 2 ^ 8 := by
    simp only [v641011, w277002, w747348]; linear_combination heq - c 3 ^ 8 * hζ
  have w046923 : c 3 * v132842 D c 0 1 = c 1 * v132842 D c 0 3 - c 0 * v132842 D c 1 3 := by
    simp only [v132842]; ring
  have w705274 : m768693 D δ ![c 0, ζ * c 3, c 2, ζ * c 1] 2 =
      ζ ^ 2 * (-(m768693 D δ c 2) + ζ ^ 4 * c 0 * v132842 D c 1 3) +
      (4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * v132842 D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * v132842 D c 0 1) +
        ζ ^ 2 * c 0 * v132842 D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4)) := by
    simp only [m768693, w847853, Function.comp_apply, v132842, w277002, w747348, w462446, w866059]
    linear_combination 4 * ζ * δ ζ * c 0 * (c 1 * D (c 3) - c 3 * D (c 1)) * hζ
  have hnb : w409785 D δ ![c 0, ζ * c 3, c 2, ζ * c 1] =
      (c 0 ^ 7 * m768693 D δ ![c 0, ζ * c 3, c 2, ζ * c 1] 2 ^ 2 +
        v132842 D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3 * (c 2 ^ 8 * (ζ * c 1) *
          v132842 D ![c 0, ζ * c 3, c 2, ζ * c 1] 0 1 + v641011 ![c 0, ζ * c 3, c 2, ζ * c 1] * c 0 *
            v132842 D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3)) / c 2 ^ 14 := rfl
  have hnc : w409785 D δ c = (c 0 ^ 7 * m768693 D δ c 2 ^ 2 + v132842 D c 1 3 * (c 2 ^ 8 * c 3 * v132842 D c 0 1 +
      (c 0 ^ 8 - c 1 ^ 8) * c 0 * v132842 D c 1 3)) / c 2 ^ 14 := rfl
  rw [hnb, hnc, w340903, w081496, hbe, w705274]
  have hE : w (4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * v132842 D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * v132842 D c 0 1) +
        ζ ^ 2 * c 0 * v132842 D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4)) ≤
      w 2 * (max (f670928 D w c) (w874362 D w δ c) * n746359 w c ^ 3) := by
    have h4 : w (4 : F) ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
      exact mul_le_one' h2.le h2.le
    refine w.map_add_le ?_ ?_
    · rw [w.map_mul, w.map_mul, w232765, mul_one]
      calc w 4 * w ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * v132842 D c 0 3 -
            (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * v132842 D c 0 1)
          ≤ 1 * (w 2 * n746359 w c * (max (f670928 D w c) (w874362 D w δ c) * n746359 w c ^ 2)) := by
            gcongr
            refine w.map_sub_le ?_ ?_ <;> rw [w.map_mul] <;> gcongr
        _ = w 2 * (max (f670928 D w c) (w874362 D w δ c) * n746359 w c ^ 3) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [w.map_mul, w.map_mul, w.map_mul, w.map_neg, w.map_pow, w232765, one_pow, one_mul]
      calc w (c 0) * w (v132842 D c 1 3) * w (4 * ζ ^ 7 * δ ζ + ζ ^ 4)
          ≤ n746359 w c * (max (f670928 D w c) (w874362 D w δ c) * n746359 w c ^ 2) * w 2 := by
            gcongr
        _ = w 2 * (max (f670928 D w c) (w874362 D w δ c) * n746359 w c ^ 3) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hA : w (-(m768693 D δ c 2) + ζ ^ 4 * c 0 * v132842 D c 1 3) ≤
      max (f670928 D w c) (w874362 D w δ c) * n746359 w c ^ 3 := by
    refine w.map_add_le (by rw [w.map_neg]; exact w304552) ?_
    rw [w.map_mul, w.map_mul, w.map_pow, w232765, one_pow, one_mul]
    calc w (c 0) * w (v132842 D c 1 3) ≤ n746359 w c * (max (f670928 D w c) (w874362 D w δ c) * n746359 w c ^ 2) := by
          gcongr
      _ = max (f670928 D w c) (w874362 D w δ c) * n746359 w c ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  generalize 4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * v132842 D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * v132842 D c 0 1) +
        ζ ^ 2 * c 0 * v132842 D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4) = E at hE ⊢
  generalize v132842 D c 1 3 = w034071 at w631490 w046923 hA ⊢
  generalize v132842 D c 0 3 = w792899 at w330189 w046923 ⊢
  generalize v132842 D c 0 1 = w214119 at w848036 w046923 ⊢
  generalize m768693 D δ c 2 = w066881 at w304552 hA ⊢
  have key : ∀ X Y : F, X - ζ ^ 4 * Y = c 0 ^ 7 * (2 * c 0 * w034071 * w066881 +
      2 * ζ ^ 2 * (-w066881 + ζ ^ 4 * c 0 * w034071) * E + E ^ 2) -
      2 * ζ ^ 4 * w034071 * (c 2 ^ 8 * c 1 * w792899 - c 3 ^ 8 * c 0 * w034071) →
      X / c 2 ^ 14 - ζ ^ 4 * (Y / c 2 ^ 14) = (c 0 ^ 7 * (2 * c 0 * w034071 * w066881 +
      2 * ζ ^ 2 * (-w066881 + ζ ^ 4 * c 0 * w034071) * E + E ^ 2) -
      2 * ζ ^ 4 * w034071 * (c 2 ^ 8 * c 1 * w792899 - c 3 ^ 8 * c 0 * w034071)) / c 2 ^ 14 := by
    intro X Y h; rw [← h]; ring
  rw [key]
  · rw [w.map_div, w.map_pow, h2', mul_div_assoc',
      div_le_iff₀ (pow_pos (zero_lt_iff.mpr w595136) 14)]
    generalize max (f670928 D w c) (w874362 D w δ c) = M at w631490 w330189 w848036 w304552 hA hE ⊢
    generalize n746359 w c = N at hc0 hc1 w009678 hc3 w631490 w330189 w848036 w304552 hA hE ⊢
    generalize -w066881 + ζ ^ 4 * c 0 * w034071 = A at hA ⊢
    have w815254 : w (c 0 ^ 7 * (2 * c 0 * w034071 * w066881 + 2 * ζ ^ 2 * A * E + E ^ 2) -
        2 * ζ ^ 4 * w034071 * (c 2 ^ 8 * c 1 * w792899 - c 3 ^ 8 * c 0 * w034071)) ≤
        w 2 * M ^ 2 * N ^ 13 := by
      refine w.map_sub_le ?_ ?_
      · have t1 : w (2 * c 0 * w034071 * w066881) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_mul, w.map_mul, w.map_mul]
          calc w 2 * w (c 0) * w w034071 * w w066881 ≤ w 2 * N * (M * N ^ 2) * (M * N ^ 3) := by
                gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        have t2 : w (2 * ζ ^ 2 * A * E) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, w232765, one_pow, mul_one]
          calc w 2 * w A * w E ≤ w 2 * (M * N ^ 3) * (w 2 * (M * N ^ 3)) := by gcongr
            _ ≤ w 2 * (M * N ^ 3) * (1 * (M * N ^ 3)) := by gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        have w823203 : w (E ^ 2) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_pow, sq]
          calc w E * w E ≤ w 2 * (M * N ^ 3) * (w 2 * (M * N ^ 3)) := by gcongr
            _ ≤ w 2 * (M * N ^ 3) * (1 * (M * N ^ 3)) := by gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        rw [w.map_mul, w.map_pow]
        calc w (c 0) ^ 7 * w (2 * c 0 * w034071 * w066881 + 2 * ζ ^ 2 * A * E + E ^ 2)
            ≤ N ^ 7 * (w 2 * M ^ 2 * N ^ 6) := by
              gcongr
              exact w.map_add_le (w.map_add_le t1 t2) w823203
          _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · have u1 : w (c 2 ^ 8 * c 1 * w792899) ≤ N ^ 8 * N * (M * N ^ 2) := by
          rw [w.map_mul, w.map_mul, w.map_pow]; gcongr
        have w780697 : w (c 3 ^ 8 * c 0 * w034071) ≤ N ^ 8 * N * (M * N ^ 2) := by
          rw [w.map_mul, w.map_mul, w.map_pow]; gcongr
        rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, w232765, one_pow, mul_one]
        calc w 2 * w w034071 * w (c 2 ^ 8 * c 1 * w792899 - c 3 ^ 8 * c 0 * w034071)
            ≤ w 2 * (M * N ^ 2) * (N ^ 8 * N * (M * N ^ 2)) := by
              gcongr
              exact w.map_sub_le u1 w780697
          _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    calc N * w (c 0 ^ 7 * (2 * c 0 * w034071 * w066881 + 2 * ζ ^ 2 * A * E + E ^ 2) -
        2 * ζ ^ 4 * w034071 * (c 2 ^ 8 * c 1 * w792899 - c 3 ^ 8 * c 0 * w034071))
        ≤ N * (w 2 * M ^ 2 * N ^ 13) := mul_le_mul' le_rfl w815254
      _ = w 2 * M ^ 2 * N ^ 14 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · linear_combination (-2 * c 0 ^ 8 * w034071 * w066881 + ζ ^ 4 * c 0 ^ 9 * w034071 ^ 2) * hζ +
      (-2 * ζ ^ 4 * c 0 * w034071 ^ 2) * heq + (-ζ ^ 4 * w034071 * c 2 ^ 8) * w046923

theorem w913532 {F : Type} [Field F] (x y z : Fin 3 → F) :
    (Matrix.of fun (i j : Fin 3) => ![x i, y i, z i] j).det =
      z 0 * (x 1 * y 2 - x 2 * y 1) - z 1 * (x 0 * y 2 - x 2 * y 0) +
        z 2 * (x 0 * y 1 - x 1 * y 0) := by
  simp [Matrix.det_fin_three]
  ring

theorem w749502 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) (k : Fin 4) :
    v015178 D a b k = b (k.succAbove 0) * v132842 D a (k.succAbove 1) (k.succAbove 2) -
      b (k.succAbove 1) * v132842 D a (k.succAbove 0) (k.succAbove 2) +
      b (k.succAbove 2) * v132842 D a (k.succAbove 0) (k.succAbove 1) := by
  have h := w913532 (fun i => a (k.succAbove i)) (fun i => D (a (k.succAbove i)))
    (fun i => b (k.succAbove i))
  unfold v015178
  rw [h]
  simp only [v132842]

theorem w273882 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (η : F) (hη : w η = 1)
    (hD : D η = 0) (c : Fin 4 → F) (N P : Γ) (hN : ∀ i, w (c i) ≤ N)
    (hP : ∀ i j, w (v132842 D c i j) ≤ P) (k : Fin 4) :
    w (m768693 D δ (η • c) k - η ^ 3 * m768693 D δ c k) ≤ w 2 ^ 3 * (N * P) := by
  obtain ⟨r, hr⟩ : ∃ r : Fin 4 → F, ∀ i, r i = δ (η * c i) - η * δ (c i) - c i * δ η :=
    ⟨_, fun _ => rfl⟩
  have hrw : ∀ i, w (r i) ≤ w 2 * N := by
    intro i
    rw [hr]
    have h := hap.mul η (c i)
    rw [hη, one_mul] at h
    exact h.trans (mul_le_mul' le_rfl (hN i))
  have key : m768693 D δ (η • c) k - η ^ 3 * m768693 D δ c k = 4 * η ^ 2 *
      (r (k.succAbove 0) * v132842 D c (k.succAbove 1) (k.succAbove 2) -
        r (k.succAbove 1) * v132842 D c (k.succAbove 0) (k.succAbove 2) +
        r (k.succAbove 2) * v132842 D c (k.succAbove 0) (k.succAbove 1)) := by
    simp only [m768693, w749502, hr, Function.comp_apply, Pi.smul_apply, smul_eq_mul, v132842,
      D.leibniz, hD, mul_zero, add_zero]
    ring
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← w.map_pow]; norm_num
  rw [key, w.map_mul, w.map_mul, w.map_pow, hη, one_pow, mul_one, h4]
  have hS : w (r (k.succAbove 0) * v132842 D c (k.succAbove 1) (k.succAbove 2) -
        r (k.succAbove 1) * v132842 D c (k.succAbove 0) (k.succAbove 2) +
        r (k.succAbove 2) * v132842 D c (k.succAbove 0) (k.succAbove 1)) ≤ w 2 * N * P := by
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_ <;>
      (rw [w.map_mul]; exact mul_le_mul' (hrw _) (hP _ _))
  calc _ ≤ w 2 ^ 2 * (w 2 * N * P) := mul_le_mul' le_rfl hS
    _ = w 2 ^ 3 * (N * P) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem w806430 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 ≤ 1)
    (η m e : F) (hη : w η = 1) (N P J : Γ) (hm : w m ≤ J * N ^ 3)
    (he : w e ≤ w 2 ^ 3 * (N * (P * N ^ 2))) :
    w (2 * η ^ 3 * m * e + e ^ 2) ≤ w 2 * max P J ^ 2 * N ^ 6 := by
  apply w.map_add_le
  · rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, hη, one_pow, mul_one]
    calc w 2 * w m * w e ≤ w 2 * (J * N ^ 3) * (w 2 ^ 3 * (N * (P * N ^ 2))) :=
          mul_le_mul' (mul_le_mul' le_rfl hm) he
      _ = w 2 ^ 3 * (w 2 * (J * P) * N ^ 6) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ 1 * (w 2 * (J * P) * N ^ 6) := mul_le_mul' (pow_le_one' h2 3) le_rfl
      _ ≤ w 2 * max P J ^ 2 * N ^ 6 := by
          rw [one_mul, pow_two]
          exact mul_le_mul' (mul_le_mul' le_rfl
            (mul_le_mul' (le_max_right _ _) (le_max_left _ _))) le_rfl
  · rw [w.map_pow]
    calc w e ^ 2 ≤ (w 2 ^ 3 * (N * (P * N ^ 2))) ^ 2 := pow_le_pow_left' he 2
      _ = w 2 ^ 5 * (w 2 * (P * P) * N ^ 6) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ 1 * (w 2 * (P * P) * N ^ 6) := mul_le_mul' (pow_le_one' h2 5) le_rfl
      _ ≤ w 2 * max P J ^ 2 * N ^ 6 := by
          rw [one_mul, pow_two]
          exact mul_le_mul' (mul_le_mul' le_rfl
            (mul_le_mul' (le_max_left _ _) (le_max_left _ _))) le_rfl

theorem w933462 {x T N : Γ} (a k : ℕ) (ha : a = k + 1) (hN : N ≠ 0)
    (h : x * N ^ a ≤ T * N ^ k) : N * x ≤ T := by
  have hp : 0 < N ^ k := zero_lt_iff.mpr (pow_ne_zero k hN)
  rw [← mul_le_mul_iff_left₀ hp]
  calc N * x * N ^ k = x * N ^ a := by rw [ha, pow_succ]; ac_rfl
    _ ≤ T * N ^ k := h

theorem w791109 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (η : F) (hD : D η = 0) (c : Fin 4 → F) (i j : Fin 4) :
    v132842 D (η • c) i j = η ^ 2 * v132842 D c i j := by
  simp only [v132842, Pi.smul_apply, smul_eq_mul, D.leibniz, hD, smul_zero, add_zero]
  ring

theorem w925069 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 ≤ 1) (hap : v090508 2 w δ)
    (η : F) (hη : w η = 1) (w458178 : η ≠ 0) (hD : D η = 0) (c : Fin 4 → F) (N P J : Γ)
    (w595136 : N ≠ 0) (hN : ∀ i, w (c i) ≤ N) (hc : w (c 0) = N) (hc0 : c 0 ≠ 0)
    (hP : ∀ i j, w (v132842 D c i j) ≤ P * N ^ 2) (w513829 : w (m768693 D δ c 0) ≤ J * N ^ 3) :
    N * w (w104755 D δ (η • c) - η⁻¹ * w104755 D δ c) ≤ w 2 * max P J ^ 2 := by
  have he := w273882 D w δ hap η hη hD c N _ hN hP 0
  obtain ⟨e, w681963⟩ : ∃ e, e = m768693 D δ (η • c) 0 - η ^ 3 * m768693 D δ c 0 := ⟨_, rfl⟩
  rw [← w681963] at he
  have hm : m768693 D δ (η • c) 0 = η ^ 3 * m768693 D δ c 0 + e := by rw [w681963]; ring
  have w759487 : (w104755 D δ (η • c) - η⁻¹ * w104755 D δ c) * (η ^ 7 * c 0 ^ 7) =
      2 * η ^ 3 * m768693 D δ c 0 * e + e ^ 2 := by
    unfold w104755
    rw [hm]
    simp only [w791109 D η hD, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have w573381 := congrArg w w759487
  rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, hη, one_pow, one_mul, hc] at w573381
  have hb := w806430 w h2 η (m768693 D δ c 0) e hη N P J w513829 he
  rw [← w573381] at hb
  exact w933462 7 6 rfl w595136 hb

theorem w300608 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 ≤ 1) (hap : v090508 2 w δ)
    (η : F) (hη : w η = 1) (w458178 : η ≠ 0) (hD : D η = 0) (c : Fin 4 → F) (N P J : Γ)
    (w595136 : N ≠ 0) (hN : ∀ i, w (c i) ≤ N) (hc : w (c 2) = N) (w009678 : c 2 ≠ 0)
    (hP : ∀ i j, w (v132842 D c i j) ≤ P * N ^ 2) (w513829 : w (m768693 D δ c 2) ≤ J * N ^ 3) :
    N * w (w409785 D δ (η • c) - η⁻¹ * w409785 D δ c) ≤ w 2 * max P J ^ 2 := by
  have he := w273882 D w δ hap η hη hD c N _ hN hP 2
  obtain ⟨e, w681963⟩ : ∃ e, e = m768693 D δ (η • c) 2 - η ^ 3 * m768693 D δ c 2 := ⟨_, rfl⟩
  rw [← w681963] at he
  have hm : m768693 D δ (η • c) 2 = η ^ 3 * m768693 D δ c 2 + e := by rw [w681963]; ring
  have w759487 : (w409785 D δ (η • c) - η⁻¹ * w409785 D δ c) * (η ^ 7 * c 2 ^ 14) =
      c 0 ^ 7 * (2 * η ^ 3 * m768693 D δ c 2 * e + e ^ 2) := by
    unfold w409785 v641011
    rw [hm]
    simp only [w791109 D η hD, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have w573381 := congrArg w w759487
  rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, w.map_pow, w.map_pow, hη, one_pow, one_mul,
    hc] at w573381
  have hb := w806430 w h2 η (m768693 D δ c 2) e hη N P J w513829 he
  have hb' : w (c 0) ^ 7 * w (2 * η ^ 3 * m768693 D δ c 2 * e + e ^ 2) ≤
      w 2 * max P J ^ 2 * N ^ 13 :=
    calc _ ≤ N ^ 7 * (w 2 * max P J ^ 2 * N ^ 6) := mul_le_mul' (pow_le_pow_left' (hN 0) 7) hb
      _ = w 2 * max P J ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [← w573381] at hb'
  exact w933462 14 13 rfl w595136 hb'

theorem w033732 {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [w.map_mul, hu, one_mul]
  rcases le_or_gt (N * w x) E with hx | hx
  · rcases le_or_gt (N * w y) E with hy' | hy'
    · rw [max_eq_right hx, max_eq_right hy']
    · have hlt : w (x - u * y) < w (u * y) := by
        by_contra hc
        push_neg at hc
        rw [hy] at hc
        exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hy')
      have := w.map_eq_of_sub_lt (x := u * y) (y := x) hlt
      rw [this, hy] at hx
      exact absurd hx (not_le.mpr hy')
  · have hlt : w (u * y - x) < w x := by
      rw [w.map_sub_swap]
      by_contra hc
      push_neg at hc
      exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hx)
    have := w.map_eq_of_sub_lt hlt
    rw [hy] at this
    rw [this]

theorem w631944 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : v090508 2 w δ) (b : Fin 4 → F)
    (w713276 : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (h1 : w (b 0) ≠ n746359 w b → w (b 2) ≠ n746359 w b → w (b 1) = n746359 w b) :
    max (w743370 D w δ (algebraMap K F y • b)) (w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2) =
      max (w743370 D w δ b) (w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2) := by
  have w863501 : algebraMap K F y ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have hη : w (algebraMap K F y) = 1 := w007279 w w863501
  have w458178 : algebraMap K F y ≠ 0 := fun h => by
    rw [h, w.map_zero] at hη; exact zero_ne_one hη
  have hD : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have hu : w (algebraMap K F y)⁻¹ = 1 := by rw [w.map_inv, hη, inv_one]
  have h2' : w 2 ≤ 1 := h2.le
  have hw : ∀ i, w ((algebraMap K F y • b) i) = w (b i) := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, w.map_mul, hη, one_mul]
  have hnA : n746359 w (algebraMap K F y • b) = n746359 w b := by simp only [n746359, hw]
  have w595136 : n746359 w b ≠ 0 := (w702809 w b (w713276 0)).ne'
  have hN : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hP : ∀ i j, w (v132842 D b i j) ≤ f670928 D w b * n746359 w b ^ 2 := by
    intro i j
    rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 w595136)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
      (Finset.mem_univ (i, j))
  have w513829 : ∀ k, w (m768693 D δ b k) ≤ w874362 D w δ b * n746359 w b ^ 3 := by
    intro k
    have h := Finset.le_sup (f := w544947 D w δ b) (Finset.mem_univ k)
    have e : w (m768693 D δ b k) = w544947 D w δ b k * n746359 w b ^ 3 := by
      rw [w544947, div_mul_cancel₀ _ (pow_ne_zero 3 w595136)]
    rw [e]
    exact mul_le_mul' h le_rfl
  unfold w743370
  rw [hnA, hw 0, hw 2]
  by_cases h0 : w (b 0) = n746359 w b
  · rw [if_pos h0, if_pos h0]
    exact w033732 w _ _ _ _ _ hu
      (w925069 D w δ h2' hap _ hη w458178 hD b _ _ _ w595136 hN h0 (w713276 0) hP (w513829 0))
  · rw [if_neg h0, if_neg h0]
    by_cases w009678 : w (b 2) = n746359 w b
    · rw [if_pos w009678, if_pos w009678]
      exact w033732 w _ _ _ _ _ hu
        (w300608 D w δ h2' hap _ hη w458178 hD b _ _ _ w595136 hN w009678 (w713276 2) hP (w513829 2))
    · rw [if_neg w009678, if_neg w009678]
      have hb1 := h1 h0 w009678
      have hs : ![(algebraMap K F y • b) 0, (algebraMap K F y • b) 2,
          (algebraMap K F y • b) 1, (algebraMap K F y • b) 3] =
          algebraMap K F y • ![b 0, b 2, b 1, b 3] := by
        funext i
        fin_cases i <;> rfl
      rw [hs]
      have hs' : ∀ i, ![b 0, b 2, b 1, b 3] i = b (![0, 2, 1, 3] i) := by
        intro i
        fin_cases i <;> rfl
      have hsN : ∀ i, w (![b 0, b 2, b 1, b 3] i) ≤ n746359 w b := fun i => by
        rw [hs']; exact hN _
      have hsP : ∀ i j, w (v132842 D ![b 0, b 2, b 1, b 3] i j) ≤ f670928 D w b * n746359 w b ^ 2 := by
        intro i j
        simp only [v132842, hs']
        exact hP _ _
      have w387345 : m768693 D δ ![b 0, b 2, b 1, b 3] 2 = m768693 D δ b 1 := by
        simp only [m768693, w749502]
        rfl
      exact w033732 w _ _ _ _ _ hu
        (w300608 D w δ h2' hap _ hη w458178 hD _ _ _ _ w595136 hsN hb1 (w713276 1) hsP
          (w387345 ▸ w513829 1))

theorem w238807 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : v090508 2 w δ) (b : Fin 4 → F)
    (w713276 : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    max (w743370 D w δ (algebraMap K F y • b)) (w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2) =
      max (w743370 D w δ b) (w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2) := by
  refine w631944 D w δ h2 hap b w713276 y hy fun h0 w009678 => ?_
  have hs' : ∀ i, ![b 0, b 2, b 1, b 3] i = b (![0, 2, 1, 3] i) := by
    intro i
    fin_cases i <;> rfl
  have hsA : n746359 w ![b 0, b 2, b 1, b 3] = n746359 w b := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [hs']
        exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
    · refine Finset.sup_le fun i _ => ?_
      have h := fun j => Finset.le_sup (f := fun i => w (![b 0, b 2, b 1, b 3] i))
        (Finset.mem_univ j)
      fin_cases i
      · exact h 0
      · exact h 2
      · exact h 1
      · exact h 3
  have hq : ![b 0, b 2, b 1, b 3] 0 ^ 8 + ![b 0, b 2, b 1, b 3] 3 ^ 8 =
      ![b 0, b 2, b 1, b 3] 1 ^ 8 + ![b 0, b 2, b 1, b 3] 2 ^ 8 := by
    show b 0 ^ 8 + b 3 ^ 8 = b 2 ^ 8 + b 1 ^ 8
    rw [heq]
    ring
  have hc := w373330 w ![b 0, b 2, b 1, b 3] hq (by rw [hsA]; exact h0)
    (by rw [hsA]; exact w009678)
  rw [hsA] at hc
  exact hc

theorem w467671 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : v090508 2 w δ) (b : Fin 4 → F)
    (w713276 : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    max (w743370 D w δ (algebraMap K F y • b)) (w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2) =
      max (w743370 D w δ b) (w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2) :=
  w238807 D w δ h2 hap b w713276 y hy heq

theorem w806741 {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → Γ) (g : κ → Γ)
    (h1 : ∀ i, ∃ j, f i = g j) (h2 : ∀ j, ∃ i, g j = f i) :
    Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ := h1 i
    rw [hj]
    exact Finset.le_sup (Finset.mem_univ j)
  · refine Finset.sup_le fun j _ => ?_
    obtain ⟨i, hi⟩ := h2 j
    rw [hi]
    exact Finset.le_sup (Finset.mem_univ i)

theorem w265153 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c c' : Fin 4 → F)
    (p : Fin 4 → Fin 4) (hp : Function.Surjective p) (hc : ∀ i, c' i = c (p i))
    (hm : ∀ k, w (m768693 D δ c' k) = w (m768693 D δ c (p k))) :
    n746359 w c' = n746359 w c ∧ f670928 D w c' = f670928 D w c ∧ w874362 D w δ c' = w874362 D w δ c := by
  have hN : n746359 w c' = n746359 w c := by
    unfold n746359
    exact w806741 _ _ (fun i => ⟨p i, by rw [hc]⟩)
      (fun j => by obtain ⟨i, rfl⟩ := hp j; exact ⟨i, by rw [hc]⟩)
  refine ⟨hN, ?_, ?_⟩
  · unfold f670928
    rw [hN]
    congr 1
    exact w806741 _ _ (fun q => ⟨(p q.1, p q.2), by simp only [v132842, hc]⟩)
      (fun q => by
        obtain ⟨i, hi⟩ := hp q.1
        obtain ⟨j, hj⟩ := hp q.2
        exact ⟨(i, j), by simp only [v132842, hc, hi, hj]⟩)
  · unfold w874362
    exact w806741 _ _ (fun k => ⟨p k, by simp only [w544947, hm, hN]⟩)
      (fun k => by obtain ⟨i, rfl⟩ := hp k; exact ⟨i, by simp only [w544947, hm, hN]⟩)

theorem w501616 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, n746359 w (w021641 k c) = n746359 w c ∧ f670928 D w (w021641 k c) = f670928 D w c ∧
      w874362 D w δ (w021641 k c) = w874362 D w δ c) ∧
    (n746359 w ![c 0, c 2, c 1, c 3] = n746359 w c ∧ f670928 D w ![c 0, c 2, c 1, c 3] = f670928 D w c ∧
      w874362 D w δ ![c 0, c 2, c 1, c 3] = w874362 D w δ c) := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · exact ⟨rfl, rfl, rfl⟩
    · refine w265153 D w δ c _ ![1, 0, 3, 2] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> first
        | (congr 1; done)
        | (congr 1; rw [m768693, m768693]; congr 1
           simp [v015178, w021641, w023256, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
        | (rw [← Valuation.map_neg]; congr 1; rw [m768693, m768693, ← mul_neg]; congr 1
           simp [v015178, w021641, w023256, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
    · refine w265153 D w δ c _ ![2, 3, 0, 1] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> first
        | (congr 1; done)
        | (congr 1; rw [m768693, m768693]; congr 1
           simp [v015178, w021641, w023256, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
        | (rw [← Valuation.map_neg]; congr 1; rw [m768693, m768693, ← mul_neg]; congr 1
           simp [minor, w021641, w023256, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
    · refine w265153 D w δ c _ ![3, 2, 1, 0] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> first
        | (congr 1; done)
        | (congr 1; rw [m768693, m768693]; congr 1
           simp [v015178, w021641, w023256, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
        | (rw [← Valuation.map_neg]; congr 1; rw [m768693, m768693, ← mul_neg]; congr 1
           simp [v015178, w021641, w023256, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
  · refine w265153 D w δ c _ ![0, 2, 1, 3] (by decide)
      (fun i => by fin_cases i <;> rfl) (fun k => ?_)
    fin_cases k <;> first
      | (congr 1; done)
      | (congr 1; rw [m768693, m768693]; congr 1
         simp [v015178, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def, -mul_eq_mul_left_iff,
         -mul_eq_mul_right_iff] <;> ring1)
      | (rw [← Valuation.map_neg]; congr 1; rw [m768693, m768693, ← mul_neg]; congr 1
         simp [v015178, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def, -mul_eq_mul_left_iff,
         -mul_eq_mul_right_iff] <;> ring1)

theorem w616771 {F : Type} [Field F] (w : Valuation F Γ) {x : F} (h : w (x ^ 2) < 1) :
    w x < 1 := by
  by_contra hc
  push Not at hc
  exact absurd h (not_lt.mpr (by rw [w.map_pow]; exact one_le_pow₀ hc))

theorem w076688 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have h1 := w007279 w hζ
  have e2 : ∀ n : ℕ, w (2 * ζ ^ n) < 1 := fun n => by
    rw [w.map_mul, w.map_pow, h1, one_pow, mul_one]; exact h2
  have w560602 : w (ζ ^ 4 + 1) < 1 := w616771 w (by
    have e : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
    rw [e]; exact e2 4)
  have a2 : w (ζ ^ 2 + 1) < 1 := w616771 w (by
    have e : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [e]; exact w.map_add_lt w560602 (e2 2))
  exact w616771 w (by
    have e : (ζ - 1) ^ 2 = (ζ ^ 2 + 1) - 2 * ζ ^ 1 := by ring
    rw [e]; exact w.map_sub_lt a2 (e2 1))

theorem w408065 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) : w (δ (-2)) ≤ w 2 := by
  have hm1 : w (-1 : F) = 1 := by rw [w.map_neg, w.map_one]
  have w209487 : w 2 * w 2 ≤ w 2 := mul_le_of_le_one_left' h2.le
  have a1 := hap.mul 1 1
  have a2 := hap.mul (-1) (-1)
  have a3 := hap.mul (-1) 2
  have w560602 := hap.prime
  simp only [Nat.cast_ofNat, w.map_one, hm1, mul_one] at a1 a2 a3 w560602
  rw [one_mul] at a3
  have e : δ (-2) = (δ ((-1) * 2) - (-1) * δ 2 - 2 * δ (-1)) - (δ 2 - 2) - 2 +
      (δ ((-1) * (-1)) - (-1) * δ (-1) - (-1) * δ (-1)) + (δ 1 - 1 * δ 1 - 1 * δ 1) := by
    rw [show ((-1 : F) * 2) = -2 by norm_num, show ((-1 : F) * (-1)) = 1 by norm_num]
    ring
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_sub_le (w.map_sub_le (a3.trans w209487)
    (w560602.trans w209487)) le_rfl) a2) a1

theorem w892146 (hR : v667774) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h1 := w007279 w hζ
  have w503105 : w 2 ≠ 0 := (w.ne_zero_iff).mpr two_ne_zero
  have w043364 := (hR K F w δ h2 hap).2 ζ (w076688 w h2 hζ)
  rw [hζ, show (-1 : F) - 1 = -2 by norm_num] at w043364
  have hA : w (δ (-2) / 2) ≤ 1 := by
    rw [w.map_div, div_le_one₀ (zero_lt_iff.mpr w503105)]; exact w408065 w δ h2 hap
  have hB : w (ζ ^ 4 - 1) ≤ 1 :=
    w.map_sub_le (by rw [w.map_pow, h1, one_pow]) (by rw [w.map_one])
  have w821773 : w (2 * (ζ ^ 2 - 1)) ≤ 1 := by
    rw [w.map_mul]
    exact mul_le_one' h2.le (w.map_sub_le (by rw [w.map_pow, h1, one_pow]) (by rw [w.map_one]))
  have w221389 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]; exact mul_le_one' h2.le h2.le
  have w234689 : w (-2 : F) ≤ 1 := by rw [w.map_neg]; exact h2.le
  have hC := w043364.trans (max_le w821773 (max_le w221389 w234689))
  have e : 4 * ζ ^ 7 * δ ζ =
      δ (-2) / 2 - (ζ ^ 4 - 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
  have h7 : w (4 * ζ ^ 7 * δ ζ) = w (4 * δ ζ) := by
    rw [show 4 * ζ ^ 7 * δ ζ = ζ ^ 7 * (4 * δ ζ) by ring, w.map_mul, w.map_pow, h1, one_pow,
      one_mul]
  rw [← h7, e]
  exact w.map_sub_le (w.map_sub_le hA hB) hC

theorem w310022 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := w007279 w hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat, h1, one_mul] at hm
  have w336380 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      x * (4 * δ ζ) + 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) := by ring
  rw [e]
  refine w.map_add_le ?_ ?_
  · rw [w.map_mul]; exact mul_le_of_le_one_right' h4
  · rw [w.map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (w 2 * w x) := mul_le_mul' w336380 hm
      _ ≤ w x := by rw [one_mul]; exact mul_le_of_le_one_left' h2.le

theorem w254400 {F : Type} [Field F] (w : Valuation F Γ) {u X A P B Q : F} {N M : Γ}
    (hu : w u = 1) (hA : w A ≤ N) (hP : w P ≤ M) (hB : w B ≤ N) (hQ : w Q ≤ M) :
    w (u * X + A * P + B * Q) ≤ max (w X) (N * M) := by
  refine w.map_add_le (w.map_add_le ?_ ?_) ?_
  · rw [w.map_mul, hu, one_mul]; exact le_max_left _ _
  · rw [w.map_mul]; exact (mul_le_mul' hA hP).trans (le_max_right _ _)
  · rw [w.map_mul]; exact (mul_le_mul' hB hQ).trans (le_max_right _ _)

theorem w458293 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (w713276 : c 0 ≠ 0) {ζ : F} (hζ : ζ ^ 8 = -1)
    (hD : D ζ = 0) (hg : ∀ x, w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x) (k : Fin 4) :
    ∃ k', w (m768693 D δ (w002935 ζ 2 c) k) ≤
      max (w (m768693 D δ c k')) (n746359 w c * (f670928 D w c * n746359 w c ^ 2)) := by
  have h1 := w007279 w hζ
  have w618899 : ∀ i j, w (v132842 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by
    intro i j
    have hN2 : n746359 w c ^ 2 ≠ 0 := pow_ne_zero 2 (w702809 w c w713276).ne'
    unfold f670928
    rw [div_mul_cancel₀ _ hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hz : ∀ i j, w (ζ * v132842 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := fun i j => by
    rw [w.map_mul, h1, one_mul]; exact w618899 i j
  have w815141 : ∀ i j, w (-(ζ * v132842 D c i j)) ≤ f670928 D w c * n746359 w c ^ 2 := fun i j => by
    rw [w.map_neg]; exact hz i j
  have hn : ∀ i j, w (-v132842 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := fun i j => by
    rw [w.map_neg]; exact w618899 i j
  have hG : ∀ i, w (4 * (δ (ζ * c i) - ζ * δ (c i))) ≤ n746359 w c := fun i =>
    (hg (c i)).trans (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i))
  have h0 : w (0 : F) ≤ n746359 w c := by rw [w.map_zero]; exact zero_le
  have w783849 : w (0 : F) ≤ f670928 D w c * n746359 w c ^ 2 := by rw [w.map_zero]; exact zero_le
  have hu1 : w (-ζ) = 1 := by rw [w.map_neg, h1]
  have hu2 : w (-ζ ^ 2) = 1 := by rw [w.map_neg, w.map_pow, h1, one_pow]
  have hL : ∀ x, D (ζ * x) = ζ * D x := fun x => by
    rw [D.leibniz, hD, smul_zero, add_zero, smul_eq_mul]
  fin_cases k
  · refine ⟨0, ?_⟩
    have e : m768693 D δ (w002935 ζ 2 c) 0 = (-ζ ^ 2) * m768693 D δ c 0 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (ζ * v132842 D c 2 1) +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * (ζ * v132842 D c 3 2) := by
      simp [m768693, v015178, Matrix.det_fin_three, w002935, v132842, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (w254400 w hu2 (hG 3) (hz 2 1) (hG 1) (hz 3 2))
  · refine ⟨3, ?_⟩
    have e : m768693 D δ (w002935 ζ 2 c) 1 = (-ζ) * m768693 D δ c 3 +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * v132842 D c 0 2 + 0 * 0 := by
      simp [m768693, v015178, Matrix.det_fin_three, w002935, v132842, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (w254400 w hu1 (hG 1) (w618899 0 2) h0 w783849)
  · refine ⟨2, ?_⟩
    have e : m768693 D δ (w002935 ζ 2 c) 2 = (-ζ ^ 2) * m768693 D δ c 2 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (-(ζ * v132842 D c 0 1)) +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * (ζ * v132842 D c 0 3) := by
      simp [m768693, v015178, Matrix.det_fin_three, w002935, v132842, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (w254400 w hu2 (hG 3) (w815141 0 1) (hG 1) (hz 0 3))
  · refine ⟨1, ?_⟩
    have e : m768693 D δ (w002935 ζ 2 c) 3 = (-ζ) * m768693 D δ c 1 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (-v132842 D c 0 2) + 0 * 0 := by
      simp [m768693, v015178, Matrix.det_fin_three, w002935, v132842, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (w254400 w hu1 (hG 3) (hn 0 2) h0 w783849)

theorem w125739 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (c : Fin 4 → F) (w713276 : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) :
    n746359 w (w002935 (algebraMap K F y) 2 c) = n746359 w c ∧
      max (f670928 D w (w002935 (algebraMap K F y) 2 c)) (w874362 D w δ (w002935 (algebraMap K F y) 2 c)) ≤
        max (f670928 D w c) (w874362 D w δ c) := by
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have hD : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have hch : w002935 (algebraMap K F y) 2 c = v157470 c (algebraMap K F y) (2, false) := by
    simp [v157470, v992182]
  have hN : n746359 w (w002935 (algebraMap K F y) 2 c) = n746359 w c := by
    rw [hch]; exact w722681 w c hζ (2, false)
  refine ⟨hN, ?_⟩
  rw [hch, w357909 D w c hζ hD, ← hch]
  refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
  have h4 := w892146 hR K w δ h2 hap hζ
  have hpos := w702809 w c (w713276 0)
  have hp3 : 0 < n746359 w c ^ 3 := zero_lt_iff.mpr (pow_ne_zero 3 hpos.ne')
  obtain ⟨k', hk⟩ :=
    w458293 D w δ c (w713276 0) hζ hD (w310022 w δ h2 hap hζ h4) k
  unfold w544947
  rw [hN, div_le_iff₀ hp3]
  refine hk.trans (max_le ?_ ?_)
  · have hj : w544947 D w δ c k' ≤ w874362 D w δ c := Finset.le_sup (f := w544947 D w δ c) (Finset.mem_univ k')
    unfold w544947 at hj
    rw [div_le_iff₀ hp3] at hj
    exact hj.trans (mul_le_mul' (le_max_right _ _) le_rfl)
  · have w694113 : n746359 w c * (f670928 D w c * n746359 w c ^ 2) = f670928 D w c * n746359 w c ^ 3 := by
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [w694113]; exact mul_le_mul' (le_max_left _ _) le_rfl

theorem w916387 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 8 + y ^ 8) < N ^ 8) : (w x = N ↔ w y = N) := by
  constructor
  · intro w254376
    by_contra w328037
    have hlt : w (y ^ 8) < w (x ^ 8) := by
      rw [w.map_pow, w.map_pow, w254376]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hy w328037) zero_le (by norm_num)
    rw [w.map_add_eq_of_lt_left hlt, w.map_pow, w254376] at h
    exact lt_irrefl _ h
  · intro w328037
    by_contra w254376
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [w.map_pow, w.map_pow, w328037]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hx w254376) zero_le (by norm_num)
    rw [w.map_add_eq_of_lt_right hlt, w.map_pow, w328037] at h
    exact lt_irrefl _ h

theorem w896802 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (ha : ∀ i, a i ≠ 0) (q : Fin 3 × Bool)
    (h0 : w (a (w556313 q 0)) < n746359 w a) (h1 : w (a (w556313 q 1)) < n746359 w a) :
    e721402 w (v157470 a ζ q) < 1 := by
  unfold e721402
  rw [div_lt_one₀ (w702809 w _ (w082733 a hζ ha q 0)), max_lt_iff,
    w691937 w a hζ, w691937 w a hζ, w722681 w a hζ]
  exact ⟨h0, h1⟩

theorem w611567 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hs : w897359 D a) (s : Bool) :
    v641011 (v157470 a ζ (2, s)) = a 0 ^ 8 + a 3 ^ 8 := by
  cases s
  · simp [v157470, v992182, w002935, v641011]
    linear_combination (-(a 3 ^ 8)) * hζ
  · simp [v157470, v992182, w002935, w023256, v641011]
    linear_combination (-(a 1 ^ 8)) * hζ - hs.eq

theorem w390870 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : w897359 D a)
    (s : Bool) (hq : w022940 D w δ (v157470 a ζ (2, s))) (k : Fin 4) :
    ¬ (w (w021641 k a 0) ≠ n746359 w a ∧ w (w021641 k a 2) ≠ n746359 w a) := by
  have hle : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  obtain ⟨w450000, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (a i))
  have hk' : n746359 w a = w (a w450000) := hk
  have key : ¬ (w (a 0) ≠ n746359 w a ∧ w (a 2) ≠ n746359 w a) ∧
      ¬ (w (a 1) ≠ n746359 w a ∧ w (a 3) ≠ n746359 w a) := by
    unfold w022940 at hq
    split_ifs at hq with hem
    · have w713276 : ∀ c : Fin 3 × Bool, c ≠ (2, s) → ¬ e721402 w (v157470 a ζ c) < 1 :=
        fun c hc h => hc (w088922 w a ζ hζ hs c (2, s) h hem)
      constructor
      · rintro ⟨h0, h2⟩
        exact w713276 (1, false) (by cases s <;> decide)
          (w896802 w a hζ hs.ne (1, false) (lt_of_le_of_ne (hle 0) h0)
            (lt_of_le_of_ne (hle 2) h2))
      · rintro ⟨h1, h3⟩
        exact w713276 (1, true) (by cases s <;> decide)
          (w896802 w a hζ hs.ne (1, true) (lt_of_le_of_ne (hle 1) h1)
            (lt_of_le_of_ne (hle 3) h3))
    · obtain ⟨-, hnb, -, -⟩ := hq
      have hpos := w702809 w _ (w082733 a hζ hs.ne (2, s) 0)
      unfold o097893 at hnb
      rw [div_lt_one₀ (pow_pos hpos 8), w611567 a hζ hs s,
        w722681 w a hζ] at hnb
      have w958878 : w (a 1 ^ 8 + a 2 ^ 8) < n746359 w a ^ 8 := by rw [← hs.eq]; exact hnb
      have w973938 := w916387 w _ _ _ (hle 0) (hle 3) hnb
      have w824796 := w916387 w _ _ _ (hle 1) (hle 2) w958878
      have w264725 : ¬ (w (a 0) ≠ n746359 w a ∧ w (a 1) ≠ n746359 w a ∧ w (a 2) ≠ n746359 w a ∧
          w (a 3) ≠ n746359 w a) := by
        rintro ⟨h0, h1, h2, h3⟩
        fin_cases w450000
        · exact h0 hk'.symm
        · exact h1 hk'.symm
        · exact h2 hk'.symm
        · exact h3 hk'.symm
      constructor
      · rintro ⟨h0, h2⟩
        exact w264725 ⟨h0, fun h => h2 (w824796.mp h), h2, fun h => h0 (w973938.mpr h)⟩
      · rintro ⟨h1, h3⟩
        exact w264725 ⟨fun h => h3 (w973938.mp h), h1, fun h => h1 (w824796.mpr h), h3⟩
  rintro ⟨hA, hB⟩
  fin_cases k
  · exact key.1 ⟨by simpa [w021641] using hA, by simpa [w021641] using hB⟩
  · exact key.2 ⟨by simpa [w021641] using hA, by simpa [w021641] using hB⟩
  · exact key.1 ⟨by simpa [w021641, w023256] using hB, by simpa [w021641, w023256] using hA⟩
  · exact key.2 ⟨by simpa [w021641] using hB, by simpa [w021641] using hA⟩

theorem w029218 {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [w.map_mul, hu, one_mul]
  rcases le_or_gt (N * w x) E with hx | hx
  · rcases le_or_gt (N * w y) E with hy' | hy'
    · rw [max_eq_right hx, max_eq_right hy']
    · have hlt : w (x - u * y) < w (u * y) := by
        by_contra hc
        push_neg at hc
        rw [hy] at hc
        exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hy')
      have := w.map_eq_of_sub_lt (x := u * y) (y := x) hlt
      rw [this, hy] at hx
      exact absurd hx (not_le.mpr hy')
  · have hlt : w (u * y - x) < w x := by
      rw [w.map_sub_swap]
      by_contra hc
      push_neg at hc
      exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hx)
    have := w.map_eq_of_sub_lt hlt
    rw [hy] at this
    rw [this]

theorem w586450 {x y E E' : Γ} (h : max x E' = max y E') (hE : E' ≤ E) :
    max x E = max y E := by
  have e : ∀ t : Γ, max t E = max (max t E') E := fun t => by rw [max_assoc, max_eq_right hE]
  rw [e x, h, ← e y]

theorem w149433 (f g : Fin 4 → Γ) (π : Fin 4 → Fin 4) (hπ : Function.Bijective π)
    (E : Γ) (h : ∀ k, max (f k) E = max (g (π k)) E) :
    max (Finset.univ.sup f) E = max (Finset.univ.sup g) E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    calc f k ≤ max (f k) E := le_max_left _ _
      _ = max (g (π k)) E := h k
      _ ≤ _ := max_le_max (Finset.le_sup (f := g) (Finset.mem_univ _)) le_rfl
  · refine max_le (Finset.sup_le fun j _ => ?_) (le_max_right _ _)
    obtain ⟨k, rfl⟩ := hπ.2 j
    calc g (π k) ≤ max (g (π k)) E := le_max_left _ _
      _ = max (f k) E := (h k).symm
      _ ≤ _ := max_le_max (Finset.le_sup (f := f) (Finset.mem_univ _)) le_rfl

theorem w793907 {x y E c : Γ} (h : max x E = max y E) (hc : c ≠ 0) (hE : w553964 E ≤ w553964 c) :
    w553964 (max x c) = w553964 (max y c) := by
  have key : ∀ t : Γ, t ≤ E → w553964 (max t c) = w553964 c := fun t ht => by
    by_cases w846707 : t = 0
    · rw [w846707, max_eq_right zero_le]
    · rw [w313055 w846707 hc]
      exact max_eq_right (le_trans (w599189 w846707 ht) hE)
  rcases le_total x E with hx | hx
  · have hy : y ≤ E := by
      have := le_max_left y E
      rwa [← h, max_eq_right hx] at this
    rw [key x hx, key y hy]
  · rcases le_total y E with hy | hy
    · have hx' : x ≤ E := by
        have := le_max_left x E
        rwa [h, max_eq_right hy] at this
      rw [key x hx', key y hy]
    · rw [max_eq_left hx, max_eq_left hy] at h
      rw [h]

theorem w350362 {F : Type} [Field F] (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) :
    w021641 k a 0 ^ 8 + w021641 k a 3 ^ 8 = w021641 k a 1 ^ 8 + w021641 k a 2 ^ 8 := by
  fin_cases k <;> simp [w021641, w023256] <;>
    first | linear_combination heq | linear_combination -heq

theorem w402210 {F : Type} [Field F] (a : Fin 4 → F) (w713276 : ∀ j, a j ≠ 0)
    (k j : Fin 4) : w021641 k a j ≠ 0 := by
  fin_cases k <;> fin_cases j <;> simp [w021641, w023256, w713276]

theorem w490818 {F : Type} [Field F] (ζ : F) (c : Fin 4 → F) :
    w002935 ζ 1 c = ![c 0, c 2, c 1, c 3] := by
  simp [w002935]

theorem w812094 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (k : Fin 4) :
    w021641 k (w002935 ζ 1 a) = w002935 ζ 1 (w021641 (![0, 2, 1, 3] k) a) := by
  fin_cases k <;> funext j <;> fin_cases j <;> simp [w021641, w002935, w023256]

theorem w575588 {F : Type} [Field F] (ζ : F) (hζ : ζ ≠ 0) (a : Fin 4 → F) :
    w021641 0 (w002935 ζ 2 a) = w002935 ζ 2 (w021641 0 a) ∧
    w021641 1 (w002935 ζ 2 a) = ζ • w002935 ζ⁻¹ 2 (w021641 3 a) ∧
    w021641 2 (w002935 ζ 2 a) = w002935 ζ 2 (w021641 2 a) ∧
    w021641 3 (w002935 ζ 2 a) = ζ • w002935 ζ⁻¹ 2 (w021641 1 a) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;>
    simp [w021641, w002935, w023256, hζ]

theorem w506167 {F : Type} (c : Fin 4 → F) : ![c 0, c 1, c 2, c 3] = c := by
  funext j; fin_cases j <;> rfl

theorem w074123 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (ζ : F) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (w713276 : ∀ j, c j ≠ 0) :
    max (w743370 D w δ (w002935 ζ 1 c)) (w 2 * max (f670928 D w c) (w874362 D w δ c) ^ 2) =
      max (w743370 D w δ c) (w 2 * max (f670928 D w c) (w874362 D w δ c) ^ 2) := by
  rw [w490818]
  have hnA := (w501616 D w δ c).2.1
  unfold w743370
  rw [hnA]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, w506167]
  by_cases h0 : w (c 0) = n746359 w c
  · rw [if_pos h0, if_pos h0, w806107]
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : w (c 1) = n746359 w c
    · rw [if_pos h1]
      by_cases w957186 : w (c 2) = n746359 w c
      · rw [if_pos w957186]
        have hb := w190768 hR D w δ h2 hap c heq w713276
          (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)) h0) h1 w957186
        refine w029218 w _ _ _ _ 1 w.map_one ?_
        rw [one_mul, w.map_sub_swap]
        exact hb
      · rw [if_neg w957186]
    · rw [if_neg h1, if_pos (w373330 w c heq h0 h1)]

theorem w668632 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (w713276 : ∀ j, c j ≠ 0) (y : K)
    (hy : y ^ 8 = -1) (hx : ¬ (w (c 0) ≠ n746359 w c ∧ w (c 2) ≠ n746359 w c)) :
    max (w743370 D w δ (w002935 (algebraMap K F y) 2 c)) (w 2 * max (f670928 D w c) (w874362 D w δ c) ^ 2) =
      max (w743370 D w δ c) (w 2 * max (f670928 D w c) (w874362 D w δ c) ^ 2) := by
  obtain ⟨hnA, -⟩ := w125739 hR D w δ h2 hap c w713276 y hy
  have w055743 : w002935 (algebraMap K F y) 2 c 0 = c 0 := by simp [w002935]
  have hb2 : w002935 (algebraMap K F y) 2 c 2 = c 2 := by simp [w002935]
  unfold w743370
  rw [hnA, w055743, hb2]
  by_cases h0 : w (c 0) = n746359 w c
  · rw [if_pos h0, if_pos h0]
    obtain ⟨u, hu, hb⟩ := w329834 hR D w δ h2 hap c heq w713276 y hy h0
    exact w029218 w _ _ _ _ u hu hb
  · have w957186 : w (c 2) = n746359 w c := by
      by_contra h
      exact hx ⟨h0, h⟩
    rw [if_neg h0, if_neg h0, if_pos w957186, if_pos w957186]
    obtain ⟨u, hu, hb⟩ := w644753 hR D w δ h2 hap c heq w713276 y hy
      (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)) h0) w957186
    exact w029218 w _ _ _ _ u hu hb

theorem w939716 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (w713276 : ∀ j, c j ≠ 0) (y y' : K)
    (hy : y ^ 8 = -1) (hy' : y' ^ 8 = -1) (hx : ¬ (w (c 0) ≠ n746359 w c ∧ w (c 2) ≠ n746359 w c)) :
    max (w743370 D w δ (algebraMap K F y' • w002935 (algebraMap K F y) 2 c))
        (w 2 * max (f670928 D w c) (w874362 D w δ c) ^ 2) =
      max (w743370 D w δ c) (w 2 * max (f670928 D w c) (w874362 D w δ c) ^ 2) := by
  have w156631 : ∀ j, w002935 (algebraMap K F y) 2 c j ≠ 0 := by
    have hy0 : algebraMap K F y ≠ 0 := by
      intro h0
      have : y = 0 := (algebraMap K F).injective (by rw [h0, map_zero])
      rw [this] at hy
      norm_num at hy
    intro j
    fin_cases j <;> simp [w002935, w713276, hy0]
  have w155652 : w002935 (algebraMap K F y) 2 c 0 ^ 8 + w002935 (algebraMap K F y) 2 c 3 ^ 8 =
      w002935 (algebraMap K F y) 2 c 1 ^ 8 + w002935 (algebraMap K F y) 2 c 2 ^ 8 := by
    have w634868 : algebraMap K F y ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
    have e0 : w002935 (algebraMap K F y) 2 c 0 = c 0 := by simp [w002935]
    have e1 : w002935 (algebraMap K F y) 2 c 1 = algebraMap K F y * c 3 := by simp [w002935]
    have e2 : w002935 (algebraMap K F y) 2 c 2 = c 2 := by simp [w002935]
    have w694113 : w002935 (algebraMap K F y) 2 c 3 = algebraMap K F y * c 1 := by simp [w002935]
    rw [e0, e1, e2, w694113]
    linear_combination heq + (c 1 ^ 8 - c 3 ^ 8) * w634868
  have hF := w467671 D w δ h2 hap _ w156631 y' hy' w155652
  have hle := (w125739 hR D w δ h2 hap c w713276 y hy).2
  have hF' := w586450 hF (mul_le_mul' le_rfl (pow_le_pow_left' hle 2))
  rw [hF']
  exact w668632 hR D w δ h2 hap c heq w713276 y hy hx

theorem w484105 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a e : Fin 4 → F) (k : Fin 4) :
    v015178 D a e k = e (k.succAbove 0) * v132842 D a (k.succAbove 1) (k.succAbove 2) -
      e (k.succAbove 1) * v132842 D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 2) * v132842 D a (k.succAbove 0) (k.succAbove 1) := by
  unfold v015178 v132842
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem w186192 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b b' : Fin 4 → F) (φ : F) (k : Fin 4) :
    v015178 D a b k - v015178 D a b' k = v015178 D a (fun i => b i - b' i - φ * D (a i)) k := by
  rw [w484105, w484105, w484105]
  unfold v132842
  ring

theorem w580140 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a e : Fin 4 → F) (C : Γ)
    (he : ∀ i, w (e i) ≤ C) (k : Fin 4) :
    w (v015178 D a e k) ≤ C * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2) := by
  rw [w484105]
  have hp : ∀ i j, w (v132842 D a i j) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2) := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2)) (Finset.mem_univ (i, j))
  have ht : ∀ i j l, w (e i * v132842 D a j l) ≤
      C * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2) := fun i j l => by
    rw [w.map_mul]
    exact mul_le_mul' (he i) (hp j l)
  exact w.map_add_le (w.map_sub_le (ht _ _ _) (ht _ _ _)) (ht _ _ _)

theorem w372143 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (E : Γ)
    (h : w (x - y) ≤ E) : max (w x) E = max (w y) E := by
  rcases le_or_gt (w x) E with hx | hx
  · have hy : w y ≤ E := by
      have e : y = x - (x - y) := by ring
      rw [e]
      exact w.map_sub_le hx h
    rw [max_eq_right hx, max_eq_right hy]
  · have hlt : w (y - x) < w x := by
      rw [w.map_sub_swap]
      exact lt_of_le_of_lt h hx
    rw [w.map_eq_of_sub_lt hlt]

theorem w515185 (x y N : Γ) : max x y / N = max (x / N) (y / N) := by
  have hm : ∀ s t : Γ, s ≤ t → s / N ≤ t / N := fun s t h => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul' h le_rfl
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (hm x y h)]
  · rw [max_eq_left h, max_eq_left (hm y x h)]

theorem w326231 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (a : Fin 4 → F) (φ : F) (C : Γ)
    (hC : C ≤ 1) (h4 : w 4 ≤ 1) (hnA : n746359 w a ≠ 0)
    (hφ : ∀ i, w (δ' (a i) - δ (a i) - φ * D (a i)) ≤ C * w (a i)) (k : Fin 4) :
    max (w544947 D w δ' a k) (f670928 D w a) = max (w544947 D w δ a k) (f670928 D w a) := by
  have he : ∀ i, w ((δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) ≤ n746359 w a := fun i => by
    refine le_trans (hφ i) ?_
    calc C * w (a i) ≤ 1 * n746359 w a :=
          mul_le_mul' hC (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i))
      _ = n746359 w a := one_mul _
  have hb : w (m768693 D δ' a k - m768693 D δ a k) ≤ f670928 D w a * n746359 w a ^ 3 := by
    have e1 : m768693 D δ' a k - m768693 D δ a k =
        4 * v015178 D a (fun i => (δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) k := by
      unfold m768693
      rw [← w186192 D a (δ' ∘ a) (δ ∘ a) φ k]
      ring
    have e2 : f670928 D w a * n746359 w a ^ 3 =
        n746359 w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2) := by
      unfold f670928
      rw [show n746359 w a ^ 3 = n746359 w a ^ 2 * n746359 w a from pow_succ _ 2, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 2 hnA), mul_comm]
    rw [e1, e2, w.map_mul]
    calc w 4 * w (v015178 D a (fun i => (δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) k) ≤
          1 * (n746359 w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2)) :=
        mul_le_mul' h4 (w580140 D w a _ _ he k)
      _ = _ := one_mul _
  have hc := w372143 w _ _ _ hb
  have hN : n746359 w a ^ 3 ≠ 0 := pow_ne_zero 3 hnA
  unfold w544947
  calc max (w (m768693 D δ' a k) / n746359 w a ^ 3) (f670928 D w a) =
        max (w (m768693 D δ' a k) / n746359 w a ^ 3) (f670928 D w a * n746359 w a ^ 3 / n746359 w a ^ 3) := by
        rw [mul_div_cancel_right₀ _ hN]
    _ = max (w (m768693 D δ' a k)) (f670928 D w a * n746359 w a ^ 3) / n746359 w a ^ 3 :=
        (w515185 _ _ _).symm
    _ = max (w (m768693 D δ a k)) (f670928 D w a * n746359 w a ^ 3) / n746359 w a ^ 3 := by rw [hc]
    _ = max (w (m768693 D δ a k) / n746359 w a ^ 3) (f670928 D w a * n746359 w a ^ 3 / n746359 w a ^ 3) :=
        w515185 _ _ _
    _ = _ := by rw [mul_div_cancel_right₀ _ hN]

theorem w998175 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (a : Fin 4 → F) (hs : w897359 D a) (d : S.Dir) :
    w553964 (max (f670928 D (S.w d) a) (w874362 D (S.w d) (S.δ d) a)) =
      w553964 (max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a)) := by
  have hw : ∀ g, w249114 (S.w d g) (S.w579066 g) := fun g => w171405 S d g
  have s1 := (w515370 D hw a).max (w231141 D hw (S.δ d) a)
  rw [s1.2]
  congr 1
  obtain ⟨φ, hφ⟩ := S.compat d
  have h2 : S.w579066 2 < 1 := S.small
  have h4 : S.w579066 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, S.w579066.map_mul]
    exact mul_le_one' h2.le h2.le
  have hnA : n746359 S.w579066 a ≠ 0 := by
    intro h
    have h0 : S.w579066 (a 0) ≤ n746359 S.w579066 a :=
      Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ 0)
    rw [h] at h0
    exact hs.ne 0 ((map_eq_zero _).mp (le_antisymm h0 zero_le))
  have key : ∀ k, max (w544947 D S.w579066 (S.δ d) a k) (f670928 D S.w579066 a) =
      max (w544947 D S.w579066 S.δ0 a k) (f670928 D S.w579066 a) := fun k =>
    w326231 D S.w579066 S.δ0 (S.δ d) a φ _ S.small.le h4 hnA (fun i => hφ (a i)) k
  unfold w874362
  rw [max_comm, max_comm (f670928 D S.w579066 a)]
  exact w149433 _ _ id Function.bijective_id _ key

theorem w462233 (hR : v667774) (hC : Choice) (hT : v108580) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a)
    (hB : v475981 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (i : Fin 3) (hi : i ≠ 0) (s : Bool)
    (hq : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (i, s)))
    (nd : ¬ w262278 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (i, s))) :
    w553964 (max (w130820 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (i, false))) (S.w579066 2 * X)) =
      w553964 (max (w130820 D (S.w d) (S.δ d) a) (S.w579066 2 * X)) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w682118 : S.w d 2 < 1 := by rw [w263880 S d]; exact S.small
  have w931967 := S.ap d
  have heq := hs.eq
  have w713276 := hs.ne
  have w333658 : algebraMap K F z ≠ 0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  have hG : ∀ k, S.w d 2 * max (f670928 D (S.w d) (w021641 k a)) (w874362 D (S.w d) (S.δ d) (w021641 k a)) ^ 2
      = S.w d 2 * max (f670928 D (S.w d) a) (w874362 D (S.w d) (S.δ d) a) ^ 2 := fun k => by
    obtain ⟨-, e1, e2⟩ := (w501616 D (S.w d) (S.δ d) a).1 k
    rw [e1, e2]
  have hch : v157470 a (algebraMap K F z) (i, false) = w002935 (algebraMap K F z) i a := by
    simp [v157470, v992182]
  have key : max (w130820 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (i, false)))
      (S.w d 2 * max (f670928 D (S.w d) a) (w874362 D (S.w d) (S.δ d) a) ^ 2) =
      max (w130820 D (S.w d) (S.δ d) a)
      (S.w d 2 * max (f670928 D (S.w d) a) (w874362 D (S.w d) (S.δ d) a) ^ 2) := by
    unfold w130820
    rw [hch]
    have hi' : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
    rcases hi' with rfl | rfl
    · refine w149433 _ _ ![0, 2, 1, 3] (by decide) _ fun k => ?_
      show max (w743370 D (S.w d) (S.δ d) (w021641 k (w002935 (algebraMap K F z) 1 a))) _ =
        max (w743370 D (S.w d) (S.δ d) (w021641 (![0, 2, 1, 3] k) a)) _
      rw [w812094, ← hG (![0, 2, 1, 3] k)]
      exact w074123 hR D _ _ w682118 w931967 _ _ (w350362 a heq _)
        (w402210 a w713276 _)
    · have hx : ∀ k, ¬ (S.w d (w021641 k a 0) ≠ n746359 (S.w d) (w021641 k a) ∧
          S.w d (w021641 k a 2) ≠ n746359 (S.w d) (w021641 k a)) := fun k => by
        rw [((w501616 D (S.w d) (S.δ d) a).1 k).1]
        exact w390870 (S.w d) (S.δ d) a _ hζ hs s hq k
      obtain ⟨w450000, w456038, w475049, w303567⟩ := w575588 _ w333658 a
      have hzi : (algebraMap K F z)⁻¹ = algebraMap K F z⁻¹ := (map_inv₀ _ _).symm
      have w027199 : z⁻¹ ^ 8 = -1 := by rw [inv_pow, hz]; norm_num
      have w568829 := fun k => w350362 a heq k
      have w183657 := fun k => w402210 a w713276 k
      refine w149433 _ _ ![0, 3, 2, 1] (by decide) _ fun k => ?_
      fin_cases k
      · show max (w743370 D (S.w d) (S.δ d) (w021641 0 (w002935 (algebraMap K F z) 2 a))) _ =
          max (w743370 D (S.w d) (S.δ d) (w021641 0 a)) _
        rw [w450000, ← hG 0]
        exact w668632 hR D _ _ w682118 w931967 _ (w568829 0) (w183657 0) z hz (hx 0)
      · show max (w743370 D (S.w d) (S.δ d) (w021641 1 (w002935 (algebraMap K F z) 2 a))) _ =
          max (w743370 D (S.w d) (S.δ d) (w021641 3 a)) _
        rw [w456038, hzi, ← hG 3]
        exact w939716 hR D _ _ w682118 w931967 _ (w568829 3) (w183657 3) z⁻¹ z w027199 hz (hx 3)
      · show max (w743370 D (S.w d) (S.δ d) (w021641 2 (w002935 (algebraMap K F z) 2 a))) _ =
          max (w743370 D (S.w d) (S.δ d) (w021641 2 a)) _
        rw [w475049, ← hG 2]
        exact w668632 hR D _ _ w682118 w931967 _ (w568829 2) (w183657 2) z hz (hx 2)
      · show max (w743370 D (S.w d) (S.δ d) (w021641 3 (w002935 (algebraMap K F z) 2 a))) _ =
          max (w743370 D (S.w d) (S.δ d) (w021641 1 a)) _
        rw [w303567, hzi, ← hG 1]
        exact w939716 hR D _ _ w682118 w931967 _ (w568829 1) (w183657 1) z⁻¹ z w027199 hz (hx 1)
  have w739633 : S.w579066 2 ≠ 0 := (S.w579066.ne_zero_iff).mpr two_ne_zero
  have hc : S.w579066 2 * X ≠ 0 := mul_ne_zero w739633 hB.1
  refine w793907 key hc ?_
  have w646646 : max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (w402923 S.w579066 a hs)) (le_max_left _ _))
  have w588167 : max (f670928 D (S.w d) a) (w874362 D (S.w d) (S.δ d) a) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (w402923 (S.w d) a hs)) (le_max_left _ _))
  have x0 : w486531 D S.w579066 S.δ0 a (algebraMap K F z) =
      max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ^ 4 := by
    unfold w486531
    rw [dif_neg h0, dif_neg (fun h => m0 h.choose h.choose_spec)]
  have w658438 : max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ^ 2 ≤ X := by
    by_contra hlt
    push_neg at hlt
    have h4 := hB.2.2.1
    rw [x0] at h4
    have := pow_lt_pow_left₀ hlt zero_le (by norm_num : (2 : ℕ) ≠ 0)
    rw [← pow_mul] at this
    exact absurd h4 (not_le.mpr this)
  have w476398 : ∀ t : Γ, t ≠ 0 → w553964 (t ^ 2) = 2 * w553964 t := fun t ht => by
    rw [pow_two, w309752 ht ht]; ring
  rw [w263880 S d, w309752 w739633 (pow_ne_zero 2 w588167), w309752 w739633 hB.1, w476398 _ w588167,
    w998175 S a hs d, ← w476398 _ w646646]
  linarith [w599189 (pow_ne_zero 2 w646646) w658438]

theorem w298739 (hR : v667774) (hC : Choice) (hT : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a)
    (hB : v475981 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (hd : ∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)) :
    w553964 (max (v676901 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.w579066 2 * X)) =
      w553964 (max (v676901 D S.w579066 S.δ0 a (algebraMap K F z)) (S.w579066 2 * X)) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w682118 : S.w d 2 < 1 := by rw [w263880 S d]; exact S.small
  have w742565 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) w682118 (S.ap d) hζ hs
  obtain ⟨⟨i, s⟩, hq⟩ := hd
  have w121947 := ((w742565 (i, s)).2 hq).2.1
  have w055743 := w082733 a hζ hs.ne (i, s) 0
  have hem := w105503 S.w579066 _ w055743
  by_cases M0 : ∃ q, e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1
  · have w145165 : (i, s) = M0.choose := w924602 S a hζ hs d _ _ M0.choose_spec hq
    have hc : e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) < 1 := w145165 ▸ M0.choose_spec
    have x0 : w486531 D S.w579066 S.δ0 a (algebraMap K F z) =
        max (w153357 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 a)
          (w544947 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) 2 ^ 2) ^ 2 := by
      unfold w486531; rw [dif_neg h0, dif_pos M0, ← w145165]
    have nR : ¬ w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) := fun r => h0 ⟨_, r⟩
    unfold w022940 at nR
    rw [if_pos hc, w357909 D S.w579066 a hζ hD] at nR
    have w800715 : (e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 a) ^ 4 ≤
        w486531 D S.w579066 S.δ0 a (algebraMap K F z) := by
      rw [x0]
      by_cases hp : w153357 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) <
          e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 a
      · have hm := not_lt.mp (fun h => nR ⟨hp, h⟩)
        calc (e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 a) ^ 4
            = ((e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 a) ^ 2) ^ 2 := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ (w544947 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) 2 ^ 2) ^ 2 :=
            pow_le_pow_left' (pow_le_pow_left' hm 2) 2
          _ ≤ _ := pow_le_pow_left' (le_max_right _ _) 2
      · have hp' := not_lt.mp hp
        calc (e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 a) ^ 4
            = e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 2 *
              (e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 a * f670928 D S.w579066 a) ^ 2 := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ (e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 a * f670928 D S.w579066 a) ^ 2 :=
            mul_le_of_le_one_left' (pow_le_one' hem 2)
          _ ≤ (w153357 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 a) ^ 2 :=
            pow_le_pow_left' (mul_le_mul' hp' le_rfl) 2
          _ ≤ _ := pow_le_pow_left' (le_max_left _ _) 2
    have nd := w900986 hC hT S a z X hz hs d (i, s) hq w800715
    have e0 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) =
        w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) := by
      unfold v676901; rw [dif_neg h0, dif_pos M0, ← w145165]
    rw [w121947, w049026, if_neg nd, e0]
    exact w476422 hR hC hT S a z X hz hs hB d (i, s) (Or.inr ⟨h0, Or.inl hc⟩)
      (fun q r _ => h0 ⟨q, r⟩)
  · have x0 : w486531 D S.w579066 S.δ0 a (algebraMap K F z) =
        max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ^ 4 := by
      unfold w486531; rw [dif_neg h0, dif_neg M0]
    have w800715 : (e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 a) ^ 4 ≤
        w486531 D S.w579066 S.δ0 a (algebraMap K F z) := by
      rw [x0]
      calc (e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 a) ^ 4 ≤ f670928 D S.w579066 a ^ 4 :=
            pow_le_pow_left' (mul_le_of_le_one_left' hem) 4
        _ ≤ _ := pow_le_pow_left' (le_max_left _ _) 4
    have nd := w900986 hC hT S a z X hz hs d (i, s) hq w800715
    have e0 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) = w130820 D S.w579066 S.δ0 a := by
      unfold v676901; rw [dif_neg h0, dif_neg M0]
    have B := w476422 hR hC hT S a z X hz hs hB d (0, false)
      (Or.inr ⟨h0, Or.inr ⟨rfl, fun q h => M0 ⟨q, h⟩⟩⟩) (fun q r _ => h0 ⟨q, r⟩)
    rw [w240262] at B
    rw [w121947, w049026, if_neg nd, e0, w370056 D (S.w d) (S.δ d) a _ i s, ← B]
    by_cases hi : i = 0
    · subst hi; rw [w240262]
    · exact w462233 hR hC hT S a z X hz hs hB d h0 (fun q h => M0 ⟨q, h⟩) i hi s hq nd

theorem w569048 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
  simp [Fin.univ_succ, Finset.sup_insert]

theorem w268019 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w ![c 0, c 2, c 1, c 3] = n746359 w c := by
  simp only [n746359, w569048]
  simp
  rw [max_left_comm (w (c 2))]

theorem w007704 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    n746359 w (w021641 k c) = n746359 w c := by
  fin_cases k <;> simp [w021641, w023256, n746359, w569048] <;> ac_rfl

theorem w332500 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : w104755 D δ ![c 0, c 2, c 1, c 3] = w104755 D δ c := by
  simp only [w104755, m768693, v015178, v132842, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem w642649 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (h : w (c 1) = n746359 w c ↔ w (c 2) ≠ n746359 w c) :
    w743370 D w δ ![c 0, c 2, c 1, c 3] = w743370 D w δ c := by
  have hs : (![(![c 0, c 2, c 1, c 3] : Fin 4 → F) 0, (![c 0, c 2, c 1, c 3] : Fin 4 → F) 2,
      (![c 0, c 2, c 1, c 3] : Fin 4 → F) 1,
      (![c 0, c 2, c 1, c 3] : Fin 4 → F) 3] : Fin 4 → F) = c := by
    funext i; fin_cases i <;> rfl
  unfold w743370
  have x0 : (![c 0, c 2, c 1, c 3] : Fin 4 → F) 0 = c 0 := rfl
  have w838305 : (![c 0, c 2, c 1, c 3] : Fin 4 → F) 2 = c 1 := rfl
  rw [hs, w268019, w332500, x0, w838305]
  by_cases h0 : w (c 0) = n746359 w c
  · simp only [h0, ite_true]
  · by_cases h1 : w (c 1) = n746359 w c
    · have h2 := h.mp h1
      simp only [h0, h1, h2, ite_false, ite_true]
    · have h2 : w (c 2) = n746359 w c := by
        by_contra h2; exact h1 (h.mpr h2)
      simp only [h0, h1, h2, ite_false, ite_true]

theorem w670581 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h12 : w (a 1) = n746359 w a ↔ w (a 2) ≠ n746359 w a)
    (w214862 : w (a 0) = n746359 w a ↔ w (a 3) ≠ n746359 w a) :
    w130820 D w δ ![a 0, a 2, a 1, a 3] = w130820 D w δ a := by
  have w169351 : ∀ k k' : Fin 4, w021641 k ![a 0, a 2, a 1, a 3] = w021641 k' a →
      w743370 D w δ (w021641 k ![a 0, a 2, a 1, a 3]) = w743370 D w δ (w021641 k' a) := by
    intro k k' e; rw [e]
  have e0 : w021641 0 ![a 0, a 2, a 1, a 3] = ![(w021641 0 a) 0, (w021641 0 a) 2, (w021641 0 a) 1,
      (w021641 0 a) 3] := by funext i; fin_cases i <;> rfl
  have e1 : w021641 1 ![a 0, a 2, a 1, a 3] = ![(w021641 2 a) 0, (w021641 2 a) 2, (w021641 2 a) 1,
      (w021641 2 a) 3] := by funext i; fin_cases i <;> rfl
  have e2 : w021641 2 ![a 0, a 2, a 1, a 3] = ![(w021641 1 a) 0, (w021641 1 a) 2, (w021641 1 a) 1,
      (w021641 1 a) 3] := by funext i; fin_cases i <;> rfl
  have w694113 : w021641 3 ![a 0, a 2, a 1, a 3] = ![(w021641 3 a) 0, (w021641 3 a) 2, (w021641 3 a) 1,
      (w021641 3 a) 3] := by funext i; fin_cases i <;> rfl
  have g : ∀ k : Fin 4,
      (w (w021641 k a 1) = n746359 w (w021641 k a) ↔ w (w021641 k a 2) ≠ n746359 w (w021641 k a)) := by
    intro k
    rw [w007704]
    fin_cases k <;> simp only [w021641, w023256] <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact h12
    · exact w214862
    · constructor
      · intro e e'; exact (w214862.mp e') e
      · intro e; by_contra e'; exact e (w214862.mpr e')
    · constructor
      · intro e e'; exact (h12.mp e') e
      · intro e; by_contra e'; exact e (h12.mpr e')
  unfold w130820
  rw [w569048, w569048, e0, e1, e2, w694113, w642649 D w δ _ (g 0),
    w642649 D w δ _ (g 2), w642649 D w δ _ (g 1),
    w642649 D w δ _ (g 3)]
  rw [max_left_comm (w743370 D w δ (w021641 2 a))]

theorem w523329 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) (hk : w (a k) = n746359 w a) :
    ∃ j, j ≠ k ∧ w (a j) = n746359 w a := by
  by_contra hc
  push Not at hc
  have lt : ∀ j, j ≠ k → w (a j ^ 8) < n746359 w a ^ 8 := fun j hj => by
    rw [map_pow]
    exact pow_lt_pow_left₀ (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (a i))
      (Finset.mem_univ j)) (hc j hj)) zero_le (by norm_num)
  have top : w (a k ^ 8) = n746359 w a ^ 8 := by rw [map_pow, hk]
  have key : ∀ x y t : F, w x < n746359 w a ^ 8 → w y < n746359 w a ^ 8 → w t < n746359 w a ^ 8 →
      w (x + y - t) < n746359 w a ^ 8 := fun x y t hx hy ht =>
    (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt hx hy)) ht)
  have w886431 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases w886431 with rfl | rfl | rfl | rfl
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 3 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 2 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 1 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 0 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this

theorem w650548 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k l : Fin 4) (w794563 : k ≠ l)
    (hs : ∀ m, m ≠ k → m ≠ l → w (a m) < n746359 w a) :
    w (a k) = n746359 w a ∧ w (a l) = n746359 w a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have ht' : w (a t) = n746359 w a := ht.symm
  obtain ⟨t', htt', ht''⟩ := w523329 w a heq t ht'
  have mem : ∀ m, w (a m) = n746359 w a → m = k ∨ m = l := fun m hm => by
    by_contra hc
    push Not at hc
    exact (hs m hc.1 hc.2).ne hm
  rcases mem t ht' with rfl | rfl <;> rcases mem t' ht'' with rfl | rfl
  · exact absurd rfl htt'
  · exact ⟨ht', ht''⟩
  · exact ⟨ht'', ht'⟩
  · exact absurd rfl htt'

theorem w014595 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (h : e721402 w b < 1) : w (b 0) < n746359 w b ∧ w (b 1) < n746359 w b := by
  have h0 : 0 < n746359 w b := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  rw [e721402, div_lt_one₀ h0] at h
  exact max_lt_iff.mp h

theorem w037109 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hs : w897359 D a) (s : Bool)
    (hq : e721402 w (v157470 a ζ (1, s)) < 1) :
    w130820 D w δ (v157470 a ζ (1, false)) = w130820 D w δ a := by
  have hc : v157470 a ζ (1, false) = ![a 0, a 2, a 1, a 3] := rfl
  rw [hc]
  have heq := hs.eq
  cases s
  · rw [hc] at hq
    obtain ⟨p0, p2⟩ := w014595 w ![a 0, a 2, a 1, a 3] (hs.ne 0) hq
    rw [w268019] at p0 p2
    have w888094 : w (a 0) < n746359 w a := p0
    have p2' : w (a 2) < n746359 w a := p2
    obtain ⟨w747348, w462446⟩ := w650548 w a heq 1 3 (by decide) (fun m h1 h3 => by
      fin_cases m
      · exact w888094
      · exact absurd rfl h1
      · exact p2'
      · exact absurd rfl h3)
    exact w670581 D w δ a ⟨fun _ => p2'.ne, fun _ => w747348⟩
      ⟨fun e => absurd e w888094.ne, fun e => absurd w462446 e⟩
  · have hc' : v157470 a ζ (1, true) = w023256 ![a 0, a 2, a 1, a 3] := rfl
    rw [hc'] at hq
    have hn : n746359 w (w023256 ![a 0, a 2, a 1, a 3]) = n746359 w a := by
      rw [show w023256 ![a 0, a 2, a 1, a 3] = w021641 2 ![a 0, a 2, a 1, a 3] from rfl,
        w007704, w268019]
    obtain ⟨p1, w042049⟩ := w014595 w (w023256 ![a 0, a 2, a 1, a 3]) (hs.ne 1) hq
    rw [hn] at p1 w042049
    have p1' : w (a 1) < n746359 w a := p1
    have w171658 : w (a 3) < n746359 w a := w042049
    obtain ⟨w277002, w583709⟩ := w650548 w a heq 0 2 (by decide) (fun m h0 h2 => by
      fin_cases m
      · exact absurd rfl h0
      · exact p1'
      · exact absurd rfl h2
      · exact w171658)
    exact w670581 D w δ a ⟨fun e => absurd e p1'.ne, fun e => absurd w583709 e⟩
      ⟨fun _ => w171658.ne, fun _ => w277002⟩

theorem w444815 (u v : Fin 4 → Γ) (c : Γ) (hc : c ≠ 0)
    (h : ∀ k, w553964 (max (u k) c) = w553964 (max (v k) c)) :
    w553964 (max (Finset.univ.sup u) c) = w553964 (max (Finset.univ.sup v) c) := by
  have ne : ∀ x : Γ, max x c ≠ 0 := fun x e => hc (v332159.mp e).2
  have f : ∀ x y : Γ, w553964 (max (max x y) c) = max (w553964 (max x c)) (w553964 (max y c)) := fun x y => by
    rw [← w313055 (ne x) (ne y), max_max_max_comm, max_self]
  rw [w569048, w569048, f, f, f, f, f, f, h 0, h 1, h 2, h 3]

theorem w223870 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact w.map_add_le ih (le_of_eq w.map_one)

theorem w319819 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : w ζ = 1)
    (c k : ℕ) : w ((c : F) * ζ ^ k) ≤ 1 := by
  rw [w.map_mul, w.map_pow, hζ, one_pow, mul_one]
  exact w223870 w c

theorem w643953 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem w721683 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have hw := w643953 w hζ
  have e : (ζ - 1) ^ 8 = 2 * (((14 : ℕ) : F) * ζ ^ 6 + ((35 : ℕ) : F) * ζ ^ 4 +
      ((14 : ℕ) : F) * ζ ^ 2 - (((4 : ℕ) : F) * ζ ^ 7 + ((28 : ℕ) : F) * ζ ^ 5 +
      ((28 : ℕ) : F) * ζ ^ 3 + ((4 : ℕ) : F) * ζ ^ 1)) := by
    push_cast; linear_combination hζ
  have hy : w (((14 : ℕ) : F) * ζ ^ 6 + ((35 : ℕ) : F) * ζ ^ 4 +
      ((14 : ℕ) : F) * ζ ^ 2 - (((4 : ℕ) : F) * ζ ^ 7 + ((28 : ℕ) : F) * ζ ^ 5 +
      ((28 : ℕ) : F) * ζ ^ 3 + ((4 : ℕ) : F) * ζ ^ 1)) ≤ 1 := by
    have t := w319819 w hw
    exact w.map_sub_le (w.map_add_le (w.map_add_le (t _ _) (t _ _)) (t _ _))
      (w.map_add_le (w.map_add_le (w.map_add_le (t _ _) (t _ _)) (t _ _)) (t _ _))
  have w376869 : w (ζ - 1) ^ 8 < 1 := by
    rw [← w.map_pow, e, w.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hy) h2
  exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp w376869

theorem w501732 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : v090508 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) : w (4 * δ ζ - ζ ^ 5) ≤ w 2 := by
  have hw := w643953 w hζ
  have hrel := (hR K F w δ h2 hA).2 ζ (w721683 w h2 hζ)
  have w376869 : ζ ^ 8 - 1 = -2 := by rw [hζ]; norm_num
  rw [w376869] at hrel
  have h21 : w 2 ≤ 1 := h2.le
  have hr1 : w (2 * (ζ ^ 2 - 1)) ≤ w 2 := by
    rw [w.map_mul]
    refine mul_le_of_le_one_right' (w.map_sub_le ?_ (le_of_eq w.map_one))
    rw [w.map_pow, hw, one_pow]
  have w367731 : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
    exact mul_le_of_le_one_right' h21
  have hE : w (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) ≤ w 2 := by
    refine le_trans hrel (max_le hr1 (max_le w367731 ?_))
    rw [w.map_neg]
  have h0 : δ 0 = 0 := by
    have := hA.add 0 0
    rw [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff, sub_self,
      zero_sub, neg_eq_zero] at this
    exact this
  have hp := hA.prime
  have w081924 := hA.add 2 (-2)
  simp only [Nat.cast_ofNat] at hp w081924
  rw [add_neg_cancel, h0, w.map_neg, max_self] at w081924
  have he : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have : δ (-2) + 2 = -(0 - δ 2 - δ (-2)) - (δ 2 - 2) := by ring
    rw [this]
    exact w.map_sub_le (by rw [w.map_neg]; exact w081924) hp
  have w376289 : w (2 : F) ≠ 0 := by
    rw [Valuation.ne_zero_iff, ← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  have w441559 : w ((δ (-2) + 2) / 2) ≤ w 2 := by
    rw [map_div₀]
    calc w (δ (-2) + 2) / w 2 ≤ w 2 * w 2 / w 2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; gcongr
      _ = w 2 := by rw [mul_div_assoc, div_self w376289, mul_one]
  have w279899 : (2 : F) ≠ 0 := fun e => w376289 (by rw [e, map_zero])
  have key : 4 * δ ζ - ζ ^ 5 = ζ * ((δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) -
      (δ (-2) + 2) / 2) := by
    linear_combination (4 * δ ζ) * hζ + ζ * inv_mul_cancel₀ w279899
  rw [key, w.map_mul, hw, one_mul]
  exact w.map_sub_le hE w441559

theorem w045791 {x : Γ} (hx : x ≠ 0) (n : ℕ) : w553964 (x ^ n) = n * w553964 x := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one, w627241]
    simp
  | succ n ih =>
    rw [pow_succ, w309752 (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

theorem w113930 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1)
    (hs : w897359 D a) (hB : v475981 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) :
    max (f670928 D (S.w d) a) (w874362 D (S.w d) (S.δ d) a) ≠ 0 ∧
      2 * w553964 (max (f670928 D (S.w d) a) (w874362 D (S.w d) (S.δ d) a)) ≤ w553964 X := by
  have hw : ∀ g, w249114 (S.w d g) (S.w579066 g) := w171405 S d
  have hnA : n746359 S.w579066 a ≠ 0 := by
    intro e
    have h := Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ 0)
    have h' : S.w579066 (a 0) ≤ n746359 S.w579066 a := h
    rw [e] at h'
    exact (Valuation.ne_zero_iff _).mpr (hs.ne 0) (le_antisymm h' zero_le)
  have hep : f670928 D S.w579066 a ≠ 0 := by
    unfold f670928
    refine div_ne_zero ?_ (pow_ne_zero 2 hnA)
    intro e
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2))
      (Finset.mem_univ ((0 : Fin 4), (1 : Fin 4)))
    rw [e] at h
    exact (Valuation.ne_zero_iff _).mpr (hs.w727026 0 1 (by decide)) (le_antisymm h zero_le)
  have w376869 : S.w579066 8 ≤ 1 := by
    have h2 : S.w579066 2 < 1 := by simpa using S.small
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
    exact pow_le_one₀ zero_le h2.le
  have hmn : ∀ k, w544947 D S.w579066 (S.δ d) a k ≤ max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) := by
    intro k
    have hH := w975373 S d a k
    have h1 : S.w579066 (m768693 D (S.δ d) a k) ≤
        max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) * n746359 S.w579066 a ^ 3 := by
      have e : m768693 D (S.δ d) a k = (m768693 D (S.δ d) a k - m768693 D S.δ0 a k) + m768693 D S.δ0 a k := by ring
      rw [e]
      refine (S.w579066.map_add _ _).trans (max_le ?_ ?_)
      · refine hH.trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_left ?_ _
        calc S.w579066 8 * f670928 D S.w579066 a ≤ 1 * f670928 D S.w579066 a := mul_le_mul_left w376869 _
          _ = f670928 D S.w579066 a := one_mul _
          _ ≤ max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) := le_max_left _ _
      · have h3 : S.w579066 (m768693 D S.δ0 a k) = w544947 D S.w579066 S.δ0 a k * n746359 S.w579066 a ^ 3 := by
          rw [w544947, div_mul_cancel₀ _ (pow_ne_zero 3 hnA)]
        rw [h3]
        refine mul_le_mul_left ?_ _
        exact (Finset.le_sup (f := w544947 D S.w579066 S.δ0 a) (Finset.mem_univ k)).trans
          (le_max_right _ _)
    rw [w544947, div_eq_mul_inv]
    calc S.w579066 (m768693 D (S.δ d) a k) * (n746359 S.w579066 a ^ 3)⁻¹ ≤
        max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) * n746359 S.w579066 a ^ 3 * (n746359 S.w579066 a ^ 3)⁻¹ :=
          mul_le_mul_left h1 _
      _ = max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) :=
          mul_inv_cancel_right₀ (pow_ne_zero 3 hnA) _
  have hjm : w874362 D S.w579066 (S.δ d) a ≤ max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) :=
    Finset.sup_le fun k _ => hmn k
  have w817391 : w249114 (max (f670928 D (S.w d) a) (w874362 D (S.w d) (S.δ d) a))
      (max (f670928 D S.w579066 a) (w874362 D S.w579066 (S.δ d) a)) :=
    (w515370 D hw a).max (w231141 D hw (S.δ d) a)
  have hM' : max (f670928 D S.w579066 a) (w874362 D S.w579066 (S.δ d) a) ≠ 0 := fun e => hep (v332159.mp e).1
  have hle : max (f670928 D S.w579066 a) (w874362 D S.w579066 (S.δ d) a) ≤ max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) :=
    max_le (le_max_left _ _) hjm
  refine ⟨mt w817391.1.mp hM', ?_⟩
  rw [w817391.2]
  have l1 := w599189 hM' hle
  have w646646 : max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ≠ 0 := fun e => hep (v332159.mp e).1
  have hx : w486531 D S.w579066 S.δ0 a (algebraMap K F z) =
      max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ^ 4 := by
    rw [w486531, dif_neg h0, dif_neg (fun ⟨q, hq⟩ => m0 q hq)]
  have w079641 := w599189 (pow_ne_zero 4 w646646) (hx ▸ hB.2.2.1)
  rw [w045791 w646646, w045791 hB.1] at w079641
  push_cast at w079641
  linarith

theorem w187556 {ι : Type*} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    Finset.univ.sup (fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (e i)) (Finset.mem_univ (e.symm i))
    simpa using h

theorem w638187 {F : Type} (c : Fin 4 → F) : w023256 c = fun i => c (i + 2) := by
  funext i; fin_cases i <;> rfl

theorem w617775 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (k : Fin 4) : m768693 D δ (w023256 c) k = m768693 D δ c (k + 2) := by
  unfold m768693
  congr 1
  fin_cases k <;> simp only [v015178, Matrix.det_fin_three] <;>
    simp [w023256, Fin.succAbove] <;> ring

theorem w890296 {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    w021641 k (w023256 c) = w021641 (k + 2) c := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem w413355 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    f670928 D w (w023256 c) = f670928 D w c ∧ w874362 D w δ (w023256 c) = w874362 D w δ c ∧
      w130820 D w δ (w023256 c) = w130820 D w δ c := by
  have hA : n746359 w (w023256 c) = n746359 w c := w007704 w c 2
  refine ⟨?_, ?_, ?_⟩
  · unfold f670928
    rw [hA, w638187]
    exact congrArg (· / n746359 w c ^ 2) (w187556
      ((Equiv.addRight (2 : Fin 4)).prodCongr (Equiv.addRight (2 : Fin 4)))
      (fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)))
  · have hm : w544947 D w δ (w023256 c) = fun k => w544947 D w δ c (k + 2) := by
      funext k; simp only [w544947, hA, w617775]
    unfold w874362
    rw [hm]
    exact w187556 (Equiv.addRight (2 : Fin 4)) (w544947 D w δ c)
  · unfold w130820
    simp only [w890296]
    exact w187556 (Equiv.addRight (2 : Fin 4)) (fun k => w743370 D w δ (w021641 k c))

theorem w715692 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (ζ : F) (w339700 : D ζ = 0) (a : Fin 4 → F) :
    m768693 D δ (w002935 ζ 2 a) 0 + ζ ^ 2 * (m768693 D δ a 0 + ζ ^ 4 * (a 3 * v132842 D a 1 2 + a 1 * v132842 D a 2 3))
        = -ζ * ((4 * δ ζ - ζ ^ 5) * a 3) * v132842 D a 1 2 + -ζ * ((4 * δ ζ - ζ ^ 5) * a 1) * v132842 D a 2 3
          + -ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * v132842 D a 1 2
          + -ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * v132842 D a 2 3 ∧
      m768693 D δ (w002935 ζ 2 a) 1 + ζ * (m768693 D δ a 3 - ζ ^ 4 * (a 1 * v132842 D a 0 2))
        = 1 * ((4 * δ ζ - ζ ^ 5) * a 1) * v132842 D a 0 2
          + 1 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * v132842 D a 0 2 ∧
      m768693 D δ (w002935 ζ 2 a) 2 + ζ ^ 2 * (m768693 D δ a 2 - ζ ^ 4 * (a 1 * v132842 D a 0 3 - a 3 * v132842 D a 0 1))
        = ζ * ((4 * δ ζ - ζ ^ 5) * a 1) * v132842 D a 0 3 + -ζ * ((4 * δ ζ - ζ ^ 5) * a 3) * v132842 D a 0 1
          + ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * v132842 D a 0 3
          + -ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * v132842 D a 0 1 ∧
      m768693 D δ (w002935 ζ 2 a) 3 + ζ * (m768693 D δ a 1 + ζ ^ 4 * (a 3 * v132842 D a 0 2))
        = -1 * ((4 * δ ζ - ζ ^ 5) * a 3) * v132842 D a 0 2
          + -1 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * v132842 D a 0 2 := by
  simp only [m768693, v015178, v132842, Matrix.det_fin_three, w002935]
  simp [Fin.succAbove, w339700]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem w336403 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : v090508 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (w339700 : D ζ = 0) (w144113 : w (4 * δ ζ - ζ ^ 5) ≤ w 2) (a : Fin 4 → F)
    (w713276 : ∀ i, a i ≠ 0) :
    w (m768693 D δ (w002935 ζ 2 a) 0 + ζ ^ 2 * (m768693 D δ a 0 + ζ ^ 4 * (a 3 * v132842 D a 1 2 + a 1 * v132842 D a 2 3)))
        ≤ w 2 * (f670928 D w a * n746359 w a ^ 3) ∧
      w (m768693 D δ (w002935 ζ 2 a) 1 + ζ * (m768693 D δ a 3 - ζ ^ 4 * (a 1 * v132842 D a 0 2)))
        ≤ w 2 * (f670928 D w a * n746359 w a ^ 3) ∧
      w (m768693 D δ (w002935 ζ 2 a) 2 + ζ ^ 2 * (m768693 D δ a 2 - ζ ^ 4 * (a 1 * v132842 D a 0 3 - a 3 * v132842 D a 0 1)))
        ≤ w 2 * (f670928 D w a * n746359 w a ^ 3) ∧
      w (m768693 D δ (w002935 ζ 2 a) 3 + ζ * (m768693 D δ a 1 + ζ ^ 4 * (a 3 * v132842 D a 0 2)))
        ≤ w 2 * (f670928 D w a * n746359 w a ^ 3) := by
  have hnA : n746359 w a ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (w713276 0)))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)))
  have hai : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have w618899 : ∀ i j, w (v132842 D a i j) ≤ f670928 D w a * n746359 w a ^ 2 := fun i j => by
    rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 hnA)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hz : w ζ = 1 := by
    have w376869 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd w376869 (pow_lt_one₀ zero_le h (by norm_num)).ne
    · exact h
    · exact absurd w376869 (one_lt_pow₀ h (by norm_num)).ne'
  have h2' : w (2 : F) ≤ 1 := h2.le
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact (mul_le_mul' h2' h2').trans (by rw [one_mul])
  have hE : ∀ i, w (4 * (δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ)) ≤ w 2 * n746359 w a := fun i => by
    have := hA.mul ζ (a i)
    rw [Nat.cast_ofNat, hz, one_mul] at this
    rw [map_mul]
    exact (mul_le_mul' h4 (this.trans (mul_le_mul' le_rfl (hai i)))).trans (by rw [one_mul])
  have hη : ∀ i, w ((4 * δ ζ - ζ ^ 5) * a i) ≤ w 2 * n746359 w a := fun i => by
    rw [map_mul]; exact mul_le_mul' w144113 (hai i)
  have term : ∀ c x i j, w c ≤ 1 → w x ≤ w 2 * n746359 w a →
      w (c * x * v132842 D a i j) ≤ w 2 * (f670928 D w a * n746359 w a ^ 3) := fun c x i j hc hx => by
    rw [map_mul, map_mul]
    refine (mul_le_mul' (mul_le_mul' hc hx) (w618899 i j)).trans (le_of_eq ?_)
    rw [one_mul, show n746359 w a ^ 3 = n746359 w a ^ 2 * n746359 w a from pow_succ _ 2]
    ac_rfl
  have wz : w ζ ≤ 1 := hz.le
  have w649753 : w (-ζ) ≤ 1 := by rw [Valuation.map_neg]; exact wz
  have w247127 : w (1 : F) ≤ 1 := by rw [map_one]
  have w485244 : w (-1 : F) ≤ 1 := by rw [Valuation.map_neg, map_one]
  obtain ⟨e0, e1, e2, w694113⟩ := w715692 D δ ζ w339700 a
  rw [e0, e1, e2, w694113]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact w.map_add_le (w.map_add_le (w.map_add_le (term _ _ _ _ w649753 (hη 3))
      (term _ _ _ _ w649753 (hη 1))) (term _ _ _ _ w649753 (hE 3))) (term _ _ _ _ w649753 (hE 1))
  · exact w.map_add_le (term _ _ _ _ w247127 (hη 1)) (term _ _ _ _ w247127 (hE 1))
  · exact w.map_add_le (w.map_add_le (w.map_add_le (term _ _ _ _ wz (hη 1))
      (term _ _ _ _ w649753 (hη 3))) (term _ _ _ _ wz (hE 1))) (term _ _ _ _ w649753 (hE 3))
  · exact w.map_add_le (term _ _ _ _ w485244 (hη 3)) (term _ _ _ _ w485244 (hE 3))

theorem w757451 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | l | l
  · exact absurd h (pow_lt_one₀ zero_le l (by norm_num)).ne
  · exact l
  · exact absurd h (one_lt_pow₀ l (by norm_num)).ne'

theorem w293083 {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [map_mul, hu, one_mul]
  have hx := w.map_add (x - u * y) (u * y)
  rw [sub_add_cancel] at hx
  have hy' := w.map_sub x (x - u * y)
  rw [sub_sub_cancel, hy] at hy'
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    rcases le_total (w (x - u * y)) (w (u * y)) with l | l
    · rw [max_eq_right l, hy] at hx
      exact (mul_le_mul_right hx N).trans (le_max_left _ _)
    · rw [max_eq_left l] at hx
      exact ((mul_le_mul_right hx N).trans h).trans (le_max_right _ _)
  · refine max_le ?_ (le_max_right _ _)
    rcases le_total (w x) (w (x - u * y)) with l | l
    · rw [max_eq_right l] at hy'
      exact ((mul_le_mul_right hy' N).trans h).trans (le_max_right _ _)
    · rw [max_eq_left l] at hy'
      exact (mul_le_mul_right hy' N).trans (le_max_left _ _)

theorem w978974 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (a : Fin 4 → F) :
    m768693 D δ ![a 2, ζ * a 1, a 0, ζ * a 3] 0 = m768693 D δ (w002935 ζ 2 a) 2 := by
  simp only [m768693, v015178]
  congr 1
  simp only [Matrix.det_fin_three]
  simp [Fin.succAbove, w002935]
  ring

theorem w060976 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) : m768693 D δ ![a 2, a 3, a 0, a 1] 0 = m768693 D δ a 2 := by
  simp only [m768693, v015178]
  congr 1
  simp only [Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem w493701 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : v090508 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (w339700 : D ζ = 0) (w144113 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : w897359 D a) (hq : e721402 w (w002935 ζ 2 a) < 1) :
    w553964 (max (w743370 D w δ (w021641 2 (w002935 ζ 2 a))) (w 2 * max (f670928 D w a) (w874362 D w δ a) ^ 2)) =
      w553964 (max (w743370 D w δ (w021641 2 a)) (w 2 * max (f670928 D w a) (w874362 D w δ a) ^ 2)) := by
  have hz := w757451 w ζ hζ
  have w188328 : w (ζ ^ 4) = 1 := by rw [map_pow, hz, one_pow]
  have hb : w002935 ζ 2 a = ![a 0, ζ * a 3, a 2, ζ * a 1] := rfl
  have hnb : n746359 w (w002935 ζ 2 a) = n746359 w a := by
    rw [hb]; simp only [n746359, w569048]; simp [hz]; ac_rfl
  obtain ⟨w702372, w166225⟩ := w014595 w (w002935 ζ 2 a) (hs.ne 0) hq
  rw [hnb] at w702372 w166225
  have w796452 : w (a 0) < n746359 w a := w702372
  have w156463 : w (a 3) < n746359 w a := by
    have e : w ((w002935 ζ 2 a) 1) = w (a 3) := by rw [hb]; simp [hz]
    rwa [e] at w166225
  obtain ⟨e1, e2⟩ := w650548 w a hs.eq 1 2 (by decide) (fun m h1 h2 => by
    fin_cases m
    · exact w796452
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact w156463)
  have w595136 : n746359 w a ≠ 0 := by rw [← e1]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have hc : w021641 2 (w002935 ζ 2 a) = ![a 2, ζ * a 1, a 0, ζ * a 3] := by
    funext i; fin_cases i <;> rfl
  have hc' : w021641 2 a = ![a 2, a 3, a 0, a 1] := by funext i; fin_cases i <;> rfl
  have hnc : n746359 w (w021641 2 (w002935 ζ 2 a)) = n746359 w a := by rw [w007704, hnb]
  have w235821 : n746359 w (w021641 2 a) = n746359 w a := w007704 w a 2
  have hu1 : w743370 D w δ (w021641 2 (w002935 ζ 2 a)) = n746359 w a * w (w104755 D δ (w021641 2 (w002935 ζ 2 a))) := by
    unfold w743370; rw [hnc, if_pos]; rw [hc]; exact e2
  have w826580 : w743370 D w δ (w021641 2 a) = n746359 w a * w (w104755 D δ (w021641 2 a)) := by
    unfold w743370; rw [w235821, if_pos]; rw [hc']; exact e2
  have ha : ∀ i, w (a i) ≤ n746359 w a := fun i => Finset.le_sup (f := fun i => w (a i))
    (Finset.mem_univ i)
  have w618899 : ∀ i j, w (v132842 D a i j) ≤ f670928 D w a * n746359 w a ^ 2 := fun i j => by
    unfold f670928; rw [div_mul_cancel₀ _ (pow_ne_zero 2 w595136)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2)) (Finset.mem_univ (i, j))
  have hmi : ∀ k, w (m768693 D δ a k) ≤ w874362 D w δ a * n746359 w a ^ 3 := fun k => by
    have h1 : w544947 D w δ a k ≤ w874362 D w δ a := Finset.le_sup (f := w544947 D w δ a) (Finset.mem_univ k)
    calc w (m768693 D δ a k) = w544947 D w δ a k * n746359 w a ^ 3 := by
          rw [w544947, div_mul_cancel₀ _ (pow_ne_zero 3 w595136)]
      _ ≤ _ := mul_le_mul_left h1 _
  obtain ⟨M, hM⟩ : ∃ M, M = max (f670928 D w a) (w874362 D w δ a) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = M * n746359 w a ^ 3 := ⟨_, rfl⟩
  have w723505 : w (m768693 D δ a 2) ≤ G :=
    (hmi 2).trans (by rw [hG, hM]; exact mul_le_mul_left (le_max_right _ _) _)
  have w268925 : ∀ i j l, w (a i * v132842 D a j l) ≤ G := fun i j l => by
    rw [map_mul]
    calc w (a i) * w (v132842 D a j l) ≤ n746359 w a * (f670928 D w a * n746359 w a ^ 2) := mul_le_mul' (ha i) (w618899 j l)
      _ = f670928 D w a * n746359 w a ^ 3 := by
          rw [show n746359 w a ^ 3 = n746359 w a * n746359 w a ^ 2 from pow_succ' _ 2]; ac_rfl
      _ ≤ G := by rw [hG, hM]; exact mul_le_mul_left (le_max_left _ _) _
  obtain ⟨-, -, w453659, -⟩ := w336403 D w δ h2 hA ζ hζ w339700 w144113 a hs.ne
  obtain ⟨m, hm⟩ : ∃ m, m = m768693 D δ a 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = a 1 * v132842 D a 0 3 - a 3 * v132842 D a 0 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = m768693 D δ (w002935 ζ 2 a) 2 + ζ ^ 2 * (m - ζ ^ 4 * Q) := ⟨_, rfl⟩
  rw [← hm, ← hQ, ← he] at w453659
  rw [← hm] at w723505
  have w415612 : w e ≤ w 2 * G := w453659.trans (mul_le_mul_right (by
    rw [hG, hM]; exact mul_le_mul_left (le_max_left _ _) _) _)
  have w527880 : w e ≤ G := w415612.trans (mul_le_of_le_one_left' h2.le)
  have w202065 : w Q ≤ G := by rw [hQ]; exact Valuation.map_sub_le w (w268925 1 0 3) (w268925 3 0 1)
  obtain ⟨X, hX⟩ : ∃ X, X = -(ζ ^ 2 * (m - ζ ^ 4 * Q)) := ⟨_, rfl⟩
  have hGX : w X ≤ G := by
    rw [hX, Valuation.map_neg, map_mul, map_pow, hz, one_pow, one_mul]
    exact Valuation.map_sub_le w w723505 (by rw [map_mul, w188328, one_mul]; exact w202065)
  have w413839 : a 1 * v132842 D a 0 3 - a 3 * v132842 D a 0 1 = a 0 * v132842 D a 1 3 := by simp only [v132842]; ring
  have hp1 : v132842 D ![a 2, ζ * a 1, a 0, ζ * a 3] 1 3 = ζ ^ 2 * v132842 D a 1 3 := by
    simp [v132842, w339700]; ring
  have hp2 : v132842 D ![a 2, ζ * a 1, a 0, ζ * a 3] 2 3 = ζ * v132842 D a 0 3 := by
    simp [v132842, w339700]; ring
  have hp3 : v132842 D ![a 2, a 3, a 0, a 1] 1 3 = -v132842 D a 1 3 := by simp [v132842]
  have w431311 : v132842 D ![a 2, a 3, a 0, a 1] 2 3 = v132842 D a 0 1 := by simp [v132842]
  have hb2 : m768693 D δ (w002935 ζ 2 a) 2 = e + X := by rw [he, hX]; ring
  have hA1 : w104755 D δ (w021641 2 (w002935 ζ 2 a)) =
      ((e + X) ^ 2 + ζ * a 1 * a 0 * (ζ ^ 2 * v132842 D a 1 3) * (ζ * v132842 D a 0 3)) / a 2 ^ 7 := by
    rw [hc]; unfold w104755; rw [w978974, hb2, hp1, hp2]; rfl
  have hA2 : w104755 D δ (w021641 2 a) =
      (m ^ 2 + a 3 * a 0 * (-v132842 D a 1 3) * v132842 D a 0 1) / a 2 ^ 7 := by
    rw [hc']; unfold w104755; rw [w060976, ← hm, hp3, w431311]; rfl
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * (m * (a 0 * v132842 D a 1 3) +
      ζ ^ 4 * ((a 0 * v132842 D a 1 3) * (a 3 * v132842 D a 0 1)) + X * e) + e ^ 2 := ⟨_, rfl⟩
  have h7 : a 2 ^ 7 ≠ 0 := pow_ne_zero 7 (hs.ne 2)
  have hdiff : (w104755 D δ (w021641 2 (w002935 ζ 2 a)) - ζ ^ 4 * w104755 D δ (w021641 2 a)) * a 2 ^ 7 = T := by
    rw [hA1, hA2, sub_mul, div_mul_cancel₀ _ h7, mul_assoc (ζ ^ 4), div_mul_cancel₀ _ h7]
    rw [hT, hX, hQ]
    linear_combination (-2 * m * (a 1 * v132842 D a 0 3 - a 3 * v132842 D a 0 1) +
      ζ ^ 4 * (a 1 * v132842 D a 0 3 - a 3 * v132842 D a 0 1) ^ 2) * hζ +
      (2 * m - ζ ^ 4 * (a 1 * v132842 D a 0 3 - a 3 * v132842 D a 0 1)) * w413839
  have w232560 : w T ≤ w 2 * (G * G) := by
    rw [hT]
    refine Valuation.map_add_le w ?_ ?_
    · rw [map_mul]
      refine mul_le_mul_right ?_ _
      refine Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_
      · rw [map_mul]; exact mul_le_mul' w723505 (w268925 0 1 3)
      · rw [map_mul, w188328, one_mul, map_mul]; exact mul_le_mul' (w268925 0 1 3) (w268925 3 0 1)
      · rw [map_mul]; exact mul_le_mul' hGX w527880
    · rw [map_pow, pow_two, ← mul_assoc]; exact mul_le_mul' w415612 w527880
  have w036682 : n746359 w a * w (w104755 D δ (w021641 2 (w002935 ζ 2 a)) - ζ ^ 4 * w104755 D δ (w021641 2 a)) ≤
      w 2 * M ^ 2 := by
    have pos : 0 < n746359 w a ^ 6 := zero_lt_iff.mpr (pow_ne_zero 6 w595136)
    rw [← mul_le_mul_iff_left₀ pos]
    calc n746359 w a * w (w104755 D δ (w021641 2 (w002935 ζ 2 a)) - ζ ^ 4 * w104755 D δ (w021641 2 a)) * n746359 w a ^ 6
        = w T := by
          rw [← hdiff, map_mul, map_pow, e2,
            show n746359 w a ^ 7 = n746359 w a ^ 6 * n746359 w a from pow_succ _ 6]
          ac_rfl
      _ ≤ w 2 * (G * G) := w232560
      _ = w 2 * M ^ 2 * n746359 w a ^ 6 := by
          rw [hG, pow_two, show n746359 w a ^ 6 = n746359 w a ^ 3 * n746359 w a ^ 3 by rw [← pow_add]]; ac_rfl
  rw [hu1, w826580, ← hM, w293083 w _ _ _ _ _ w188328 w036682]

theorem w672940 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | e | g
  · exact absurd h (pow_lt_one₀ zero_le l (by norm_num)).ne
  · exact e
  · exact absurd h (one_lt_pow₀ g (by norm_num)).ne'

theorem w532040 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (s t : Γ)
    (h : s * w (x - y) ≤ t) : max (s * w x) t = max (s * w y) t := by
  have key : ∀ u v : F, s * w (u - v) ≤ t → max (s * w u) t ≤ max (s * w v) t := by
    intro u v huv
    refine max_le ?_ (le_max_right _ _)
    have hu : w u ≤ max (w v) (w (u - v)) := by
      have e : u = v + (u - v) := by ring
      calc w u = w (v + (u - v)) := congrArg w e
        _ ≤ _ := w.map_add _ _
    rcases le_max_iff.mp hu with l | l
    · exact (mul_le_mul' le_rfl l).trans (le_max_left _ _)
    · exact ((mul_le_mul' le_rfl l).trans huv).trans (le_max_right _ _)
  exact le_antisymm (key x y h) (key y x (by rw [Valuation.map_sub_swap]; exact h))

theorem w743667 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) :
    m768693 D δ (w021641 3 b) 0 = -m768693 D δ b 3 ∧ m768693 D δ (w021641 1 b) 0 = -m768693 D δ b 1 := by
  constructor <;> simp [m768693, v015178, Matrix.det_fin_three, w021641, Fin.succAbove] <;> ring

theorem w281462 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (w339700 : D ζ = 0) (a : Fin 4 → F) (ha : a 1 ≠ 0)
    (hz : ζ ≠ 0) :
    (w104755 D δ (w021641 3 (w002935 ζ 2 a)) - ζ ^ 3 * w104755 D δ (w021641 1 a)) * (ζ ^ 7 * a 1 ^ 7) =
      (m768693 D δ (w002935 ζ 2 a) 3 + ζ * (m768693 D δ a 1 + ζ ^ 4 * (a 3 * v132842 D a 0 2))) ^ 2 -
        2 * (m768693 D δ (w002935 ζ 2 a) 3 + ζ * (m768693 D δ a 1 + ζ ^ 4 * (a 3 * v132842 D a 0 2))) *
          (ζ * m768693 D δ a 1 + ζ ^ 5 * (a 3 * v132842 D a 0 2)) +
        2 * ζ ^ 2 * m768693 D δ a 1 ^ 2 + 2 * ζ ^ 6 * m768693 D δ a 1 * (a 3 * v132842 D a 0 2) := by
  obtain ⟨h3, -⟩ := w743667 D δ (w002935 ζ 2 a)
  obtain ⟨-, h1⟩ := w743667 D δ a
  have e1 : w104755 D δ (w021641 3 (w002935 ζ 2 a)) * (ζ ^ 7 * a 1 ^ 7) =
      m768693 D δ (w002935 ζ 2 a) 3 ^ 2 + ζ ^ 2 * (a 2 * a 3 * v132842 D a 0 2 * v132842 D a 0 3) := by
    rw [w104755, h3]
    have c0 : w021641 3 (w002935 ζ 2 a) 0 = ζ * a 1 := rfl
    have c1 : w021641 3 (w002935 ζ 2 a) 1 = a 2 := rfl
    have c2 : w021641 3 (w002935 ζ 2 a) 2 = ζ * a 3 := rfl
    have w915672 : w021641 3 (w002935 ζ 2 a) 3 = a 0 := rfl
    simp only [v132842, c0, c1, c2, w915672, Derivation.leibniz, w339700, smul_eq_mul, mul_zero, add_zero]
    rw [show ζ ^ 7 * a 1 ^ 7 = (ζ * a 1) ^ 7 by ring,
      div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero hz ha))]
    ring
  have e2 : w104755 D δ (w021641 1 a) * a 1 ^ 7 =
      m768693 D δ a 1 ^ 2 - a 0 * a 3 * v132842 D a 0 2 * v132842 D a 2 3 := by
    rw [w104755, h1]
    have c0 : w021641 1 a 0 = a 1 := rfl
    have c1 : w021641 1 a 1 = a 0 := rfl
    have c2 : w021641 1 a 2 = a 3 := rfl
    have w915672 : w021641 1 a 3 = a 2 := rfl
    simp only [v132842, c0, c1, c2, w915672]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ ha)]
    ring
  simp only [v132842] at e1 e2 ⊢
  linear_combination e1 - ζ ^ 10 * e2 +
    (ζ ^ 2 * (a 3 * (a 0 * D (a 2) - a 2 * D (a 0)) * (a 0 * (a 2 * D (a 3) - a 3 * D (a 2)) +
      a 3 * (a 0 * D (a 2) - a 2 * D (a 0))) - m768693 D δ a 1 ^ 2)) * hζ

theorem w932165 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : v090508 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (w339700 : D ζ = 0) (w144113 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : w897359 D a) (hq : e721402 w (w002935 ζ 2 a) < 1) :
    w553964 (max (w743370 D w δ (w021641 3 (w002935 ζ 2 a))) (w 2 * max (f670928 D w a) (w874362 D w δ a) ^ 2)) =
      w553964 (max (w743370 D w δ (w021641 1 a)) (w 2 * max (f670928 D w a) (w874362 D w δ a) ^ 2)) := by
  have w713276 := hs.ne
  have w056270 := w672940 w ζ hζ
  have hz : ζ ≠ 0 := fun e => by rw [e, map_zero] at w056270; exact zero_ne_one w056270
  have hpos : 0 < n746359 w a := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (w713276 0)))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  have hN : n746359 w a ≠ 0 := hpos.ne'
  have w503482 : n746359 w (w002935 ζ 2 a) = n746359 w a := by
    simp only [n746359, w569048]
    simp [w002935, w056270]
    ac_rfl
  obtain ⟨p0, p1⟩ := w014595 w (w002935 ζ 2 a) (w713276 0) hq
  rw [w503482] at p0 p1
  have w888094 : w (a 0) < n746359 w a := p0
  have w171658 : w (a 3) < n746359 w a := by
    have e : w002935 ζ 2 a 1 = ζ * a 3 := rfl
    rwa [e, map_mul, w056270, one_mul] at p1
  obtain ⟨w747348, -⟩ := w650548 w a hs.eq 1 2 (by decide) (fun m h1 h2 => by
      fin_cases m
      · exact w888094
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact w171658)
  have c0 : w (w021641 3 (w002935 ζ 2 a) 0) = n746359 w a := by
    show w (ζ * a 1) = n746359 w a
    rw [map_mul, w056270, one_mul, w747348]
  have n1 : w743370 D w δ (w021641 3 (w002935 ζ 2 a)) = n746359 w a * w (w104755 D δ (w021641 3 (w002935 ζ 2 a))) := by
    rw [w743370, w007704, w503482, if_pos c0]
  have w570428 : w743370 D w δ (w021641 1 a) = n746359 w a * w (w104755 D δ (w021641 1 a)) := by
    rw [w743370, w007704, if_pos (show w (w021641 1 a 0) = n746359 w a from w747348)]
  rw [n1, w570428]
  congr 1
  set M := max (f670928 D w a) (w874362 D w δ a) with hM
  have hm : w (m768693 D δ a 1) ≤ M * n746359 w a ^ 3 := by
    calc w (m768693 D δ a 1) = w544947 D w δ a 1 * n746359 w a ^ 3 := (div_mul_cancel₀ _ (pow_ne_zero _ hN)).symm
      _ ≤ M * n746359 w a ^ 3 := mul_le_mul' ((Finset.le_sup (f := w544947 D w δ a)
          (Finset.mem_univ 1)).trans (le_max_right _ _)) le_rfl
  have hp : w (a 3 * v132842 D a 0 2) ≤ M * n746359 w a ^ 3 := by
    have w618899 : w (v132842 D a 0 2) ≤ f670928 D w a * n746359 w a ^ 2 := by
      rw [f670928, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2))
        (Finset.mem_univ (0, 2))
    calc w (a 3 * v132842 D a 0 2) = w (a 3) * w (v132842 D a 0 2) := map_mul _ _ _
      _ ≤ n746359 w a * (f670928 D w a * n746359 w a ^ 2) :=
          mul_le_mul' (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 3)) w618899
      _ = f670928 D w a * n746359 w a ^ 3 := by
          rw [show n746359 w a ^ 3 = n746359 w a ^ 2 * n746359 w a from pow_succ _ 2]; ac_rfl
      _ ≤ M * n746359 w a ^ 3 := mul_le_mul' (le_max_left _ _) le_rfl
  set Q := M * n746359 w a ^ 3 with hQ
  have hE : w (m768693 D δ (w002935 ζ 2 a) 3 + ζ * (m768693 D δ a 1 + ζ ^ 4 * (a 3 * v132842 D a 0 2))) ≤
      w 2 * Q :=
    (w336403 D w δ h2 hA ζ hζ w339700 w144113 a w713276).2.2.2.trans
      (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have w089491 : w (m768693 D δ (w002935 ζ 2 a) 3 + ζ * (m768693 D δ a 1 + ζ ^ 4 * (a 3 * v132842 D a 0 2))) ≤ Q :=
    hE.trans (by simpa using mul_le_mul' h2.le (le_refl Q))
  have hS : w (ζ * m768693 D δ a 1 + ζ ^ 5 * (a 3 * v132842 D a 0 2)) ≤ Q :=
    Valuation.map_add_le _ (by rw [map_mul, w056270, one_mul]; exact hm)
      (by rw [map_mul, map_pow, w056270, one_pow, one_mul]; exact hp)
  have hR : w ((m768693 D δ (w002935 ζ 2 a) 3 + ζ * (m768693 D δ a 1 + ζ ^ 4 * (a 3 * v132842 D a 0 2))) ^ 2 -
        2 * (m768693 D δ (w002935 ζ 2 a) 3 + ζ * (m768693 D δ a 1 + ζ ^ 4 * (a 3 * v132842 D a 0 2))) *
          (ζ * m768693 D δ a 1 + ζ ^ 5 * (a 3 * v132842 D a 0 2)) +
        2 * ζ ^ 2 * m768693 D δ a 1 ^ 2 + 2 * ζ ^ 6 * m768693 D δ a 1 * (a 3 * v132842 D a 0 2)) ≤
      w 2 * Q ^ 2 := by
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · rw [map_pow, sq]
      calc _ ≤ (w 2 * Q) * Q := mul_le_mul' hE w089491
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
    · rw [map_mul, map_mul]
      calc _ ≤ w 2 * Q * Q := mul_le_mul' (mul_le_mul' le_rfl w089491) hS
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
    · rw [map_mul, map_mul, map_pow, map_pow, w056270, one_pow, mul_one, sq]
      calc _ ≤ w 2 * (Q * Q) := mul_le_mul' le_rfl (mul_le_mul' hm hm)
        _ = w 2 * Q ^ 2 := by rw [sq]
    · rw [map_mul, map_mul, map_mul, map_pow, w056270, one_pow, mul_one]
      calc _ ≤ w 2 * Q * Q := mul_le_mul' (mul_le_mul' le_rfl hm) hp
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
  have h7 : w (w104755 D δ (w021641 3 (w002935 ζ 2 a)) - ζ ^ 3 * w104755 D δ (w021641 1 a)) * n746359 w a ^ 7 ≤
      w 2 * Q ^ 2 := by
    have e := congrArg w (w281462 D δ ζ hζ w339700 a (w713276 1) hz)
    rw [map_mul, map_mul, map_pow, map_pow, w056270, one_pow, one_mul, w747348] at e
    rw [e]
    exact hR
  have key : n746359 w a * w (w104755 D δ (w021641 3 (w002935 ζ 2 a)) - ζ ^ 3 * w104755 D δ (w021641 1 a)) ≤
      w 2 * M ^ 2 := by
    refine le_of_mul_le_mul_right (a := n746359 w a ^ 6) ?_ (pow_pos hpos 6)
    calc _ = w (w104755 D δ (w021641 3 (w002935 ζ 2 a)) - ζ ^ 3 * w104755 D δ (w021641 1 a)) * n746359 w a ^ 7 := by
          rw [show n746359 w a ^ 7 = n746359 w a * n746359 w a ^ 6 by rw [← pow_succ']]; ac_rfl
      _ ≤ w 2 * Q ^ 2 := h7
      _ = w 2 * M ^ 2 * n746359 w a ^ 6 := by
          rw [hQ, mul_pow, ← pow_mul, mul_assoc]
  rw [w532040 w _ _ _ _ key, map_mul, map_pow, w056270, one_pow, one_mul]

theorem w441524 {F : Type} [Field F] (x0 x1 w838305 w862646 z w034071 w792899 w214119 m e : F)
    (hz : z ^ 8 = -1) (heq : x0 ^ 8 + w862646 ^ 8 = x1 ^ 8 + w838305 ^ 8)
    (hp : x0 * w034071 - x1 * w792899 + w862646 * w214119 = 0) :
    x0 ^ 7 * (e - z ^ 2 * (m - z ^ 4 * (x1 * w792899 - w862646 * w214119))) ^ 2 +
        -(z ^ 2 * w034071) * (w838305 ^ 8 * (z * x1) * (z * w792899) +
          (x0 ^ 8 - (z * w862646) ^ 8) * x0 * -(z ^ 2 * w034071)) -
      z ^ 4 * (x0 ^ 7 * m ^ 2 + w034071 * (w838305 ^ 8 * w862646 * w214119 + (x0 ^ 8 - x1 ^ 8) * x0 * w034071)) =
    2 * (x0 ^ 8 * m * w034071 - z ^ 4 * x1 * w838305 ^ 8 * w034071 * w792899 + z ^ 4 * x0 * w862646 ^ 8 * w034071 ^ 2) +
      x0 ^ 7 * e * (e - 2 * z ^ 2 * (m - z ^ 4 * x0 * w034071)) := by
  linear_combination
    (x0 * (w214119 ^ 2 * x0 ^ 6 * w862646 ^ 2 * z ^ 4 - 2 * w214119 * w792899 * x0 ^ 6 * x1 * w862646 * z ^ 4 +
      2 * w214119 * m * x0 ^ 6 * w862646 + w792899 ^ 2 * x0 ^ 6 * x1 ^ 2 * z ^ 4 - 2 * w792899 * m * x0 ^ 6 * x1 -
      w034071 ^ 2 * w862646 ^ 8 * z ^ 4)) * hz +
    (-(w034071 ^ 2 * x0 * z ^ 4)) * heq +
    (-(w214119 * x0 ^ 7 * w862646 * z ^ 4) + w792899 * x0 ^ 7 * x1 * z ^ 4 + w034071 * x0 ^ 8 * z ^ 4 -
      w034071 * w838305 ^ 8 * z ^ 4 - 2 * e * x0 ^ 7 * z ^ 6 - 2 * m * x0 ^ 7) * hp

theorem w265870 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (h : N * w (x - y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have k : ∀ u v : F, N * w (u - v) ≤ E → max (N * w u) E ≤ max (N * w v) E := by
    intro u v huv
    refine max_le ?_ (le_max_right _ _)
    have hu : w u ≤ max (w v) (w (u - v)) := by
      have := w.map_add v (u - v)
      rwa [add_sub_cancel] at this
    rcases le_max_iff.mp hu with l | l
    · exact (mul_le_mul_right l N).trans (le_max_left _ _)
    · exact ((mul_le_mul_right l N).trans huv).trans (le_max_right _ _)
  refine le_antisymm (k x y h) (k y x ?_)
  rwa [Valuation.map_sub_swap]

theorem w761682 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have w376869 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | l | l
  · exact absurd w376869 (ne_of_lt (pow_lt_one₀ zero_le l (by norm_num)))
  · exact l
  · exact absurd w376869 (ne_of_gt (one_lt_pow₀ l (by norm_num)))

theorem w705880 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : v090508 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (w339700 : D ζ = 0) (w144113 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : w897359 D a) (hq : e721402 w (w002935 ζ 2 a) < 1) :
    w553964 (max (w743370 D w δ (w021641 0 (w002935 ζ 2 a))) (w 2 * max (f670928 D w a) (w874362 D w δ a) ^ 2)) =
      w553964 (max (w743370 D w δ (w021641 0 a)) (w 2 * max (f670928 D w a) (w874362 D w δ a) ^ 2)) := by
  have hwz := w761682 w ζ hζ
  have heq := hs.eq
  set N := n746359 w a with w902749
  set M := max (f670928 D w a) (w874362 D w δ a) with w357003
  have hai : ∀ i, w (a i) ≤ N := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have w595136 : N ≠ 0 := fun e =>
    (Valuation.ne_zero_iff w).mpr (hs.ne 0) (le_antisymm ((hai 0).trans (le_of_eq e)) zero_le)
  have w618899 : ∀ i j, w (v132842 D a i j) ≤ M * N ^ 2 := by
    intro i j
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : f670928 D w a * N ^ 2 = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2) := by
      rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 w595136)]
    exact this.trans (le_of_eq e.symm) |>.trans (mul_le_mul_left (le_max_left _ _) _)
  have hmi : ∀ k, w (m768693 D δ a k) ≤ M * N ^ 3 := by
    intro k
    have := Finset.le_sup (f := w544947 D w δ a) (Finset.mem_univ k)
    have e : w544947 D w δ a k * N ^ 3 = w (m768693 D δ a k) := by
      rw [w544947, div_mul_cancel₀ _ (pow_ne_zero 3 w595136)]
    rw [← e]
    exact mul_le_mul_left (this.trans (le_max_right _ _)) _
  have w503105 : w 2 ≤ 1 := h2.le
  have hnb : n746359 w (w002935 ζ 2 a) = N := by
    simp only [w902749, n746359, w569048]
    simp [w002935, hwz]
    ac_rfl
  obtain ⟨p0, p1⟩ := w014595 w (w002935 ζ 2 a) (hs.ne 0) hq
  rw [hnb] at p0 p1
  have w888094 : w (a 0) < N := p0
  have w171658 : w (a 3) < N := by
    have : w (ζ * a 3) < N := p1
    rwa [map_mul, hwz, one_mul] at this
  obtain ⟨-, w583709⟩ := w650548 w a heq 1 2 (by decide) (fun m h1 h2 => by
    fin_cases m
    · exact w888094
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact w171658)
  have w986238 : w743370 D w δ (w021641 0 a) = N * w (w409785 D δ a) := by
    rw [show w021641 0 a = a from rfl]
    unfold w743370
    rw [if_neg w888094.ne, if_pos w583709]
  have w779527 : w743370 D w δ (w021641 0 (w002935 ζ 2 a)) = N * w (w409785 D δ (w002935 ζ 2 a)) := by
    rw [show w021641 0 (w002935 ζ 2 a) = w002935 ζ 2 a from rfl]
    unfold w743370
    rw [hnb, show (w002935 ζ 2 a) 0 = a 0 from rfl, show (w002935 ζ 2 a) 2 = a 2 from rfl,
      if_neg w888094.ne, if_pos w583709]
  have w210787 : v132842 D (w002935 ζ 2 a) 1 3 = -(ζ ^ 2 * v132842 D a 1 3) := by
    simp [v132842, w002935, Derivation.leibniz, w339700]
    ring
  have w248954 : v132842 D (w002935 ζ 2 a) 0 1 = ζ * v132842 D a 0 3 := by
    simp [v132842, w002935, Derivation.leibniz, w339700]
    ring
  have hp : a 0 * v132842 D a 1 3 - a 1 * v132842 D a 0 3 + a 3 * v132842 D a 0 1 = 0 := by
    simp only [v132842]
    ring
  obtain ⟨-, -, hE, -⟩ := w336403 D w δ h2 hA ζ hζ w339700 w144113 a hs.ne
  set e := m768693 D δ (w002935 ζ 2 a) 2 + ζ ^ 2 * (m768693 D δ a 2 - ζ ^ 4 *
    (a 1 * v132842 D a 0 3 - a 3 * v132842 D a 0 1)) with he
  have hmb : m768693 D δ (w002935 ζ 2 a) 2 = e - ζ ^ 2 * (m768693 D δ a 2 - ζ ^ 4 *
      (a 1 * v132842 D a 0 3 - a 3 * v132842 D a 0 1)) := by
    rw [he]
    ring
  have hdiff : w409785 D δ (w002935 ζ 2 a) - ζ ^ 4 * w409785 D δ a =
      (2 * (a 0 ^ 8 * m768693 D δ a 2 * v132842 D a 1 3 -
          ζ ^ 4 * a 1 * a 2 ^ 8 * v132842 D a 1 3 * v132842 D a 0 3 +
          ζ ^ 4 * a 0 * a 3 ^ 8 * v132842 D a 1 3 ^ 2) +
        a 0 ^ 7 * e * (e - 2 * ζ ^ 2 * (m768693 D δ a 2 - ζ ^ 4 * a 0 * v132842 D a 1 3))) / a 2 ^ 14 := by
    rw [← w441524 (a 0) (a 1) (a 2) (a 3) ζ (v132842 D a 1 3) (v132842 D a 0 3) (v132842 D a 0 1)
      (m768693 D δ a 2) e hζ heq hp]
    unfold w409785 v641011
    rw [w210787, w248954, hmb]
    simp only [w002935, Matrix.cons_val]
    ring
  have w543102 : N * (M * N ^ 2) = M * N ^ 3 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hY : w (m768693 D δ a 2 - ζ ^ 4 * a 0 * v132842 D a 1 3) ≤ M * N ^ 3 := by
    refine Valuation.map_sub_le _ (hmi 2) ?_
    rw [map_mul, map_mul, map_pow, hwz, one_pow, one_mul, ← w543102]
    exact mul_le_mul' (hai 0) (w618899 1 3)
  have w745764 : w e ≤ w 2 * (M * N ^ 3) :=
    hE.trans (mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _)
  have w400209 : w e ≤ M * N ^ 3 := w745764.trans (mul_le_of_le_one_left' w503105)
  have w512847 : w (e - 2 * ζ ^ 2 * (m768693 D δ a 2 - ζ ^ 4 * a 0 * v132842 D a 1 3)) ≤ M * N ^ 3 := by
    refine Valuation.map_sub_le _ w400209 ?_
    rw [map_mul, map_mul, map_pow, hwz, one_pow, mul_one]
    exact (mul_le_of_le_one_left' w503105).trans hY
  have hS : w (a 0 ^ 8 * m768693 D δ a 2 * v132842 D a 1 3 -
      ζ ^ 4 * a 1 * a 2 ^ 8 * v132842 D a 1 3 * v132842 D a 0 3 +
      ζ ^ 4 * a 0 * a 3 ^ 8 * v132842 D a 1 3 ^ 2) ≤ M ^ 2 * N ^ 13 := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · simp only [map_mul, map_pow]
      calc w (a 0) ^ 8 * w (m768693 D δ a 2) * w (v132842 D a 1 3)
          ≤ N ^ 8 * (M * N ^ 3) * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' (pow_le_pow_left' (hai 0) 8) (hmi 2)) (w618899 1 3)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · simp only [map_mul, map_pow, hwz, one_pow, one_mul]
      calc w (a 1) * w (a 2) ^ 8 * w (v132842 D a 1 3) * w (v132842 D a 0 3)
          ≤ N * N ^ 8 * (M * N ^ 2) * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (hai 1) (pow_le_pow_left' (hai 2) 8))
              (w618899 1 3)) (w618899 0 3)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · simp only [map_mul, map_pow, hwz, one_pow, one_mul]
      calc w (a 0) * w (a 3) ^ 8 * w (v132842 D a 1 3) ^ 2
          ≤ N * N ^ 8 * (M * N ^ 2) ^ 2 :=
            mul_le_mul' (mul_le_mul' (hai 0) (pow_le_pow_left' (hai 3) 8))
              (pow_le_pow_left' (w618899 1 3) 2)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : w (2 * (a 0 ^ 8 * m768693 D δ a 2 * v132842 D a 1 3 -
          ζ ^ 4 * a 1 * a 2 ^ 8 * v132842 D a 1 3 * v132842 D a 0 3 +
          ζ ^ 4 * a 0 * a 3 ^ 8 * v132842 D a 1 3 ^ 2) +
        a 0 ^ 7 * e * (e - 2 * ζ ^ 2 * (m768693 D δ a 2 - ζ ^ 4 * a 0 * v132842 D a 1 3))) ≤
      w 2 * M ^ 2 * N ^ 13 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_assoc (w 2)]
      exact mul_le_mul_right hS _
    · rw [map_mul, map_mul, map_pow]
      calc w (a 0) ^ 7 * w e * w (e - 2 * ζ ^ 2 * (m768693 D δ a 2 - ζ ^ 4 * a 0 * v132842 D a 1 3))
          ≤ N ^ 7 * (w 2 * (M * N ^ 3)) * (M * N ^ 3) :=
            mul_le_mul' (mul_le_mul' (pow_le_pow_left' (hai 0) 7) w745764) w512847
        _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : N * w (w409785 D δ (w002935 ζ 2 a) - ζ ^ 4 * w409785 D δ a) ≤ w 2 * M ^ 2 := by
    rw [hdiff, map_div₀, map_pow, w583709, ← mul_div_assoc,
      show N ^ 14 = N * N ^ 13 by rw [← pow_succ'], mul_div_mul_left _ _ w595136,
      div_le_iff₀ (pow_pos (zero_lt_iff.mpr w595136) 13)]
    exact hR
  rw [w986238, w779527, w265870 w _ _ N _ hb, map_mul, map_pow, hwz, one_pow, one_mul]

theorem w508313 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem w146502 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : m768693 D δ (w021641 1 c) 2 = -m768693 D δ c 3 := by
  simp only [m768693, v015178, Matrix.det_fin_three]
  simp [w021641, Fin.succAbove]
  ring

theorem w031625 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : m768693 D δ (w021641 3 c) 2 = -m768693 D δ c 1 := by
  simp only [m768693, v015178, Matrix.det_fin_three]
  simp [w021641, Fin.succAbove]
  ring

theorem w973867 {F : Type} [Field F] (z a0 a1 a2 a3 d0 d2 d3 m n : F)
    (hz : z ^ 8 = -1) (he : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8) :
    (z * a3) ^ 7 * m ^ 2 + (a0 * d2 - a2 * d0) * ((z * a1) ^ 8 * a2 * (z * a3 * d0 - a0 * (z * d3))
      + ((z * a3) ^ 8 - a0 ^ 8) * (z * a3) * (a0 * d2 - a2 * d0))
      + z ^ 17 * (a3 ^ 7 * n ^ 2 + (a2 * d0 - a0 * d2) * (a1 ^ 8 * a0 * (a3 * d2 - a2 * d3)
      + (a3 ^ 8 - a2 ^ 8) * a3 * (a2 * d0 - a0 * d2))) =
    z ^ 7 * a3 ^ 7 * ((m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))) *
      ((m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0))))
        - 2 * (z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))))) +
    2 * (-z * (a0 * d2 - a2 * d0) * (z ^ 4 * a3 ^ 8 * n
      + (a2 ^ 8 - a3 ^ 8) * a3 * (a0 * d2 - a2 * d0) - a0 * a1 ^ 8 * (a2 * d3 - a3 * d2))) := by
  linear_combination (a0^2*a1^8*a2*d2*d3*z^9 - 2*a0^2*a1^8*a2*d2*d3*z - a0^2*a1^8*a3*d2^2*z^9
      + a0^2*a1^8*a3*d2^2*z - a0^2*a2^8*a3*d2^2*z^9 + a0^2*a2^8*a3*d2^2*z + 2*a0^2*a3^9*d2^2*z^9
      - a0^2*a3^9*d2^2*z - a0*a1^8*a2^2*d0*d3*z^9 + 2*a0*a1^8*a2^2*d0*d3*z
      + a0*a1^8*a2*a3*d0*d2*z^9 + 2*a0*a2^9*a3*d0*d2*z^9 - 2*a0*a2^9*a3*d0*d2*z
      - 4*a0*a2*a3^9*d0*d2*z^9 + 2*a0*a2*a3^9*d0*d2*z + 2*a0*a3^8*d2*n*z^5 - a1^8*a2^2*a3*d0^2*z
      - a2^10*a3*d0^2*z^9 + a2^10*a3*d0^2*z + 2*a2^2*a3^9*d0^2*z^9 - a2^2*a3^9*d0^2*z
      - 2*a2*a3^8*d0*n*z^5 + a3^7*n^2*z^9) * hz
    + (-a0^2*a3*d2^2*z + 2*a0*a2*a3*d0*d2*z - a2^2*a3*d0^2*z) * he

theorem w506492 {F : Type} [Field F] (w : Valuation F Γ) (z a0 a1 a2 a3 n P Q X Y : F)
    (M N : Γ) (wz : w z = 1) (h2 : w 2 ≤ 1) (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2' : w a2 ≤ N)
    (h3 : w a3 ≤ N) (hP : w P ≤ M * N ^ 2) (hQ : w Q ≤ M * N ^ 2) (hn : w n ≤ M * N ^ 3)
    (hX : w X ≤ M * N ^ 3) (hY : w Y ≤ w 2 * (M * N ^ 3)) :
    w (z ^ 7 * a3 ^ 7 * (Y * (Y - 2 * (z * X))) +
      2 * (-z * P * (z ^ 4 * a3 ^ 8 * n + (a2 ^ 8 - a3 ^ 8) * a3 * P - a0 * a1 ^ 8 * Q))) ≤
      w 2 * (M ^ 2 * N ^ 13) := by
  have w057751 : w (2 * (z * X)) ≤ w 2 * (M * N ^ 3) := by
    rw [w.map_mul, w.map_mul, wz, one_mul]
    exact mul_le_mul' le_rfl hX
  have w594193 : w (Y - 2 * (z * X)) ≤ w 2 * (M * N ^ 3) := w.map_sub_le hY w057751
  apply w.map_add_le
  · rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul, w.map_mul]
    calc w a3 ^ 7 * (w Y * w (Y - 2 * (z * X)))
        ≤ N ^ 7 * ((w 2 * (M * N ^ 3)) * (w 2 * (M * N ^ 3))) :=
          mul_le_mul' (pow_le_pow_left' h3 7) (mul_le_mul' hY w594193)
      _ ≤ N ^ 7 * ((w 2 * (M * N ^ 3)) * (1 * (M * N ^ 3))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' h2 le_rfl))
      _ = w 2 * (M ^ 2 * N ^ 13) := by
          rw [show (13 : ℕ) = 7 + 3 + 3 from rfl, pow_add, pow_add, pow_two M]; ac_rfl
  · rw [w.map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [w.map_mul, w.map_mul, w.map_neg, wz, one_mul]
    have w674330 : w (z ^ 4 * a3 ^ 8 * n) ≤ M * N ^ 11 := by
      rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul]
      calc w a3 ^ 8 * w n ≤ N ^ 8 * (M * N ^ 3) := mul_le_mul' (pow_le_pow_left' h3 8) hn
        _ = M * N ^ 11 := by rw [show (11 : ℕ) = 8 + 3 from rfl, pow_add]; ac_rfl
    have w399631 : w ((a2 ^ 8 - a3 ^ 8) * a3 * P) ≤ M * N ^ 11 := by
      have d : w (a2 ^ 8 - a3 ^ 8) ≤ N ^ 8 := w.map_sub_le
        (by rw [w.map_pow]; exact pow_le_pow_left' h2' 8)
        (by rw [w.map_pow]; exact pow_le_pow_left' h3 8)
      rw [w.map_mul, w.map_mul]
      calc w (a2 ^ 8 - a3 ^ 8) * w a3 * w P ≤ N ^ 8 * N * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' d h3) hP
        _ = M * N ^ 11 := by
          rw [show (11 : ℕ) = 8 + 1 + 2 from rfl, pow_add, pow_add, pow_one]; ac_rfl
    have w514551 : w (a0 * a1 ^ 8 * Q) ≤ M * N ^ 11 := by
      rw [w.map_mul, w.map_mul, w.map_pow]
      calc w a0 * w a1 ^ 8 * w Q ≤ N * N ^ 8 * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' h0 (pow_le_pow_left' h1 8)) hQ
        _ = M * N ^ 11 := by
          rw [show (11 : ℕ) = 1 + 8 + 2 from rfl, pow_add, pow_add, pow_one]; ac_rfl
    calc w P * w (z ^ 4 * a3 ^ 8 * n + (a2 ^ 8 - a3 ^ 8) * a3 * P - a0 * a1 ^ 8 * Q)
        ≤ (M * N ^ 2) * (M * N ^ 11) := mul_le_mul' hP (w.map_sub_le (w.map_add_le w674330 w399631) w514551)
      _ = M ^ 2 * N ^ 13 := by rw [show (13 : ℕ) = 2 + 11 from rfl, pow_add, pow_two M]; ac_rfl

theorem w624494 {F : Type} [Field F] (w : Valuation F Γ)
    (z a0 a1 a2 a3 d0 d2 d3 m n L : F) (M N : Γ) (hz : z ^ 8 = -1)
    (he : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8) (h2 : w 2 ≤ 1)
    (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2' : w a2 ≤ N) (h3 : w a3 ≤ N)
    (hP : w (a0 * d2 - a2 * d0) ≤ M * N ^ 2) (hQ : w (a2 * d3 - a3 * d2) ≤ M * N ^ 2)
    (hn : w n ≤ M * N ^ 3)
    (hm : w (m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))) ≤ w 2 * (M * N ^ 3))
    (hL : L = (z * a3) ^ 7 * m ^ 2 + (a0 * d2 - a2 * d0) * ((z * a1) ^ 8 * a2 *
      (z * a3 * d0 - a0 * (z * d3)) + ((z * a3) ^ 8 - a0 ^ 8) * (z * a3) * (a0 * d2 - a2 * d0))
      + z ^ 17 * (a3 ^ 7 * n ^ 2 + (a2 * d0 - a0 * d2) * (a1 ^ 8 * a0 * (a3 * d2 - a2 * d3)
      + (a3 ^ 8 - a2 ^ 8) * a3 * (a2 * d0 - a0 * d2)))) :
    w L ≤ w 2 * (M ^ 2 * N ^ 13) := by
  have wz := w508313 w hz
  have hX : w (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0))) ≤ M * N ^ 3 := by
    apply w.map_add_le hn
    rw [w.map_mul, w.map_pow, wz, one_pow, one_mul, w.map_mul]
    calc w a3 * w (a0 * d2 - a2 * d0) ≤ N * (M * N ^ 2) := mul_le_mul' h3 hP
      _ = M * N ^ 3 := by rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]; ac_rfl
  rw [hL, w973867 z a0 a1 a2 a3 d0 d2 d3 m n hz he]
  exact w506492 w z a0 a1 a2 a3 n _ _ _ _ M N wz h2 h0 h1 h2' h3 hP hQ hn hX hm

theorem w432159 {F : Type} [Field F] (w : Valuation F Γ) (x y u : F) (N T : Γ)
    (hu : w u = 1) (h : N * w (x + u * y) ≤ T) : max (N * w x) T = max (N * w y) T := by
  have e1 : w x ≤ max (w (x + u * y)) (w y) := by
    have := w.map_sub (x + u * y) (u * y)
    rwa [add_sub_cancel_right, w.map_mul, hu, one_mul] at this
  have e2 : w y ≤ max (w (x + u * y)) (w x) := by
    have := w.map_sub (x + u * y) x
    rwa [add_sub_cancel_left, w.map_mul, hu, one_mul] at this
  have g : ∀ s t : Γ, s ≤ max (w (x + u * y)) t → N * s ≤ max (N * t) T := by
    intro s t hs
    calc N * s ≤ N * max (w (x + u * y)) t := mul_le_mul' le_rfl hs
      _ ≤ max (N * t) T := by
        rcases le_total (w (x + u * y)) t with h' | h'
        · rw [max_eq_right h']; exact le_max_left _ _
        · rw [max_eq_left h']; exact h.trans (le_max_right _ _)
  exact le_antisymm (max_le (g _ _ e1) (le_max_right _ _)) (max_le (g _ _ e2) (le_max_right _ _))

theorem w725097 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : v090508 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (w339700 : D ζ = 0) (w144113 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : w897359 D a) (hq : e721402 w (w002935 ζ 2 a) < 1) :
    w553964 (max (w743370 D w δ (w021641 1 (w002935 ζ 2 a))) (w 2 * max (f670928 D w a) (w874362 D w δ a) ^ 2)) =
      w553964 (max (w743370 D w δ (w021641 3 a)) (w 2 * max (f670928 D w a) (w874362 D w δ a) ^ 2)) := by
  have wz := w508313 w hζ
  have w333658 : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  have hb : n746359 w (w002935 ζ 2 a) = n746359 w a := by
    simp only [n746359, w569048]
    show max (w (a 0)) (max (w (ζ * a 3)) (max (w (a 2)) (w (ζ * a 1)))) =
      max (w (a 0)) (max (w (a 1)) (max (w (a 2)) (w (a 3))))
    rw [w.map_mul, w.map_mul, wz, one_mul, one_mul]
    ac_rfl
  obtain ⟨q0, p1⟩ := w014595 w (w002935 ζ 2 a) (hs.ne 0) hq
  rw [hb] at q0 p1
  have w358612 : w (a 3) < n746359 w a := by
    have e : w (w002935 ζ 2 a 1) = w (a 3) := by
      show w (ζ * a 3) = _
      rw [w.map_mul, wz, one_mul]
    rw [← e]
    exact p1
  have w522939 : w (a 0) < n746359 w a := q0
  obtain ⟨t1, -⟩ := w650548 w a hs.eq 1 2 (by decide) (fun k h1 h2 => by
    fin_cases k
    · exact w522939
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact w358612)
  have n1 : w743370 D w δ (w021641 1 (w002935 ζ 2 a)) = n746359 w a * w (w409785 D δ (w021641 1 (w002935 ζ 2 a))) := by
    have c0 : w (w021641 1 (w002935 ζ 2 a) 0) ≠ n746359 w a := by
      show w (ζ * a 3) ≠ _
      rw [w.map_mul, wz, one_mul]
      exact w358612.ne
    have c2 : w (w021641 1 (w002935 ζ 2 a) 2) = n746359 w a := by
      show w (ζ * a 1) = _
      rw [w.map_mul, wz, one_mul]
      exact t1
    unfold w743370
    rw [w007704, hb, if_neg c0, if_pos c2]
  have w074350 : w743370 D w δ (w021641 3 a) = n746359 w a * w (w409785 D δ (w021641 3 a)) := by
    unfold w743370
    rw [w007704, if_neg (show w (w021641 3 a 0) ≠ n746359 w a from w358612.ne),
      if_pos (show w (w021641 3 a 2) = n746359 w a from t1)]
  have hN : n746359 w a ≠ 0 := by
    rw [← t1]
    exact (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have ha : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have w618899 : ∀ i j, w (v132842 D a i j) ≤ max (f670928 D w a) (w874362 D w δ a) * n746359 w a ^ 2 := by
    intro i j
    have e : w (v132842 D a i j) ≤ f670928 D w a * n746359 w a ^ 2 := by
      unfold f670928
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2))
        (Finset.mem_univ (i, j))
    exact e.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : w (m768693 D δ a 1) ≤ max (f670928 D w a) (w874362 D w δ a) * n746359 w a ^ 3 := by
    have e1 : w544947 D w δ a 1 ≤ w874362 D w δ a := Finset.le_sup (f := w544947 D w δ a) (Finset.mem_univ 1)
    have e2 : w (m768693 D δ a 1) = w544947 D w δ a 1 * n746359 w a ^ 3 := by
      unfold w544947
      rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    rw [e2]
    exact mul_le_mul' (e1.trans (le_max_right _ _)) le_rfl
  have hY := (w336403 D w δ h2 hA ζ hζ w339700 w144113 a hs.ne).2.2.2
  have hY' : w (m768693 D δ (w002935 ζ 2 a) 3 + ζ * (m768693 D δ a 1 + ζ ^ 4 * (a 3 * v132842 D a 0 2))) ≤
      w 2 * (max (f670928 D w a) (w874362 D w δ a) * n746359 w a ^ 3) :=
    hY.trans (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have w453659 : D (ζ * a 3) = ζ * D (a 3) := by
    rw [Derivation.leibniz, w339700, smul_zero, add_zero, smul_eq_mul]
  have e1 : w409785 D δ (w021641 1 (w002935 ζ 2 a)) = ((ζ * a 3) ^ 7 * (-m768693 D δ (w002935 ζ 2 a) 3) ^ 2 +
      (a 0 * D (a 2) - a 2 * D (a 0)) * ((ζ * a 1) ^ 8 * a 2 *
      (ζ * a 3 * D (a 0) - a 0 * D (ζ * a 3)) + ((ζ * a 3) ^ 8 - a 0 ^ 8) * (ζ * a 3) *
      (a 0 * D (a 2) - a 2 * D (a 0)))) / (ζ * a 1) ^ 14 := by
    unfold w409785 v641011 v132842
    rw [w146502]
    rfl
  have w694113 : w409785 D δ (w021641 3 a) = (a 3 ^ 7 * (-m768693 D δ a 1) ^ 2 + (a 2 * D (a 0) - a 0 * D (a 2)) *
      (a 1 ^ 8 * a 0 * (a 3 * D (a 2) - a 2 * D (a 3)) + (a 3 ^ 8 - a 2 ^ 8) * a 3 *
      (a 2 * D (a 0) - a 0 * D (a 2)))) / a 1 ^ 14 := by
    unfold w409785 v641011 v132842
    rw [w031625]
    rfl
  have w350689 := hs.ne 1
  have hB := w624494 w ζ (a 0) (a 1) (a 2) (a 3) (D (a 0)) (D (a 2)) (D (a 3))
    (m768693 D δ (w002935 ζ 2 a) 3) (m768693 D δ a 1)
    ((w409785 D δ (w021641 1 (w002935 ζ 2 a)) + ζ ^ 3 * w409785 D δ (w021641 3 a)) * (ζ ^ 14 * a 1 ^ 14))
    (max (f670928 D w a) (w874362 D w δ a)) (n746359 w a) hζ hs.eq h2.le (ha 0) (ha 1) (ha 2) (ha 3)
    (w618899 0 2) (w618899 2 3) hmi hY' (by
      rw [e1, w694113, w453659]
      field_simp)
  rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul, t1] at hB
  have hfin : n746359 w a * w (w409785 D δ (w021641 1 (w002935 ζ 2 a)) + ζ ^ 3 * w409785 D δ (w021641 3 a)) ≤
      w 2 * max (f670928 D w a) (w874362 D w δ a) ^ 2 := by
    have hpos : 0 < n746359 w a ^ 13 := zero_lt_iff.mpr (pow_ne_zero 13 hN)
    rw [← mul_le_mul_iff_left₀ hpos]
    calc n746359 w a * w (w409785 D δ (w021641 1 (w002935 ζ 2 a)) + ζ ^ 3 * w409785 D δ (w021641 3 a)) * n746359 w a ^ 13
        = w (w409785 D δ (w021641 1 (w002935 ζ 2 a)) + ζ ^ 3 * w409785 D δ (w021641 3 a)) * n746359 w a ^ 14 := by
          rw [show (14 : ℕ) = 1 + 13 from rfl, pow_add, pow_one]; ac_rfl
      _ ≤ w 2 * (max (f670928 D w a) (w874362 D w δ a) ^ 2 * n746359 w a ^ 13) := hB
      _ = w 2 * max (f670928 D w a) (w874362 D w δ a) ^ 2 * n746359 w a ^ 13 := (mul_assoc _ _ _).symm
  rw [n1, w074350, w432159 w _ _ (ζ ^ 3) _ _ (by rw [w.map_pow, wz, one_pow]) hfin]

theorem w525274 {u v c c' : Γ} (hc : c ≠ 0) (hc' : c' ≠ 0) (hl : w553964 c ≤ w553964 c')
    (h : w553964 (max u c) = w553964 (max v c)) : w553964 (max u c') = w553964 (max v c') := by
  have key : ∀ x : Γ, w553964 (max x c') = max (w553964 (max x c)) (w553964 c') := by
    intro x
    by_cases hx : x = 0
    · rw [hx, max_eq_right zero_le, max_eq_right zero_le, max_eq_right hl]
    · rw [w313055 hx hc', w313055 hx hc, max_assoc, max_eq_right hl]
  rw [key u, key v, h]

theorem w017466 {x0 x1 w838305 w862646 w253539 w223984 y2 w501625 c : Γ} (hc : c ≠ 0)
    (h0 : w553964 (max x0 c) = w553964 (max w253539 c)) (h1 : w553964 (max x1 c) = w553964 (max w223984 c))
    (h2 : w553964 (max w838305 c) = w553964 (max y2 c)) (h3 : w553964 (max w862646 c) = w553964 (max w501625 c)) :
    w553964 (max (max x0 (max x1 (max w838305 w862646))) c) = w553964 (max (max w253539 (max w223984 (max y2 w501625))) c) := by
  have ne : ∀ x : Γ, max x c ≠ 0 := fun x e => hc (v332159.mp e).2
  have f : ∀ x y : Γ, w553964 (max (max x y) c) = max (w553964 (max x c)) (w553964 (max y c)) := fun x y => by
    rw [← w313055 (ne x) (ne y), max_max_max_comm, max_self]
  rw [f, f, f, f, f, f, h0, h1, h2, h3]

theorem w658133 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : v090508 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (w339700 : D ζ = 0) (w144113 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : w897359 D a) (hq : e721402 w (w002935 ζ 2 a) < 1)
    (hE : w 2 * max (f670928 D w a) (w874362 D w δ a) ^ 2 ≠ 0) :
    w553964 (max (w130820 D w δ (w002935 ζ 2 a)) (w 2 * max (f670928 D w a) (w874362 D w δ a) ^ 2)) =
      w553964 (max (w130820 D w δ a) (w 2 * max (f670928 D w a) (w874362 D w δ a) ^ 2)) := by
  have e0 := w705880 D w δ h2 hA ζ hζ w339700 w144113 a hs hq
  have e1 := w725097 D w δ h2 hA ζ hζ w339700 w144113 a hs hq
  have e2 := w493701 D w δ h2 hA ζ hζ w339700 w144113 a hs hq
  have w694113 := w932165 D w δ h2 hA ζ hζ w339700 w144113 a hs hq
  unfold w130820
  rw [w569048, w569048]
  have r : max (w743370 D w δ (w021641 0 a)) (max (w743370 D w δ (w021641 1 a))
      (max (w743370 D w δ (w021641 2 a)) (w743370 D w δ (w021641 3 a)))) =
      max (w743370 D w δ (w021641 0 a)) (max (w743370 D w δ (w021641 3 a))
      (max (w743370 D w δ (w021641 2 a)) (w743370 D w δ (w021641 1 a)))) := by ac_rfl
  rw [r]
  exact w017466 hE e0 e1 e2 w694113

theorem w450898 (hR : v667774) (hC : Choice) (hT : v108580) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a)
    (hB : v475981 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (hd : ¬ ∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (s : Bool)
    (hq : e721402 (S.w d) (v157470 a (algebraMap K F z) (2, s)) < 1) :
    w553964 (max (w130820 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (2, false))) (S.w579066 2 * X)) =
      w553964 (max (w130820 D (S.w d) (S.δ d) a) (S.w579066 2 * X)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w339700 : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have h2 : S.w d 2 < 1 := by rw [w263880 S d]; exact S.small
  have hA := S.ap d
  have w144113 := w501732 hR (K := K) (S.w d) (S.δ d) h2 hA (algebraMap K F z) hζ
  obtain ⟨w076856, hfl⟩ := w113930 S a z X hz hs hB d h0 m0
  have w966046 : X ≠ 0 := hB.1
  have w503105 : S.w579066 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hc : S.w d 2 * max (f670928 D (S.w d) a) (w874362 D (S.w d) (S.δ d) a) ^ 2 ≠ 0 := by
    rw [w263880 S d]; exact mul_ne_zero w503105 (pow_ne_zero 2 w076856)
  have hc' : S.w579066 2 * X ≠ 0 := mul_ne_zero w503105 w966046
  have hl : w553964 (S.w d 2 * max (f670928 D (S.w d) a) (w874362 D (S.w d) (S.δ d) a) ^ 2) ≤
      w553964 (S.w579066 2 * X) := by
    rw [w263880 S d, w309752 w503105 (pow_ne_zero 2 w076856), w309752 w503105 w966046, pow_two, w309752 w076856 w076856]
    linarith
  have hch : v157470 a (algebraMap K F z) (2, false) = w002935 (algebraMap K F z) 2 a := by
    simp [v157470, v992182]
  rw [hch]
  cases s
  · have hq' : e721402 (S.w d) (w002935 (algebraMap K F z) 2 a) < 1 := by rw [← hch]; exact hq
    exact w525274 hc hc' hl
      (w658133 D (S.w d) (S.δ d) h2 hA _ hζ w339700 w144113 a hs           hq' hc)
  · have hsa : w897359 D (w023256 a) := by
      have e : v157470 a (algebraMap K F z) (0, true) = w023256 a := by simp [v157470, v992182, w002935]
      rw [← e]
      exact (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 hA hζ hs (0, true)).1
    have hf : w002935 (algebraMap K F z) 2 (w023256 a) = w023256 (w002935 (algebraMap K F z) 2 a) := by
      funext i; fin_cases i <;> rfl
    have hct : v157470 a (algebraMap K F z) (2, true) = w023256 (w002935 (algebraMap K F z) 2 a) := by
      simp [v157470, v992182]
    have hq' : e721402 (S.w d) (w002935 (algebraMap K F z) 2 (w023256 a)) < 1 := by
      rw [hf, ← hct]; exact hq
    obtain ⟨hep, hjm, w247376⟩ := w413355 D (S.w d) (S.δ d) a
    have w009678 : S.w d 2 * max (f670928 D (S.w d) (w023256 a)) (w874362 D (S.w d) (S.δ d) (w023256 a)) ^ 2 ≠ 0 := by
      rw [hep, hjm]; exact hc
    have key := w658133 D (S.w d) (S.δ d) h2 hA _ hζ w339700 w144113 (w023256 a) hsa hq' w009678
    rw [hf, (w413355 D (S.w d) (S.δ d) (w002935 (algebraMap K F z) 2 a)).2.2, hep, hjm, w247376] at key
    exact w525274 hc hc' hl key

theorem w811809 (hR : v667774) (hC : Choice) (hT : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a)
    (hB : v475981 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (hd : ¬ ∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1)
    (w457948 : ∃ q, e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1) :
    w553964 (max (v676901 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.w579066 2 * X)) =
      w553964 (max (v676901 D S.w579066 S.δ0 a (algebraMap K F z)) (S.w579066 2 * X)) := by
  have e0 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) = w130820 D S.w579066 S.δ0 a := by
    unfold v676901
    rw [dif_neg h0, dif_neg (fun h => by obtain ⟨q, hq⟩ := h; exact m0 q hq)]
  have w644468 : v676901 D (S.w d) (S.δ d) a (algebraMap K F z) =
      w130820 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) w457948.choose) := by
    unfold v676901
    rw [dif_neg hd, dif_pos w457948]
  have hB0 := w476422 hR hC hT S a z X hz hs hB d (0, false)
    (Or.inr ⟨h0, Or.inr ⟨rfl, m0⟩⟩) (fun q r _ => h0 ⟨q, r⟩)
  rw [w240262] at hB0
  rw [e0, w644468, ← hB0]
  have hq := w457948.choose_spec
  generalize w457948.choose = q at hq ⊢
  obtain ⟨i, s⟩ := q
  rw [w370056 D (S.w d) (S.δ d) a _ i s]
  have w806602 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases w806602 with rfl | rfl | rfl
  · rw [w240262]
  · rw [w037109 D (S.w d) (S.δ d) a _ hs s hq]
  · exact w450898 hR hC hT S a z X hz hs hB d h0 hd m0 s hq

end w347808

theorem w347808 : v930451 w595132 := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB d
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w682118 : S.w d 2 < 1 := by rw [w347808.w263880 S d]; exact S.small
  have w819175 := hC K F D S.w579066 S.δ0 a (algebraMap K F z) S.small S.w121116 hζ hs
  have w742565 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) w682118 (S.ap d) hζ hs
  have w416322 := ((hT K F D S a z X hz hs).2 d).2.2
  by_cases w669257 : ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q)
  · obtain ⟨⟨i0, t0⟩, w190203⟩ := w669257
    obtain ⟨s1, hs1⟩ := w416322 i0 ⟨t0, w190203⟩
    have e0 := ((w819175 (i0, t0)).2 w190203).2.1
    have w644468 := ((w742565 (i0, s1)).2 hs1).2.1
    by_cases w109557 : ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) ∧
        w347808.w262278 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q)
    · by_cases w387423 : ∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) ∧
          w347808.w262278 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)
      · obtain ⟨⟨w674330, t1⟩, r1, d1⟩ := w109557
        obtain ⟨⟨w399631, t2⟩, r2, d2⟩ := w387423
        have f1 : w674330 = i0 := ((w819175 (i0, t0)).2 w190203).2.2 (w674330, t1) r1
        have f2 : w399631 = i0 := ((w742565 (i0, s1)).2 hs1).2.2 (w399631, t2) r2
        rw [((w819175 (w674330, t1)).2 r1).2.1, ((w742565 (w399631, t2)).2 r2).2.1, w347808.w049026,
          w347808.w049026, if_pos d1, if_pos d2, f1, f2]
        exact w347808.w503359 (w347808.w144864 S a _ d i0 t2 t1)
      · exact w347808.w656358 hR hC hT S a z X hz hs hB d ⟨(i0, t0), w190203⟩
          (fun h => w387423 (h.mp w109557))
    · by_cases w387423 : ∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) ∧
          w347808.w262278 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)
      · exact w347808.w656358 hR hC hT S a z X hz hs hB d ⟨(i0, t0), w190203⟩
          (fun h => w109557 (h.mpr w387423))
      · have n0 : ¬ w347808.w262278 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i0, t0)) :=
          fun h => w109557 ⟨_, w190203, h⟩
        have nd : ¬ w347808.w262278 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (i0, s1)) :=
          fun h => w387423 ⟨_, hs1, h⟩
        rw [e0, w644468, w347808.w049026, w347808.w049026, if_neg n0, if_neg nd,
          w347808.w370056 D (S.w d) (S.δ d) a _ i0 s1,
          w347808.w370056 D S.w579066 S.δ0 a _ i0 t0]
        exact w347808.w476422 hR hC hT S a z X hz hs hB d (i0, false)
          (Or.inl ⟨t0, w190203⟩) (fun q r h => w109557 ⟨q, r, h⟩)
  · by_cases w583508 : ∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)
    · exact w347808.w298739 hR hC hT S a z X hz hs hB d w669257 w583508
    · have e0 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) =
          if h : ∃ q, e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1 then
            w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) h.choose) else w130820 D S.w579066 S.δ0 a := by
        unfold v676901; rw [dif_neg w669257]
      have w644468 : v676901 D (S.w d) (S.δ d) a (algebraMap K F z) =
          if h : ∃ q, e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1 then
            w130820 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) h.choose) else w130820 D (S.w d) (S.δ d) a := by
        unfold v676901; rw [dif_neg w583508]
      by_cases M0 : ∃ q, e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1
      · have w558391 : ∃ q, e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1 :=
          ⟨M0.choose, w347808.w502708 S d _ M0.choose_spec⟩
        have w145165 : w558391.choose = M0.choose :=
          w347808.w088922 (S.w d) a _ hζ hs _ _ w558391.choose_spec
            (w347808.w502708 S d _ M0.choose_spec)
        rw [e0, w644468, dif_pos M0, dif_pos w558391, w145165]
        exact w347808.w476422 hR hC hT S a z X hz hs hB d M0.choose
          (Or.inr ⟨w669257, Or.inl M0.choose_spec⟩) (fun q r _ => w669257 ⟨q, r⟩)
      · by_cases w558391 : ∃ q, e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1
        · exact w347808.w811809 hR hC hT S a z X hz hs hB d w669257 w583508
            (fun q h => M0 ⟨q, h⟩) w558391
        · rw [e0, w644468, dif_neg M0, dif_neg w558391]
          have := w347808.w476422 hR hC hT S a z X hz hs hB d (0, false)
            (Or.inr ⟨w669257, Or.inr ⟨rfl, fun q h => M0 ⟨q, h⟩⟩⟩) (fun q r _ => w669257 ⟨q, r⟩)
          rwa [w347808.w240262] at this

end w439130.w376741

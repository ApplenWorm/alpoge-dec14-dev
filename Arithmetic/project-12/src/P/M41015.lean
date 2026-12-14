import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical

namespace w768261

theorem w388916 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    n746359 w (u ∘ π) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h

theorem w385867 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) (a b : Fin 4) :
    pp D w (u ∘ π) a b = pp D w u (π a) (π b) := by
  simp only [pp, w388916]; rfl

def w658122 : Perm (Fin 4) := swap 0 2 * swap 1 3

theorem w091328 : w658122 0 = 2 := by decide
theorem w866885 : w658122 1 = 3 := by decide
theorem w871970 : w658122 2 = 0 := by decide
theorem w067888 : w658122 3 = 1 := by decide

theorem w450151 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    w439130.w559789.o153732 D w (u ∘ ((σ * w658122 : Perm (Fin 4)) : Fin 4 → Fin 4)) = w439130.w559789.o153732 D w (u ∘ σ) := by
  unfold w439130.w559789.o153732
  rw [w385867, w385867, w385867, w385867]
  simp only [Perm.coe_mul, Function.comp_apply, w091328, w866885, w871970, w067888]
  exact max_comm _ _

theorem w084529 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w439130.w559789.v407895 D (x / y) = D x / x - D y / y := by
  unfold w439130.w559789.v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w968708 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u) (b : Fin 4) :
    ∑ i, u i * (D (u i) / u i - D (u b) / u b) = 0 := by
  have h1 : ∀ i, u i * (D (u i) / u i - D (u b) / u b) = D (u i) - u i * (D (u b) / u b) := by
    intro i
    rw [mul_sub]
    congr 1
    field_simp [w050337.ne i]
  simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum, w050337.eq, map_zero,
    zero_mul, sub_zero]

theorem w523424 {A B C E e1 e2 w694113 : Γ} (hA : A ≠ 0) (hC : C ≤ A) (hE : E ≤ A)
    (h : A * e1 ≤ max (C * e2) (E * w694113)) :
    A * B * e1 ^ 7 ≤ max (C * B * e2 ^ 7) (E * B * w694113 ^ 7) := by
  have key : ∀ X e : Γ, X ≤ A → A * e1 ≤ X * e → A * B * e1 ^ 7 ≤ X * B * e ^ 7 := by
    intro X e hX h1
    have hpos : (0 : Γ) < A ^ 6 := zero_lt_iff.mpr (pow_ne_zero _ hA)
    have h7 : ∀ Y : Γ, Y ^ 7 = Y ^ 6 * Y := fun Y => pow_succ Y 6
    have w791086 : A ^ 6 * (A * B * e1 ^ 7) = B * (A * e1) ^ 7 := by
      rw [mul_pow, h7 A]
      simp only [mul_comm, mul_assoc, mul_left_comm]
    have w376330 : B * (X * e) ^ 7 = X ^ 6 * (X * B * e ^ 7) := by
      rw [mul_pow, h7 X]
      simp only [mul_comm, mul_assoc, mul_left_comm]
    apply le_of_mul_le_mul_left _ hpos
    calc A ^ 6 * (A * B * e1 ^ 7) = B * (A * e1) ^ 7 := w791086
      _ ≤ B * (X * e) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h1 7)
      _ = X ^ 6 * (X * B * e ^ 7) := w376330
      _ ≤ A ^ 6 * (X * B * e ^ 7) := mul_le_mul' (pow_le_pow_left' hX 6) le_rfl
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (key C e2 hC h)
  · exact le_max_of_le_right (key E w694113 hE h)

theorem w290541 {A B C e1 e2 w694113 : Γ} (hA : A ≤ C) (hB : B ≤ C) (h : e1 ≤ max e2 w694113) :
    A * B * e1 ^ 7 ≤ max (A * C * e2 ^ 7) (C * B * w694113 ^ 7) := by
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (mul_le_mul' (mul_le_mul' le_rfl hB) (pow_le_pow_left' h 7))
  · exact le_max_of_le_right (mul_le_mul' (mul_le_mul' hA le_rfl) (pow_le_pow_left' h 7))

theorem w722420 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u) (w : Valuation F Γ) (a b c d : Fin 4)
    (hcov : ∀ m : Fin 4, m = a ∨ m = b ∨ m = c ∨ m = d)
    (hPb : u a * (D (u a) / u a - D (u b) / u b) + u c * (D (u c) / u c - D (u b) / u b)
      + u d * (D (u d) / u d - D (u b) / u b) = 0)
    (hPa : u b * (D (u b) / u b - D (u a) / u a) + u c * (D (u c) / u c - D (u a) / u a)
      + u d * (D (u d) / u d - D (u a) / u a) = 0) :
    pp D w u a b ≤
      max (max (pp D w u a c) (pp D w u c b)) (max (pp D w u a d) (pp D w u d b)) := by
  have hpp : ∀ x y, pp D w u x y =
      w (u x) * w (u y) * w (D (u x) / u x - D (u y) / u y) ^ 7 / n746359 w u ^ 2 := by
    intro x y
    unfold pp
    rw [w084529 D (w050337.ne x) (w050337.ne y), map_mul, map_mul, map_pow]
  have hmono : Monotone (fun x : Γ => x / n746359 w u ^ 2) := fun x y h => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul' h le_rfl
  have w304552 : ∀ x y : Γ, max (x / n746359 w u ^ 2) (y / n746359 w u ^ 2) = max x y / n746359 w u ^ 2 :=
    fun x y => (hmono.map_max (a := x) (b := y)).symm
  rw [hpp a b, hpp a c, hpp c b, hpp a d, hpp d b, w304552, w304552, w304552]
  apply hmono
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hmax : ∀ i, w (u i) ≤ w (u m) := fun i => by
    have := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    rw [hm] at this
    exact this
  have w713276 : ∀ i, w (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (w050337.ne i)
  set va := D (u a) / u a
  set vb := D (u b) / u b
  set w427383 := D (u c) / u c
  set w985925 := D (u d) / u d
  rcases hcov m with h | h | h | h <;> rw [h] at hmax
  · have w618899 : w (u a) * w (va - vb) ≤ max (w (u c) * w (w427383 - vb)) (w (u d) * w (w985925 - vb)) := by
      have e : u a * (va - vb) = -(u c * (w427383 - vb) + u d * (w985925 - vb)) := by
        linear_combination hPb
      rw [← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
      exact Valuation.map_add _ _ _
    have := w523424 (B := w (u b)) (w713276 a) (hmax c) (hmax d) w618899
    exact le_trans this
      (max_le (le_max_of_le_left (le_max_right _ _)) (le_max_of_le_right (le_max_right _ _)))
  · have w618899 : w (u b) * w (vb - va) ≤ max (w (u c) * w (w427383 - va)) (w (u d) * w (w985925 - va)) := by
      have e : u b * (vb - va) = -(u c * (w427383 - va) + u d * (w985925 - va)) := by
        linear_combination hPa
      rw [← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
      exact Valuation.map_add _ _ _
    have := w523424 (B := w (u a)) (w713276 b) (hmax c) (hmax d) w618899
    rw [Valuation.map_sub_swap w vb va, Valuation.map_sub_swap w w427383 va,
      Valuation.map_sub_swap w w985925 va, mul_comm (w (u b)) (w (u a)),
      mul_comm (w (u c)) (w (u a)), mul_comm (w (u d)) (w (u a))] at this
    exact le_trans this
      (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _)))
  · have w631905 : w (va - vb) ≤ max (w (va - w427383)) (w (w427383 - vb)) := by
      have e : va - vb = (va - w427383) + (w427383 - vb) := by ring
      rw [e]
      exact Valuation.map_add _ _ _
    exact le_max_of_le_left (w290541 (hmax a) (hmax b) w631905)
  · have w631905 : w (va - vb) ≤ max (w (va - w985925)) (w (w985925 - vb)) := by
      have e : va - vb = (va - w985925) + (w985925 - vb) := by ring
      rw [e]
      exact Valuation.map_add _ _ _
    exact le_max_of_le_right (w290541 (hmax a) (hmax b) w631905)

theorem w774184 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u) (w : Valuation F Γ) (i j : Fin 3)
    (hi : w439130.w559789.o153732 D w (w694462 i u) < w439130.w559789.f670928 D w u)
    (hj : w439130.w559789.o153732 D w (w694462 j u) < w439130.w559789.f670928 D w u) : i = j := by
  have hsym : ∀ a b, pp D w u b a = pp D w u a b := by
    intro a b
    unfold pp
    rw [w084529 D (w050337.ne b) (w050337.ne a),
      w084529 D (w050337.ne a) (w050337.ne b), map_mul, map_mul, map_pow, map_mul,
      map_mul, map_pow, Valuation.map_sub_swap, mul_comm (w (u b))]
  have hdiag : ∀ a, pp D w u a a = 0 := by
    intro a
    unfold pp
    rw [div_self (w050337.ne a)]
    unfold w439130.w559789.v407895
    simp
  have w287759 := hsym 0 1
  have w848999 := hsym 0 2
  have w209562 := hsym 0 3
  have w392777 := hsym 1 3
  have w885901 := hsym 2 1
  have f32 := hsym 2 3
  have w122741 := w722420 D u w050337 w 0 1 2 3 (by decide)
    (by have h := w968708 D u w050337 1; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := w968708 D u w050337 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have w551399 := w722420 D u w050337 w 2 3 0 1 (by decide)
    (by have h := w968708 D u w050337 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := w968708 D u w050337 2; rw [Fin.sum_univ_four] at h; linear_combination h)
  have w769808 := w722420 D u w050337 w 0 2 1 3 (by decide)
    (by have h := w968708 D u w050337 2; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := w968708 D u w050337 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have w680246 := w722420 D u w050337 w 1 3 0 2 (by decide)
    (by have h := w968708 D u w050337 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := w968708 D u w050337 1; rw [Fin.sum_univ_four] at h; linear_combination h)
  have w049066 := w722420 D u w050337 w 0 3 1 2 (by decide)
    (by have h := w968708 D u w050337 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := w968708 D u w050337 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have w549778 := w722420 D u w050337 w 2 1 0 3 (by decide)
    (by have h := w968708 D u w050337 1; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := w968708 D u w050337 2; rw [Fin.sum_univ_four] at h; linear_combination h)
  have w532320 : max (pp D w u 0 1) (pp D w u 2 3) ≤
      max (max (pp D w u 0 2) (pp D w u 1 3)) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    refine max_le (le_trans w122741 ?_) (le_trans w551399 ?_) <;>
      simp only [w287759, w848999, w209562, w392777, w885901, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have w578897 : max (pp D w u 0 2) (pp D w u 1 3) ≤
      max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    refine max_le (le_trans w769808 ?_) (le_trans w680246 ?_) <;>
      simp only [w287759, w848999, w209562, w392777, w885901, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have w053627 : max (pp D w u 0 3) (pp D w u 2 1) ≤
      max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 2) (pp D w u 1 3)) := by
    refine max_le (le_trans w049066 ?_) (le_trans w549778 ?_) <;>
      simp only [w287759, w848999, w209562, w392777, w885901, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have w148024 : ∀ m : Fin 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by decide
  have hep : w439130.w559789.f670928 D w u ≤ max (max (max (pp D w u 0 1) (pp D w u 2 3))
      (max (pp D w u 0 2) (pp D w u 1 3))) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    unfold w439130.w559789.f670928
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨a, b⟩ := c
    rcases w148024 a with rfl | rfl | rfl | rfl <;> rcases w148024 b with rfl | rfl | rfl | rfl <;>
      simp only [hdiag, w287759, w848999, w209562, w392777, w885901, f32, zero_le, le_max_iff, le_refl, true_or,
        or_true]
  have w143865 : w439130.w559789.o153732 D w (w694462 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    unfold w439130.w559789.o153732 w694462
    rw [w385867, w385867]
    rfl
  have hn1 : w439130.w559789.o153732 D w (w694462 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    unfold w439130.w559789.o153732 w694462
    rw [w385867, w385867]
    rfl
  have hn2 : w439130.w559789.o153732 D w (w694462 2 u) = max (pp D w u 0 3) (pp D w u 2 1) := by
    unfold w439130.w559789.o153732 w694462
    rw [w385867, w385867]
    rfl
  have hc3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases hc3 i with rfl | rfl | rfl <;> rcases hc3 j with rfl | rfl | rfl <;>
  first
  | rfl
  | (rw [w143865, hn1, hn2] at * <;> skip
     first
     | exact absurd hep (not_le.mpr (max_lt (max_lt hi hj) (lt_of_le_of_lt w053627 (max_lt hi hj))))
     | exact absurd hep (not_le.mpr (max_lt (max_lt hj hi) (lt_of_le_of_lt w053627 (max_lt hj hi))))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt hi (lt_of_le_of_lt w578897 (max_lt hi hj))) hj))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt hj (lt_of_le_of_lt w578897 (max_lt hj hi))) hi))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt (lt_of_le_of_lt w532320 (max_lt hi hj)) hi) hj))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt (lt_of_le_of_lt w532320 (max_lt hj hi)) hj) hi)))

theorem w747733 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ w553964 a < w553964 b ∨ (w553964 a = w553964 b ∧ w875373 b ≤ w875373 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_eq_right, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem w664968 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ w553964 a < w553964 b ∨ (w553964 a = w553964 b ∧ w875373 b < w875373 a) := by
  rw [← not_le, w747733 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (w553964 a) (w553964 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> linarith

theorem w344393 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (d : S.Dir) {g h : F} (H : S.w579066 g < S.w579066 h) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [w664968 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.w342915, S.w342915]; exact lt_irrefl _)

theorem w476448 {F : Type} [Field F] {L : List F} {N : ℕ} {g x : F}
    (hg : g ∈ w111896 N L) (hx : x ∈ L) (hx0 : x ≠ 0) (k : ℤ) :
    g * x ^ k ∈ w111896 (N + k.natAbs) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
  refine ⟨(e + Pi.single i k : Fin L.length → ℤ), fun j => ?_, ?_⟩
  · have := he j
    have := abs_nonneg k
    by_cases hj : j = i
    · subst hj; simp only [Pi.add_apply, Pi.single_eq_same]
      have := abs_add_le (e j) k
      push_cast; linarith
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]; push_cast; linarith
  · have h1 : ∀ j, L.get j ^ ((e + Pi.single i k : Fin L.length → ℤ) j) =
        L.get j ^ e j * L.get j ^ ((Pi.single i k : Fin L.length → ℤ) j) := by
      intro j
      by_cases hj : j = i
      · subst hj; simp only [Pi.add_apply]; exact zpow_add₀ hx0 _ _
      · simp [Pi.single_eq_of_ne hj]
    rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp

theorem w315038 {F : Type} [Field F] {L : List F} {N : ℕ} {g : F}
    (hg : g ∈ w111896 N L) : g⁻¹ ∈ w111896 N L := by
  obtain ⟨e, he, rfl⟩ := hg
  refine ⟨-e, fun j => by simpa using he j, ?_⟩
  rw [← Finset.prod_inv_distrib]
  simp [zpow_neg]

theorem w955103 {F : Type} [Field F] {L : List F} {N M : ℕ} (h : N ≤ M) {g : F}
    (hg : g ∈ w111896 N L) : g ∈ w111896 M L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun j => (he j).trans (by exact_mod_cast h), rfl⟩

theorem w993327 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : w280684 D B T) (P : C.V → Prop)
    (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih =>
      obtain ⟨d, d', e⟩ := e
      exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem w682628 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b c d : Fin 4) :
    pp D w u c d < pp D w u a b ↔
      w (u c * u d * v407895 D (u c / u d) ^ 7) < w (u a * u b * v407895 D (u a / u b) ^ 7) := by
  have hn : n746359 w u ≠ 0 := by
    have h0 : w (u 0) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu 0))) h0)
  unfold pp
  exact div_lt_div_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 hn))

theorem w501706 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (v v' : Valuation F Γ)
    (hT : ∀ a b c d : Fin 4, u a * u b * v407895 D (u a / u b) ^ 7 ≠ 0 →
      v (u c * u d * v407895 D (u c / u d) ^ 7) < v (u a * u b * v407895 D (u a / u b) ^ 7) →
      v' (u c * u d * v407895 D (u c / u d) ^ 7) < v' (u a * u b * v407895 D (u a / u b) ^ 7))
    (i : Fin 3) (h : w439130.w559789.o153732 D v (w694462 i u) < w439130.w559789.f670928 D v u) :
    w439130.w559789.o153732 D v' (w694462 i u) < w439130.w559789.f670928 D v' u := by
  obtain ⟨w085426, -, hab⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D v u c.1 c.2)
  have hep : w439130.w559789.f670928 D v u = pp D v u w085426.1 w085426.2 := hab
  have key : ∀ c d, pp D v u c d < w439130.w559789.f670928 D v u →
      pp D v' u c d < w439130.w559789.f670928 D v' u := by
    intro c d hcd
    rw [hep] at hcd
    have hX : u w085426.1 * u w085426.2 * v407895 D (u w085426.1 / u w085426.2) ^ 7 ≠ 0 := by
      intro h0
      have : pp D v u w085426.1 w085426.2 = 0 := by simp [pp, h0]
      rw [this] at hcd
      exact not_lt_zero hcd
    refine lt_of_lt_of_le ((w682628 D v' u hu _ _ c d).2
      (hT _ _ c d hX ((w682628 D v u hu _ _ c d).1 hcd))) ?_
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D v' u c.1 c.2) (Finset.mem_univ w085426)
  unfold w439130.w559789.o153732 at h ⊢
  unfold w694462 at h ⊢
  rw [w385867, w385867] at h ⊢
  exact max_lt (key _ _ (lt_of_le_of_lt (le_max_left _ _) h))
    (key _ _ (lt_of_le_of_lt (le_max_right _ _) h))

theorem w472724 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b c d : Fin 4)
    (hab : v407895 D (u a / u b) ≠ 0) (hcd : v407895 D (u c / u d) ≠ 0) :
    u a * u b * v407895 D (u a / u b) ^ 7 / (u c * u d * v407895 D (u c / u d) ^ 7) ∈ w606219 D δ q u := by
  have hu' : ∀ a, u a ∈ w083519 D δ u := fun a => by
    simp only [w083519, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange,
      List.mem_ofFn, true_and]
    exact Or.inl (Or.inl (Or.inr ⟨a, rfl⟩))
  have hom : ∀ a b, v407895 D (u a / u b) ∈ w083519 D δ u := fun a b => by
    simp only [w083519, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange,
      List.mem_ofFn, true_and]
    exact Or.inl (Or.inr ⟨a, Or.inl (Or.inr ⟨b, rfl⟩)⟩)
  have hL : ∀ {x : F}, x ∈ w083519 D δ u → x ∈ w083519 D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => v139093 D δ q (u ∘ σ) :=
    fun h => List.mem_append_left _ h
  have h1 : (1 : F) ∈ w111896 0 (w083519 D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => v139093 D δ q (u ∘ σ)) :=
    ⟨0, fun _ => by simp, by simp⟩
  have hm := w476448 (w476448 (w476448
    (w476448 (w476448 (w476448 h1
      (hL (hu' a)) (hu a) 1) (hL (hu' b)) (hu b) 1) (hL (hom a b)) hab 7)
      (hL (hu' c)) (hu c) (-1)) (hL (hu' d)) (hu d) (-1)) (hL (hom c d)) hcd (-7)
  have he : u a * u b * v407895 D (u a / u b) ^ 7 / (u c * u d * v407895 D (u c / u d) ^ 7) =
      1 * u a ^ (1 : ℤ) * u b ^ (1 : ℤ) * v407895 D (u a / u b) ^ (7 : ℤ) * u c ^ (-1 : ℤ) *
        u d ^ (-1 : ℤ) * v407895 D (u c / u d) ^ (-7 : ℤ) := by
    simp only [zpow_neg, zpow_ofNat]
    ring
  rw [he]
  exact w955103 (by norm_num) hm

theorem w785614 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (B : Set F) (C : w280684 D B fun δ q => w606219 D δ q u)
    (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e') (a b c d : Fin 4)
    (hX : u a * u b * v407895 D (u a / u b) ^ 7 ≠ 0)
    (hlt : (C.S e.1).w e.2 (u c * u d * v407895 D (u c / u d) ^ 7) <
      (C.S e.1).w e.2 (u a * u b * v407895 D (u a / u b) ^ 7)) :
    (C.S e'.1).w e'.2 (u c * u d * v407895 D (u c / u d) ^ 7) <
      (C.S e'.1).w e'.2 (u a * u b * v407895 D (u a / u b) ^ 7) := by
  set v := (C.S e.1).w e.2
  set v' := (C.S e'.1).w e'.2
  have hX' : v' (u a * u b * v407895 D (u a / u b) ^ 7) ≠ 0 := (Valuation.ne_zero_iff _).2 hX
  by_cases hY : u c * u d * v407895 D (u c / u d) ^ 7 = 0
  · rw [hY, map_zero]
    exact zero_lt_iff.2 hX'
  have hab : v407895 D (u a / u b) ≠ 0 := fun h => hX (by simp [h])
  have hcd : v407895 D (u c / u d) ≠ 0 := fun h => hY (by simp [h])
  have hmem := w472724 D ((C.S e.1).δ e.2) (C.q e.1 e.2) u hu a b c d hab hcd
  obtain ⟨-, -, len, -, hE⟩ := C.edge e e' he
  have hiff := (hE _ hmem).2.2
  have w597482 : 0 < v (u c * u d * v407895 D (u c / u d) ^ 7) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hY)
  have w590830 : 0 < v' (u c * u d * v407895 D (u c / u d) ^ 7) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hY)
  rw [map_div₀, map_div₀, div_le_one₀ w597482, div_le_one₀ w590830] at hiff
  exact not_le.1 fun h => (not_le.2 hlt) (hiff.2 h)

theorem w432858 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u) (B : Set F) (C : w280684 D B fun δ q => w606219 D δ q u)
    (hdisj : ∀ (w : Valuation F Γ) (i j : Fin 3), w439130.w559789.o153732 D w (w694462 i u) < w439130.w559789.f670928 D w u →
      w439130.w559789.o153732 D w (w694462 j u) < w439130.w559789.f670928 D w u → i = j)
    (w512847 : ∀ x, w381277 D (C.S x).w579066 u) :
    ∃ i : Fin 3, ∀ x, w439130.w559789.o153732 D (C.S x).w579066 (w694462 i u) < w439130.w559789.f670928 D (C.S x).w579066 u := by
  have hu := w050337.ne
  obtain ⟨i, hi⟩ := w512847 C.root
  have dir : ∀ (x : C.V) (d : (C.S x).Dir) (k : Fin 3),
      w439130.w559789.o153732 D (C.S x).w579066 (w694462 k u) < w439130.w559789.f670928 D (C.S x).w579066 u →
      w439130.w559789.o153732 D ((C.S x).w d) (w694462 k u) < w439130.w559789.f670928 D ((C.S x).w d) u :=
    fun x d k => w501706 D u hu _ _
      (fun _ _ _ _ _ h => w344393 (C.S x) d h) k
  refine ⟨i, fun y => w993327 C
    (fun x => w439130.w559789.o153732 D (C.S x).w579066 (w694462 i u) < w439130.w559789.f670928 D (C.S x).w579066 u) ?_ hi y⟩
  intro e e' he hP
  obtain ⟨j, hj⟩ := w512847 e'.1
  have h2 := w501706 D u hu _ _
    (fun a b c d hX h => w785614 D u hu B C e e' he a b c d hX h) i (dir e.1 e.2 i hP)
  obtain rfl := hdisj _ i j h2 (dir e'.1 e'.2 j hj)
  exact hj

theorem w565214 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ w553964 a < w553964 b ∨ (w553964 a = w553964 b ∧ w875373 b ≤ w875373 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [w553964, w875373, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem w571396 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ w553964 a < w553964 b ∨ (w553964 a = w553964 b ∧ w875373 b < w875373 a) := by
  rw [← not_le, w565214 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (w553964 a) (w553964 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem w905398 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : v895175 p K F D) (d : S.Dir) {g h : F}
    (H : S.w579066 g < S.w579066 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [w571396 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.w342915, S.w342915]; exact lt_irrefl _)

theorem w046449 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : w439130.w559789.w897359 D u) (σ : Perm (Fin 4)) :
    w439130.w559789.w897359 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  w727026 := have ⟨i, j, h⟩ := s.w727026; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w940699 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : w280684 D B T)
    (P : C.V → Prop) (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x)
    (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem w467523 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : w280684 D B T)
    {u : Fin 4 → F} (s : w439130.w559789.w897359 D u) (hB : w439130.w559789.v929462 u ⊆ B) (x : C.V) :
    Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.w727026
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  w940699 C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem w476463 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) (E : F) :
    v885041 w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold v885041
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring

theorem w799219 {X N Y : Γ} (hX : w875373 X = 0) (hY : w875373 Y = 0) (hl : w553964 X = w553964 N)
    (hN : N ≤ Y) (w613879 : X ≠ 0 → N ≠ 0) : X ≤ Y := by
  rcases eq_or_ne X 0 with rfl | w966046
  · exact zero_le
  have w595136 := w613879 w966046
  have w597482 : Y ≠ 0 := fun h => w595136 (le_antisymm (h ▸ hN) zero_le)
  have h1 : w553964 N ≤ w553964 Y := by
    rcases (w565214 w595136 w597482).1 hN with c | ⟨c, -⟩
    exacts [c.le, c.le]
  rcases (hl ▸ h1).lt_or_eq with c | c
  · exact (w565214 w966046 w597482).2 (.inl c)
  · exact (w565214 w966046 w597482).2 (.inr ⟨c, by rw [hX, hY]⟩)

theorem w681441 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (w618899 : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w439130.w559789.v929462 u ⊆ B)
    (C : w280684 D B fun δ q => w606219 D δ q u) (hT : w020247 u C ∅) :
    ∀ x, ∃ q0, w702175 (C.S x).w579066 (C.S x).δ0 q0 ∧ w135607 D (C.S x).w579066 (C.S x).δ0 q0 u := by
  intro x
  obtain ⟨t, ht, -, -⟩ := C.w928708 x
  have h2 : (C.S x).w579066 2 < 1 := by simpa using (C.S x).small
  obtain ⟨q0, w190203⟩ := hG.1.1.1 K F D u w050337 (C.S x).w579066 (C.S x).δ0 t h2 (C.S x).w121116 ht.1
  refine ⟨q0, w190203, fun σ E hE => ?_⟩
  obtain ⟨w221876, w296263, -⟩ := hG.1.2.1 K F D u w050337 (C.S x).w579066 (C.S x).δ0 q0 h2 (C.S x).w121116 w190203
  obtain ⟨d⟩ := w467523 C w050337 hB x
  have w469865 : (C.S x).w d 2 < 1 := by
    have := w905398 (C.S x) d (g := 2) (h := 1) (by simpa using h2)
    simpa using this
  have hex := (hG.1.2.2.2.1 K F D u w050337 ((C.S x).w d) ((C.S x).δ d) (C.q x d) w469865
    ((C.S x).ap d) (C.frob x d)).1 (σ 0)
  have hex' : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      w293445 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := by
    obtain ⟨τ, E', h1, h2⟩ := hex
    exact ⟨⟨τ, E'⟩, h1, h2⟩
  obtain ⟨Y, w597482, w652660, w297935⟩ := ((hT.2 x).2 (σ 0) d).2 (Set.notMem_empty _)
  have w867565 : w733006 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u (σ 0) =
      v885041 ((C.S x).w d) (u ∘ hex'.choose.1) hex'.choose.2 := by
    unfold w733006; rw [dif_pos hex']
  set c := hex'.choose with w839225
  have hc : c.1 0 = σ 0 ∧ w293445 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 :=
    hex'.choose_spec
  have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c.1) = u ∘ c.1 := by
    funext i; simp
  have w535100 := hG.1.2.2.2.2.1 K F D (u ∘ σ) (w046449 w050337 σ) (C.S x) q0 (C.q x)
    ⟨t, ht⟩ w190203 (C.frob x) d (σ⁻¹ * c.1) E c.2 (by simp [Perm.mul_apply, hc.1]) hE
    (hcomp ▸ hc.2)
  rw [w296263 σ] at w535100
  have hX : v885041 (C.S x).w579066 (u ∘ σ) c.2 ≤ Y := by
    have e1 : v885041 (C.S x).w579066 (u ∘ σ) c.2 = v885041 (C.S x).w579066 (u ∘ c.1) c.2 := by
      rw [w476463, w476463, hc.1]
    rw [e1]
    refine w799219 (N := w733006 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u (σ 0))
      ?_ w597482 ?_ w652660 ?_
    · unfold v885041; rw [← map_pow]; exact (C.S x).w342915 _
    · rw [w867565]; unfold v885041; rw [← map_pow, ← map_pow, (C.S x).size]
    · rw [w867565]; unfold v885041; rw [← map_pow, ← map_pow]
      intro h h'
      exact h ((map_eq_zero _).2 ((map_eq_zero _).1 h'))
  have hlt : (C.S x).w579066 2 ^ 49 * w492462 D (C.S x).w579066 (C.S x).δ0 u <
      w492462 D (C.S x).w579066 (C.S x).δ0 u :=
    mul_lt_of_lt_one_left (zero_lt_iff.2 w221876) (pow_lt_one₀ zero_le h2 (by norm_num))
  have w745764 : (C.S x).w579066 E ≤ (C.S x).w579066 (E - c.2) ∨ (C.S x).w579066 E ≤ (C.S x).w579066 c.2 := by
    have := (C.S x).w579066.map_add (E - c.2) c.2
    rw [sub_add_cancel] at this
    exact le_max_iff.1 this
  rw [w476463] at w535100 hX ⊢
  rcases w745764 with h | h
  · exact lt_of_le_of_lt (le_trans (by gcongr) w535100) hlt
  · exact lt_of_le_of_lt (le_trans (by gcongr) hX) w297935

theorem w324323 {ι : Type} (f : ι → ℤ) (hfin : {d | f d ≠ 0}.Finite)
    (hsum : ∑ᶠ d, f d = 0) (n : ℤ) (a : ι) (h : ∀ d, d ≠ a → n ∣ f d) : n ∣ f a := by
  have hsub : Function.support f ⊆ ↑(insert a hfin.toFinset) := by
    intro d hd
    simp only [Finset.coe_insert, Set.Finite.coe_toFinset]
    exact Or.inr hd
  rw [finsum_eq_sum_of_support_subset f hsub,
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self a _)] at hsum
  have w220781 : n ∣ ∑ d ∈ (insert a hfin.toFinset).erase a, f d :=
    Finset.dvd_sum fun d hd => h d (Finset.ne_of_mem_erase hd)
  have h0 : n ∣ f a + ∑ d ∈ (insert a hfin.toFinset).erase a, f d := by rw [hsum]; exact dvd_zero n
  exact (dvd_add_left w220781).mp h0

theorem w933871 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (B : Set F) (T : (F → F) → (F → F) → Set F) (C : w280684 D B T) (g : F)
    (hg : ∀ x d, g ∈ T ((C.S x).δ d) (C.q x d)) (n : ℤ) (w284578 : (Σ x, (C.S x).Dir) → Prop)
    (w028350 : ∀ e e', C.Edge e e' → e.2 ∉ C.w336717 e.1 → w284578 e → ∀ d, d ≠ e'.2 → w284578 ⟨e'.1, d⟩)
    (w681908 : ∀ e, (¬ ∃ e', C.Edge e e') → w284578 e → n ∣ w875373 ((C.S e.1).w e.2 g)) :
    ∀ e, e.2 ∉ C.w336717 e.1 → w284578 e → n ∣ w875373 ((C.S e.1).w e.2 g) := by
  suffices H : ∀ m, ∀ e : (Σ x, (C.S x).Dir), C.height e.1 = m → e.2 ∉ C.w336717 e.1 → w284578 e →
      n ∣ w875373 ((C.S e.1).w e.2 g) from fun e => H _ e rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro e hm he hP
  by_cases hE : ∃ e', C.Edge e e'
  · obtain ⟨e', hee'⟩ := hE
    rcases C.side e e' hee' with hx | ⟨w647923, hlt⟩
    · exact absurd hx he
    obtain ⟨-, -, len, -, w088828⟩ := C.edge e e' hee'
    have h1 := (w088828 g (hg e.1 e.2)).1
    have hd : n ∣ w875373 ((C.S e'.1).w e'.2 g) := by
      refine w324323 (fun d => w875373 ((C.S e'.1).w d g)) ((C.S e'.1).fin g)
        ((C.S e'.1).sum g) n e'.2 fun d hd => ?_
      refine ih (C.height e'.1) (hm ▸ hlt) ⟨e'.1, d⟩ rfl ?_ (w028350 e e' hee' he hP d hd)
      show d ∉ C.w336717 e'.1
      rw [w647923, Set.mem_singleton_iff]
      exact hd
    have h2 : w875373 ((C.S e.1).w e.2 g) = -w875373 ((C.S e'.1).w e'.2 g) := by rw [h1]; ring
    rw [h2]
    exact (dvd_neg).mpr hd
  · exact w681908 e hE hP

def w806043 (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : Prop :=
  w (u (σ 0)) = w (u (σ 1)) ∧ w (u (σ 0)) < n746359 w u ∧
    ∀ c : K, ¬ w (u (σ 0) / u (σ 1) - algebraMap K F c) < 1

namespace w411399

theorem w252499 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ w553964 a < w553964 b ∨ (w553964 a = w553964 b ∧ w875373 b ≤ w875373 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [w553964, w875373, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem w885767 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ w553964 a < w553964 b ∨ (w553964 a = w553964 b ∧ w875373 b < w875373 a) := by
  rw [← not_le, w252499 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (w553964 a) (w553964 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem w292641 {F : Type} [Field F] {N : ℕ} (hN : 0 < N) {L : List F} {a b : F}
    (ha : a ∈ L) (hb : b ∈ L) (h0 : b ≠ 0) : a / b ∈ w111896 N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem w572425 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ w439130.w559789.w083519 D δ u := by
  unfold w439130.w559789.w083519
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))

theorem w542050 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b : Fin 4) : u a / u b ∈ w606219 D δ q u :=
  w292641 (by norm_num) (List.mem_append_left _ (w572425 D δ u a))
    (List.mem_append_left _ (w572425 D δ u b)) (hu b)

theorem w566473 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 p K F D) (d : S.Dir) {g h : F} (H : S.w579066 g < S.w579066 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [w885767 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.w342915, S.w342915]; exact lt_irrefl _)

theorem w587279 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 p K F D) (d : S.Dir) {g h : F} (H : S.w d g ≤ S.w d h) : S.w579066 g ≤ S.w579066 h :=
  not_lt.1 fun c => absurd H (not_le.2 (w566473 S d c))

theorem w275652 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : w280684 D B T) (P : C.V → Prop)
    (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem w530562 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (s : w439130.w559789.w897359 D u) (σ : Perm (Fin 4)) : w439130.w559789.w897359 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  w727026 := have ⟨i, j, h⟩ := s.w727026; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w482440 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (h : D (b / a) = 0) : D (a / b) = 0 := by
  rw [← inv_div, Derivation.leibniz_inv, h]; simp

theorem w819076 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (w : Valuation F Γ) (δ q : F → F) (hw : w 2 < 1) (hap : v090508 2 w δ) (hq : w702175 w δ q)
    (hl : w135607 D w δ q u) (σ : Perm (Fin 4))
    (hz : w439130.w559789.o153732 D w (u ∘ σ) < w439130.w559789.f670928 D w u) :
    w439130.w559789.o153732 D w (u ∘ σ) < v081207 w (u ∘ σ) ^ 2 * w439130.w559789.f670928 D w (u ∘ σ) ∧
      (¬ w623087 D w (u ∘ σ) → v081207 w (u ∘ σ) < 1) := by
  have w401429 := w530562 w050337 σ
  have hep : w439130.w559789.f670928 D w (u ∘ σ) = w439130.w559789.f670928 D w u := by
    unfold w439130.w559789.f670928
    apply le_antisymm
    · refine Finset.sup_le fun c _ => ?_
      rw [w385867]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
    · refine Finset.sup_le fun c _ => ?_
      have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w (u ∘ σ) c.1 c.2)
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa [w385867] using h
  have hS := hG.1.2.1 K F D u w050337 w δ q hw hap hq
  have w800715 : w439130.w559789.w135607 D w δ q (u ∘ σ) := fun σ' E h => by
    rw [hS.2.1 σ]
    exact hl (σ * σ') E h
  obtain ⟨h1, h2, -⟩ := hG.1.2.2.2.2.2 K F D (u ∘ σ) w401429 w δ q hw hap hq w800715 (by rw [hep]; exact hz)
  exact ⟨h1, fun hn => (h2 hn).1⟩

theorem w073115 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (w050337 : w439130.w559789.w897359 D v) (w : Valuation F Γ)
    (hN : ¬ w623087 D w v → v081207 w v < 1) (h0 : w (v 0) = n746359 w v) (h1 : w (v 1) = n746359 w v) :
    ∃ c : K, w (v 0 / v 1 - algebraMap K F c) < 1 := by
  have hv1 : v 1 ≠ 0 := w050337.ne 1
  have hA : n746359 w v ≠ 0 := by rw [← h1]; exact (Valuation.ne_zero_iff w).2 hv1
  have key : w (v 0 + v 1) < w (v 1) := by
    by_cases hn : w623087 D w v
    · exact hn.2.1
    have hs := hN hn
    have hM : max (w (v 2)) (w (v 3)) < n746359 w v := by
      by_contra hc
      rw [not_lt] at hc
      apply (lt_irrefl (1 : Γ))
      have : v081207 w v = 1 := by
        unfold v081207
        rw [h0, h1, max_self, min_eq_left hc, div_self hA]
      rwa [this] at hs
    have hsum : v 0 + v 1 = -(v 2 + v 3) := by
      have := w050337.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    rw [hsum, Valuation.map_neg, h1]
    exact lt_of_le_of_lt (Valuation.map_add w _ _) hM
  refine ⟨-1, ?_⟩
  rw [map_neg, map_one, sub_neg_eq_add, div_add_one hv1, Valuation.map_div]
  have hw1 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hv1
  rw [div_lt_one₀ (zero_lt_iff.2 hw1)]
  exact key

theorem w579013 {a : Γ} (ha : a ≠ 0) (hl : w553964 a = 0) (ho : w875373 a = 0) :
    a = 1 := by
  have h1 : (1 : Γ) ≠ 0 := one_ne_zero
  have l1 : w553964 (1 : Γ) = 0 := by
    rw [← WithZero.coe_one]; simp [w553964] <;> rfl
  have w802905 : w875373 (1 : Γ) = 0 := by
    rw [← WithZero.coe_one]; simp [w875373] <;> rfl
  apply le_antisymm
  · rw [w252499 ha h1]; exact .inr ⟨by rw [hl, l1], by rw [ho, w802905]⟩
  · rw [w252499 h1 ha]; exact .inr ⟨by rw [hl, l1], by rw [ho, w802905]⟩

theorem w247352 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) {g h : F} (hh : h ≠ 0) (he : S.w579066 g = S.w579066 h)
    (hc : ∃ c : K, S.w579066 (g / h - algebraMap K F c) < 1) (d : S.Dir) : S.w d g = S.w d h := by
  obtain ⟨c, hc⟩ := hc
  have w767044 : S.w579066 h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  have hr : S.w579066 (g / h) = 1 := by rw [Valuation.map_div, he, div_self w767044]
  have hc1 : S.w579066 (algebraMap K F c) = 1 := by
    have e : algebraMap K F c = g / h - (g / h - algebraMap K F c) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [hr]; exact hc), hr]
  have hcd : S.w d (algebraMap K F c) = 1 := by
    have w713276 : algebraMap K F c ≠ 0 := by
      rw [← Valuation.ne_zero_iff S.w579066, hc1]; exact one_ne_zero
    refine w579013 ((Valuation.ne_zero_iff _).2 w713276) ?_ (S.const d c)
    rw [S.size, hc1, ← WithZero.coe_one]; simp [w553964] <;> rfl
  have w361782 : S.w d (g / h - algebraMap K F c) < 1 := by
    have := w566473 S d (g := g / h - algebraMap K F c) (h := 1)
      (by rw [map_one]; exact hc)
    rwa [map_one] at this
  have hrd : S.w d (g / h) = 1 := by
    have e : g / h = (g / h - algebraMap K F c) + algebraMap K F c := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hcd]; exact w361782), hcd]
  rw [Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hh)] at hrd
  exact hrd

theorem w781643 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) {g h : F} (hh : h ≠ 0)
    (hc : S.w579066 g = S.w579066 h → ∃ c : K, S.w579066 (g / h - algebraMap K F c) < 1)
    (H : S.w579066 g ≤ S.w579066 h) (d : S.Dir) : S.w d g ≤ S.w d h :=
  H.lt_or_eq.elim (fun l => (w566473 S d l).le)
    (fun e => (w247352 S hh e (hc e) d).le)

theorem w526241 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) {g h : F} (hh : h ≠ 0)
    (hc : S.w579066 g = S.w579066 h → ∃ c : K, S.w579066 (g / h - algebraMap K F c) < 1)
    (H : S.w579066 h ≤ S.w579066 g) (d : S.Dir) : S.w d h ≤ S.w d g :=
  H.lt_or_eq.elim (fun l => (w566473 S d l).le)
    (fun e => (w247352 S hh e.symm (hc e.symm) d).ge)

theorem w493064 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u) {B : Set F}
    (C : w280684 D B fun δ q => w606219 D δ q u) (i j : Fin 4) (e e' : Σ x, (C.S x).Dir)
    (he : C.Edge e e') (H : (C.S e.1).w e.2 (u i) ≤ (C.S e.1).w e.2 (u j)) :
    (C.S e'.1).w e'.2 (u i) ≤ (C.S e'.1).w e'.2 (u j) := by
  have hm := w542050 D ((C.S e.1).δ e.2) (C.q e.1 e.2) u w050337.ne i j
  obtain ⟨-, -, len, -, hg⟩ := C.edge e e' he
  have key := (hg (u i / u j) hm).2.2
  have h0 : ∀ (v : Valuation F Γ), 0 < v (u j) := fun v =>
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (w050337.ne j))
  rw [Valuation.map_div, Valuation.map_div, div_le_one₀ (h0 _), div_le_one₀ (h0 _)] at key
  exact key.1 H

theorem w979778 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u) (B : Set F) (C : w280684 D B fun δ q => w606219 D δ q u)
    (a b : Fin 4)
    (hc : ∀ x, (C.S x).w579066 (u a) = (C.S x).w579066 (u b) →
      ∃ c : K, (C.S x).w579066 (u a / u b - algebraMap K F c) < 1) :
    (∀ x d, (C.S x).w d (u a) ≤ (C.S x).w d (u b)) ∨ (∀ x d, (C.S x).w d (u b) ≤ (C.S x).w d (u a)) := by
  have hb : u b ≠ 0 := w050337.ne b
  have ha : u a ≠ 0 := w050337.ne a
  rcases le_total ((C.S C.root).w579066 (u a)) ((C.S C.root).w579066 (u b)) with h0 | h0
  · left
    have hP : ∀ x, (C.S x).w579066 (u a) ≤ (C.S x).w579066 (u b) := fun y =>
      w275652 C (fun x => (C.S x).w579066 (u a) ≤ (C.S x).w579066 (u b))
        (fun e e' he hx => w587279 (C.S e'.1) e'.2
          (w493064 u w050337 C a b e e' he
            (w781643 (C.S e.1) hb (hc e.1) hx e.2))) h0 y
    exact fun x d => w781643 (C.S x) hb (hc x) (hP x) d
  · right
    have hP : ∀ x, (C.S x).w579066 (u b) ≤ (C.S x).w579066 (u a) := fun y =>
      w275652 C (fun x => (C.S x).w579066 (u b) ≤ (C.S x).w579066 (u a))
        (fun e e' he hx => w587279 (C.S e'.1) e'.2
          (w493064 u w050337 C b a e e' he
            (w526241 (C.S e.1) hb (hc e.1) hx e.2))) h0 y
    exact fun x d => w526241 (C.S x) hb (hc x) (hP x) d

theorem w538577 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (w050337 : w439130.w559789.w897359 D v)
    (w254759 : D (v 0 / v 1) = 0) (i : Fin 4) (hi : i = 0 ∨ i = 1) :
    D (v i / (v 0 + v 1)) = 0 := by
  have h1 : v 1 ≠ 0 := w050337.ne 1
  have w671926 : v 0 + v 1 ≠ 0 := w050337.off 0 1 (by decide)
  have hA : D ((v 0 + v 1) / v 1) = 0 := by
    rw [add_div, div_self h1, map_add, w254759, Derivation.map_one_eq_zero, add_zero]
  have hA' : D (v 1 / (v 0 + v 1)) = 0 := w482440 D hA
  rcases hi with rfl | rfl
  · have e : v 0 / (v 0 + v 1) = v 0 / v 1 * (v 1 / (v 0 + v 1)) := by field_simp
    rw [e, Derivation.leibniz, w254759, hA']
    simp
  · exact hA'

theorem w410156 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (w050337 : w439130.w559789.w897359 D v)
    (w254759 : D (v 0 / v 1) = 0) (i : Fin 4) (hi : i = 0 ∨ i = 1) :
    (v 0 + v 1) * v407895 D (v i / v 3) = -(v 2 * v407895 D (v 2 / v 3)) ∧
      (v 0 + v 1) * v407895 D (v i / v 2) = v 3 * v407895 D (v 2 / v 3) := by
  have w713276 := w050337.ne
  have w671926 : v 0 + v 1 ≠ 0 := w050337.off 0 1 (by decide)
  have w731994 : v i ≠ 0 := w713276 i
  have h2 : v 2 ≠ 0 := w713276 2
  have h3 : v 3 ≠ 0 := w713276 3
  have hc := w538577 D v w050337 w254759 i hi
  have hsum : v 0 + v 1 = -(v 2 + v 3) := by
    have := w050337.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hD : ∀ j, v j ≠ 0 → D (v i / v j) = v i / (v 0 + v 1) * D ((v 0 + v 1) / v j) := by
    intro j hj
    have e : v i / v j = v i / (v 0 + v 1) * ((v 0 + v 1) / v j) := by field_simp
    rw [e, Derivation.leibniz, hc, smul_eq_mul, smul_eq_mul]
    ring
  have w453659 : D ((v 0 + v 1) / v 3) = -D (v 2 / v 3) := by
    have e : (v 0 + v 1) / v 3 = -(v 2 / v 3) - 1 := by
      rw [hsum]; field_simp; ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have w750152 : D ((v 0 + v 1) / v 2) = (v 3 / v 2) ^ 2 * D (v 2 / v 3) := by
    have e : (v 0 + v 1) / v 2 = -(v 2 / v 3)⁻¹ - 1 := by
      rw [hsum]; field_simp; ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_inv,
      smul_eq_mul, inv_div]
    ring
  unfold v407895
  constructor
  · rw [hD 3 h3, w453659]
    field_simp
  · rw [hD 2 h2, w750152]
    field_simp

theorem w747418 {s X Y Z O P A N : Γ} (hA : A ≠ 0) (w036682 : A * O = Z * P)
    (hs1 : s ≤ 1) (hs : s * X ≤ A) (w512847 : Z ≤ A) :
    s ^ 2 * (X * Y * O ^ 7 / N ^ 2) ≤ Y * Z * P ^ 7 / N ^ 2 := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have h7 : A ^ 7 ≠ 0 := pow_ne_zero 7 hA
  have w100004 : A ^ 7 * O ^ 7 = Z ^ 7 * P ^ 7 := by rw [← mul_pow, ← mul_pow, w036682]
  have w766554 : Z ^ 7 = Z ^ 6 * Z := pow_succ Z 6
  have w629007 : A ^ 7 = A * A ^ 6 := pow_succ' A 6
  have e1 : s ^ 2 * (X * Y * O ^ 7) * A ^ 7 = s * (s * X) * Z ^ 6 * (Y * Z * P ^ 7) := by
    calc s ^ 2 * (X * Y * O ^ 7) * A ^ 7 = s ^ 2 * X * Y * (A ^ 7 * O ^ 7) := by ac_rfl
      _ = s ^ 2 * X * Y * (Z ^ 7 * P ^ 7) := by rw [w100004]
      _ = s * (s * X) * Z ^ 6 * (Y * Z * P ^ 7) := by rw [w766554, sq]; ac_rfl
  have hle : s * (s * X) * Z ^ 6 ≤ A ^ 7 := by
    rw [w629007]
    calc s * (s * X) * Z ^ 6 ≤ 1 * A * A ^ 6 :=
          mul_le_mul' (mul_le_mul' hs1 hs) (pow_le_pow_left' w512847 6)
      _ = A * A ^ 6 := by rw [one_mul]
  have H : s ^ 2 * (X * Y * O ^ 7) * A ^ 7 ≤ Y * Z * P ^ 7 * A ^ 7 := by
    rw [e1, mul_comm (Y * Z * P ^ 7)]
    exact mul_le_mul_left hle _
  calc s ^ 2 * (X * Y * O ^ 7) = s ^ 2 * (X * Y * O ^ 7) * A ^ 7 * (A ^ 7)⁻¹ :=
        (mul_inv_cancel_right₀ h7 _).symm
    _ ≤ Y * Z * P ^ 7 * A ^ 7 * (A ^ 7)⁻¹ := mul_le_mul_left H _
    _ = Y * Z * P ^ 7 := mul_inv_cancel_right₀ h7 _

theorem w615048 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (w050337 : w439130.w559789.w897359 D v) (w : Valuation F Γ) (w254759 : D (v 0 / v 1) = 0)
    (h3 : w (v 3) ≤ w (v 0 + v 1)) (i j : Fin 4) (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) :
    v081207 w v ^ 2 * pp D w v i j ≤ pp D w v 2 3 := by
  have w713276 := w050337.ne
  have w671926 : v 0 + v 1 ≠ 0 := w050337.off 0 1 (by decide)
  have w056385 : w (v 0 + v 1) ≠ 0 := (map_ne_zero w).2 w671926
  have hsum : v 2 = -(v 0 + v 1) - v 3 := by
    have := w050337.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have h2 : w (v 2) ≤ w (v 0 + v 1) := by
    rw [hsum]
    exact (Valuation.map_sub w _ _).trans (max_le (by rw [Valuation.map_neg]) h3)
  have hnA : ∀ k, w (v k) ≤ n746359 w v := fun k =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ k)
  have w442826 : n746359 w v ≠ 0 := fun h =>
    (map_ne_zero w).2 (w713276 0) (le_antisymm (h ▸ hnA 0) zero_le)
  have w890153 : v081207 w v ≤ 1 ∧ v081207 w v * w (v i) ≤ w (v 0 + v 1) := by
    unfold v081207
    have hm1 : min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≤ n746359 w v :=
      (min_le_left _ _).trans (max_le (hnA 0) (hnA 1))
    have w934791 : min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≤ w (v 0 + v 1) :=
      (min_le_right _ _).trans (max_le h2 h3)
    constructor
    · rw [div_eq_mul_inv, ← mul_inv_cancel₀ w442826]
      exact mul_le_mul_left hm1 _
    · rw [div_eq_mul_inv, mul_assoc]
      calc _ ≤ min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) *
            (n746359 w v * (n746359 w v)⁻¹) := by
            rw [mul_comm (n746359 w v)⁻¹]
            exact mul_le_mul_right (mul_le_mul_left (hnA i) _) _
        _ ≤ w (v 0 + v 1) := by rw [mul_inv_cancel₀ w442826, mul_one]; exact w934791
  obtain ⟨w303567, w475049⟩ := w410156 D v w050337 w254759 i hi
  unfold pp
  simp only [map_mul, map_pow]
  rcases hj with rfl | rfl
  · exact w747418 w056385 (by rw [← map_mul, ← map_mul, w475049]) w890153.1 w890153.2 h3
  · rw [mul_comm (w (v 2)) (w (v 3))]
    exact w747418 w056385 (by rw [← map_mul, ← map_mul, w303567, Valuation.map_neg])
      w890153.1 w890153.2 h2

theorem w974170 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    w439130.w559789.pp D w v j i = w439130.w559789.pp D w v i j := by
  unfold w439130.w559789.pp
  have h : v j / v i = (v i / v j)⁻¹ := (inv_div _ _).symm
  have hom : w439130.w559789.v407895 D ((v i / v j)⁻¹) = - w439130.w559789.v407895 D (v i / v j) := by
    unfold w439130.w559789.v407895
    rw [Derivation.leibniz_inv, smul_eq_mul]
    by_cases hg : v i / v j = 0
    · simp [hg]
    · field_simp
  rw [h, hom, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (v j) (v i)]

theorem w493197 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4)
    (h : D (v i / v j) = 0) : w439130.w559789.pp D w v i j = 0 := by
  unfold w439130.w559789.pp w439130.w559789.v407895
  simp [h]

theorem w920254 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (w050337 : w439130.w559789.w897359 D v) (w : Valuation F Γ) (w254759 : D (v 0 / v 1) = 0)
    (w168253 : w (v 3) ≤ w (v 0 + v 1) → ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      v081207 w v ^ 2 * pp D w v i j ≤ pp D w v 2 3)
    (hz : w439130.w559789.o153732 D w v < v081207 w v ^ 2 * w439130.w559789.f670928 D w v) :
    w (v 0 + v 1) < w (v 3) := by
  by_contra h
  push Not at h
  have hnA : ∀ i, w (v i) ≤ n746359 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have w890153 : v081207 w v ^ 2 ≤ 1 := by
    apply pow_le_one₀ zero_le
    unfold v081207
    have hpos : 0 < n746359 w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 (w050337.ne 0)) (hnA 0)
    rw [div_le_one₀ hpos]
    exact le_trans (min_le_left _ _) (max_le (hnA 0) (hnA 1))
  have h23 : w439130.w559789.pp D w v 2 3 ≤ w439130.w559789.o153732 D w v := le_max_right _ _
  have w512847 : ∀ i j : Fin 4, (i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) →
      w439130.w559789.pp D w v i j = 0 := by
    intro i j hij
    apply w493197
    rcases hij with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [div_self (w050337.ne _)]; exact D.map_one_eq_zero
    · exact w254759
    · exact w482440 D w254759
  have hC : ∀ i j : Fin 4, ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3)) ∨
      ((j = 0 ∨ j = 1) ∧ (i = 2 ∨ i = 3)) →
      v081207 w v ^ 2 * w439130.w559789.pp D w v i j ≤ w439130.w559789.o153732 D w v := by
    intro i j hij
    rcases hij with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · exact le_trans (w168253 h i j hi hj) h23
    · rw [w974170 D w v j i]
      exact le_trans (w168253 h j i hj hi) h23
  have hT : ∀ i j : Fin 4, (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) →
      v081207 w v ^ 2 * w439130.w559789.pp D w v i j ≤ w439130.w559789.o153732 D w v := by
    intro i j hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_trans (mul_le_of_le_one_left zero_le w890153) h23
    · rw [w974170 D w v 2 3]
      exact le_trans (mul_le_of_le_one_left zero_le w890153) h23
  have key : ∀ i j : Fin 4, v081207 w v ^ 2 * w439130.w559789.pp D w v i j ≤ w439130.w559789.o153732 D w v := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
        | (rw [w512847 _ _ (by decide)]; simp)
        | exact hC _ _ (by decide)
        | exact hT _ _ (by decide)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w v c.1 c.2)
  have hle : v081207 w v ^ 2 * w439130.w559789.f670928 D w v ≤ w439130.w559789.o153732 D w v := by
    unfold w439130.w559789.f670928
    rw [hc]
    exact key _ _
  exact absurd hz (not_lt.2 hle)

theorem w669586 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : D x = 0) (hy : D y = 0) : D (x / y) = 0 := by
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hx, hy]; simp

theorem w281543 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u) (σ : Perm (Fin 4))
    (h1 : D (u (σ 0) / u (σ 1)) = 0) (h2 : D (u (σ 3) / (u (σ 0) + u (σ 1))) = 0) : False := by
  have w713276 : ∀ k, u (σ k) ≠ 0 := fun k => w050337.ne _
  have hoff : u (σ 0) + u (σ 1) ≠ 0 := w050337.off _ _ (σ.injective.ne (by decide))
  have hn1 : u (σ 1) ≠ 0 := w713276 1
  have hsum : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have := (Equiv.sum_comp σ u).trans w050337.eq
    simpa [Fin.sum_univ_four] using this
  have c1 : D (u (σ 1) / u (σ 1)) = 0 := by rw [div_self (w713276 1)]; exact D.map_one_eq_zero
  have w694113 : u (σ 3) / u (σ 1) =
      (u (σ 3) / (u (σ 0) + u (σ 1))) * (u (σ 0) / u (σ 1) + 1) := by
    field_simp
  have w915672 : D (u (σ 3) / u (σ 1)) = 0 := by
    rw [w694113, Derivation.leibniz, map_add, h1, h2, D.map_one_eq_zero]; simp
  have e2 : u (σ 2) / u (σ 1) = -(u (σ 0) / u (σ 1) + 1 + u (σ 3) / u (σ 1)) := by
    have h : u (σ 2) = -(u (σ 0) + u (σ 1) + u (σ 3)) := by linear_combination hsum
    rw [h]; field_simp
  have c2 : D (u (σ 2) / u (σ 1)) = 0 := by
    rw [e2, map_neg, map_add, map_add, h1, w915672, D.map_one_eq_zero]; simp
  have call : ∀ m, D (u (σ m) / u (σ 1)) = 0 := by
    intro m; fin_cases m
    exacts [h1, c1, c2, w915672]
  have w264725 : ∀ k, D (u k / u (σ 1)) = 0 := fun k => by simpa using call (σ.symm k)
  obtain ⟨i, j, hij⟩ := w050337.w727026
  apply hij
  rw [← div_div_div_cancel_right₀ (w713276 1) (u i) (u j)]
  exact w669586 D (w264725 i) (w264725 j)

end w411399

theorem w411399 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (w618899 : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w439130.w559789.v929462 u ⊆ B)
    (C : w280684 D B fun δ q => w606219 D δ q u) (hT : w020247 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, w439130.w559789.o153732 D (C.S x).w579066 (u ∘ σ) < w439130.w559789.f670928 D (C.S x).w579066 u)
    (w800715 : ∀ x, ∃ q0, w702175 (C.S x).w579066 (C.S x).δ0 q0 ∧ w135607 D (C.S x).w579066 (C.S x).δ0 q0 u) :
    ∃ x, w806043 K (C.S x).w579066 u σ := by
  by_contra hno
  have w670016 : ∀ x, ¬ w806043 K (C.S x).w579066 u σ := fun x hx => hno ⟨x, hx⟩
  have w401429 := w439130.w559789.w768261.w411399.w530562 w050337 σ
  have hT : ∀ x, w439130.w559789.o153732 D (C.S x).w579066 (u ∘ σ) <
        v081207 (C.S x).w579066 (u ∘ σ) ^ 2 * w439130.w559789.f670928 D (C.S x).w579066 (u ∘ σ) ∧
      (¬ w623087 D (C.S x).w579066 (u ∘ σ) → v081207 (C.S x).w579066 (u ∘ σ) < 1) := fun x => by
    obtain ⟨q0, hq, hl⟩ := w800715 x
    exact w439130.w559789.w768261.w411399.w819076 hG K F D u w050337 (C.S x).w579066
      (C.S x).δ0 q0 (by simpa using (C.S x).small) (C.S x).w121116 hq hl σ (hz x)
  have hc : ∀ x, (C.S x).w579066 (u (σ 0)) = (C.S x).w579066 (u (σ 1)) →
      ∃ c : K, (C.S x).w579066 (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := fun x he => by
    by_cases htop : (C.S x).w579066 (u (σ 0)) = n746359 (C.S x).w579066 u
    · exact w439130.w559789.w768261.w411399.w073115 K F D (u ∘ σ) w401429 (C.S x).w579066
        (hT x).2 (by rw [w388916]; exact htop) (by rw [w388916]; exact he ▸ htop)
    · by_contra w713276
      push_neg at w713276
      refine w670016 x ⟨he, lt_of_le_of_ne ?_ htop, fun c hc' => absurd hc' (not_lt.2 (w713276 c))⟩
      exact Finset.le_sup (f := fun i => (C.S x).w579066 (u i)) (Finset.mem_univ _)
  have hsub : ∀ i j : Fin 4, (∀ x d, (C.S x).w d (u i) ≤ (C.S x).w d (u j)) → D (u j / u i) = 0 :=
    fun i j h => by
      by_contra hD
      obtain ⟨x, d, hlt⟩ := C.full _ (hB (.inl ⟨j, rfl⟩)) _ (hB (.inl ⟨i, rfl⟩)) hD
      exact absurd (h x d) (not_le.2 hlt)
  have w254759 : D (u (σ 0) / u (σ 1)) = 0 := by
    rcases w439130.w559789.w768261.w411399.w979778 K F D u w050337 B C (σ 0) (σ 1) hc
      with h | h
    · exact w439130.w559789.w768261.w411399.w482440 D (hsub _ _ h)
    · exact hsub _ _ h
  have hlt : ∀ x, (C.S x).w579066 (u (σ 0) + u (σ 1)) < (C.S x).w579066 (u (σ 3)) := fun x =>
    w439130.w559789.w768261.w411399.w920254 K F D (u ∘ σ) w401429 (C.S x).w579066 w254759
      (fun h3 i j hi hj =>
        w439130.w559789.w768261.w411399.w615048 K F D (u ∘ σ) w401429 (C.S x).w579066 w254759
          h3 i j hi hj) (hT x).1
  have h3 : D (u (σ 3) / (u (σ 0) + u (σ 1))) = 0 := by
    by_contra hD
    obtain ⟨x, d, hl⟩ := C.full _ (hB (.inl ⟨σ 3, rfl⟩)) _ (hB (.inr ⟨σ 0, σ 1, rfl⟩)) hD
    exact lt_asymm hl (w439130.w559789.w768261.w411399.w566473 (C.S x) d (hlt x))
  exact w439130.w559789.w768261.w411399.w281543 K F D u w050337 σ w254759 h3

theorem w104051 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u) (w : Valuation F Γ) (σ : Perm (Fin 4))
    (hx : w806043 K w u σ) :
    w (u (σ 2)) = n746359 w u ∧ w (u (σ 3)) = n746359 w u ∧ w (u (σ 0) + u (σ 1)) = w (u (σ 0)) := by
  obtain ⟨w254759, w945813, hnc⟩ := hx
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := w050337.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hN : n746359 w u = w (u j) := hj
  have w258666 : w (u (σ 1)) < n746359 w u := w254759 ▸ w945813
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have w632413 : ¬ (w (u (σ 2)) < n746359 w u ∧ w (u (σ 3)) < n746359 w u) := by
    rintro ⟨h2, h3⟩
    have w264725 : ∀ i, w (u (σ i)) < n746359 w u := by
      intro i; fin_cases i
      · exact w945813
      · exact w258666
      · exact h2
      · exact h3
    have := w264725 (σ.symm j)
    rw [Equiv.apply_symm_apply, ← hN] at this
    exact lt_irrefl _ this
  have h2 : w (u (σ 2)) = n746359 w u := by
    refine le_antisymm (hle _) (not_lt.1 fun h2 => w632413 ⟨h2, ?_⟩)
    have e : u (σ 3) = -(u (σ 0) + u (σ 1) + u (σ 2)) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ w945813 w258666) h2
  have h3 : w (u (σ 3)) = n746359 w u := by
    refine le_antisymm (hle _) (not_lt.1 fun h3 => w632413 ⟨?_, h3⟩)
    have e : u (σ 2) = -(u (σ 0) + u (σ 1) + u (σ 3)) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ w945813 w258666) h3
  have hne1 : u (σ 1) ≠ 0 := w050337.ne (σ 1)
  refine ⟨h2, h3, le_antisymm ?_ (not_lt.1 fun hlt => hnc (-1) ?_)⟩
  · exact (Valuation.map_add _ _ _).trans (max_le le_rfl w254759.ge)
  · have e : u (σ 0) / u (σ 1) - algebraMap K F (-1) = (u (σ 0) + u (σ 1)) / u (σ 1) := by
      rw [map_neg (algebraMap K F), map_one (algebraMap K F)]; field_simp; ring
    rw [e, map_div₀, ← w254759]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (w050337.ne (σ 0))))).2 hlt

theorem w560397 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u) (w : Valuation F Γ) (σ : Perm (Fin 4))
    (hx : w806043 K w u σ) (w488808 : K)
    (hka : w ((u (σ 0) + u (σ 1)) / (algebraMap K F w488808 * u (σ 3)) - 1) < 1) :
    w (u (σ 0) / (algebraMap K F w488808 * u (σ 3))) = 1 ∧
      ∀ a : K, ¬ w (u (σ 0) / (algebraMap K F w488808 * u (σ 3)) - algebraMap K F a) < 1 := by
  obtain ⟨h2, h3, hbe⟩ := w104051 D u w050337 w σ hx
  obtain ⟨w254759, w945813, hnc⟩ := hx
  have hu0 : u (σ 0) ≠ 0 := w050337.ne (σ 0)
  have hu1 : u (σ 1) ≠ 0 := w050337.ne (σ 1)
  have hw0 : w (u (σ 0)) ≠ 0 := (Valuation.ne_zero_iff w).2 hu0
  have w297025 : u (σ 0) + u (σ 1) ≠ 0 := w050337.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  have w420040 : w ((u (σ 0) + u (σ 1)) / (algebraMap K F w488808 * u (σ 3))) = 1 := by
    have := Valuation.map_one_add_of_lt w hka
    rwa [add_sub_cancel] at this
  have hc0 : algebraMap K F w488808 * u (σ 3) ≠ 0 := by
    intro h0; rw [h0, div_zero, Valuation.map_zero] at w420040; exact zero_ne_one w420040
  have hwc : w (u (σ 0) + u (σ 1)) = w (algebraMap K F w488808 * u (σ 3)) := by
    rw [map_div₀] at w420040; exact (div_eq_one_iff_eq ((Valuation.ne_zero_iff w).2 hc0)).1 w420040
  refine ⟨by rw [map_div₀, ← hwc, hbe, div_self hw0], fun a ha => ?_⟩
  obtain ⟨r, w125413⟩ : ∃ r, r = u (σ 0) / (u (σ 0) + u (σ 1)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = algebraMap K F a := ⟨_, rfl⟩
  rw [← hA] at ha
  have hr : w r = 1 := by rw [w125413, map_div₀, hbe, div_self hw0]
  have hg : u (σ 0) / (algebraMap K F w488808 * u (σ 3)) =
      r * ((u (σ 0) + u (σ 1)) / (algebraMap K F w488808 * u (σ 3))) := by
    rw [w125413]; field_simp
  have hra : w (r - A) < 1 := by
    have e : r - A = (u (σ 0) / (algebraMap K F w488808 * u (σ 3)) - A) +
        -(r * ((u (σ 0) + u (σ 1)) / (algebraMap K F w488808 * u (σ 3)) - 1)) := by rw [hg]; ring
    rw [e]
    refine Valuation.map_add_lt _ ha ?_
    rw [Valuation.map_neg, Valuation.map_mul, hr, one_mul]
    exact hka
  have hr1 : w (1 - r) = 1 := by
    have e : 1 - r = u (σ 1) / (u (σ 0) + u (σ 1)) := by rw [w125413]; field_simp; ring
    rw [e, map_div₀, ← w254759, hbe, div_self hw0]
  have w056385 : w A = 1 := by
    have hsub : w (A - r) < w r := by rw [hr, ← neg_sub, Valuation.map_neg]; exact hra
    rw [Valuation.map_eq_of_sub_lt w hsub, hr]
  have w576147 : w (1 - A) = 1 := by
    refine le_antisymm ((Valuation.map_sub _ _ _).trans (by rw [Valuation.map_one, w056385,
      max_self])) (not_lt.1 fun hlt => ?_)
    have e : 1 - r = (1 - A) - (r - A) := by ring
    have : w (1 - r) < 1 := by
      rw [e, sub_eq_add_neg]
      exact Valuation.map_add_lt _ hlt (by rw [Valuation.map_neg]; exact hra)
    rw [hr1] at this; exact lt_irrefl _ this
  have hA1 : 1 - A ≠ 0 := fun h => by rw [h, Valuation.map_zero] at w576147; exact zero_ne_one w576147
  have w701365 : 1 - r ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hr1; exact zero_ne_one hr1
  apply hnc (a / (1 - a))
  have e : u (σ 0) / u (σ 1) - algebraMap K F (a / (1 - a)) = (r - A) / ((1 - r) * (1 - A)) := by
    have w180622 : u (σ 0) / u (σ 1) = r / (1 - r) := by
      rw [div_eq_div_iff hu1 w701365, w125413]; field_simp; ring
    rw [map_div₀, map_sub, map_one (algebraMap K F), ← hA, w180622]
    field_simp
    ring
  rw [e, map_div₀, Valuation.map_mul, hr1, w576147, mul_one, div_one]
  exact hra

namespace w348434

theorem w159508 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a ≤ b ↔ w553964 a < w553964 b ∨ (w553964 a = w553964 b ∧ w875373 b ≤ w875373 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [w553964, w875373, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem w089301 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : w553964 a = w553964 b) (h' : w875373 a = w875373 b) : a = b :=
  le_antisymm ((w159508 ha hb).2 (.inr ⟨h, h'.ge⟩)) ((w159508 hb ha).2 (.inr ⟨h.symm, h'.le⟩))

theorem w589295 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a < b ↔ w553964 a < w553964 b ∨ (w553964 a = w553964 b ∧ w875373 b < w875373 a) := by
  rw [← not_le, w159508 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (w553964 a) (w553964 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem w309752 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a * b) = w553964 a + w553964 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, w553964, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  rfl

theorem w295601 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a * b) = w875373 a + w875373 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, w875373, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  exact neg_add _ _

theorem w094607 : w553964 1 = 0 := by have := w309752 one_ne_zero one_ne_zero; simp at this; exact this
theorem w291038 : w875373 1 = 0 := by have := w295601 one_ne_zero one_ne_zero; simp at this; exact this

theorem w439672 {F : Type} [Field F] {N : ℕ} (hN : 0 < N) {L : List F} {a : F} (ha : a ∈ L) :
    a ∈ w111896 N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem w467370 {F : Type} [Field F] {N : ℕ} (hN : 0 < N) {L : List F} {a b : F} (ha : a ∈ L)
    (hb : b ∈ L) (h0 : b ≠ 0) : a / b ∈ w111896 N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem w009693 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (u : Fin 4 → F) (i : Fin 4) : u i ∈ w083519 D δ u := by
  unfold w083519
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))

theorem w067933 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i j : Fin 4) (δ q : F → F) : u i / u j ∈ w606219 D δ q u := by
  unfold w606219
  exact w467370 (by norm_num) (List.mem_append_left _ (w009693 D δ u i))
    (List.mem_append_left _ (w009693 D δ u j)) (hu j)

theorem w101069 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {p : ℕ}
    (S : v895175 p K F D) (d : S.Dir) {g h : F} (H : S.w579066 g < S.w579066 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [w589295 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.w342915, S.w342915]; exact lt_irrefl _)

theorem w842031 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : w280684 D B T) (g : F) (hg : ∀ δ q, g ∈ T δ q)
    (k : ℤ) (P : (Σ x, (C.S x).Dir) → Prop)
    (keep : ∀ e e', C.Edge e e' → C.height e'.1 < C.height e.1 → P e → ∀ d, P ⟨e'.1, d⟩)
    (w076362 : ∀ e, P e → (∃ e', C.Edge e e') ∨ k ∣ w875373 ((C.S e.1).w e.2 g)) (x : C.V) :
    ∀ d, d ∉ C.w336717 x → P ⟨x, d⟩ → k ∣ w875373 ((C.S x).w d g) := by
  induction' hn : C.height x using Nat.strong_induction_on with n ih generalizing x
  intro d hd hp
  refine (w076362 _ hp).elim (fun ⟨⟨y, d'⟩, he⟩ => ?_) id
  obtain ⟨ex, lt⟩ := (C.side _ _ he).resolve_left hd
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ he
  have o : w875373 ((C.S y).w d' g) = -w875373 ((C.S x).w d g) := (t g (hg _ _)).1
  have fin : (Function.support fun a => w875373 ((C.S y).w a g)).Finite := (C.S y).fin g
  have sum := (C.S y).sum g
  rw [finsum_eq_sum_of_support_subset _ (s := insert d' (fin.toFinset.erase d')) (fun a ha => by
    by_cases c : a = d' <;> simp_all), Finset.sum_insert (by simp), o, neg_add_eq_zero] at sum
  rw [sum]
  refine Finset.dvd_sum fun a ha => ih _ (hn ▸ lt) y rfl a ?_ (keep _ _ he lt hp a)
  rw [show C.w336717 y = {d'} from ex]
  exact (Finset.mem_erase.1 ha).1

theorem w077789 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (h : F) (h0 : h ≠ 0) (hd : ∀ d, w875373 (S.w d h) = 0) :
    ∃ w488808 : K, S.w579066 (h / algebraMap K F w488808 - 1) < 1 := by
  obtain ⟨c, hc⟩ := S.scale h
  have hc0 : algebraMap K F c ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at hc; exact h0 ((Valuation.zero_iff _).1 hc)
  have hw : S.w579066 (h / algebraMap K F c) = 1 := by
    rw [map_div₀, hc, div_self ((Valuation.ne_zero_iff _).2 hc0)]
  have hle : ∀ d, S.w d (h / algebraMap K F c) ≤ 1 := by
    intro d
    have hn : S.w d (h / algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero h0 hc0)
    have hn1 : S.w d (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
    have w088828 : w875373 (S.w d (h / algebraMap K F c)) = 0 := by
      have := hd d
      rw [show h = h / algebraMap K F c * algebraMap K F c from (div_mul_cancel₀ _ hc0).symm,
        Valuation.map_mul, w295601 hn hn1, S.const] at this
      simpa using this
    have hlg : w553964 (S.w d (h / algebraMap K F c)) = 0 := by rw [S.size, hw, w094607]
    exact le_of_eq (w089301 hn one_ne_zero (by rw [hlg, w094607]) (by rw [w088828, w291038]))
  obtain ⟨c', hc'⟩ := S.regular _ hle
  have hw' : S.w579066 (algebraMap K F c') = 1 := by
    have := Valuation.map_eq_of_sub_lt S.w579066 (show S.w579066 (algebraMap K F c' - h / algebraMap K F c) <
      S.w579066 (h / algebraMap K F c) by rw [hw, ← Valuation.map_neg, neg_sub]; exact hc')
    rw [this, hw]
  have w911698 : algebraMap K F c' ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at hw'; exact zero_ne_one hw'
  refine ⟨c * c', ?_⟩
  have e : h / algebraMap K F (c * c') - 1 =
      (h / algebraMap K F c - algebraMap K F c') / algebraMap K F c' := by
    rw [map_mul]; field_simp
  rw [e, map_div₀, hw', div_one]; exact hc'

def w098372 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : w280684 D B T) (x : C.V) (d : (C.S x).Dir) :
    (Σ y, (C.S y).Dir) → Prop :=
  Relation.ReflTransGen (fun e f => ∃ e', C.Edge e e' ∧ C.height e'.1 < C.height e.1 ∧ f.1 = e'.1) ⟨x, d⟩

theorem w539642 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : w439130.w559789.w897359 D u) (π : Perm (Fin 4)) :
    w439130.w559789.w897359 D (u ∘ π) where
  eq := (Equiv.sum_comp π u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (π.injective.ne h)
  w727026 := have ⟨i, j, h⟩ := s.w727026; ⟨π.symm i, π.symm j, by simpa using h⟩

theorem w428235 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    w439130.w559789.f670928 D w (u ∘ π) = w439130.w559789.f670928 D w u := by
  unfold w439130.w559789.f670928
  simp only [w385867]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (π c.1) (π c.2))
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa using h


theorem w638998 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (B : Set F) (C : w280684 D B fun δ q => w606219 D δ q u) (hT : w020247 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, w439130.w559789.o153732 D (C.S x).w579066 (u ∘ σ) < w439130.w559789.f670928 D (C.S x).w579066 u)
    (w800715 : ∀ x, ∃ q0, w702175 (C.S x).w579066 (C.S x).δ0 q0 ∧ w135607 D (C.S x).w579066 (C.S x).δ0 q0 u)
    (x : C.V) (hx : w806043 K (C.S x).w579066 u σ) (d : (C.S x).Dir) :
    w875373 ((C.S x).w d (v407895 D (u (σ 1) / u (σ 3)) ^ 7 * ((u (σ 0) + u (σ 1)) / u (σ 3)) ^ 2)) = 0 := by
  have hS : v652425 := hG.1.2.1
  have w512847 : w778987 := hG.2.2.2.2.1
  obtain ⟨q0, w029106, hl⟩ := w800715 x
  obtain ⟨t, hb, -⟩ := C.w928708 x
  have w596856 := (hS K F D u w050337 (C.S x).w579066 (C.S x).δ0 q0 (C.S x).small (C.S x).w121116 w029106).2.1
  have w503105 : ∀ d', (C.S x).w d' 2 < 1 := fun d' => by
    have := w101069 (C.S x) d' (show (C.S x).w579066 2 < (C.S x).w579066 1 by simpa using (C.S x).small)
    simpa using this
  have w285542 : w135607 D (C.S x).w579066 (C.S x).δ0 q0 (u ∘ σ) := by
    intro π E hE
    rw [w596856 σ]
    exact hl (σ * π) E hE
  have hnn : w439130.w559789.o153732 D (C.S x).w579066 (u ∘ σ) < w439130.w559789.f670928 D (C.S x).w579066 (u ∘ σ) := by
    rw [w428235]; exact hz x
  have w332825 : Flat (u ∘ σ) (C.S x) := by
    intro d'
    have h1 := (hT.2 x).1 d'
    unfold v739766 at h1 ⊢
    rw [(hS K F D u w050337 ((C.S x).w d') ((C.S x).δ d') (C.q x d') (w503105 d') ((C.S x).ap d')
      (C.frob x d')).2.1 σ]
    exact h1
  have H := w512847 K F D (u ∘ σ) (w539642 w050337 σ) (C.S x) q0 (C.q x) ⟨t, hb⟩ w029106
    (C.frob x) w285542 hnn
  exact H.2 w332825 hx.1 (by rw [w388916]; exact hx.2.1) hx.2.2 d

namespace w464482

theorem w091661 {ι : Type} {f : ι → ℤ} (hf : f.support.Finite) (h0 : ∀ i, 0 ≤ f i)
    (hs : ∑ᶠ i, f i ≤ 0) (i : ι) : f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)

theorem w800819 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : w280684 D B T) (P : C.V → Prop)
    (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem w073671 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : w280684 D B T)
    (val : (Σ x, (C.S x).Dir) → Γ) (b : ℝ → Prop) (hb : ∀ r s, b r → r ≤ s → b s)
    (h1 : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (w553964 (val ⟨x, d⟩)) →
      (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ w553964 (val ⟨x, d'⟩) = w553964 (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ w875373 (val ⟨x, d'⟩)) → ∀ d', w875373 (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      w553964 (val e') = w553964 (val e) - l * w875373 (val e))
    (h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ w875373 (val e)) {e0} (n0 : val e0 ≠ 0) (w277002 : b (w553964 (val e0))) :
    ∃ Y, Y ≠ 0 ∧ w875373 Y = 0 ∧ ∀ e, val e = Y := by
  have := C.finite
  let A : Set C.V := {x | ∃ d, val ⟨x, d⟩ ≠ 0 ∧ b (w553964 (val ⟨x, d⟩))}
  let m : C.V → ℝ := fun x => if h : x ∈ A then w553964 (val ⟨x, h.choose⟩) else 0
  have hm : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (w553964 (val ⟨x, d⟩)) → m x = w553964 (val ⟨x, d⟩) := fun x d n c => by
    have h : x ∈ A := ⟨d, n, c⟩
    simp only [m, dif_pos h]
    exact ((h1 x d n c).1 _).2
  obtain ⟨x0, ⟨d0, n1, w747348⟩, hx⟩ := Set.exists_max_image A m (Set.toFinite _) ⟨e0.1, e0.2, n0, w277002⟩
  rw [hm x0 d0 n1 w747348] at hx
  set M := w553964 (val ⟨x0, d0⟩)
  have top : ∀ x, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ w553964 (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ w553964 (val ⟨x, d⟩) = M ∧ w875373 (val ⟨x, d⟩) = 0 := by
    rintro x ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x d n (c ▸ w747348)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    rcases h3 ⟨x, d'⟩ with ⟨e', he⟩ | h
    · obtain ⟨n', l, hl, el⟩ := h2 _ _ he (p d').1
      by_contra hn
      have : (w875373 (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < w553964 (val e') := by rw [el, (p d').2, c]; nlinarith
      have w128421 := hb _ _ w747348 lt.le
      exact absurd (hm e'.1 e'.2 n' w128421 ▸ hx e'.1 ⟨e'.2, n', w128421⟩) (not_le.2 lt)
    · exact h
  have all := w800819 C (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ w553964 (val ⟨x, d⟩) = M) (fun e e' he h => by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show w875373 (val e) = 0 from o, show w553964 (val e) = M from c]; simp⟩)
    ⟨d0, n1, rfl⟩
  have w012489 := (top _ (all x0) d0).2.2
  exact ⟨_, n1, w012489, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; w089301 n n1 c (o.trans w012489.symm)⟩

theorem w547232 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : w280684 D B T) {u : Fin 4 → F} (s : w439130.w559789.w897359 D u)
    (hB : w439130.w559789.v929462 u ⊆ B) (x : C.V) : Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.w727026
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  w800819 C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem w592753 {a : Γ} (ha : a ≠ 0) : w553964 a⁻¹ = -w553964 a := by
  have h := w309752 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, w094607] at h; linarith

theorem w651007 {a : Γ} (ha : a ≠ 0) : w875373 a⁻¹ = -w875373 a := by
  have h := w295601 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, w291038] at h; omega

theorem w269595 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w553964 (a ^ n) = n * w553964 a := by
  induction n with
  | zero => simp [w094607]
  | succ n ih => rw [pow_succ, w309752 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem w586990 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w875373 (a ^ n) = n * w875373 a := by
  induction n with
  | zero => simp [w291038]
  | succ n ih => rw [pow_succ, w295601 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem w561816 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0) :
    v081207 w a ≠ 0 := by
  have h : ∀ k, w (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (ha k)
  have hA : n746359 w a ≠ 0 := by
    intro h0; apply h 0; apply le_antisymm _ zero_le'
    rw [← h0]; exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)
  unfold v081207
  refine div_ne_zero ?_ hA
  rcases min_choice (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with e | e <;> rw [e]
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 0)) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 2)) (le_max_left _ _))

theorem w710519 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (i j : Fin 4) (δ q : F → F) : v407895 D (u i / u j) ∈ w606219 D δ q u := by
  unfold w606219
  refine w439672 (by norm_num) (List.mem_append_left _ ?_)
  unfold w439130.w559789.w083519
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))

def v692232 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (a : Fin 4 → F) (i j : Fin 4) : Prop :=
  (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∧ w (a 0) ≤ w (a i) ∧ w (a 1) ≤ w (a i) ∧ w (a 2) ≤ w (a j) ∧
    w (a 3) ≤ w (a j) ∧
    ∀ k l : Fin 4, w (a k * a l * v407895 D (a k / a l) ^ 7) ≤ w (a i * a j * v407895 D (a i / a j) ^ 7)

theorem w254198 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0) (i j : Fin 4) (h : v692232 D w a i j) :
    w439130.w559789.f670928 D w a = v081207 w a * w (v407895 D (a i / a j)) ^ 7 := by
  obtain ⟨hi, hj, h0, h1, h2, h3, hc⟩ := h
  have hx : w (a i) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha i)
  have w254759 : max (w (a 0)) (w (a 1)) = w (a i) := by
    refine le_antisymm (max_le h0 h1) ?_
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h23 : max (w (a 2)) (w (a 3)) = w (a j) := by
    refine le_antisymm (max_le h2 h3) ?_
    rcases hj with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hA : n746359 w a = max (w (a i)) (w (a j)) := by
    unfold n746359
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (max_le ?_ ?_)
    · fin_cases k
      · exact le_trans h0 (le_max_left _ _)
      · exact le_trans h1 (le_max_left _ _)
      · exact le_trans h2 (le_max_right _ _)
      · exact le_trans h3 (le_max_right _ _)
    · exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
    · exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j)
  have hm : max (w (a i)) (w (a j)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) (le_max_left _ _))
  have hep : w439130.w559789.f670928 D w a = pp D w a i j := by
    unfold w439130.w559789.f670928
    refine le_antisymm (Finset.sup_le fun c _ => ?_)
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w a c.1 c.2) (Finset.mem_univ (i, j)))
    unfold pp
    simpa only [div_eq_mul_inv] using mul_le_mul_left (hc c.1 c.2) (n746359 w a ^ 2)⁻¹
  rw [hep]
  unfold pp v081207
  rw [w254759, h23, hA, map_mul, map_mul, map_pow, ← min_mul_max (w (a i)) (w (a j)), eq_comm,
    div_mul_eq_mul_div, div_eq_div_iff hm (pow_ne_zero 2 hm), pow_two]
  ac_rfl

def w653470 {F : Type} [Field F] (N : ℕ) (L : List F) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ t, |e t| ≤ N) ∧ (∀ t, e t ≠ 0 → L.get t ≠ 0) ∧
    g = ∏ t, L.get t ^ e t}

theorem w885830 {F : Type} [Field F] {L : List F} {a : F} (ha : a ∈ L)
    (h0 : a ≠ 0) : a ∈ w653470 1 L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, fun t ht => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp
  · dsimp only at ht; split_ifs at ht with h
    · rw [h]; exact h0
    · exact absurd rfl ht
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem w544217 {F : Type} [Field F] {L : List F} {N M : ℕ} {g h : F}
    (hg : g ∈ w653470 N L) (hh : h ∈ w653470 M L) :
    g * h ∈ w653470 (N + M) L := by
  obtain ⟨e, he, w671154, rfl⟩ := hg
  obtain ⟨f, hf, w827350, rfl⟩ := hh
  refine ⟨fun t => e t + f t, fun t => ?_, fun t ht => ?_, ?_⟩
  · have h1 := abs_le.1 (he t); have h2 := abs_le.1 (hf t)
    rw [abs_le]; push_cast; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · by_cases h : e t = 0
    · exact w827350 t (by simpa [h] using ht)
    · exact w671154 t h
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases ha : L.get t = 0
    · have h1 : e t = 0 := by by_contra h; exact w671154 t h ha
      have h2 : f t = 0 := by by_contra h; exact w827350 t h ha
      simp [h1, h2]
    · exact (zpow_add₀ ha _ _).symm

theorem w819675 {F : Type} [Field F] {L : List F} {N : ℕ} {g : F}
    (hg : g ∈ w653470 N L) : g⁻¹ ∈ w653470 N L := by
  obtain ⟨e, he, w671154, rfl⟩ := hg
  refine ⟨fun t => -e t, fun t => by simpa [abs_neg] using he t,
    fun t ht => w671154 t (by simpa using ht), ?_⟩
  simp [zpow_neg, Finset.prod_inv_distrib]

theorem w057843 {F : Type} [Field F] {L : List F} {N : ℕ} {g : F}
    (hg : g ∈ w653470 N L) (n : ℕ) :
    g ^ n ∈ w653470 (n * N) L := by
  induction n with
  | zero => exact ⟨0, fun t => by simp, fun t ht => absurd rfl ht, by simp⟩
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact w544217 ih hg

theorem w738445 {F : Type} [Field F] {L : List F} {N M : ℕ} {g : F}
    (hg : g ∈ w653470 N L) (hNM : N ≤ M) : g ∈ w111896 M L := by
  obtain ⟨e, he, -, rfl⟩ := hg
  exact ⟨e, fun t => (he t).trans (by exact_mod_cast hNM), rfl⟩

theorem w512314 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) (δ q : F → F) (i j k l : Fin 4)
    (hij : v407895 D (u i / u j) ≠ 0) (w794563 : v407895 D (u k / u l) ≠ 0) :
    u k * u l * v407895 D (u k / u l) ^ 7 / (u i * u j * v407895 D (u i / u j) ^ 7) ∈ w606219 D δ q u := by
  unfold w606219
  have mu : ∀ m, u m ∈ w439130.w559789.w083519 D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
        (fun σ => v139093 D δ q (u ∘ σ)) :=
    fun m => List.mem_append_left _ (w009693 D δ u m)
  have w097175 : ∀ m n, v407895 D (u m / u n) ∈ w439130.w559789.w083519 D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
        (fun σ => v139093 D δ q (u ∘ σ)) := by
    intro m n
    refine List.mem_append_left _ ?_
    unfold w439130.w559789.w083519
    refine List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨m, List.mem_finRange m, ?_⟩))
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨n, rfl⟩))
  rw [div_eq_mul_inv]
  refine w738445 (w544217
    (w544217 (w544217
      (w885830 (mu k) (hu k)) (w885830 (mu l) (hu l)))
      (w057843 (w885830 (w097175 k l) w794563) 7))
    (w819675 (w544217
      (w544217 (w885830 (mu i) (hu i))
        (w885830 (mu j) (hu j)))
      (w057843 (w885830 (w097175 i j) hij) 7)))) (by norm_num)

theorem w637218 {F : Type} [Field F] (w w' : Valuation F Γ) {a b : F}
    (hb : b ≠ 0) (h : w (a / b) ≤ 1 ↔ w' (a / b) ≤ 1) : w a ≤ w b ↔ w' a ≤ w' b := by
  have key : ∀ x y : Γ, y ≠ 0 → (x ≤ y ↔ x / y ≤ 1) := by
    intro x y hy
    constructor
    · intro hxy
      calc x / y = x * y⁻¹ := div_eq_mul_inv _ _
        _ ≤ y * y⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hy
    · intro hxy
      calc x = x / y * y := (div_mul_cancel₀ x hy).symm
        _ ≤ 1 * y := by gcongr
        _ = y := one_mul y
  rw [key _ _ ((Valuation.ne_zero_iff _).2 hb), key _ _ ((Valuation.ne_zero_iff _).2 hb),
    ← map_div₀, ← map_div₀]
  exact h

theorem w968189 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) {B : Set F} (C : w280684 D B fun δ q => w606219 D δ q u)
    (σ : Perm (Fin 4)) {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') (i j : Fin 4)
    (h : v692232 D ((C.S e.1).w e.2) (u ∘ σ) i j) (hom : v407895 D (u (σ i) / u (σ j)) ≠ 0) :
    v692232 D ((C.S e'.1).w e'.2) (u ∘ σ) i j := by
  obtain ⟨hi, hj, h0, h1, h2, h3, w264725⟩ := h
  obtain ⟨-, -, len, -, hT⟩ := C.edge e e' he
  have tr : ∀ a b : F, b ≠ 0 → a / b ∈ w606219 D ((C.S e.1).δ e.2) (C.q e.1 e.2) u →
      ((C.S e.1).w e.2 a ≤ (C.S e.1).w e.2 b ↔ (C.S e'.1).w e'.2 a ≤ (C.S e'.1).w e'.2 b) :=
    fun a b hb hr => w637218 _ _ hb (hT _ hr).2.2
  have w220956 : ∀ m n : Fin 4, (C.S e.1).w e.2 (u (σ m)) ≤ (C.S e.1).w e.2 (u (σ n)) →
      (C.S e'.1).w e'.2 (u (σ m)) ≤ (C.S e'.1).w e'.2 (u (σ n)) :=
    fun m n => (tr _ _ (hu _) (w067933 D u hu _ _ _ _)).1
  refine ⟨hi, hj, w220956 _ _ h0, w220956 _ _ h1, w220956 _ _ h2, w220956 _ _ h3, fun k l => ?_⟩
  show (C.S e'.1).w e'.2 (u (σ k) * u (σ l) * v407895 D (u (σ k) / u (σ l)) ^ 7) ≤
    (C.S e'.1).w e'.2 (u (σ i) * u (σ j) * v407895 D (u (σ i) / u (σ j)) ^ 7)
  by_cases w794563 : v407895 D (u (σ k) / u (σ l)) = 0
  · rw [w794563]; simp
  have hb : u (σ i) * u (σ j) * v407895 D (u (σ i) / u (σ j)) ^ 7 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hu _) (hu _)) (pow_ne_zero _ hom)
  exact (tr _ _ hb (w512314 D u hu _ _ _ _ _ _ hom w794563)).1 (w264725 k l)

theorem w657817 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v407895 D (x / y) = v407895 D x - v407895 D y := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w989859 {x y z t T c : Γ} (h : x * y * t ^ 7 < c * (x * z * T ^ 7))
    (hc : c * z ≤ y) : t < T := by
  have h1 : c * (x * z * T ^ 7) ≤ x * y * T ^ 7 := by
    calc c * (x * z * T ^ 7) = x * (c * z) * T ^ 7 := by ac_rfl
      _ ≤ x * y * T ^ 7 := mul_le_mul_left (mul_le_mul_right hc x) _
  have h3 : t ^ 7 < T ^ 7 := by
    by_contra hh
    exact absurd (lt_of_lt_of_le h h1) (not_lt.2 (mul_le_mul_right (not_lt.1 hh) _))
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h3

theorem w537031 {s s' q T t : Γ} (hs : s < s') (hq : q ≠ 0) (hT : T ≠ 0)
    (h : s' * q * t ^ 7 ≤ s * q * T ^ 7) : t < T := by
  by_contra hh
  have hpos : 0 < q * T ^ 7 := zero_lt_iff.2 (mul_ne_zero hq (pow_ne_zero _ hT))
  have h1 : s * q * T ^ 7 < s' * q * T ^ 7 := by
    have := mul_lt_mul_of_pos_right hs hpos
    simpa only [mul_assoc] using this
  have h2 : s' * q * T ^ 7 ≤ s' * q * t ^ 7 :=
    mul_le_mul_right (pow_le_pow_left' (not_lt.1 hh) 7) _
  exact absurd (lt_of_lt_of_le h1 h2) (not_lt.2 h)

theorem w168775 {k : Fin 4} (h : k.val < 2) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp_all

theorem w056527 {k : Fin 4} (h : 2 ≤ k.val) : k = 2 ∨ k = 3 := by
  fin_cases k <;> simp_all

theorem w031800 {n x y : Fin 4} (hn : n.val < 2 ↔ x.val < 2)
    (hy : x.val < 2 ↔ y.val < 2) (hxy : x ≠ y) : n = x ∨ n = y := by
  rw [Ne, Fin.ext_iff] at hxy
  rw [Fin.ext_iff, Fin.ext_iff]
  have := n.isLt; have := x.isLt; have := y.isLt
  omega

theorem w136589 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (ht : w439130.w559789.o153732 D S.w579066 a < v081207 S.w579066 a ^ 2 * w439130.w559789.f670928 D S.w579066 a) :
    ∃ g : F, g ≠ 0 ∧ ∀ d, ∃ i j, v692232 D (S.w d) a i j ∧ S.w d (v407895 D (a i / a j)) = S.w d g := by
  have hs0 : ∀ k, S.w579066 (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (ha k)
  have w559493 : ∀ k l, v407895 D (a k / a l) = v407895 D (a k) - v407895 D (a l) := fun k l =>
    w657817 D (ha k) (ha l)
  obtain ⟨X, hX⟩ : ∃ X : Fin 4 → Fin 4 → Γ, ∀ k l, X k l =
      S.w579066 (a k) * S.w579066 (a l) * S.w579066 (v407895 D (a k) - v407895 D (a l)) ^ 7 := ⟨_, fun _ _ => rfl⟩
  have w879873 : ∀ k l, X k l = X l k := by
    intro k l
    rw [hX, hX, Valuation.map_sub_swap S.w579066 (v407895 D (a k)) (v407895 D (a l)), mul_comm (S.w579066 (a k))]
  have w966046 : ∀ k, X k k = 0 := by intro k; rw [hX, sub_self, map_zero]; simp
  have hnA : n746359 S.w579066 a ≠ 0 := by
    intro h0; apply hs0 0; apply le_antisymm _ zero_le
    rw [← h0]; exact Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ 0)
  have w728341 : 0 < n746359 S.w579066 a ^ 2 := zero_lt_iff.2 (pow_ne_zero _ hnA)
  have w562456 : ∀ k l, X k l = w439130.w559789.pp D S.w579066 a k l * n746359 S.w579066 a ^ 2 := by
    intro k l
    rw [w439130.w559789.pp, div_mul_cancel₀ _ (pow_ne_zero _ hnA), map_mul, map_mul, map_pow, w559493, hX]
  obtain ⟨c0, -, hc0⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => w439130.w559789.pp D S.w579066 a c.1 c.2)
  have hep : w439130.w559789.f670928 D S.w579066 a = w439130.w559789.pp D S.w579066 a c0.1 c0.2 := hc0
  obtain ⟨E, hE⟩ : ∃ E, E = X c0.1 c0.2 := ⟨_, rfl⟩
  have hmax : ∀ k l, X k l ≤ E := by
    intro k l
    rw [hE, w562456, w562456, ← hep]
    exact mul_le_mul_left
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D S.w579066 a c.1 c.2)
        (Finset.mem_univ (k, l))) _
  have hlt : ∀ k l, w439130.w559789.pp D S.w579066 a k l < v081207 S.w579066 a ^ 2 * w439130.w559789.f670928 D S.w579066 a →
      X k l < v081207 S.w579066 a ^ 2 * E := by
    intro k l h
    rw [w562456, hE, w562456, ← mul_assoc, ← hep]
    exact mul_lt_mul_of_pos_right h w728341
  have ht' : max (w439130.w559789.pp D S.w579066 a 0 1) (w439130.w559789.pp D S.w579066 a 2 3) <
      v081207 S.w579066 a ^ 2 * w439130.w559789.f670928 D S.w579066 a := ht
  have w254759 := hlt 0 1 (lt_of_le_of_lt (le_max_left _ _) ht')
  have h23 := hlt 2 3 (lt_of_le_of_lt (le_max_right _ _) ht')
  have w076856 : E ≠ 0 := by
    intro h0
    have h1 : w439130.w559789.f670928 D S.w579066 a = 0 := by
      rw [hep]
      have h2 := w562456 c0.1 c0.2
      rw [← hE, h0] at h2
      rcases mul_eq_zero.1 h2.symm with h3 | h3
      · exact h3
      · exact absurd h3 (pow_ne_zero _ hnA)
    rw [h1, mul_zero] at ht'
    exact not_lt_zero ht'
  have w863007 : v081207 S.w579066 a ≠ 0 := w561816 S.w579066 a ha
  have w070199 : ∀ k, S.w579066 (a k) ≤ n746359 S.w579066 a := fun k =>
    Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ k)
  have w815473 : v081207 S.w579066 a ≤ 1 := by
    unfold v081207
    rw [div_le_one₀ (zero_lt_iff.2 hnA)]
    exact le_trans (min_le_left _ _) (max_le (w070199 0) (w070199 1))
  have w626896 : v081207 S.w579066 a * n746359 S.w579066 a =
      min (max (S.w579066 (a 0)) (S.w579066 (a 1))) (max (S.w579066 (a 2)) (S.w579066 (a 3))) := by
    unfold v081207; exact div_mul_cancel₀ _ hnA
  have w173639 : ∀ q, v081207 S.w579066 a ^ 2 * S.w579066 (a q) ≤
      min (max (S.w579066 (a 0)) (S.w579066 (a 1))) (max (S.w579066 (a 2)) (S.w579066 (a 3))) := by
    intro q
    rw [← w626896, sq, mul_assoc]
    exact mul_le_mul_right (le_trans (mul_le_of_le_one_left' w815473) (w070199 q)) _
  have hP : ∀ q, v081207 S.w579066 a ^ 2 * S.w579066 (a q) ≤ max (S.w579066 (a 0)) (S.w579066 (a 1)) := fun q =>
    (w173639 q).trans (min_le_left _ _)
  have hQ : ∀ q, v081207 S.w579066 a ^ 2 * S.w579066 (a q) ≤ max (S.w579066 (a 2)) (S.w579066 (a 3)) := fun q =>
    (w173639 q).trans (min_le_right _ _)
  have w138524 : 0 < v081207 S.w579066 a ^ 2 * E := zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ w863007) w076856)
  have w845851 : v081207 S.w579066 a ^ 2 * E ≤ E := mul_le_of_le_one_left' (pow_le_one' w815473 2)
  have w660186 : ∀ k l : Fin 4, (k.val < 2 ↔ l.val < 2) → X k l < v081207 S.w579066 a ^ 2 * E := by
    intro k l h
    rcases lt_or_ge k.val 2 with hk | hk
    · have hl : l.val < 2 := h.1 hk
      rcases w168775 hk with rfl | rfl <;>
        rcases w168775 hl with rfl | rfl
      · rw [w966046]; exact w138524
      · exact w254759
      · rw [w879873]; exact w254759
      · rw [w966046]; exact w138524
    · have hl : 2 ≤ l.val := by by_contra hl; exact absurd (h.2 (by omega)) (by omega)
      rcases w056527             hk with rfl | rfl <;>
        rcases w056527           hl with rfl | rfl
      · rw [w966046]; exact w138524
      · exact h23
      · rw [w879873]; exact h23
      · rw [w966046]; exact w138524
  obtain ⟨i0, w271445, w802658, hj0, w952469⟩ : ∃ i0 w271445 : Fin 4, i0.val < 2 ∧ 2 ≤ w271445.val ∧ X i0 w271445 = E := by
    by_cases h1 : c0.1.val < 2
    · by_cases h2 : c0.2.val < 2
      · exact absurd (lt_of_lt_of_le (hE ▸ w660186 _ _ (iff_of_true h1 h2)) w845851) (lt_irrefl _)
      · exact ⟨c0.1, c0.2, h1, by omega, hE.symm⟩
    · by_cases h2 : c0.2.val < 2
      · exact ⟨c0.2, c0.1, h2, by omega, by rw [w879873]; exact hE.symm⟩
      · exact absurd (lt_of_lt_of_le (hE ▸ w660186 _ _ (iff_of_false h1 h2)) w845851) (lt_irrefl _)
  have hgen : ∀ p p' q : Fin 4, (p.val < 2 ↔ p'.val < 2) → X p q = E →
      (S.w579066 (a p) < S.w579066 (a p') → v081207 S.w579066 a ^ 2 * S.w579066 (a q) ≤ S.w579066 (a p')) →
      S.w579066 (a p') ≤ S.w579066 (a p) := by
    intro p p' q hpp' hpq hc
    by_contra w262220
    have hlt' := not_le.1 w262220
    have hT : S.w579066 (v407895 D (a p) - v407895 D (a q)) ≠ 0 := by
      intro h0; apply w076856; rw [← hpq, hX, h0]; simp
    have h1 : S.w579066 (v407895 D (a p') - v407895 D (a q)) < S.w579066 (v407895 D (a p) - v407895 D (a q)) := by
      refine w537031 hlt' (hs0 q) hT ?_
      rw [← hX, ← hX, hpq]; exact hmax p' q
    have h2 : S.w579066 (v407895 D (a p) - v407895 D (a p')) = S.w579066 (v407895 D (a p) - v407895 D (a q)) := by
      have e : v407895 D (a p) - v407895 D (a p') =
          (v407895 D (a p) - v407895 D (a q)) - (v407895 D (a p') - v407895 D (a q)) := by ring
      rw [e, Valuation.map_sub_eq_of_lt_left _ h1]
    have h3 := w660186 p p' hpp'
    rw [hX, h2, ← hpq, hX] at h3
    exact lt_irrefl _ (w989859 h3 (hc hlt'))
  have w619423 : ∀ m k q : Fin 4, (m.val < 2 ↔ k.val < 2) → S.w579066 (a k) < S.w579066 (a m) →
      v081207 S.w579066 a ^ 2 * S.w579066 (a q) ≤ S.w579066 (a m) := by
    intro m k q w062960 hlt'
    have w342583 : m ≠ k := fun h => by rw [h] at hlt'; exact lt_irrefl _ hlt'
    have hn : ∀ n : Fin 4, (n.val < 2 ↔ m.val < 2) → S.w579066 (a n) ≤ S.w579066 (a m) := by
      intro n hn
      rcases w031800 hn w062960 w342583 with rfl | rfl
      · exact le_rfl
      · exact hlt'.le
    by_cases hm : m.val < 2
    · exact (hP q).trans (max_le (hn 0 (iff_of_true (by decide) hm))
        (hn 1 (iff_of_true (by decide) hm)))
    · exact (hQ q).trans (max_le (hn 2 (iff_of_false (by decide) hm))
        (hn 3 (iff_of_false (by decide) hm)))
  have hc1 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E →
      (∀ m : Fin 4, (m.val < 2 ↔ k.val < 2) → S.w579066 (a m) ≤ S.w579066 (a k)) ∧
      (∀ m : Fin 4, (m.val < 2 ↔ l.val < 2) → S.w579066 (a m) ≤ S.w579066 (a l)) := by
    intro k l hk hl w794563
    exact ⟨fun m hm => hgen k m l hm.symm w794563 (w619423 m k l hm),
      fun m hm => hgen l m k hm.symm (by rw [w879873]; exact w794563) (w619423 m l k hm)⟩
  have w009678 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E → ∀ m : Fin 4,
      ((m.val < 2 ↔ k.val < 2) → S.w579066 (a m) = S.w579066 (a k) →
        S.w579066 (v407895 D (a m) - v407895 D (a k)) < S.w579066 (v407895 D (a k) - v407895 D (a l))) ∧
      ((m.val < 2 ↔ l.val < 2) → S.w579066 (a m) = S.w579066 (a l) →
        S.w579066 (v407895 D (a m) - v407895 D (a l)) < S.w579066 (v407895 D (a k) - v407895 D (a l))) := by
    intro k l hk hl w794563 m
    obtain ⟨w578897, w239942⟩ := hc1 k l hk hl w794563
    refine ⟨fun hm w387345 => ?_, fun hm w387345 => ?_⟩
    · have h := w660186 m k hm
      rw [hX, w387345, ← w794563, hX] at h
      exact w989859 h ((hP l).trans (max_le (w578897 0 (iff_of_true (by decide) hk))
        (w578897 1 (iff_of_true (by decide) hk))))
    · have hl' : ¬ l.val < 2 := by omega
      have h := w660186 m l hm
      rw [hX, w387345, ← w794563, hX, mul_comm (S.w579066 (a k)) (S.w579066 (a l))] at h
      exact w989859                 h ((hQ k).trans (max_le (w239942 2 (iff_of_false (by decide) hl'))
        (w239942 3 (iff_of_false (by decide) hl'))))
  have w740289 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → S.w579066 (a k) = S.w579066 (a i0) →
      S.w579066 (a l) = S.w579066 (a w271445) →
      S.w579066 ((v407895 D (a k) - v407895 D (a i0)) - (v407895 D (a l) - v407895 D (a w271445))) <
        S.w579066 (v407895 D (a i0) - v407895 D (a w271445)) := by
    intro k l hk hl w099518 hls
    have h1 := (w009678 i0 w271445 w802658 hj0 w952469 k).1 (iff_of_true hk w802658) w099518
    have h2 := (w009678 i0 w271445 w802658 hj0 w952469 l).2 (iff_of_false (by omega) (by omega)) hls
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  have hsplit : ∀ k l : Fin 4, v407895 D (a k) - v407895 D (a l) = (v407895 D (a i0) - v407895 D (a w271445)) +
      ((v407895 D (a k) - v407895 D (a i0)) - (v407895 D (a l) - v407895 D (a w271445))) := fun k l => by ring
  have w404670 : v407895 D (a i0) - v407895 D (a w271445) ≠ 0 := by
    intro h0; apply w076856; rw [← w952469, hX, h0]; simp
  refine ⟨v407895 D (a i0) - v407895 D (a w271445), w404670, fun d => ?_⟩
  have w266882 : ∀ x y : F, S.w d x ≤ S.w d y → S.w579066 x ≤ S.w579066 y := fun x y h =>
    not_lt.1 fun h' => not_le.2 (w348434.w101069 S d h') h
  have w763468 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → S.w579066 (a k) = S.w579066 (a i0) →
      S.w579066 (a l) = S.w579066 (a w271445) →
      S.w579066 (v407895 D (a k) - v407895 D (a l)) = S.w579066 (v407895 D (a i0) - v407895 D (a w271445)) ∧
      S.w d (v407895 D (a k) - v407895 D (a l)) = S.w d (v407895 D (a i0) - v407895 D (a w271445)) := by
    intro k l hk hl w099518 hls
    have h := w740289 k l hk hl w099518 hls
    rw [hsplit k l]
    exact ⟨Valuation.map_add_eq_of_lt_left _ h,
      Valuation.map_add_eq_of_lt_left _ (w348434.w101069 S d h)⟩
  obtain ⟨i, hi, w256073, w069362, w750101⟩ : ∃ i : Fin 4, i.val < 2 ∧ (i = 0 ∨ i = 1) ∧
      S.w d (a 0) ≤ S.w d (a i) ∧ S.w d (a 1) ≤ S.w d (a i) := by
    by_cases h : S.w d (a 1) ≤ S.w d (a 0)
    · exact ⟨0, by decide, .inl rfl, le_rfl, h⟩
    · exact ⟨1, by decide, .inr rfl, (not_le.1 h).le, le_rfl⟩
  obtain ⟨j, hj, w342634, w346184, w314682⟩ : ∃ j : Fin 4, 2 ≤ j.val ∧ (j = 2 ∨ j = 3) ∧
      S.w d (a 2) ≤ S.w d (a j) ∧ S.w d (a 3) ≤ S.w d (a j) := by
    by_cases h : S.w d (a 3) ≤ S.w d (a 2)
    · exact ⟨2, by decide, .inl rfl, le_rfl, h⟩
    · exact ⟨3, by decide, .inr rfl, (not_le.1 h).le, le_rfl⟩
  obtain ⟨hI1, hJ1⟩ := hc1 i0 w271445 w802658 hj0 w952469
  have hsi : S.w579066 (a i) = S.w579066 (a i0) := by
    refine le_antisymm (hI1 i (iff_of_true hi w802658)) ?_
    rcases w168775 w802658 with h | h <;> rw [h]
    · exact w266882 _ _ w069362
    · exact w266882 _ _ w750101
  have hsj : S.w579066 (a j) = S.w579066 (a w271445) := by
    refine le_antisymm (hJ1 j (iff_of_false (by omega) (by omega))) ?_
    rcases w056527 hj0 with h | h <;> rw [h]
    · exact w266882 _ _ w346184
    · exact w266882 _ _ w314682
  obtain ⟨w750007, w342045⟩ := w763468 i j hi hj hsi hsj
  have w384750 : X i j = E := by rw [hX, hsi, hsj, w750007, ← hX, w952469]
  have htop : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E →
      S.w d (a k) * S.w d (a l) * S.w d (v407895 D (a k) - v407895 D (a l)) ^ 7 ≤
        S.w d (a i) * S.w d (a j) * S.w d (v407895 D (a i) - v407895 D (a j)) ^ 7 := by
    intro k l hk hl w794563
    have w099518 : S.w579066 (a k) = S.w579066 (a i0) :=
      le_antisymm (hI1 k (iff_of_true hk w802658)) ((hc1 k l hk hl w794563).1 i0 (iff_of_true w802658 hk))
    have hls : S.w579066 (a l) = S.w579066 (a w271445) :=
      le_antisymm (hJ1 l (iff_of_false (by omega) (by omega)))
        ((hc1 k l hk hl w794563).2 w271445 (iff_of_false (by omega) (by omega)))
    rw [(w763468 k l hk hl w099518 hls).2, w342045]
    refine mul_le_mul_left (mul_le_mul' ?_ ?_) _
    · rcases w168775 hk with h | h <;> rw [h]
      · exact w069362
      · exact w750101
    · rcases w056527 hl with h | h <;> rw [h]
      · exact w346184
      · exact w314682
  refine ⟨i, j, ⟨w256073, w342634, w069362, w750101, w346184, w314682, fun k l => ?_⟩, by rw [w559493]; exact w342045⟩
  rw [map_mul, map_mul, map_pow, w559493, map_mul, map_mul, map_pow, w559493]
  rcases (hmax k l).lt_or_eq with w794563 | w794563
  · have h : S.w579066 (a k * a l * (v407895 D (a k) - v407895 D (a l)) ^ 7) <
        S.w579066 (a i * a j * (v407895 D (a i) - v407895 D (a j)) ^ 7) := by
      rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow, ← hX, ← hX, w384750]
      exact w794563
    have h' := w348434.w101069 S d h
    rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow] at h'
    exact h'.le
  · by_cases hk : k.val < 2
    · by_cases hl : l.val < 2
      · exact absurd (lt_of_lt_of_le (w794563 ▸ w660186 k l (iff_of_true hk hl)) w845851) (lt_irrefl _)
      · exact htop k l hk (by omega) w794563
    · by_cases hl : l.val < 2
      · rw [Valuation.map_sub_swap (S.w d) (v407895 D (a k)) (v407895 D (a l)),
          mul_comm (S.w d (a k)) (S.w d (a l))]
        exact htop l k hl (by omega) (by rw [w879873]; exact w794563)
      · exact absurd (lt_of_lt_of_le (w794563 ▸ w660186 k l (iff_of_false hk hl)) w845851) (lt_irrefl _)

theorem w239032 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : w439130.w559789.w897359 D u) (σ : Perm (Fin 4)) :
    w439130.w559789.w897359 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  w727026 := have ⟨i, j, h⟩ := s.w727026; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w824247 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    w439130.w559789.f670928 D w (u ∘ σ) = w439130.w559789.f670928 D w u := by
  unfold w439130.w559789.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w385867]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [w385867] using h

theorem w912766 (hG : w176095) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (w : Valuation F Γ) (δ q : F → F) (hw : w 2 < 1) (hap : v090508 2 w δ) (hq : w702175 w δ q)
    (hl : w135607 D w δ q u) (σ : Perm (Fin 4)) (hz : w439130.w559789.o153732 D w (u ∘ σ) < w439130.w559789.f670928 D w u) :
    w439130.w559789.o153732 D w (u ∘ σ) < v081207 w (u ∘ σ) ^ 2 * w439130.w559789.f670928 D w (u ∘ σ) := by
  have hs := w239032 w050337 σ
  have hR : w492462 D w δ (u ∘ σ) = w492462 D w δ u := (hG.1.2.1 K F D u w050337 w δ q hw hap hq).2.1 σ
  have hL : w135607 D w δ q (u ∘ σ) := fun τ E hE => by
    rw [hR]
    exact hl (σ * τ) E hE
  have he := w824247 D w u σ
  exact (hG.1.2.2.2.2.2 K F D (u ∘ σ) hs w δ q hw hap hq hL (he ▸ hz)).1

theorem w585144 : w875373 (0 : Γ) = 0 := by
  unfold w875373; rw [dif_pos rfl]

theorem w716812 {a b : Γ} (ha : w875373 a = 0) (hb : w875373 b = 0) :
    w875373 (a * b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_mul]; exact w585144
  rcases eq_or_ne b 0 with rfl | w055743
  · rw [mul_zero]; exact w585144
  rw [w295601 ha0 w055743, ha, hb, add_zero]

theorem w207303 {a b : Γ} (ha : w875373 a = 0) (hb : w875373 b = 0) :
    w875373 (a / b) = 0 := by
  rw [div_eq_mul_inv]
  refine w716812 ha ?_
  rcases eq_or_ne b 0 with rfl | w055743
  · rw [inv_zero]; exact w585144
  rw [w651007 w055743, hb, neg_zero]

theorem w534217 {a : Γ} (ha : w875373 a = 0) (n : ℕ) : w875373 (a ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact w291038
  | succ n ih => rw [pow_succ]; exact w716812 ih ha

theorem w368295 {a b : Γ} (ha : w875373 a = 0) (hb : w875373 b = 0) :
    w875373 (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem w062773 {a b : Γ} (ha : w875373 a = 0) (hb : w875373 b = 0) :
    w875373 (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem w906963 {ι : Type} (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, w875373 (f i) = 0) :
    w875373 (s.sup f) = 0 := by
  refine Finset.sup_induction (p := fun x => w875373 x = 0) ?_
    (fun a ha b hb => w368295 ha hb) (fun i _ => h i)
  show w875373 (⊥ : Γ) = 0
  rw [show (⊥ : Γ) = 0 from le_antisymm bot_le zero_le']
  exact w585144

theorem w774534 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (hw : ∀ g, w875373 (w g) = 0) (δ : F → F)
    (u : Fin 4 → F) : w875373 (w439130.w559789.w492462 D w δ u) = 0 := by
  have hA : ∀ v : Fin 4 → F, w875373 (n746359 w v) = 0 := fun v =>
    w906963 _ _ fun i => hw _
  have hp : ∀ (v : Fin 4 → F) i j, w875373 (w439130.w559789.pp D w v i j) = 0 := fun v i j =>
    w207303 (hw _) (w534217 (hA v) 2)
  have he : ∀ v : Fin 4 → F, w875373 (w439130.w559789.f670928 D w v) = 0 := fun v =>
    w906963 _ _ fun c => hp v _ _
  have hn : ∀ v : Fin 4 → F, w875373 (w439130.w559789.o153732 D w v) = 0 := fun v =>
    w368295 (hp v _ _) (hp v _ _)
  have hs : ∀ v : Fin 4 → F, w875373 (v081207 w v) = 0 := fun v =>
    w207303 (w062773 (w368295 (hw _)
      (hw _)) (w368295 (hw _) (hw _))) (hA v)
  have hk : ∀ v : Fin 4 → F, w875373 (w439130.w559789.w648164 D w δ v) = 0 := fun v =>
    w207303 (hw _) (w534217 (hA v) 4)
  have hj : ∀ v : Fin 4 → F, w875373 (w439130.w559789.w541482 D w δ v) = 0 := by
    intro v
    unfold w439130.w559789.w541482
    split_ifs
    · exact w716812 (hw _) (w534217 (hA v) 3)
    · exact hk v
    · exact hk _
  have hz : ∀ v : Fin 4 → F, w875373 (w439130.w559789.w450672 D w δ v) = 0 := by
    intro v
    unfold w439130.w559789.w450672
    refine w368295 (w368295 ?_ ?_)
      (w368295 ?_ ?_)
    · exact w534217 (w716812 (he v) (hn v)) 7
    · refine w534217 (w207303
        (w716812 ?_ (w534217 (he v) 2))
        (w534217 (hs v) 5)) 7
      exact w534217 (w207303 (hw _) (hA v)) 7
    · exact w716812 (w534217
        (w716812 (hs v) (he v)) 6) (w534217 (hj v) 8)
    · exact w534217 (hj v) 14
  unfold w439130.w559789.w492462
  split_ifs
  · exact hz _
  · exact w534217 (w368295 (he u)
      (w906963 _ _ fun k => hk _)) 14

theorem w718423 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) (E : F) :
    v885041 w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold v885041
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring

theorem w104829 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : w439130.w559789.w897359 D u) (σ : Perm (Fin 4)) :
    w439130.w559789.w897359 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  w727026 := have ⟨i, j, h⟩ := s.w727026; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w836904 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (B : Set F) (C : w280684 D B fun δ q => w606219 D δ q u) (hT : w020247 u C ∅) (x : C.V)
    (d : (C.S x).Dir) :
    w135607 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u := by
  obtain ⟨t, ht, -⟩ := C.w928708 x
  have w387345 : (C.S x).w579066 2 < 1 := by simpa using (C.S x).small
  obtain ⟨q0, w190203⟩ := hG.1.1.1 K F D u w050337 (C.S x).w579066 (C.S x).δ0 t w387345 (C.S x).w121116 ht.1
  have w503105 : (C.S x).w d 2 < 1 := by
    have := w101069 (C.S x) d (show (C.S x).w579066 2 < (C.S x).w579066 1 by rw [Valuation.map_one]; exact w387345)
    rwa [Valuation.map_one] at this
  have hcont := hG.1.2.2.1 K F D u w050337 (C.S x) q0 (C.q x) ⟨t, ht⟩ w190203 (C.frob x) d
  have hsy := hG.1.2.1 K F D u w050337 ((C.S x).w d) ((C.S x).δ d) (C.q x d) w503105 ((C.S x).ap d)
    (C.frob x d)
  have w125127 := hG.1.2.1 K F D u w050337 (C.S x).w579066 (C.S x).δ0 q0 w387345 (C.S x).w121116 w190203
  have w947021 : w875373 (w439130.w559789.w492462 D ((C.S x).w d) ((C.S x).δ d) u) = 0 := (hT.2 x).1 d
  have w181890 : w439130.w559789.w492462 D ((C.S x).w d) ((C.S x).δ d) u =
      w439130.w559789.w492462 D (C.S x).w579066 (C.S x).δ0 u :=
    w089301 hsy.1 w125127.1 hcont
      (by rw [w947021, w774534 D (C.S x).w579066 (C.S x).w342915])
  intro σ E hE
  obtain ⟨Y, -, hY, w297935⟩ := ((hT.2 x).2 (σ 0) d).2 (by simp)
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      w293445 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
  unfold w733006 at hY
  rw [dif_pos hex] at hY
  obtain ⟨w551961, hτ⟩ := hex.choose_spec
  set τ := hex.choose.1
  set E' := hex.choose.2
  have w070485 := (hG.1.2.2.2.1 K F D (u ∘ τ) (w104829 w050337 τ) ((C.S x).w d)
    ((C.S x).δ d) (C.q x d) w503105 ((C.S x).ap d) (C.frob x d)).2 E' hτ
  have hcomp : (u ∘ τ) ∘ ⇑(τ.symm * σ) = u ∘ σ := by
    ext i; simp
  have hdiff := w070485.2 (τ.symm * σ) E (by rw [Perm.mul_apply, ← w551961]; simp)
    (by rw [hcomp]; exact hE)
  rw [(hG.1.2.1 K F D u w050337 ((C.S x).w d) ((C.S x).δ d) (C.q x d) w503105 ((C.S x).ap d)
    (C.frob x d)).2.1 τ, w181890] at hdiff
  rw [w181890]
  set R := w439130.w559789.w492462 D (C.S x).w579066 (C.S x).δ0 u
  have w221876 : R ≠ 0 := w125127.1
  set w := (C.S x).w d
  rw [w718423] at hY hdiff ⊢
  rw [w551961] at hY hdiff
  set A := w ((∏ i, u i) ^ 2 / u (σ 0))
  have w501449 : w 2 ^ 49 * R < R := by
    have h1 : w 2 ^ 49 < 1 := pow_lt_one₀ zero_le' w503105 (by norm_num)
    calc w 2 ^ 49 * R < 1 * R := mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 w221876)
      _ = R := one_mul R
  have hmono : ∀ a b : Γ, a ≤ b → (A * a ^ 7) ^ 7 ≤ (A * b ^ 7) ^ 7 := fun a b h =>
    pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left' h 7) A) 7
  have w400209 : w E ≤ max (w E') (w (E' - E)) := by
    have := Valuation.map_sub w E' (E' - E)
    rwa [sub_sub_cancel] at this
  calc (A * w E ^ 7) ^ 7 ≤ (A * max (w E') (w (E' - E)) ^ 7) ^ 7 := hmono _ _ w400209
    _ = max ((A * w E' ^ 7) ^ 7) ((A * w (E' - E) ^ 7) ^ 7) := by
      rcases le_total (w E') (w (E' - E)) with h | h
      · rw [max_eq_right h, max_eq_right (hmono _ _ h)]
      · rw [max_eq_left h, max_eq_left (hmono _ _ h)]
    _ < R := max_lt (hY.trans_lt w297935) (hdiff.trans_lt w501449)

theorem w591075 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : v895175 p K F D) (u : Fin 4 → F) (a b c e : Fin 4)
    (h : pp D S.w579066 u a b < pp D S.w579066 u c e) (d : S.Dir) :
    pp D (S.w d) u a b < w439130.w559789.f670928 D (S.w d) u := by
  have h0 : S.w579066 (u a * u b * v407895 D (u a / u b) ^ 7) < S.w579066 (u c * u e * v407895 D (u c / u e) ^ 7) := by
    by_contra hle
    rw [not_lt] at hle
    have hm := mul_le_mul_left hle (n746359 S.w579066 u ^ 2)⁻¹
    simp only [pp] at h
    rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hm
    exact absurd h (not_lt.2 hm)
  have h1 := w101069 S d h0
  have hN : n746359 (S.w d) u ≠ 0 := by
    intro hz
    have hc : S.w d (u c) ≤ 0 := Finset.sup_le_iff.1 (le_of_eq hz) c (Finset.mem_univ c)
    have hc0 : u c = 0 := (Valuation.zero_iff _).1 (le_antisymm hc zero_le')
    rw [hc0] at h1
    simp at h1
  have h2 : pp D (S.w d) u a b < pp D (S.w d) u c e := by
    by_contra hle
    rw [not_lt] at hle
    have hm := mul_le_mul_left hle (n746359 (S.w d) u ^ 2)
    simp only [pp] at hm
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN), div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at hm
    exact absurd h1 (not_lt.2 hm)
  exact lt_of_lt_of_le h2
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (c, e)))

theorem w049962 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {p : ℕ} (S : v895175 p K F D) (u : Fin 4 → F) (σ : Perm (Fin 4))
    (hz : w439130.w559789.o153732 D S.w579066 (u ∘ σ) < w439130.w559789.f670928 D S.w579066 u) (d : S.Dir) :
    w439130.w559789.o153732 D (S.w d) (u ∘ σ) < w439130.w559789.f670928 D (S.w d) u := by
  unfold w439130.w559789.o153732 at hz ⊢
  rw [w385867, w385867] at hz ⊢
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D S.w579066 u c.1 c.2)
  have hc' : w439130.w559789.f670928 D S.w579066 u = pp D S.w579066 u c.1 c.2 := hc
  rw [hc', max_lt_iff] at hz
  exact max_lt (w591075 S u _ _ _ _ hz.1 d)
    (w591075 S u _ _ _ _ hz.2 d)

theorem w870941 : ∀ σ : Perm (Fin 4), ∃ i : Fin 3, ∃ a b c : Bool,
    σ = swap 1 i.succ * ((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1)) := by
  decide

theorem w572047 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    pp D w a i j = pp D w a j i := by
  have h : v407895 D (a j / a i) = -v407895 D (a i / a j) := by
    rw [← inv_div]
    unfold v407895
    rw [Derivation.leibniz_inv, smul_eq_mul]
    rcases eq_or_ne (a i / a j) 0 with h0 | h0
    · simp [h0]
    · field_simp
  unfold pp
  rw [h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (a j) (a i)]

theorem w333695 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (π : Perm (Fin 4)) :
    w439130.w559789.f670928 D w (a ∘ π) = w439130.w559789.f670928 D w a := by
  unfold w439130.w559789.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    show pp D w (a ∘ π) c.1 c.2 ≤ _
    rw [w385867]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w a c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (a ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [w385867] using h

theorem w027619 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) :
    (v081207 w (y ∘ swap 0 1) = v081207 w y ∧ w439130.w559789.o153732 D w (y ∘ swap 0 1) = w439130.w559789.o153732 D w y) ∧
    (v081207 w (y ∘ swap 2 3) = v081207 w y ∧ w439130.w559789.o153732 D w (y ∘ swap 2 3) = w439130.w559789.o153732 D w y) ∧
    (v081207 w (y ∘ ⇑(swap 0 2 * swap 1 3 : Perm (Fin 4))) = v081207 w y ∧
      w439130.w559789.o153732 D w (y ∘ ⇑(swap 0 2 * swap 1 3 : Perm (Fin 4))) = w439130.w559789.o153732 D w y) := by
  have a0 : (swap (0 : Fin 4) 1) 0 = 1 := by decide
  have a1 : (swap (0 : Fin 4) 1) 1 = 0 := by decide
  have a2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
  have a3 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
  have w277002 : (swap (2 : Fin 4) 3) 0 = 0 := by decide
  have w747348 : (swap (2 : Fin 4) 3) 1 = 1 := by decide
  have w583709 : (swap (2 : Fin 4) 3) 2 = 3 := by decide
  have w462446 : (swap (2 : Fin 4) 3) 3 = 2 := by decide
  have c0 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have c1 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have c2 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 2 = 0 := by decide
  have w915672 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold v081207
    rw [w388916]
    simp only [Function.comp_apply, a0, a1, a2, a3]
    rw [max_comm (w (y 1))]
  · unfold w439130.w559789.o153732
    rw [w385867, w385867, a0, a1, a2, a3, w572047 D w y 1 0]
  · unfold v081207
    rw [w388916]
    simp only [Function.comp_apply, w277002, w747348, w583709, w462446]
    rw [max_comm (w (y 3))]
  · unfold w439130.w559789.o153732
    rw [w385867, w385867, w277002, w747348, w583709, w462446, w572047 D w y 3 2]
  · unfold v081207
    rw [w388916]
    simp only [Function.comp_apply, c0, c1, c2, w915672]
    rw [min_comm]
  · unfold w439130.w559789.o153732
    rw [w385867, w385867, c0, c1, c2, w915672, max_comm]

theorem w618890 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) (a b c : Bool) :
    v081207 w (y ∘ ⇑((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1) : Perm (Fin 4))) = v081207 w y ∧
    w439130.w559789.o153732 D w (y ∘ ⇑((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1) : Perm (Fin 4))) = w439130.w559789.o153732 D w y := by
  have e : ∀ (g : Perm (Fin 4)) (t : Bool), (∀ z : Fin 4 → F, v081207 w (z ∘ g) = v081207 w z ∧
      w439130.w559789.o153732 D w (z ∘ g) = w439130.w559789.o153732 D w z) → ∀ z : Fin 4 → F,
      v081207 w (z ∘ ⇑(if t then g else 1)) = v081207 w z ∧
      w439130.w559789.o153732 D w (z ∘ ⇑(if t then g else 1)) = w439130.w559789.o153732 D w z := by
    intro g t h z
    cases t
    · simp
    · simpa using h z
  have g1 := e _ a fun z => (w027619 D w z).1
  have g2 := e _ b fun z => (w027619 D w z).2.1
  have w731638 := e _ c fun z => (w027619 D w z).2.2
  rw [Perm.coe_mul, Perm.coe_mul, ← Function.comp_assoc, ← Function.comp_assoc]
  exact ⟨((w731638 _).1.trans (g2 _).1).trans (g1 _).1, ((w731638 _).2.trans (g2 _).2).trans (g1 _).2⟩

theorem w853234 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (w050337 : w439130.w559789.w897359 D u) (π : Perm (Fin 4)) :
    w439130.w559789.w897359 D (u ∘ π) where
  eq := by rw [← w050337.eq]; exact Equiv.sum_comp π u
  ne k := w050337.ne (π k)
  off k l h := w050337.off (π k) (π l) (π.injective.ne h)
  w727026 := by
    obtain ⟨k, l, h⟩ := w050337.w727026
    exact ⟨π.symm k, π.symm l, by simpa using h⟩

theorem w120969 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F}
    (hl : w135607 D w δ q u) (π : Perm (Fin 4)) (hR : w492462 D w δ (u ∘ π) = w492462 D w δ u) :
    w135607 D w δ q (u ∘ π) := by
  intro σ E hE
  rw [hR]
  exact hl (π * σ) E hE

theorem w447256 {F : Type} [Field F] {N : ℕ} {L : List F} {g a : F}
    (hg : g ∈ w111896 N L) (ha : a ∈ L) (h0 : a ≠ 0) (n : ℤ) :
    g * a ^ n ∈ w111896 (N + n.natAbs) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨t, rfl⟩ := List.get_of_mem ha
  refine ⟨(e + Pi.single t n : Fin L.length → ℤ), fun s => ?_, ?_⟩
  · have h1 := he s
    have h2 : |(Pi.single t n : Fin L.length → ℤ) s| ≤ |n| := by
      rw [Pi.single_apply]; split_ifs <;> simp
    rw [Pi.add_apply, Nat.cast_add, Int.natCast_natAbs]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · have h3 : ∀ s, L.get s ^ ((e + Pi.single t n : Fin L.length → ℤ) s) =
        L.get s ^ e s * L.get s ^ (Pi.single t n : Fin L.length → ℤ) s := by
      intro s
      by_cases hs : s = t
      · subst hs; rw [Pi.add_apply, zpow_add₀ h0]
      · simp [hs]
    rw [Finset.prod_congr rfl fun s _ => h3 s, Finset.prod_mul_distrib,
      Finset.prod_eq_single (f := fun s => L.get s ^ (Pi.single t n : Fin L.length → ℤ) s) t
        (fun s _ hs => by simp [hs]) (by simp)]
    simp

theorem w608030 {F : Type} [Field F] {N M : ℕ} {L : List F} (h : N ≤ M)
    {g : F} (hg : g ∈ w111896 N L) : g ∈ w111896 M L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun s => (he s).trans (by exact_mod_cast h), rfl⟩

theorem w007480 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    w875373 (a / b) = w875373 a - w875373 b := by
  rw [div_eq_mul_inv, w348434.w295601 ha (inv_ne_zero hb), w651007 hb]; ring

theorem w354286 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) (w : Valuation F Γ) (δ q : F → F)
    (i : Fin 3)
    (hz : w439130.w559789.o153732 D w (w694462 i u) < w439130.w559789.f670928 D w (w694462 i u))
    (w835017 : w492462 D w δ (w694462 i u) ≠ 0) (w947021 : w875373 (w492462 D w δ (w694462 i u)) = 0)
    (hNN : ¬ w623087 D w (w694462 i u) →
      w492462 D w δ (w694462 i u) = (v081207 w (w694462 i u) * w439130.w559789.f670928 D w (w694462 i u)) ^ 14)
    (w993545 : w623087 D w (w694462 i u) →
      w492462 D w δ (w694462 i u) = (v081207 w (w694462 i u) * w439130.w559789.f670928 D w (w694462 i u)) ^ 6 *
        w439130.w559789.w541482 D w δ (w694462 i u) ^ 8 ∧
      w439130.w559789.w541482 D w δ (w694462 i u) < v081207 w (w694462 i u) * w439130.w559789.f670928 D w (w694462 i u))
    (w799798 : (∃ R : Subalgebra K F, (∀ g ∈ w439130.w559789.v929462 u, g ∈ R ∧ g⁻¹ ∈ R) ∧
        ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R ∧ 0 ≤ w875373 (w g)) ∨
      ∀ g ∈ w606219 D δ q u, g ≠ 0 → w g ≤ 1 → 0 ≤ w875373 (w g)) :
    0 ≤ w875373 (v081207 w (w694462 i u) / w439130.w559789.f670928 D w (w694462 i u)) := by
  have hu' : ∀ k, w694462 i u k ≠ 0 := fun k => hu _
  have hw : ∀ k, w (w694462 i u k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (hu' k)
  have w371983 : w439130.w559789.f670928 D w (w694462 i u) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hz)
  have w863007 : v081207 w (w694462 i u) ≠ 0 := w561816 w _ hu'
  have w547826 : v081207 w (w694462 i u) * w439130.w559789.f670928 D w (w694462 i u) ≠ 0 := mul_ne_zero w863007 w371983
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun l => w (w694462 i u l))
  have hnA : n746359 w (w694462 i u) = w (w694462 i u k) := hk
  obtain ⟨p, hp⟩ : ∃ p, min (max (w (w694462 i u 0)) (w (w694462 i u 1)))
      (max (w (w694462 i u 2)) (w (w694462 i u 3))) = w (w694462 i u p) := by
    rcases min_choice (max (w (w694462 i u 0)) (w (w694462 i u 1)))
      (max (w (w694462 i u 2)) (w (w694462 i u 3))) with h | h <;> rw [h]
    · rcases max_choice (w (w694462 i u 0)) (w (w694462 i u 1)) with h' | h' <;> rw [h']
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    · rcases max_choice (w (w694462 i u 2)) (w (w694462 i u 3)) with h' | h' <;> rw [h']
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩]
  have w187936 : v081207 w (w694462 i u) = w (w694462 i u p / w694462 i u k) := by
    rw [v081207, hp, hnA, map_div₀]
  have w876976 : w (w694462 i u p / w694462 i u k) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (hw k)), ← hnA]
    exact Finset.le_sup (f := fun l => w (w694462 i u l)) (Finset.mem_univ p)
  obtain ⟨⟨w674330, w630743⟩, -, hij⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w (w694462 i u) c.1 c.2)
  have w037340 : w439130.w559789.f670928 D w (w694462 i u) = w (w694462 i u w674330 * w694462 i u w630743 *
      v407895 D (w694462 i u w674330 / w694462 i u w630743) ^ 7 / w694462 i u k ^ 2) := by
    have e : w439130.w559789.f670928 D w (w694462 i u) = pp D w (w694462 i u) w674330 w630743 := hij
    rw [e, pp, hnA, map_div₀, map_pow]
  have hom : v407895 D (w694462 i u w674330 / w694462 i u w630743) ≠ 0 := by
    intro h0; apply w371983; rw [w037340, h0]; simp
  have w890153 : 0 ≤ w875373 (v081207 w (w694462 i u)) := by
    rw [w187936]
    rcases w799798 with ⟨R, hb, hc⟩ | hg
    · refine (hc _ ?_).2.2
      rw [div_eq_mul_inv]
      exact R.mul_mem (hb _ (Or.inl ⟨_, rfl⟩)).1 (hb _ (Or.inl ⟨_, rfl⟩)).2
    · exact hg _ (w348434.w067933 D u hu _ _ δ q) (div_ne_zero (hu' p) (hu' k)) w876976
  have w671154 : w875373 (v081207 w (w694462 i u) * w439130.w559789.f670928 D w (w694462 i u)) ≤ 0 := by
    by_cases hN : w623087 D w (w694462 i u)
    · obtain ⟨hR, hlt⟩ := w993545 hN
      have w800745 : w439130.w559789.w541482 D w δ (w694462 i u) ≠ 0 := by
        intro h0; apply w835017; rw [hR, h0]; simp
      rw [hR, w348434.w295601 (pow_ne_zero _ w547826) (pow_ne_zero _ w800745), w586990 w547826,
        w586990 w800745] at w947021
      push_cast at w947021
      have w940306 : w439130.w559789.w541482 D w δ (w694462 i u) =
          w ((∏ l, w694462 i u l) * w439130.w559789.w793085 D δ (w694462 i u) ^ 7 * w694462 i u k ^ 3) := by
        rw [w439130.w559789.w541482, if_pos hN, hnA, ← map_pow, ← Valuation.map_mul]
      have w513829 : w439130.w559789.w793085 D δ (w694462 i u) ≠ 0 := by
        intro h0; apply w800745; rw [w940306, h0]; simp
      rcases w799798 with ⟨R, hb, hc⟩ | hg
      · have hU : ∀ l, w694462 i u l ∈ R ∧ (w694462 i u l)⁻¹ ∈ R := fun l => hb _ (Or.inl ⟨_, rfl⟩)
        have hS : w694462 i u 0 + w694462 i u 1 ∈ R ∧ (w694462 i u 0 + w694462 i u 1)⁻¹ ∈ R :=
          hb _ (Or.inr ⟨_, _, rfl⟩)
        have w157548 : ∀ a b : F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb' => by
          rw [div_eq_mul_inv]; exact R.mul_mem ha hb'
        have h2 : (2 : F)⁻¹ ∈ R := by
          have := R.algebraMap_mem ((2 : K)⁻¹); rwa [map_inv₀, map_ofNat] at this
        have hg1 : w694462 i u 1 / w694462 i u 3 ∈ R := w157548 _ _ (hU 1).1 (hU 3).2
        have w256002 : (w694462 i u 1 / w694462 i u 3)⁻¹ ∈ R := by
          rw [inv_div]; exact w157548 _ _ (hU 3).1 (hU 1).2
        have w420040 : (w694462 i u 0 + w694462 i u 1) / w694462 i u 3 ∈ R := w157548 _ _ hS.1 (hU 3).2
        have w429981 : ((w694462 i u 0 + w694462 i u 1) / w694462 i u 3)⁻¹ ∈ R := by
          rw [inv_div]; exact w157548 _ _ (hU 3).1 hS.2
        have w555993 : w439130.w559789.w793085 D δ (w694462 i u) ∈ R := by
          unfold w439130.w559789.w793085 w439130.w559789.w403562 w439130.w469703.symbol
          refine w157548 _ _ (R.mul_mem hS.1 (w157548 _ _ (w157548 _ _ (R.sub_mem
            (R.mul_mem (hc _ hg1).2.1 (hc _ w420040).1) (R.mul_mem (hc _ w420040).2.1 (hc _ hg1).1)) ?_)
            h2)) ?_
          · rw [mul_inv]; exact R.mul_mem w256002 w429981
          · rw [mul_inv]; exact R.mul_mem (hU 1).2 (hU 3).2
        have hj : 0 ≤ w875373 (w439130.w559789.w541482 D w δ (w694462 i u)) := by
          rw [w940306]
          exact (hc _ (R.mul_mem (R.mul_mem (R.prod_mem fun l _ => (hU l).1) (R.pow_mem w555993 _))
            (R.pow_mem (hU k).1 _))).2.2
        omega
      · have hL : ∀ l, w694462 i u l ∈
            (w439130.w559789.w083519 D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => w439130.w559789.v139093 D δ q (u ∘ σ)) :=
          fun l => List.mem_append_left _ (w348434.w009693 D δ u _)
        have w451196 : w439130.w559789.w793085 D δ (w694462 i u) ∈
            (w439130.w559789.w083519 D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => w439130.w559789.v139093 D δ q (u ∘ σ)) := by
          refine List.mem_append_left _ ?_
          unfold w439130.w559789.w083519
          exact List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩)
        have w764786 : v407895 D (w694462 i u w674330 / w694462 i u w630743) ∈
            (w439130.w559789.w083519 D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => w439130.w559789.v139093 D δ q (u ∘ σ)) := by
          refine List.mem_append_left _ ?_
          unfold w439130.w559789.w083519
          refine List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.2 ⟨(swap 1 i.succ) w674330, List.mem_finRange _, ?_⟩))
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_ofFn.2 ⟨(swap 1 i.succ) w630743, rfl⟩))
        have h1 : (1 : F) ∈ w111896 0
            (w439130.w559789.w083519 D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => w439130.w559789.v139093 D δ q (u ∘ σ)) :=
          ⟨0, fun s => by simp, by simp⟩
        have hm0 := w447256 h1 (hL 0) (hu' 0) 1
        have hm1 := w447256 hm0 (hL 1) (hu' 1) 1
        have w304552 := w447256 hm1 (hL 2) (hu' 2) 1
        have w078760 := w447256 w304552 (hL 3) (hu' 3) 1
        have w220255 := w447256 w078760 w451196 w513829 7
        have w390114 := w447256 w220255 (hL k) (hu' k) 6
        have w829658 := w447256 w390114 (hL p) (hu' p) (-1)
        have w321957 := w447256 w829658 (hL w674330) (hu' w674330) (-1)
        have w683818 := w447256 w321957 (hL w630743) (hu' w630743) (-1)
        have hm := w447256 w683818 w764786 hom (-7)
        have w220255 := w608030 (M := 400) (by norm_num) hm
        have heq : (1 : F) * w694462 i u 0 ^ (1 : ℤ) * w694462 i u 1 ^ (1 : ℤ) * w694462 i u 2 ^ (1 : ℤ) *
            w694462 i u 3 ^ (1 : ℤ) * w439130.w559789.w793085 D δ (w694462 i u) ^ (7 : ℤ) *
            w694462 i u k ^ (6 : ℤ) * w694462 i u p ^ (-1 : ℤ) * w694462 i u w674330 ^ (-1 : ℤ) *
            w694462 i u w630743 ^ (-1 : ℤ) * v407895 D (w694462 i u w674330 / w694462 i u w630743) ^ (-7 : ℤ) =
            ((∏ l, w694462 i u l) * w439130.w559789.w793085 D δ (w694462 i u) ^ 7 * w694462 i u k ^ 3) /
            (w694462 i u p / w694462 i u k * (w694462 i u w674330 * w694462 i u w630743 *
              v407895 D (w694462 i u w674330 / w694462 i u w630743) ^ 7 / w694462 i u k ^ 2)) := by
          rw [Fin.prod_univ_four]
          have := hu' 0; have := hu' 1; have := hu' 2; have := hu' 3; have := hu' k
          have := hu' p; have := hu' w674330; have := hu' w630743
          simp only [zpow_neg, zpow_ofNat]
          field_simp
        have w731111 : w (((∏ l, w694462 i u l) * w439130.w559789.w793085 D δ (w694462 i u) ^ 7 * w694462 i u k ^ 3) /
            (w694462 i u p / w694462 i u k * (w694462 i u w674330 * w694462 i u w630743 *
              v407895 D (w694462 i u w674330 / w694462 i u w630743) ^ 7 / w694462 i u k ^ 2))) =
            w439130.w559789.w541482 D w δ (w694462 i u) / (v081207 w (w694462 i u) * w439130.w559789.f670928 D w (w694462 i u)) := by
          rw [map_div₀, ← w940306, Valuation.map_mul, ← w187936, ← w037340]
        have w242314 := hlt
        rw [← div_lt_one₀ (zero_lt_iff.2 w547826), ← w731111] at w242314
        have hg0 : ((∏ l, w694462 i u l) * w439130.w559789.w793085 D δ (w694462 i u) ^ 7 * w694462 i u k ^ 3) /
            (w694462 i u p / w694462 i u k * (w694462 i u w674330 * w694462 i u w630743 *
              v407895 D (w694462 i u w674330 / w694462 i u w630743) ^ 7 / w694462 i u k ^ 2)) ≠ 0 := by
          intro h0; rw [h0, map_zero] at w731111; exact div_ne_zero w800745 w547826 w731111.symm
        have w088828 := hg _ (by rw [← heq]; exact w220255) hg0 w242314.le
        rw [w731111, w007480 w800745 w547826] at w088828
        omega
    · have hR := hNN hN
      rw [hR, w586990 w547826] at w947021
      push_cast at w947021
      omega
  rw [w007480 w863007 w371983]
  rw [w348434.w295601 w863007 w371983] at w671154
  omega

theorem w777026 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (w618899 : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w439130.w559789.v929462 u ⊆ B)
    (C : w280684 D B fun δ q => w606219 D δ q u) (hT : w020247 u C ∅) (σ : Perm (Fin 4)) (x : C.V)
    (d : (C.S x).Dir) (hd : ¬ ∃ e', C.Edge ⟨x, d⟩ e')
    (w800715 : w135607 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u)
    (hz : w439130.w559789.o153732 D ((C.S x).w d) (u ∘ σ) < w439130.w559789.f670928 D ((C.S x).w d) u) :
    0 ≤ w875373 (v081207 ((C.S x).w d) (u ∘ σ) / w439130.w559789.f670928 D ((C.S x).w d) (u ∘ σ)) := by
  obtain ⟨-, w607907, -, -, -, w664087⟩ := hG.1
  have hu : ∀ k, u k ≠ 0 := w050337.ne
  have w503105 : (C.S x).w d 2 < 1 := by
    have h := w348434.w101069 (C.S x) d (g := (2 : F)) (h := 1)
      (by simpa using (C.S x).small)
    simpa using h
  obtain ⟨i, a, b, c, hσ⟩ := w870941 σ
  obtain ⟨w480233, w711125⟩ := w618890 D ((C.S x).w d) (w694462 i u) a b c
  have hcomp : u ∘ ⇑σ = w694462 i u ∘ ⇑((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1) : Perm (Fin 4)) := by
    rw [hσ, Perm.coe_mul]; rfl
  have hτ : w694462 i u = u ∘ ⇑(swap 1 i.succ : Perm (Fin 4)) := rfl
  have w417855 : w439130.w559789.w897359 D (w694462 i u) := by
    rw [hτ]; exact w853234 w050337 _
  have w358315 : w439130.w559789.f670928 D ((C.S x).w d) (w694462 i u) = w439130.w559789.f670928 D ((C.S x).w d) u := by
    rw [hτ]; exact w333695 D _ u _
  have hS := w607907 K F D u w050337 ((C.S x).w d) ((C.S x).δ d) (C.q x d) w503105 ((C.S x).ap d)
    (C.frob x d)
  have w181890 : w492462 D ((C.S x).w d) ((C.S x).δ d) (w694462 i u) = w492462 D ((C.S x).w d) ((C.S x).δ d) u := by
    rw [hτ]; exact hS.2.1 _
  have hz' : w439130.w559789.o153732 D ((C.S x).w d) (w694462 i u) <
      w439130.w559789.f670928 D ((C.S x).w d) (w694462 i u) := by
    rw [w358315, ← w711125, ← hcomp]; exact hz
  have w130709 : w135607 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (w694462 i u) :=
    w120969 w800715 (swap 1 i.succ) (hS.2.1 _)
  obtain ⟨-, hNN, w993545⟩ := w664087 K F D (w694462 i u) w417855 _ _ _ w503105 ((C.S x).ap d) (C.frob x d)
    w130709 hz'
  have w947021 : w875373 (w492462 D ((C.S x).w d) ((C.S x).δ d) (w694462 i u)) = 0 := by
    rw [w181890]; exact (hT.2 x).1 d
  have w835017 : w492462 D ((C.S x).w d) ((C.S x).δ d) (w694462 i u) ≠ 0 := by rw [w181890]; exact hS.1
  have w799798 : (∃ R : Subalgebra K F, (∀ g ∈ w439130.w559789.v929462 u, g ∈ R ∧ g⁻¹ ∈ R) ∧
        ∀ g ∈ R, D g ∈ R ∧ (C.S x).δ d g ∈ R ∧ 0 ≤ w875373 ((C.S x).w d g)) ∨
      ∀ g ∈ w606219 D ((C.S x).δ d) (C.q x d) u, g ≠ 0 → (C.S x).w d g ≤ 1 →
        0 ≤ w875373 ((C.S x).w d g) := by
    rcases C.kinds x d with hE | ⟨R, hb, hc⟩ | ⟨v, w573381, -, -, -, w220495⟩
    · exact absurd hE hd
    · exact .inl ⟨R, fun g hg => hb g (hB hg),
        fun g hg => ⟨(hc g hg).1, (hc g hg).2.1, (hc g hg).2.2.2⟩⟩
    · refine .inr fun g hg hg0 hle => ?_
      obtain ⟨h1, h2⟩ := w220495 g hg
      have w961853 : v g ≠ 0 := (Valuation.ne_zero_iff _).2 hg0
      have hv1 := h2 hle
      rw [h1]
      rw [w348434.w159508 w961853 one_ne_zero] at hv1
      rcases hv1 with h | ⟨-, h⟩
      · rw [w573381.1 g, w348434.w094607] at h; exact absurd h (lt_irrefl _)
      · rwa [w348434.w291038] at h
  have w359813 := w354286 D u hu ((C.S x).w d) ((C.S x).δ d) (C.q x d) i hz'
    w835017 w947021 (fun h => (hNN h).2) (fun h => ⟨(w993545 h).1, (w993545 h).2.1⟩) w799798
  rw [hcomp, w480233, w333695]
  exact w359813

theorem w224969 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    v407895 D (g / h) = v407895 D g - v407895 D h := by
  unfold v407895
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem w149146 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (k l : Fin 4) :
    pp D v a k l = v (a k) * v (a l) * v (v407895 D (a k) - v407895 D (a l)) ^ 7 / n746359 v a ^ 2 := by
  unfold pp
  rw [w224969 D (ha k) (ha l), Valuation.map_mul, Valuation.map_mul,
    Valuation.map_pow]

theorem w770962 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) :
    n746359 v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)

theorem w628882 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (h1 : v (v407895 D (a 2) - v407895 D (a 3)) < v (v407895 D (a 1) - v407895 D (a 3)))
    (h2 : v (v407895 D (a 0) - v407895 D (a 1)) < v (v407895 D (a 1) - v407895 D (a 3)))
    (h3 : v (a 0 * a 1 * (v407895 D (a 0) - v407895 D (a 1)) ^ 7) <
      v (a 1 * a 3 * (v407895 D (a 1) - v407895 D (a 3)) ^ 7))
    (h4 : v (a 2 * a 3 * (v407895 D (a 2) - v407895 D (a 3)) ^ 7) <
      v (a 1 * a 3 * (v407895 D (a 1) - v407895 D (a 3)) ^ 7)) :
    w439130.w559789.f670928 D v a = v081207 v a * v (v407895 D (a 1) - v407895 D (a 3)) ^ 7 := by
  obtain ⟨m, hm⟩ : ∃ m, v (v407895 D (a 1) - v407895 D (a 3)) = m := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, max (v (a 0)) (v (a 1)) = P := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, max (v (a 2)) (v (a 3)) = Q := ⟨_, rfl⟩
  have hN : n746359 v a = max P Q := by rw [w770962, hP, hQ]
  have w307765 : Q ≠ 0 := by
    rw [← hQ]
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (ha 2)))
      (le_max_left _ _))
  have w646646 : max P Q ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 w307765) (le_max_right _ _))
  have w595136 : n746359 v a ≠ 0 := by rw [hN]; exact w646646
  have w903376 : v (v407895 D (a 1) - v407895 D (a 2)) = m := by
    rw [show v407895 D (a 1) - v407895 D (a 2) = (v407895 D (a 1) - v407895 D (a 3)) - (v407895 D (a 2) - v407895 D (a 3))
      by ring, Valuation.map_sub_eq_of_lt_left v h1, hm]
  have w177847 : v (v407895 D (a 0) - v407895 D (a 3)) = m := by
    rw [show v407895 D (a 0) - v407895 D (a 3) = (v407895 D (a 0) - v407895 D (a 1)) + (v407895 D (a 1) - v407895 D (a 3))
      by ring, Valuation.map_add_eq_of_lt_right v h2, hm]
  have w058862 : v (v407895 D (a 0) - v407895 D (a 2)) = m := by
    rw [show v407895 D (a 0) - v407895 D (a 2) = (v407895 D (a 0) - v407895 D (a 1)) + (v407895 D (a 1) - v407895 D (a 2))
      by ring, Valuation.map_add_eq_of_lt_right v (by rw [w903376, ← hm]; exact h2), w903376]
  have w838923 : v (v407895 D (a 2) - v407895 D (a 0)) = m := by rw [Valuation.map_sub_swap, w058862]
  have w384068 : v (v407895 D (a 3) - v407895 D (a 0)) = m := by rw [Valuation.map_sub_swap, w177847]
  have w681793 : v (v407895 D (a 2) - v407895 D (a 1)) = m := by rw [Valuation.map_sub_swap, w903376]
  have w605400 : v (v407895 D (a 3) - v407895 D (a 1)) = m := by rw [Valuation.map_sub_swap, hm]
  have w272534 : v (v407895 D (a 1) - v407895 D (a 0)) = v (v407895 D (a 0) - v407895 D (a 1)) :=
    Valuation.map_sub_swap _ _ _
  have w751768 : v (v407895 D (a 3) - v407895 D (a 2)) = v (v407895 D (a 2) - v407895 D (a 3)) :=
    Valuation.map_sub_swap _ _ _
  simp only [Valuation.map_mul, Valuation.map_pow, hm] at h3 h4
  have p0 : v (a 0) ≤ P := hP ▸ le_max_left _ _
  have p1 : v (a 1) ≤ P := hP ▸ le_max_right _ _
  have w105579 : v (a 2) ≤ Q := hQ ▸ le_max_left _ _
  have w358612 : v (a 3) ≤ Q := hQ ▸ le_max_right _ _
  have h13 : v (a 1) * v (a 3) * m ^ 7 ≤ P * Q * m ^ 7 := mul_le_mul' (mul_le_mul' p1 w358612) le_rfl
  have hX : ∀ k l : Fin 4,
      v (a k) * v (a l) * v (v407895 D (a k) - v407895 D (a l)) ^ 7 ≤ P * Q * m ^ 7 := by
    intro k l
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
    first
      | (rw [sub_self, Valuation.map_zero, zero_pow (by norm_num), mul_zero]; exact zero_le)
      | exact (h3.trans_le h13).le
      | (rw [w272534, mul_comm (v (a 1))]; exact (h3.trans_le h13).le)
      | exact (h4.trans_le h13).le
      | (rw [w751768, mul_comm (v (a 3))]; exact (h4.trans_le h13).le)
      | (rw [w058862]; exact mul_le_mul' (mul_le_mul' p0 w105579) le_rfl)
      | (rw [w177847]; exact mul_le_mul' (mul_le_mul' p0 w358612) le_rfl)
      | (rw [w903376]; exact mul_le_mul' (mul_le_mul' p1 w105579) le_rfl)
      | (rw [hm]; exact h13)
      | (rw [w838923, mul_comm (v (a 2))]; exact mul_le_mul' (mul_le_mul' p0 w105579) le_rfl)
      | (rw [w384068, mul_comm (v (a 3))]; exact mul_le_mul' (mul_le_mul' p0 w358612) le_rfl)
      | (rw [w681793, mul_comm (v (a 2))]; exact mul_le_mul' (mul_le_mul' p1 w105579) le_rfl)
      | (rw [w605400, mul_comm (v (a 3))]; exact h13)
  have w890153 : v081207 v a * m ^ 7 = P * Q * m ^ 7 / n746359 v a ^ 2 := by
    unfold v081207
    rw [hP, hQ, hN, ← min_mul_max P Q]
    field_simp
  rw [hm, w890153]
  unfold w439130.w559789.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w149146 D v a ha]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 w595136))).2 (hX c.1 c.2)
  · rcases max_choice (v (a 0)) (v (a 1)) with hi | hi <;> rw [hP] at hi <;>
    rcases max_choice (v (a 2)) (v (a 3)) with hj | hj <;> rw [hQ] at hj
    · refine Finset.le_sup_of_le (Finset.mem_univ ((0, 2) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 0 2
      rw [w149146 D v a ha, w058862, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((0, 3) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 0 3
      rw [w149146 D v a ha, w177847, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((1, 2) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 1 2
      rw [w149146 D v a ha, w903376, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 1 3
      rw [w149146 D v a ha, hm, ← hi, ← hj]

theorem w954566 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (w254759 : v (a 0) = v (a 1)) (w945813 : v (a 0) < n746359 v a) (h2 : v (a 2) = n746359 v a)
    (h3 : v (a 3) = n746359 v a)
    (ht : w439130.w559789.o153732 D v a < v081207 v a ^ 2 * w439130.w559789.f670928 D v a) :
    v (v407895 D (a 2) - v407895 D (a 3)) < v (v407895 D (a 1) - v407895 D (a 3)) ∧
    v (v407895 D (a 0) - v407895 D (a 1)) < v (v407895 D (a 1) - v407895 D (a 3)) ∧
    v (a 0 * a 1 * (v407895 D (a 0) - v407895 D (a 1)) ^ 7) <
      v (a 1 * a 3 * (v407895 D (a 1) - v407895 D (a 3)) ^ 7) ∧
    v (a 2 * a 3 * (v407895 D (a 2) - v407895 D (a 3)) ^ 7) <
      v (a 1 * a 3 * (v407895 D (a 1) - v407895 D (a 3)) ^ 7) := by
  have hpp := w149146 D v a ha
  obtain ⟨N, hN⟩ : ∃ N, n746359 v a = N := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, v (a 0) = s := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, v (v407895 D (a 1) - v407895 D (a 3)) = B := ⟨_, rfl⟩
  obtain ⟨w926895, w400209⟩ : ∃ E, v (v407895 D (a 0) - v407895 D (a 1)) = E := ⟨_, rfl⟩
  obtain ⟨E2, w238992⟩ : ∃ E, v (v407895 D (a 2) - v407895 D (a 3)) = E := ⟨_, rfl⟩
  rw [hN] at w945813 h2 h3 hpp
  rw [hs] at w254759 w945813
  have w595136 : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff v).2 (ha 2)
  have hs0 : s ≠ 0 := by rw [← hs]; exact (Valuation.ne_zero_iff v).2 (ha 0)
  have w291740 : 0 < N := zero_lt_iff.2 w595136
  have w890153 : v081207 v a = s / N := by
    unfold v081207
    rw [hs, ← w254759, h2, h3, max_self, max_self, min_eq_left w945813.le, hN]
  have hr1 : s / N ≤ 1 := (div_le_one₀ w291740).2 w945813.le
  have w248954 : pp D v a 0 1 = (s / N) ^ 2 * w926895 ^ 7 := by
    rw [hpp, hs, ← w254759, w400209]; field_simp
  have w109661 : pp D v a 1 0 = pp D v a 0 1 := by
    rw [hpp, hpp, Valuation.map_sub_swap, mul_comm (v (a 1))]
  have w959590 : pp D v a 2 3 = E2 ^ 7 := by
    rw [hpp, h2, h3, w238992]; field_simp
  have w983546 : pp D v a 3 2 = pp D v a 2 3 := by
    rw [hpp, hpp, Valuation.map_sub_swap, mul_comm (v (a 3))]
  obtain ⟨μ, hμ⟩ : ∃ μ, max B (max w926895 E2) = μ := ⟨_, rfl⟩
  have w490702 : B ≤ μ := hμ ▸ le_max_left _ _
  have w178702 : w926895 ≤ μ := hμ ▸ (le_max_left _ _).trans (le_max_right _ _)
  have w206899 : E2 ≤ μ := hμ ▸ (le_max_right _ _).trans (le_max_right _ _)
  have w544804 : v (v407895 D (a 1) - v407895 D (a 2)) ≤ μ := by
    rw [show v407895 D (a 1) - v407895 D (a 2) = (v407895 D (a 1) - v407895 D (a 3)) - (v407895 D (a 2) - v407895 D (a 3))
      by ring]
    exact (Valuation.map_sub v _ _).trans (max_le (hB ▸ w490702) (w238992 ▸ w206899))
  have w043234 : v (v407895 D (a 0) - v407895 D (a 3)) ≤ μ := by
    rw [show v407895 D (a 0) - v407895 D (a 3) = (v407895 D (a 0) - v407895 D (a 1)) + (v407895 D (a 1) - v407895 D (a 3))
      by ring]
    exact (Valuation.map_add v _ _).trans (max_le (w400209 ▸ w178702) (hB ▸ w490702))
  have w554798 : v (v407895 D (a 0) - v407895 D (a 2)) ≤ μ := by
    rw [show v407895 D (a 0) - v407895 D (a 2) = (v407895 D (a 0) - v407895 D (a 1)) + (v407895 D (a 1) - v407895 D (a 2))
      by ring]
    exact (Valuation.map_add v _ _).trans (max_le (w400209 ▸ w178702) w544804)
  have w607530 : v (v407895 D (a 1) - v407895 D (a 3)) ≤ μ := hB ▸ w490702
  have cr : ∀ k l : Fin 4, v (a k) * v (a l) = s * N →
      pp D v a k l = s / N * v (v407895 D (a k) - v407895 D (a l)) ^ 7 := by
    intro k l e
    rw [hpp, e]; field_simp
  have w056044 : ∀ k l : Fin 4, v (v407895 D (a k) - v407895 D (a l)) ≤ μ → v (a k) * v (a l) = s * N →
      pp D v a k l ≤ max (w439130.w559789.o153732 D v a) (s / N * μ ^ 7) := by
    intro k l z e
    rw [cr k l e]
    exact le_max_of_le_right (mul_le_mul' le_rfl (pow_le_pow_left' z 7))
  have w882842 : ∀ k l : Fin 4, v (v407895 D (a l) - v407895 D (a k)) ≤ μ → v (a l) * v (a k) = s * N →
      pp D v a k l ≤ max (w439130.w559789.o153732 D v a) (s / N * μ ^ 7) := by
    intro k l z e
    exact w056044 k l (by rw [Valuation.map_sub_swap]; exact z) (by rw [mul_comm]; exact e)
  have w278773 : v (a 0) * v (a 2) = s * N := by rw [hs, h2]
  have w973938 : v (a 0) * v (a 3) = s * N := by rw [hs, h3]
  have w824796 : v (a 1) * v (a 2) = s * N := by rw [← w254759, h2]
  have w499652 : v (a 1) * v (a 3) = s * N := by rw [← w254759, h3]
  have hep : w439130.w559789.f670928 D v a ≤ max (w439130.w559789.o153732 D v a) (s / N * μ ^ 7) := by
    unfold w439130.w559789.f670928
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨k, l⟩ := c
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
    first
      | (rw [hpp, sub_self, Valuation.map_zero, zero_pow (by norm_num), mul_zero, zero_div]
         exact zero_le)
      | exact le_max_of_le_left (le_max_left _ _)
      | (rw [w109661]; exact le_max_of_le_left (le_max_left _ _))
      | exact le_max_of_le_left (le_max_right _ _)
      | (rw [w983546]; exact le_max_of_le_left (le_max_right _ _))
      | exact w056044 0 2 w554798 w278773
      | exact w056044 0 3 w043234 w973938
      | exact w056044 1 2 w544804 w824796
      | exact w056044 1 3 w607530 w499652
      | exact w882842 2 0 w554798 w278773
      | exact w882842 3 0 w043234 w973938
      | exact w882842 2 1 w544804 w824796
      | exact w882842 3 1 w607530 w499652
  have hsq : (s / N) ^ 2 ≤ 1 := pow_le_one₀ zero_le hr1
  have w698503 : w439130.w559789.o153732 D v a < w439130.w559789.f670928 D v a :=
    ht.trans_le (by rw [w890153]; exact mul_le_of_le_one_left zero_le hsq)
  have w990078 : w439130.w559789.f670928 D v a ≤ s / N * μ ^ 7 := by
    rcases le_max_iff.1 hep with h | h
    · exact absurd (w698503.trans_le h) (lt_irrefl _)
    · exact h
  have hnn : w439130.w559789.o153732 D v a < (s / N) ^ 2 * (s / N * μ ^ 7) := by
    calc w439130.w559789.o153732 D v a < v081207 v a ^ 2 * w439130.w559789.f670928 D v a := ht
      _ ≤ (s / N) ^ 2 * (s / N * μ ^ 7) := by rw [w890153]; exact mul_le_mul' le_rfl w990078
  have h23 : E2 ^ 7 < (s / N) ^ 2 * (s / N * μ ^ 7) := by
    rw [← w959590]; exact (le_max_right _ _).trans_lt hnn
  have w791923 : (s / N) ^ 2 * w926895 ^ 7 < (s / N) ^ 2 * (s / N * μ ^ 7) := by
    rw [← w248954]; exact (le_max_left _ _).trans_lt hnn
  have w422788 : w926895 ^ 7 < s / N * μ ^ 7 := lt_of_mul_lt_mul_left' w791923
  have w600564 : E2 ^ 7 < s / N * μ ^ 7 :=
    h23.trans_le (mul_le_of_le_one_left zero_le hsq)
  have w317642 : w926895 < μ :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (w422788.trans_le (mul_le_of_le_one_left zero_le hr1))
  have w632979 : E2 < μ :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (w600564.trans_le (mul_le_of_le_one_left zero_le hr1))
  have hμB : μ = B := by
    rcases le_total B (max w926895 E2) with h | h
    · have hm : max w926895 E2 < μ := max_lt w317642 w632979
      rw [← hμ, max_eq_right h] at hm
      exact absurd hm (lt_irrefl _)
    · rw [← hμ, max_eq_left h]
  rw [hμB] at w317642 w632979 w600564
  refine ⟨by rw [w238992, hB]; exact w632979, by rw [w400209, hB]; exact w317642, ?_, ?_⟩
  · simp only [Valuation.map_mul, Valuation.map_pow]
    rw [hs, ← w254759, w400209, h3, hB]
    calc s * s * w926895 ^ 7 < s * s * B ^ 7 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ w317642 zero_le (by norm_num))
            (zero_lt_iff.2 (mul_ne_zero hs0 hs0))
      _ ≤ s * N * B ^ 7 := mul_le_mul' (mul_le_mul' le_rfl w945813.le) le_rfl
  · simp only [Valuation.map_mul, Valuation.map_pow]
    rw [w238992, h2, h3, ← w254759, hB]
    calc N * N * E2 ^ 7 < N * N * (s / N * B ^ 7) :=
          mul_lt_mul_of_pos_left w600564 (zero_lt_iff.2 (mul_ne_zero w595136 w595136))
      _ = s * N * B ^ 7 := by field_simp

theorem w810233 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u) (σ : Perm (Fin 4))
    (ht : w439130.w559789.o153732 D S.w579066 (u ∘ σ) < v081207 S.w579066 (u ∘ σ) ^ 2 * w439130.w559789.f670928 D S.w579066 (u ∘ σ))
    (hx : w806043 K S.w579066 u σ) (d : S.Dir) :
    w439130.w559789.f670928 D (S.w d) (u ∘ σ) = v081207 (S.w d) (u ∘ σ) * S.w d (v407895 D (u (σ 1) / u (σ 3))) ^ 7 := by
  have ha : ∀ k, (u ∘ σ) k ≠ 0 := fun k => w050337.ne (σ k)
  obtain ⟨h2, h3, -⟩ := w104051 D u w050337 S.w579066 σ hx
  obtain ⟨w254759, w945813, -⟩ := hx
  have hn : n746359 S.w579066 (u ∘ σ) = n746359 S.w579066 u := w388916 S.w579066 u σ
  obtain ⟨c1, c2, w915672, w905775⟩ := w954566 D S.w579066 (u ∘ σ) ha w254759
    (by rw [hn]; exact w945813) (by rw [hn]; exact h2) (by rw [hn]; exact h3) ht
  rw [w224969 D (w050337.ne (σ 1)) (w050337.ne (σ 3))]
  exact w628882 D (S.w d) (u ∘ σ) ha (w101069 S d c1) (w101069 S d c2)
    (w101069 S d w915672) (w101069 S d w905775)

end w464482


theorem w464482 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (w618899 : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w439130.w559789.v929462 u ⊆ B)
    (C : w280684 D B fun δ q => w606219 D δ q u) (hT : w020247 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, w439130.w559789.o153732 D (C.S x).w579066 (u ∘ σ) < w439130.w559789.f670928 D (C.S x).w579066 u)
    (w800715 : ∀ x, ∃ q0, w702175 (C.S x).w579066 (C.S x).δ0 q0 ∧ w135607 D (C.S x).w579066 (C.S x).δ0 q0 u)
    (x : C.V) (hx : w806043 K (C.S x).w579066 u σ) :
    ∀ d, w875373 ((C.S x).w d ((u (σ 0) + u (σ 1)) / u (σ 3))) = 0 := by
  have hu : ∀ k, u k ≠ 0 := w050337.ne
  have ha : ∀ k, (u ∘ σ) k ≠ 0 := fun k => w050337.ne (σ k)
  have ht : ∀ y : C.V, w439130.w559789.o153732 D (C.S y).w579066 (u ∘ σ) <
      v081207 (C.S y).w579066 (u ∘ σ) ^ 2 * w439130.w559789.f670928 D (C.S y).w579066 (u ∘ σ) := fun y => by
    obtain ⟨q0, hq, hl⟩ := w800715 y
    exact w464482.w912766 hG u w050337 (C.S y).w579066 (C.S y).δ0 q0
      (by simpa using (C.S y).small) (C.S y).w121116 hq hl σ (hz y)
  choose g hg0 w783857 using fun y => w464482.w136589 (C.S y) (u ∘ σ) ha (ht y)
  have key : ∀ (w : Valuation F Γ) (i j : Fin 4), w464482.v692232 D w (u ∘ σ) i j →
      v081207 w (u ∘ σ) / w439130.w559789.f670928 D w (u ∘ σ) = w ((v407895 D ((u ∘ σ) i / (u ∘ σ) j) ^ 7)⁻¹) := by
    intro w i j h
    rw [w464482.w254198 D w (u ∘ σ) ha i j h, map_inv₀, map_pow,
      div_mul_eq_div_div, div_self (w464482.w561816 w _ ha), one_div]
  let val : (Σ y, (C.S y).Dir) → Γ := fun e =>
    v081207 ((C.S e.1).w e.2) (u ∘ σ) / w439130.w559789.f670928 D ((C.S e.1).w e.2) (u ∘ σ)
  have w736210 : ∀ y, (g y ^ 7)⁻¹ ≠ 0 := fun y => inv_ne_zero (pow_ne_zero _ (hg0 y))
  have w107972 : ∀ y d, val ⟨y, d⟩ = (C.S y).w d ((g y ^ 7)⁻¹) := by
    intro y d
    obtain ⟨i, j, hc, he⟩ := w783857 y d
    show v081207 ((C.S y).w d) (u ∘ σ) / w439130.w559789.f670928 D ((C.S y).w d) (u ∘ σ) = _
    rw [key _ i j hc, map_inv₀, map_pow, he, map_inv₀, map_pow]
  have h1 : ∀ y d, val ⟨y, d⟩ ≠ 0 → (fun _ : ℝ => True) (w553964 (val ⟨y, d⟩)) →
      (∀ d', val ⟨y, d'⟩ ≠ 0 ∧ w553964 (val ⟨y, d'⟩) = w553964 (val ⟨y, d⟩)) ∧
      ((∀ d', 0 ≤ w875373 (val ⟨y, d'⟩)) → ∀ d', w875373 (val ⟨y, d'⟩) = 0) := by
    intro y d _ _
    refine ⟨fun d' => ⟨?_, ?_⟩, fun hpos d' => ?_⟩
    · rw [w107972]; exact (Valuation.ne_zero_iff _).2 (w736210 y)
    · rw [w107972, w107972, (C.S y).size, (C.S y).size]
    · rw [w107972]
      exact w464482.w091661 (f := fun d'' => w875373 ((C.S y).w d'' ((g y ^ 7)⁻¹)))
        ((C.S y).fin _) (fun d'' => by have := hpos d''; rwa [w107972] at this)
        (le_of_eq ((C.S y).sum _)) d'
  have h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      w553964 (val e') = w553964 (val e) - l * w875373 (val e) := by
    intro e e' he _
    obtain ⟨i, j, hc, he1⟩ := w783857 e.1 e.2
    have hom : v407895 D (u (σ i) / u (σ j)) ≠ 0 := by
      intro h0
      apply hg0 e.1
      rw [← Valuation.zero_iff ((C.S e.1).w e.2), ← he1]
      show (C.S e.1).w e.2 (v407895 D (u (σ i) / u (σ j))) = 0
      rw [h0, Valuation.map_zero]
    have hc' := w464482.w968189 u hu C σ he i j hc hom
    have w341183 : val e = (C.S e.1).w e.2 ((v407895 D (u (σ i) / u (σ j)) ^ 7)⁻¹) := key _ i j hc
    have ve' : val e' = (C.S e'.1).w e'.2 ((v407895 D (u (σ i) / u (σ j)) ^ 7)⁻¹) := key _ i j hc'
    obtain ⟨-, -, l, hl, hT'⟩ := C.edge e e' he
    have hlg := (hT' _ (w464482.w710519 D u (σ i) (σ j) _ _)).2.1
    have n1 : (C.S e.1).w e.2 (v407895 D (u (σ i) / u (σ j))) ≠ 0 := (Valuation.ne_zero_iff _).2 hom
    have w570428 : (C.S e'.1).w e'.2 (v407895 D (u (σ i) / u (σ j))) ≠ 0 := (Valuation.ne_zero_iff _).2 hom
    refine ⟨by rw [ve']; exact (Valuation.ne_zero_iff _).2 (inv_ne_zero (pow_ne_zero _ hom)), l, hl, ?_⟩
    rw [w341183, ve', map_inv₀, map_inv₀, map_pow, map_pow, w464482.w592753 (pow_ne_zero _ n1),
      w464482.w592753 (pow_ne_zero _ w570428), w464482.w651007 (pow_ne_zero _ n1),
      w464482.w269595 n1, w464482.w269595 w570428, w464482.w586990 n1, hlg]
    push_cast; ring
  have h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ w875373 (val e) := by
    intro e
    by_cases hE : ∃ e', C.Edge e e'
    · exact .inl hE
    · exact .inr (w464482.w777026 hG K F D u w050337 w618899 B hB C hT σ e.1 e.2 hE
        (w464482.w836904 hG K F D u w050337 B C hT e.1 e.2)
        (w464482.w049962 (C.S e.1) u σ (hz e.1) e.2))
  obtain ⟨d0⟩ := w464482.w547232 C w050337 hB x
  obtain ⟨Y, w597482, w691647, hY⟩ := w464482.w073671 C val (fun _ => True) (fun _ _ _ _ => trivial)
    h1 h2 h3 (e0 := ⟨x, d0⟩) (by rw [w107972]; exact (Valuation.ne_zero_iff _).2 (w736210 x)) trivial
  intro d
  have hH := w464482.w810233 (C.S x) u w050337 σ (ht x) hx d
  have w624778 : val ⟨x, d⟩ = ((C.S x).w d (v407895 D (u (σ 1) / u (σ 3))) ^ 7)⁻¹ := by
    show v081207 ((C.S x).w d) (u ∘ σ) / w439130.w559789.f670928 D ((C.S x).w d) (u ∘ σ) = _
    rw [hH, div_mul_eq_div_div, div_self (w464482.w561816 _ _ ha), one_div]
  have w106164 := hY ⟨x, d⟩
  rw [w624778] at w106164
  have ho : (C.S x).w d (v407895 D (u (σ 1) / u (σ 3))) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num), inv_zero] at w106164; exact w597482 w106164.symm
  have w088828 : w875373 ((C.S x).w d (v407895 D (u (σ 1) / u (σ 3)))) = 0 := by
    have := congrArg w875373 w106164
    rw [w691647, w464482.w651007 (pow_ne_zero _ ho), w464482.w586990 ho] at this
    omega
  have w156631 : (C.S x).w d ((u (σ 0) + u (σ 1)) / u (σ 3)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (w050337.off _ _ (σ.injective.ne (by decide))) (w050337.ne _))
  have hA := w638998 hG K F D u w050337 B C hT σ hz w800715 x hx d
  rw [Valuation.map_mul, map_pow, map_pow, w295601 (pow_ne_zero _ ho) (pow_ne_zero _ w156631),
    w464482.w586990 ho, w464482.w586990 w156631, w088828] at hA
  omega

theorem w058249 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u) (S : v895175 2 K F D) (σ : Perm (Fin 4))
    (hx : w806043 K S.w579066 u σ) (w488808 : K)
    (hka : S.w579066 ((u (σ 0) + u (σ 1)) / (algebraMap K F w488808 * u (σ 3)) - 1) < 1) (d : S.Dir) :
    w875373 (S.w d (u (σ 0) / (algebraMap K F w488808 * u (σ 3)) - 1)) = w875373 (S.w d (u (σ 1) / u (σ 3))) := by
  obtain ⟨hg1, -⟩ := w560397 D u w050337 S.w579066 σ hx w488808 hka
  have w827738 : w488808 ≠ 0 := by
    rintro rfl
    rw [RingHom.map_zero, zero_mul, div_zero, zero_sub, Valuation.map_neg,
      Valuation.map_one] at hka
    exact lt_irrefl _ hka
  have w532320 : algebraMap K F w488808 ≠ 0 := (_root_.map_ne_zero _).2 w827738
  have hu3 : u (σ 3) ≠ 0 := w050337.ne (σ 3)
  have hu0 : u (σ 0) ≠ 0 := w050337.ne (σ 0)
  have hu1 : u (σ 1) ≠ 0 := w050337.ne (σ 1)
  have h1 : S.w579066 (u (σ 1) / (algebraMap K F w488808 * u (σ 3))) = 1 := by
    rw [map_div₀] at hg1 ⊢; rw [← hx.1]; exact hg1
  have e : u (σ 0) / (algebraMap K F w488808 * u (σ 3)) - 1 =
      -(u (σ 1) / (algebraMap K F w488808 * u (σ 3))) +
        ((u (σ 0) + u (σ 1)) / (algebraMap K F w488808 * u (σ 3)) - 1) := by
    field_simp; ring
  have hlt : S.w d ((u (σ 0) + u (σ 1)) / (algebraMap K F w488808 * u (σ 3)) - 1) <
      S.w d (-(u (σ 1) / (algebraMap K F w488808 * u (σ 3)))) := by
    refine w101069 S d ?_
    rw [Valuation.map_neg, h1]; exact hka
  have e2 : u (σ 1) / (algebraMap K F w488808 * u (σ 3)) =
      u (σ 1) / u (σ 3) * algebraMap K F w488808⁻¹ := by
    rw [map_inv₀]; field_simp
  have hn1 : S.w d (u (σ 1) / u (σ 3)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero hu1 hu3)
  have hn2 : S.w d (algebraMap K F w488808⁻¹) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (inv_ne_zero w827738))
  rw [e, Valuation.map_add_eq_of_lt_left _ hlt, Valuation.map_neg, e2, Valuation.map_mul,
    w295601 hn1 hn2, S.const, add_zero]

theorem w393744 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u) (S : v895175 2 K F D) (σ : Perm (Fin 4))
    (hx : w806043 K S.w579066 u σ) (d : S.Dir) :
    w875373 (S.w d (u (σ 0) / u (σ 2))) = w875373 (S.w d (u (σ 0) / u (σ 3))) := by
  obtain ⟨h2, h3, w254759⟩ := w104051 D u w050337 S.w579066 σ hx
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := w050337.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  have w570428 : u (σ 2) ≠ 0 := w050337.ne _
  have w074350 : u (σ 3) ≠ 0 := w050337.ne _
  have e : u (σ 2) / u (σ 3) = -1 + -((u (σ 0) + u (σ 1)) / u (σ 3)) := by
    field_simp
    linear_combination hs
  have w262220 : S.w579066 (-((u (σ 0) + u (σ 1)) / u (σ 3))) < S.w579066 (-1) := by
    rw [Valuation.map_neg, Valuation.map_neg, Valuation.map_one, map_div₀, w254759, h3]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 w074350) |>.trans_eq h3)).2 hx.2.1
  have hw : S.w d (u (σ 2) / u (σ 3)) = 1 := by
    rw [e, Valuation.map_add_eq_of_lt_left _ (w101069 S d w262220), Valuation.map_neg,
      Valuation.map_one]
  have e2 : u (σ 0) / u (σ 2) = u (σ 0) / u (σ 3) / (u (σ 2) / u (σ 3)) := by
    field_simp
  rw [e2, map_div₀, hw, div_one]

theorem w441909 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u) (S : v895175 2 K F D) (σ : Perm (Fin 4)) (w488808 : K)
    (hka : S.w579066 ((u (σ 0) + u (σ 1)) / (algebraMap K F w488808 * u (σ 3)) - 1) < 1) (d : S.Dir) :
    w875373 (S.w d (u (σ 0) / (algebraMap K F w488808 * u (σ 3)))) = w875373 (S.w d (u (σ 0) / u (σ 3))) := by
  have w827738 : w488808 ≠ 0 := by
    rintro rfl
    rw [(algebraMap K F).map_zero, zero_mul, div_zero, zero_sub, Valuation.map_neg,
      Valuation.map_one] at hka
    exact lt_irrefl _ hka
  have hk : algebraMap K F w488808 ≠ 0 := (_root_.map_ne_zero _).2 w827738
  by_cases h0 : u (σ 0) = 0
  · simp [h0]
  by_cases h3 : u (σ 3) = 0
  · simp [h3]
  have e : u (σ 0) / u (σ 3) = u (σ 0) / (algebraMap K F w488808 * u (σ 3)) * algebraMap K F w488808 := by
    field_simp
  rw [e, Valuation.map_mul, w295601, S.const d w488808, add_zero]
  · exact (Valuation.ne_zero_iff _).2 (div_ne_zero h0 (mul_ne_zero hk h3))
  · exact (Valuation.ne_zero_iff _).2 hk

theorem w492316 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) : w875373 (w (a / b)) = w875373 (w a) - w875373 (w b) := by
  have h := w295601 ((Valuation.ne_zero_iff w).2 (div_ne_zero ha hb))
    ((Valuation.ne_zero_iff w).2 hb)
  rw [← Valuation.map_mul, div_mul_cancel₀ _ hb] at h
  omega

theorem w205441 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (w050337 : w439130.w559789.w897359 D u) (σ : Perm (Fin 4)) :
    u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
  have h := w050337.eq
  rw [← Equiv.sum_comp σ] at h
  simpa [Fin.sum_univ_four] using h

theorem w089261 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (w050337 : w439130.w559789.w897359 D u) (σ : Perm (Fin 4)) : w439130.w559789.w897359 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans w050337.eq
  ne i := w050337.ne (σ i)
  off i j h := w050337.off (σ i) (σ j) (σ.injective.ne h)
  w727026 := by
    obtain ⟨i, j, h⟩ := w050337.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w203349 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    w439130.w559789.f670928 D w u ≤ w439130.w559789.f670928 D w (u ∘ σ) := by
  unfold w439130.w559789.f670928
  refine Finset.sup_le fun c _ => ?_
  have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
    (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
  simpa [w385867] using h

theorem w245798 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (S : v895175 2 K F D) (σ : Perm (Fin 4)) (q0 : F → F) (hf : w702175 S.w579066 S.δ0 q0)
    (hl : w135607 D S.w579066 S.δ0 q0 u) (hz : w439130.w559789.o153732 D S.w579066 (u ∘ σ) < w439130.w559789.f670928 D S.w579066 u)
    (w254759 : S.w579066 (u (σ 0)) ≤ S.w579066 (u (σ 1)))
    (hs : S.w579066 (u (σ 0) + u (σ 1)) = S.w579066 (u (σ 1))) :
    S.w579066 (u (σ 0) + u (σ 1)) < S.w579066 (u (σ 3)) := by
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have w564338 := w089261 w050337 σ
  have hR := (hG.1.2.1 K F D u w050337 S.w579066 S.δ0 q0 h2 S.w121116 hf).2.1 σ
  have w355694 : w135607 D S.w579066 S.δ0 q0 (u ∘ σ) := by
    intro τ E hE
    rw [hR]
    exact hl (σ * τ) E hE
  have hT := hG.1.2.2.2.2.2 K F D (u ∘ σ) w564338 S.w579066 S.δ0 q0 h2 S.w121116 hf w355694
    (lt_of_lt_of_le hz (w203349 D S.w579066 u σ))
  have w752278 : ¬ w623087 D S.w579066 (u ∘ σ) := fun h => by
    have h' := h.2.1
    simp only [Function.comp_apply] at h'
    rw [hs] at h'
    exact lt_irrefl _ h'
  have w890153 := (hT.2.1 w752278).1
  unfold w439130.w469703.v081207 at w890153
  simp only [Function.comp_apply, w388916] at w890153
  have hN : 0 < n746359 S.w579066 u := lt_of_lt_of_le ((Valuation.pos_iff _).2 (w050337.ne (σ 1)))
    (Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ _))
  rw [div_lt_one₀ hN] at w890153
  have hsum := w205441 w050337 σ
  have e2 : u (σ 2) = -(u (σ 0) + u (σ 1)) - u (σ 3) := by linear_combination hsum
  have w417024 : u (σ 2) + u (σ 3) = -(u (σ 0) + u (σ 1)) := by linear_combination hsum
  by_contra w112245
  push_neg at w112245
  have a3 : S.w579066 (u (σ 3)) ≤ S.w579066 (u (σ 1)) := hs ▸ w112245
  have a2 : S.w579066 (u (σ 2)) ≤ S.w579066 (u (σ 1)) := by
    rw [e2]
    exact Valuation.map_sub_le _ (by rw [Valuation.map_neg, hs]) a3
  have w264725 : ∀ j, S.w579066 (u (σ j)) ≤ S.w579066 (u (σ 1)) := by
    intro j
    fin_cases j
    · exact w254759
    · exact le_rfl
    · exact a2
    · exact a3
  have w729679 : n746359 S.w579066 u ≤ S.w579066 (u (σ 1)) := Finset.sup_le fun i _ => by
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact w264725 j
  rw [max_eq_right w254759, min_lt_iff] at w890153
  rcases w890153 with h | h
  · exact lt_irrefl _ (lt_of_lt_of_le h w729679)
  · have h' : S.w579066 (u (σ 2) + u (σ 3)) < S.w579066 (u (σ 1)) :=
      lt_of_le_of_lt (Valuation.map_add _ _ _) (lt_of_lt_of_le h w729679)
    rw [w417024, Valuation.map_neg, hs] at h'
    exact lt_irrefl _ h'

theorem w992597 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (S : v895175 2 K F D) (σ : Perm (Fin 4)) (q0 : F → F) (hf : w702175 S.w579066 S.δ0 q0)
    (hl : w135607 D S.w579066 S.δ0 q0 u) (hz : w439130.w559789.o153732 D S.w579066 (u ∘ σ) < w439130.w559789.f670928 D S.w579066 u)
    (h : S.w579066 (u (σ 0)) < S.w579066 (u (σ 1))) (d : S.Dir) :
    S.w d (u (σ 0)) < S.w d (u (σ 1)) ∧ S.w d (u (σ 0) + u (σ 1)) < S.w d (u (σ 3)) :=
  ⟨w101069 S d h, w101069 S d (w245798 hG K F D u w050337 S σ q0 hf hl hz h.le
    (Valuation.map_add_eq_of_lt_right _ h))⟩

theorem w108974 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (S : v895175 2 K F D) (σ : Perm (Fin 4)) (q0 : F → F) (hf : w702175 S.w579066 S.δ0 q0)
    (hl : w135607 D S.w579066 S.δ0 q0 u) (hz : w439130.w559789.o153732 D S.w579066 (u ∘ σ) < w439130.w559789.f670928 D S.w579066 u)
    (heq : S.w579066 (u (σ 0)) = S.w579066 (u (σ 1))) (e : S.Dir)
    (he : S.w e (u (σ 0)) < S.w e (u (σ 1))) : w806043 K S.w579066 u σ := by
  have h1 := w050337.ne (σ 1)
  have hg1 : S.w579066 (u (σ 0) / u (σ 1)) = 1 := by
    rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff _).2 h1)]
  have w112245 : S.w e (u (σ 0) / u (σ 1)) < 1 := by
    rw [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 h1)]
    exact he
  have hnc : ∀ c : K, ¬ S.w579066 (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
    intro c hc
    have w138999 : S.w579066 (algebraMap K F c) = 1 := by
      have h' := Valuation.map_eq_of_sub_lt S.w579066 (show S.w579066 (algebraMap K F c - u (σ 0) / u (σ 1)) <
        S.w579066 (u (σ 0) / u (σ 1)) by rw [Valuation.map_sub_swap, hg1]; exact hc)
      rw [h', hg1]
    have hc0 : algebraMap K F c ≠ 0 := fun z => by
      rw [z, Valuation.map_zero] at w138999
      exact zero_ne_one w138999
    have w682459 : S.w e (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
      have h' := w101069 S e (show S.w579066 (u (σ 0) / u (σ 1) - algebraMap K F c) < S.w579066 1 by
        rw [Valuation.map_one]; exact hc)
      rwa [Valuation.map_one] at h'
    have hlt : S.w e (algebraMap K F c) < 1 := by
      have h' : algebraMap K F c = u (σ 0) / u (σ 1) - (u (σ 0) / u (σ 1) - algebraMap K F c) := by
        ring
      rw [h']
      exact Valuation.map_sub_lt _ w112245 w682459
    have w313712 : S.w e (algebraMap K F c) = 1 :=
      w089301 ((Valuation.ne_zero_iff _).2 hc0) one_ne_zero
      (by rw [S.size, w138999]) (by rw [S.const, w291038])
    exact ne_of_lt hlt w313712
  have hsum : S.w579066 (u (σ 0) + u (σ 1)) = S.w579066 (u (σ 1)) := by
    have e1 : u (σ 0) + u (σ 1) = (u (σ 0) / u (σ 1) + 1) * u (σ 1) := by field_simp
    rw [e1, Valuation.map_mul]
    have h' : S.w579066 (u (σ 0) / u (σ 1) + 1) = 1 := by
      apply le_antisymm
      · exact Valuation.map_add_le _ hg1.le (by rw [Valuation.map_one])
      · by_contra hlt
        push_neg at hlt
        apply hnc (-1)
        simpa [sub_eq_add_neg] using hlt
    rw [h', one_mul]
  have hlt := w245798 hG K F D u w050337 S σ q0 hf hl hz heq.le hsum
  refine ⟨heq, ?_, hnc⟩
  rw [heq, ← hsum]
  exact lt_of_lt_of_le hlt (Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ _))

theorem w918408 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (w618899 : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w439130.w559789.v929462 u ⊆ B)
    (C : w280684 D B fun δ q => w606219 D δ q u) (hT : w020247 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, w439130.w559789.o153732 D (C.S x).w579066 (u ∘ σ) < w439130.w559789.f670928 D (C.S x).w579066 u)
    (w800715 : ∀ x, ∃ q0, w702175 (C.S x).w579066 (C.S x).δ0 q0 ∧ w135607 D (C.S x).w579066 (C.S x).δ0 q0 u)
    (x : C.V) (hx : w806043 K (C.S x).w579066 u σ) (d : (C.S x).Dir)
    (hpos : 0 < w875373 ((C.S x).w d (u (σ 0) / u (σ 3)))) :
    (C.S x).w d (u (σ 0)) < (C.S x).w d (u (σ 1)) ∧
      (C.S x).w d (u (σ 0) + u (σ 1)) < (C.S x).w d (u (σ 3)) := by
  obtain ⟨-, w492195, hbe⟩ := w104051 D u w050337 (C.S x).w579066 σ hx
  have w768197 := w464482 hG K F D u w050337 w618899 B hB C hT σ hz w800715 x hx d
  have h3 := w050337.ne (σ 3)
  have hs0 : u (σ 0) + u (σ 1) ≠ 0 := w050337.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  refine ⟨?_, w101069 (C.S x) d (by rw [hbe, w492195]; exact hx.2.1)⟩
  have hw0 : (C.S x).w579066 (u (σ 0) / u (σ 3)) = (C.S x).w579066 ((u (σ 0) + u (σ 1)) / u (σ 3)) := by
    rw [map_div₀, map_div₀, hbe]
  have hab : (C.S x).w d (u (σ 0) / u (σ 3)) < (C.S x).w d ((u (σ 0) + u (σ 1)) / u (σ 3)) := by
    rw [w589295 ((Valuation.ne_zero_iff _).2 (div_ne_zero (w050337.ne _) h3))
      ((Valuation.ne_zero_iff _).2 (div_ne_zero hs0 h3))]
    exact Or.inr ⟨by rw [(C.S x).size, (C.S x).size, hw0], by rw [w768197]; exact hpos⟩
  rw [map_div₀, map_div₀, div_lt_div_iff_of_pos_right ((Valuation.pos_iff _).2 h3)] at hab
  have e1 : (C.S x).w d (u (σ 1)) = (C.S x).w d (u (σ 0) + u (σ 1)) := by
    have h' := Valuation.map_sub_eq_of_lt_left _ hab
    rwa [add_sub_cancel_left] at h'
  rw [e1]
  exact hab

theorem w773233 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (B : Set F) (C : w280684 D B fun δ q => w606219 D δ q u) (σ : Perm (Fin 4))
    (hz : ∀ x, w439130.w559789.o153732 D (C.S x).w579066 (u ∘ σ) < w439130.w559789.f670928 D (C.S x).w579066 u)
    (w800715 : ∀ x, ∃ q0, w702175 (C.S x).w579066 (C.S x).δ0 q0 ∧ w135607 D (C.S x).w579066 (C.S x).δ0 q0 u)
    (x : C.V) (w159613 : ∀ y, w806043 K (C.S y).w579066 u σ → C.height x ≤ C.height y) (y z : C.V)
    (f : (C.S y).Dir) (e' : (C.S z).Dir) (hE : C.Edge ⟨y, f⟩ ⟨z, e'⟩)
    (hzy : C.height z < C.height y) (hyx : C.height y ≤ C.height x)
    (h1 : (C.S y).w f (u (σ 0)) < (C.S y).w f (u (σ 1))) :
    (C.S z).w579066 (u (σ 0)) < (C.S z).w579066 (u (σ 1)) := by
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ hE
  have ht := (t _ (w067933 D u w050337.ne (σ 1) (σ 0) ((C.S y).δ f) (C.q y f))).2.2
  have p0 := w050337.ne (σ 0)
  have w922698 : (C.S z).w e' (u (σ 0)) < (C.S z).w e' (u (σ 1)) := by
    by_contra hn
    push_neg at hn
    have h' : (C.S z).w e' (u (σ 1) / u (σ 0)) ≤ 1 := by
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 p0)]
      exact hn
    have h'' := ht.2 h'
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 p0)] at h''
    exact absurd h1 (not_lt.2 h'')
  rcases lt_trichotomy ((C.S z).w579066 (u (σ 0))) ((C.S z).w579066 (u (σ 1))) with h | h | h
  · exact h
  · exfalso
    obtain ⟨q0, hf, hl⟩ := w800715 z
    have hb := w108974 hG K F D u w050337 (C.S z) σ q0 hf hl (hz z) h e' w922698
    have := w159613 z hb
    omega
  · exact absurd w922698 (not_lt.2 (w101069 (C.S z) e' h).le)

theorem w084898 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u) (B : Set F) (hB : w439130.w559789.v929462 u ⊆ B)
    (C : w280684 D B fun δ q => w606219 D δ q u) (k : Fin 4 → ℕ) (w157548 : v445937 u C k) (σ : Perm (Fin 4))
    (y : C.V) (f : (C.S y).Dir) (h1 : (C.S y).w f (u (σ 0)) < (C.S y).w f (u (σ 1)))
    (h2 : (C.S y).w f (u (σ 0) + u (σ 1)) < (C.S y).w f (u (σ 3)))
    (w890221 : ¬ ∃ e', C.Edge ⟨y, f⟩ e') :
    (k (σ 0) : ℤ) ∣ w875373 ((C.S y).w f (u (σ 0) / u (σ 3))) := by
  rw [w492316 _ (w050337.ne _) (w050337.ne _)]
  rcases (C.kinds y f).resolve_left w890221 with hF | hE
  · obtain ⟨R, hR, hR'⟩ := hF
    have h0 : ∀ i, w875373 ((C.S y).w f (u i)) = 0 := by
      intro i
      have hm : u i ∈ B := hB (Or.inl ⟨i, rfl⟩)
      have a := (hR' _ (hR _ hm).1).2.2.2
      have b := (hR' _ (hR _ hm).2).2.2.2
      have c := w295601 ((Valuation.ne_zero_iff ((C.S y).w f)).2 (w050337.ne i))
        ((Valuation.ne_zero_iff ((C.S y).w f)).2 (inv_ne_zero (w050337.ne i)))
      rw [← Valuation.map_mul, mul_inv_cancel₀ (w050337.ne i), Valuation.map_one, w291038] at c
      omega
    rw [h0, h0]
    simp
  · have hd := w157548 y f hE (σ 0)
    have e1 : (C.S y).w f (u (σ 0) + u (σ 1)) = (C.S y).w f (u (σ 1)) :=
      Valuation.map_add_eq_of_lt_right _ h1
    have a1 : (C.S y).w f (u (σ 1)) < (C.S y).w f (u (σ 3)) := lt_of_eq_of_lt e1.symm h2
    have a2 : (C.S y).w f (u (σ 2)) ≤ (C.S y).w f (u (σ 3)) := by
      rw [show u (σ 2) = -(u (σ 0) + u (σ 1)) - u (σ 3) by
        linear_combination w205441 w050337 σ]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h2.le) le_rfl
    have w264725 : ∀ j, (C.S y).w f (u (σ j)) ≤ (C.S y).w f (u (σ 3)) := by
      intro j
      fin_cases j
      · exact (h1.trans a1).le
      · exact a1.le
      · exact a2
      · exact le_rfl
    have hN : n746359 ((C.S y).w f) u = (C.S y).w f (u (σ 3)) := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_)
        (Finset.le_sup (f := fun i => (C.S y).w f (u i)) (Finset.mem_univ _))
      obtain ⟨j, rfl⟩ := σ.surjective i
      exact w264725 j
    unfold w439130.w559789.v121985 at hd
    rw [hN] at hd
    exact hd

theorem w066008 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (w618899 : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w439130.w559789.v929462 u ⊆ B)
    (C : w280684 D B fun δ q => w606219 D δ q u) (hT : w020247 u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (w157548 : v445937 u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, w439130.w559789.o153732 D (C.S x).w579066 (u ∘ σ) < w439130.w559789.f670928 D (C.S x).w579066 u)
    (w800715 : ∀ x, ∃ q0, w702175 (C.S x).w579066 (C.S x).δ0 q0 ∧ w135607 D (C.S x).w579066 (C.S x).δ0 q0 u)
    (x : C.V) (hx : w806043 K (C.S x).w579066 u σ)
    (w159613 : ∀ y, w806043 K (C.S y).w579066 u σ → C.height x ≤ C.height y) (w488808 : K)
    (hka : (C.S x).w579066 ((u (σ 0) + u (σ 1)) / (algebraMap K F w488808 * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.w336717 x)
    (hpos : 0 < w875373 ((C.S x).w d (u (σ 0) / u (σ 3)))) (e : Σ y, (C.S y).Dir) (he : w098372 C x d e)
    (w890221 : ¬ ∃ e', C.Edge e e') :
    (k (σ 0) : ℤ) ∣ w875373 ((C.S e.1).w e.2 (u (σ 0) / u (σ 3))) := by
  have key : ∀ e, w098372 C x d e → ((C.S e.1).w e.2 (u (σ 0)) < (C.S e.1).w e.2 (u (σ 1)) ∧
      (C.S e.1).w e.2 (u (σ 0) + u (σ 1)) < (C.S e.1).w e.2 (u (σ 3))) ∧
      C.height e.1 ≤ C.height x := by
    intro e he
    induction he with
    | refl =>
      exact ⟨w918408 hG K F D u w050337 w618899 B hB C hT σ hz w800715 x hx d hpos, le_rfl⟩
    | @tail b c _ hr ih =>
      obtain ⟨⟨z, e'⟩, hE, hlt, hc⟩ := hr
      obtain ⟨y, f⟩ := b
      obtain ⟨z', g⟩ := c
      obtain rfl : z = z' := hc.symm
      obtain ⟨⟨h1, -⟩, hyx⟩ := ih
      have w573381 := w773233 hG K F D u w050337 B C σ hz w800715 x w159613 y z f e' hE hlt hyx h1
      obtain ⟨q0, hf, hl⟩ := w800715 z
      exact ⟨w992597 hG K F D u w050337 (C.S z) σ q0 hf hl (hz z) w573381 g,
        (lt_of_lt_of_le hlt hyx).le⟩
  obtain ⟨⟨h1, h2⟩, -⟩ := key e he
  obtain ⟨y, f⟩ := e
  exact w084898 D u w050337 B hB C k w157548 σ y f h1 h2 w890221

theorem w007311 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : v407895 D g⁻¹ = -v407895 D g := by
  unfold v407895
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem w353898 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div],
    w007311 D _ (div_ne_zero (hu i) (hu j)),
    show u j * u i * (-v407895 D (u i / u j)) ^ 7 = -(u i * u j * v407895 D (u i / u j) ^ 7) by ring,
    Valuation.map_neg]

theorem w299186 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) :
    w439130.w559789.o153732 D w (u ∘ ((σ * swap 0 1 : Perm (Fin 4)) : Fin 4 → Fin 4)) =
      w439130.w559789.o153732 D w (u ∘ σ) := by
  unfold w439130.w559789.o153732
  rw [w385867, w385867, w385867, w385867]
  have h0 : (swap (0 : Fin 4) 1) 0 = 1 := by decide
  have h1 : (swap (0 : Fin 4) 1) 1 = 0 := by decide
  have h2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
  have h3 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
  simp only [Perm.coe_mul, Function.comp_apply, h0, h1, h2, h3]
  rw [w353898 D w u hu (σ 1) (σ 0)]

theorem w706176 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (hx : w806043 K w u σ) :
    w806043 K w u (σ * swap 0 1) := by
  obtain ⟨h1, h2, h3⟩ := hx
  have e0 : (σ * swap 0 1 : Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
  have e1 : (σ * swap 0 1 : Perm (Fin 4)) 1 = σ 0 := by simp [Perm.mul_apply]
  refine ⟨by rw [e0, e1, h1], by rw [e0, ← h1]; exact h2, fun c hc => ?_⟩
  rw [e0, e1] at hc
  have n1 : u (σ 1) ≠ 0 := fun z => h3 0 (by simp [z])
  have n0 : u (σ 0) ≠ 0 := fun z => h3 0 (by simp [z])
  have hr : w (u (σ 0) / u (σ 1)) = 1 := by
    rw [map_div₀, h1, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have hr' : w (u (σ 1) / u (σ 0)) = 1 := by
    rw [map_div₀, h1, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have w351557 : w (algebraMap K F c) = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := u (σ 1) / u (σ 0)) (by
      rw [Valuation.map_sub_swap, hr']; exact hc), hr']
  have ac : algebraMap K F c ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at w351557; exact zero_ne_one w351557
  apply h3 c⁻¹
  have key : u (σ 0) / u (σ 1) - algebraMap K F c⁻¹ =
      -(u (σ 0) / u (σ 1) * (algebraMap K F c)⁻¹ *
        (u (σ 1) / u (σ 0) - algebraMap K F c)) := by
    rw [map_inv₀]; field_simp; ring
  rw [key, Valuation.map_neg, map_mul, map_mul, hr, map_inv₀, w351557]
  simpa using hc

theorem w674761 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (w618899 : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w439130.w559789.v929462 u ⊆ B)
    (C : w280684 D B fun δ q => w606219 D δ q u) (hT : w020247 u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (w157548 : v445937 u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, w439130.w559789.o153732 D (C.S x).w579066 (u ∘ σ) < w439130.w559789.f670928 D (C.S x).w579066 u)
    (w800715 : ∀ x, ∃ q0, w702175 (C.S x).w579066 (C.S x).δ0 q0 ∧ w135607 D (C.S x).w579066 (C.S x).δ0 q0 u)
    (x : C.V) (hx : w806043 K (C.S x).w579066 u σ)
    (w159613 : ∀ y, w806043 K (C.S y).w579066 u σ → C.height x ≤ C.height y) (w488808 : K)
    (hka : (C.S x).w579066 ((u (σ 0) + u (σ 1)) / (algebraMap K F w488808 * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.w336717 x)
    (hpos : 0 < w875373 ((C.S x).w d (u (σ 1) / u (σ 3)))) (e : Σ y, (C.S y).Dir) (he : w098372 C x d e)
    (w890221 : ¬ ∃ e', C.Edge e e') :
    (k (σ 1) : ℤ) ∣ w875373 ((C.S e.1).w e.2 (u (σ 1) / u (σ 3))) := by
  have hu : ∀ i, u i ≠ 0 := w050337.ne
  have e0 : (σ * swap 0 1 : Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
  have e1 : (σ * swap 0 1 : Perm (Fin 4)) 1 = σ 0 := by simp [Perm.mul_apply]
  have w694113 : (σ * swap 0 1 : Perm (Fin 4)) 3 = σ 3 := by
    simp only [Perm.mul_apply]; rw [show (swap (0 : Fin 4) 1) 3 = 3 by decide]
  have h := w066008 hG K F D u w050337 w618899 B hB C hT k hodd w157548 (σ * swap 0 1)
    (fun y => by rw [w299186 D _ u hu σ]; exact hz y) w800715 x
    (w706176 _ u σ hx)
    (fun y hy => w159613 y (by
      have := w706176 _ u _ hy
      rwa [mul_assoc, swap_mul_self, mul_one] at this)) w488808
    (by rw [e0, e1, w694113, add_comm]; exact hka) d hd (by rw [e0, w694113]; exact hpos) e he w890221
  rw [e0, w694113] at h
  exact h

theorem w159499 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) : w875373 (w (a / b)) = w875373 (w a) - w875373 (w b) := by
  have hab : w (a / b) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero ha hb)
  have hb' : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have h := w295601 hab hb'
  rw [← Valuation.map_mul, div_mul_cancel₀ a hb] at h
  omega

theorem w642747 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u) (S : v895175 2 K F D)
    (σ : Perm (Fin 4)) (hx : w806043 K S.w579066 u σ) (d : S.Dir)
    (hb : w875373 (S.w d ((u (σ 0) + u (σ 1)) / u (σ 3))) = 0)
    (hneg : w875373 (S.w d (u (σ 0) / u (σ 3))) < 0) : S.w d (u (σ 0)) = S.w d (u (σ 1)) := by
  obtain ⟨-, -, hbe⟩ := w104051 D u w050337 S.w579066 σ hx
  have h0 := w050337.ne (σ 0)
  have h3 := w050337.ne (σ 3)
  have hs := w050337.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  have hr0 : (u (σ 0) + u (σ 1)) / u (σ 0) ≠ 0 := div_ne_zero hs h0
  have hlg : w553964 (S.w d ((u (σ 0) + u (σ 1)) / u (σ 0))) = 0 := by
    rw [S.size, map_div₀, hbe, div_self ((Valuation.ne_zero_iff _).2 h0), w094607]
  have w088828 : 0 < w875373 (S.w d ((u (σ 0) + u (σ 1)) / u (σ 0))) := by
    have e : (u (σ 0) + u (σ 1)) / u (σ 0) =
        ((u (σ 0) + u (σ 1)) / u (σ 3)) / (u (σ 0) / u (σ 3)) := by
      field_simp
    rw [e, w159499 _ (div_ne_zero hs h3) (div_ne_zero h0 h3), hb]
    omega
  have hlt : S.w d ((u (σ 0) + u (σ 1)) / u (σ 0)) < 1 := by
    rw [w589295 ((Valuation.ne_zero_iff _).2 hr0) one_ne_zero, w094607, w291038]
    exact .inr ⟨hlg, w088828⟩
  have e1 : u (σ 1) / u (σ 0) = -(1 + -((u (σ 0) + u (σ 1)) / u (σ 0))) := by
    field_simp; ring
  have hw : S.w d (u (σ 1) / u (σ 0)) = 1 := by
    rw [e1, Valuation.map_neg]
    exact Valuation.map_one_add_of_lt _ (by rw [Valuation.map_neg]; exact hlt)
  rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 h0)] at hw
  exact hw.symm

theorem w777315 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : S.w579066 a = S.w579066 b) (c : K) (hc : S.w579066 (a / b - algebraMap K F c) < 1) (d : S.Dir) :
    S.w d a = S.w d b := by
  have hwb : S.w579066 b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  have h1 : S.w579066 (a / b) = 1 := by rw [map_div₀, hab, div_self hwb]
  have w351557 : S.w579066 (algebraMap K F c) = 1 := by
    have hsub : S.w579066 (algebraMap K F c - a / b) < S.w579066 (a / b) := by
      rw [h1, ← Valuation.map_neg, neg_sub]; exact hc
    rw [Valuation.map_eq_of_sub_lt _ hsub, h1]
  have hc0 : algebraMap K F c ≠ 0 := fun z => by
    rw [z, Valuation.map_zero] at w351557; exact zero_ne_one w351557
  have hcd : S.w d (algebraMap K F c) = 1 := by
    refine w089301 ((Valuation.ne_zero_iff _).2 hc0) one_ne_zero ?_ ?_
    · rw [S.size, w351557]
    · rw [S.const, w291038]
  have hlt : S.w d (a / b - algebraMap K F c) < 1 := by
    have := w101069 S d (show S.w579066 (a / b - algebraMap K F c) < S.w579066 1 by rwa [Valuation.map_one])
    rwa [Valuation.map_one] at this
  have hq : S.w d (a / b) = 1 := by
    have hsub : S.w d (a / b - algebraMap K F c) < S.w d (algebraMap K F c) := by
      rw [hcd]; exact hlt
    have := Valuation.map_eq_of_sub_lt _ hsub
    rwa [hcd] at this
  rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hb)] at hq
  exact hq

theorem w846935 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    w439130.w559789.f670928 D w (u ∘ π) = w439130.w559789.f670928 D w u := by
  unfold w439130.w559789.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w768261.w385867]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [w768261.w385867] using h

theorem w128870 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (S : v895175 2 K F D) (σ : Perm (Fin 4))
    (hz : w439130.w559789.o153732 D S.w579066 (u ∘ σ) < w439130.w559789.f670928 D S.w579066 u) (q0 : F → F)
    (hfr : w702175 S.w579066 S.δ0 q0) (w800715 : w135607 D S.w579066 S.δ0 q0 u) (hnb : ¬ w806043 K S.w579066 u σ)
    (heq : S.w579066 (u (σ 0)) = S.w579066 (u (σ 1))) :
    ∃ c : K, S.w579066 (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
  by_contra hno
  have hnc : ∀ c : K, ¬ S.w579066 (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := fun c h => hno ⟨c, h⟩
  have hu := w050337.ne
  have hle : ∀ i, S.w579066 (u i) ≤ n746359 S.w579066 u := fun i =>
    Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ i)
  have h0 : S.w579066 (u (σ 0)) = n746359 S.w579066 u :=
    le_antisymm (hle _) (not_lt.1 fun h => hnb ⟨heq, h, hnc⟩)
  have w036682 : ¬ S.w579066 (u (σ 0) + u (σ 1)) < S.w579066 (u (σ 1)) := fun h => by
    apply hnc (-1)
    have e : u (σ 0) / u (σ 1) - algebraMap K F (-1) = (u (σ 0) + u (σ 1)) / u (σ 1) := by
      rw [map_neg (algebraMap K F), map_one (algebraMap K F)]; have := hu (σ 1); field_simp; ring
    rw [e, map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hu _)))).2 h
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := w050337.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  by_cases hA : max (S.w579066 (u (σ 2))) (S.w579066 (u (σ 3))) < n746359 S.w579066 u
  · apply w036682
    have e : u (σ 0) + u (σ 1) = -(u (σ 2) + u (σ 3)) := by linear_combination hs
    rw [e, Valuation.map_neg, ← heq, h0]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) hA
  · have hB' : max (S.w579066 (u (σ 2))) (S.w579066 (u (σ 3))) = n746359 S.w579066 u :=
      le_antisymm (max_le (hle _) (hle _)) (not_lt.1 hA)
    have w595136 : n746359 S.w579066 u ≠ 0 := by
      rw [← h0]; exact (Valuation.ne_zero_iff _).2 (hu _)
    have w890153 : v081207 S.w579066 (u ∘ σ) = 1 := by
      unfold v081207
      rw [w768261.w388916]
      simp only [Function.comp_apply]
      rw [hB', ← heq, max_self, h0, min_self, div_self w595136]
    have w022594 : w439130.w559789.w897359 D (u ∘ σ) :=
      { eq := (Equiv.sum_comp σ u).trans w050337.eq
        ne := fun _ => w050337.ne _
        off := fun _ _ h => w050337.off _ _ (σ.injective.ne h)
        w727026 := have ⟨i, j, h⟩ := w050337.w727026; ⟨σ.symm i, σ.symm j, by simpa using h⟩ }
    have w387345 : S.w579066 2 < 1 := by simpa using S.small
    have w181890 := (hG.1.2.1 K F D u w050337 S.w579066 S.δ0 q0 w387345 S.w121116 hfr).2.1 σ
    have w531281 : w135607 D S.w579066 S.δ0 q0 (u ∘ σ) := by
      intro σ' E hE
      rw [w181890]
      exact w800715 (σ * σ') E hE
    have w305231 : w439130.w559789.o153732 D S.w579066 (u ∘ σ) < w439130.w559789.f670928 D S.w579066 (u ∘ σ) := by
      rw [w846935]; exact hz
    obtain ⟨-, hnN, hN⟩ := hG.1.2.2.2.2.2 K F D (u ∘ σ) w022594 S.w579066 S.δ0 q0 w387345 S.w121116 hfr w531281 w305231
    by_cases hn : w623087 D S.w579066 (u ∘ σ)
    · exact w036682 hn.2.1
    · have := (hnN hn).1
      rw [w890153] at this
      exact lt_irrefl _ this

theorem w858947 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : w875373 (γ ^ n) = n * w875373 γ := by
  induction n with
  | zero => simp [w291038]
  | succ n ih => rw [pow_succ, w295601 (pow_ne_zero _ h) h, ih]; push_cast; ring

namespace w573090

theorem w216105 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u) (B : Set F)
    (C : w280684 D B fun δ q => w606219 D δ q u) (hT : w020247 u C ∅)
    (w800715 : ∀ x, ∃ q0, w702175 (C.S x).w579066 (C.S x).δ0 q0 ∧ w135607 D (C.S x).w579066 (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir) :
    w439130.w559789.w492462 D ((C.S y).w d) ((C.S y).δ d) u = w439130.w559789.w492462 D (C.S y).w579066 (C.S y).δ0 u := by
  have h2 : (C.S y).w d 2 < 1 := by
    have h := w101069 (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have w739633 : (C.S y).w579066 2 < 1 := by simpa using (C.S y).small
  obtain ⟨q0, w998595, -⟩ := w800715 y
  have w143865 := (hG.1.2.1 K F D u w050337 _ _ _ w739633 (C.S y).w121116 w998595).1
  have hnd := (hG.1.2.1 K F D u w050337 _ _ _ h2 ((C.S y).ap d) (C.frob y d)).1
  obtain ⟨t, ht, -⟩ := C.w928708 y
  have hlg := hG.1.2.2.1 K F D u w050337 (C.S y) q0 (C.q y) ⟨t, ht⟩ w998595 (C.frob y) d
  obtain ⟨g, -, hg, -⟩ := (hG.2.2.2.2.2.2.2.2.2 K F D u w050337 (C.S y).w579066 (C.S y).w579066
    (C.S y).δ0 q0).1 (fun _ _ => Iff.rfl)
  have w947021 : w875373 (w439130.w559789.w492462 D ((C.S y).w d) ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  refine w089301 hnd w143865 hlg ?_
  rw [w947021, hg, (C.S y).w342915]

theorem w296999 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    {E E' : F} (h : w E ≤ w E') : v885041 w v E ≤ v885041 w v E' := by
  unfold v885041
  refine pow_le_pow_left' ?_ 7
  simp only [map_div₀, map_mul, map_pow, div_eq_mul_inv]
  exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) le_rfl

theorem w251628 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    {π π' : Perm (Fin 4)} (h : π 0 = π' 0) (E : F) : v885041 w (u ∘ π) E = v885041 w (u ∘ π') E := by
  have hp : ∀ ρ : Perm (Fin 4), ∏ i, (u ∘ ρ) i = ∏ i, u i := fun ρ => Equiv.prod_comp ρ u
  unfold v885041
  rw [hp π, hp π', Function.comp_apply, Function.comp_apply, h]

theorem w518486 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u) (B : Set F)
    (C : w280684 D B fun δ q => w606219 D δ q u) (hT : w020247 u C ∅)
    (w800715 : ∀ x, ∃ q0, w702175 (C.S x).w579066 (C.S x).δ0 q0 ∧ w135607 D (C.S x).w579066 (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir) :
    w135607 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u := by
  intro σ E hE
  have h2 : (C.S y).w d 2 < 1 := by
    have h := w101069 (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  obtain ⟨w941112, w729358, -⟩ := hG.1.2.1 K F D u w050337 _ _ _ h2 hap hfr
  have hA := w216105 hG K F D u w050337 B C hT w800715 y d
  obtain ⟨Y, -, hY, w297935⟩ := ((hT.2 y).2 (σ 0) d).2 (Set.notMem_empty _)
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      w293445 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
  unfold w733006 at hY
  rw [dif_pos hex] at hY
  have hc := hex.choose_spec
  generalize hex.choose = ch at hY hc
  have w467482 : w439130.w559789.w897359 D (u ∘ ch.1) :=
    { eq := (Equiv.sum_comp ch.1 u).trans w050337.eq
      ne := fun _ => w050337.ne _
      off := fun _ _ h => w050337.off _ _ (ch.1.injective.ne h)
      w727026 := have ⟨i, j, h⟩ := w050337.w727026
        ⟨ch.1.symm i, ch.1.symm j, by simpa using h⟩ }
  have w188591 := (hG.1.2.2.2.1 K F D (u ∘ ch.1) w467482 _ _ _ h2 hap hfr).2 _ hc.2
  have hdiff := w188591.2 (ch.1⁻¹ * σ) E
    (by rw [Perm.mul_apply, ← hc.1]; simp)
    (by
      have e : (u ∘ ch.1) ∘ (ch.1⁻¹ * σ) = u ∘ σ := by
        funext i; simp [Perm.mul_apply]
      rw [e]; exact hE)
  rw [w729358] at hdiff
  rw [w251628 _ u hc.1] at hY hdiff
  have w105981 : (C.S y).w d E ≤ max ((C.S y).w d ch.2) ((C.S y).w d (ch.2 - E)) := by
    have := Valuation.map_sub ((C.S y).w d) ch.2 (ch.2 - E)
    rwa [sub_sub_cancel] at this
  have w221876 : (0 : Γ) < w439130.w559789.w492462 D ((C.S y).w d) ((C.S y).δ d) u := zero_lt_iff.2 w941112
  have w387345 : (C.S y).w d 2 ^ 49 * w439130.w559789.w492462 D ((C.S y).w d) ((C.S y).δ d) u <
      w439130.w559789.w492462 D ((C.S y).w d) ((C.S y).δ d) u :=
    mul_lt_of_lt_one_left w221876 (pow_lt_one' h2 (by norm_num))
  rcases le_total ((C.S y).w d ch.2) ((C.S y).w d (ch.2 - E)) with hm | hm
  · rw [max_eq_right hm] at w105981
    exact lt_of_le_of_lt (w296999 _ _ w105981) (lt_of_le_of_lt hdiff w387345)
  · rw [max_eq_left hm] at w105981
    exact lt_of_le_of_lt (w296999 _ _ w105981) (lt_of_le_of_lt hY (hA ▸ w297935))

theorem w392574 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : u 0 ≠ 0) (i j k l : Fin 4) :
    w439130.w559789.pp D w u i j < w439130.w559789.pp D w u k l ↔
      w (u i * u j * v407895 D (u i / u j) ^ 7) < w (u k * u l * v407895 D (u k / u l) ^ 7) := by
  have h0 : 0 < n746359 w u := lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
  unfold w439130.w559789.pp
  exact div_lt_div_iff_of_pos_right (pow_pos h0 2)

theorem w394444 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : u 0 ≠ 0) (S : v895175 2 K F D) (i j : Fin 4)
    (h : w439130.w559789.pp D S.w579066 u i j < w439130.w559789.f670928 D S.w579066 u) (d : S.Dir) :
    w439130.w559789.pp D (S.w d) u i j < w439130.w559789.f670928 D (S.w d) u := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c : Fin 4 × Fin 4 => w439130.w559789.pp D S.w579066 u c.1 c.2
  have h1 : w439130.w559789.pp D S.w579066 u i j < w439130.w559789.pp D S.w579066 u c.1 c.2 := by
    rw [← hc]; exact h
  rw [w392574 D _ u hu] at h1
  have h2 := (w392574 D (S.w d) u hu i j c.1 c.2).2 (w101069 S d h1)
  exact lt_of_lt_of_le h2
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem w804292 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u) (S : v895175 2 K F D)
    (σ : Perm (Fin 4)) (hz : w439130.w559789.o153732 D S.w579066 (u ∘ σ) < w439130.w559789.f670928 D S.w579066 u) (d : S.Dir) :
    w439130.w559789.o153732 D (S.w d) (u ∘ σ) < w439130.w559789.f670928 D (S.w d) u := by
  have hu := w050337.ne 0
  have key : ∀ w : Valuation F Γ, w439130.w559789.o153732 D w (u ∘ σ) =
      max (w439130.w559789.pp D w u (σ 0) (σ 1)) (w439130.w559789.pp D w u (σ 2) (σ 3)) := fun w => by
    unfold w439130.w559789.o153732; rw [w385867, w385867]
  rw [key] at hz ⊢
  exact max_lt (w394444 D u hu S _ _ (lt_of_le_of_lt (le_max_left _ _) hz) d)
    (w394444 D u hu S _ _ (lt_of_le_of_lt (le_max_right _ _) hz) d)

theorem w702888 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u) (B : Set F)
    (C : w280684 D B fun δ q => w606219 D δ q u) (σ : Perm (Fin 4)) (y : C.V) (d : (C.S y).Dir)
    (hE : w910758 (C.S y) (C.q y d) (w606219 D ((C.S y).δ d) (C.q y d) u) d) :
    0 ≤ w875373 (v081207 ((C.S y).w d) (u ∘ σ)) := by
  have hu : ∀ i, u i ≠ 0 := w050337.ne
  obtain ⟨v, w573381, -, -, -, w144707⟩ := hE
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    (fun i => (C.S y).w d ((u ∘ σ) i))
  have hk : ∃ k, min (max ((C.S y).w d ((u ∘ σ) 0)) ((C.S y).w d ((u ∘ σ) 1)))
      (max ((C.S y).w d ((u ∘ σ) 2)) ((C.S y).w d ((u ∘ σ) 3))) = (C.S y).w d ((u ∘ σ) k) := by
    rcases min_choice (max ((C.S y).w d ((u ∘ σ) 0)) ((C.S y).w d ((u ∘ σ) 1)))
      (max ((C.S y).w d ((u ∘ σ) 2)) ((C.S y).w d ((u ∘ σ) 3))) with h | h <;> rw [h]
    · rcases max_choice ((C.S y).w d ((u ∘ σ) 0)) ((C.S y).w d ((u ∘ σ) 1)) with h' | h' <;>
        rw [h'] <;> exact ⟨_, rfl⟩
    · rcases max_choice ((C.S y).w d ((u ∘ σ) 2)) ((C.S y).w d ((u ∘ σ) 3)) with h' | h' <;>
        rw [h'] <;> exact ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := hk
  have w890153 : v081207 ((C.S y).w d) (u ∘ σ) = (C.S y).w d (u (σ k) / u (σ m)) := by
    unfold v081207 n746359
    rw [hk, hm, Valuation.map_div]
    rfl
  have hmem := w348434.w067933 D u hu (σ k) (σ m) ((C.S y).δ d) (C.q y d)
  obtain ⟨w088828, hle⟩ := w144707 _ hmem
  have hw1 : (C.S y).w d (u (σ k) / u (σ m)) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hu _)))]
    have h := Finset.le_sup (f := fun i => (C.S y).w d ((u ∘ σ) i)) (Finset.mem_univ k)
    rw [hm] at h
    simpa using h
  have hv1 := hle hw1
  have w713276 : v (u (σ k) / u (σ m)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hu _) (hu _))
  rw [w348434.w159508 w713276 one_ne_zero, w573381.1, w348434.w094607,
    w348434.w291038] at hv1
  rw [w890153, w088828]
  rcases hv1 with h | ⟨-, h⟩
  · exact absurd h (lt_irrefl _)
  · exact h

theorem w505028 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (i j : Fin 4) (δ q : F → F) :
    v407895 D (u i / u j) ∈ w606219 D δ q u := by
  unfold w606219
  refine w439672 (by norm_num) (List.mem_append_left _ ?_)
  unfold w083519
  refine List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))

theorem w622226 (w354858 w476852 e : ℤ) (hi : w354858 = 0 ∨ 7 ≤ w354858) (hj : w476852 = 0 ∨ 7 ≤ w476852)
    (h0 : w354858 = w476852 → 0 ≤ e) (h1 : -1 ≤ e) : 0 ≤ w354858 + w476852 + 7 * e := by
  by_cases h : w354858 = w476852
  · have := h0 h
    omega
  · omega

theorem w805966 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (w618899 : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F)
    (C : w280684 D B fun δ q => w606219 D δ q u) (y : C.V) (d : (C.S y).Dir)
    (hE : w910758 (C.S y) (C.q y d) (w606219 D ((C.S y).δ d) (C.q y d) u) d) :
    0 ≤ w875373 (w439130.w559789.f670928 D ((C.S y).w d) u) := by
  obtain ⟨v, hP, ht, w197245, -, w144707⟩ := hE
  set w := (C.S y).w d with hw
  have hu := w050337.ne
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  unfold w439130.w559789.f670928
  rw [hc]
  obtain ⟨i, j⟩ := c
  dsimp only
  by_cases h0 : pp D w u i j = 0
  · rw [h0]; simp [w875373]
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun k => w (u k)
  have hnA : n746359 w u = w (u m) := hm
  have hom : v407895 D (u i / u j) ≠ 0 := by
    intro h
    apply h0
    simp [pp, h]
  have w554065 : w (u m) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu m)
  have hX : u i * u j * v407895 D (u i / u j) ^ 7 =
      (u i / u m) * (u j / u m) * v407895 D (u i / u j) ^ 7 * u m ^ 2 := by
    field_simp [hu m]
  have hpp : pp D w u i j = w ((u i / u m) * (u j / u m) * v407895 D (u i / u j) ^ 7) := by
    unfold pp
    rw [hnA, hX, Valuation.map_mul (v := w) _ (u m ^ 2), Valuation.map_pow (v := w) (u m),
      mul_div_cancel_right₀ _ (pow_ne_zero _ w554065)]
  have w713276 : ∀ a b : F, a ≠ 0 → b ≠ 0 → w a ≠ 0 ∧ w b ≠ 0 := fun a b ha hb =>
    ⟨(Valuation.ne_zero_iff _).2 ha, (Valuation.ne_zero_iff _).2 hb⟩
  have w588651 := div_ne_zero (hu i) (hu m)
  have hjm := div_ne_zero (hu j) (hu m)
  rw [hpp, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
    w295601 (mul_ne_zero (w713276 _ _ w588651 hjm).1 (w713276 _ _ w588651 hjm).2)
      (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hom)),
    w295601 (w713276 _ _ w588651 hjm).1 (w713276 _ _ w588651 hjm).2,
    w858947 ((Valuation.ne_zero_iff _).2 hom)]
  have hT := fun a b => w067933 D u hu a b ((C.S y).δ d) (C.q y d)
  rw [(w144707 _ (hT i m)).1, (w144707 _ (hT j m)).1,
    (w144707 _ (w505028 D u i j _ _)).1]
  have w213830 : ∀ k, v (u k) ≤ v (u m) := by
    intro k
    have h1 : w (u k / u m) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 w554065), ← hnA]
      exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ k)
    have h2 := (w144707 _ (hT k m)).2 h1
    have e : u k = u k / u m * u m := by field_simp [hu m]
    rw [e, Valuation.map_mul]
    exact mul_le_of_le_one_left' h2
  have w057364 : n746359 v u = v (u m) := le_antisymm (Finset.sup_le fun k _ => w213830 k)
    (Finset.le_sup (f := fun k => v (u k)) (Finset.mem_univ m))
  have w472461 : ∀ k, w875373 (v (u k / u m)) = v121985 v u k := by
    intro k
    unfold v121985
    rw [w057364, w159499 v (hu k) (hu m)]
  rw [w472461 i, w472461 j]
  have hg := div_ne_zero (hu i) (hu j)
  have w105040 : D (u i / u j) ≠ 0 := by
    intro h; apply hom; simp [v407895, h]
  obtain ⟨w579870, w110546⟩ := w197245 _ w105040
  have w011612 : w875373 (v (v407895 D (u i / u j))) = w875373 (v (D (u i / u j))) - w875373 (v (u i / u j)) := by
    unfold v407895
    exact w159499 v w105040 hg
  have w247319 : w875373 (v (u i / u j)) = v121985 v u i - v121985 v u j := by
    rw [← w472461 i, ← w472461 j, w159499 v (hu i) (hu j),
      w159499 v (hu i) (hu m), w159499 v (hu j) (hu m)]
    ring
  have key := w622226 (v121985 v u i) (v121985 v u j) (w875373 (v (v407895 D (u i / u j))))
    (w618899 v hP ht i) (w618899 v hP ht j)
    (fun e => by rw [w011612]; have := w579870 (by rw [w247319, e, sub_self]); omega)
    (by rw [w011612]; omega)
  push_cast
  linarith

def w872155 : Fin 8 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 2, 3],
  ![0, 1, 3, 2], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 0, 1], ![2, 3, 1, 0], ![3, 2, 1, 0]]

theorem w581287 : ∀ σ : Perm (Fin 4), ∃ i : Fin 3, ∃ n : Fin 8,
    ∀ k, Equiv.swap (1 : Fin 4) i.succ k = σ (w872155 n k) := by
  decide

theorem w527406 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : v407895 D g⁻¹ = -v407895 D g := by
  have h := D.leibniz g g⁻¹
  rw [mul_inv_cancel₀ hg, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  show D g⁻¹ / g⁻¹ = -(D g / g)
  rw [div_inv_eq_mul, div_eq_mul_inv]
  linear_combination -h

theorem w208549 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : w439130.w559789.pp D w u i j = w439130.w559789.pp D w u j i := by
  unfold w439130.w559789.pp
  have e : u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  rw [e, w527406 D (div_ne_zero (hu i) (hu j)),
    Odd.neg_pow (by decide : Odd 7), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]

theorem w020442 {F : Type} [Field F] (u : Fin 4 → F) (σ π : Perm (Fin 4))
    (n : Fin 8) (hπ : ∀ k, π k = σ (w872155 n k)) :
    u (π 0) + u (π 1) = u (σ 0) + u (σ 1) ∨ u (π 0) + u (π 1) = u (σ 2) + u (σ 3) := by
  simp only [hπ]
  fin_cases n <;> simp [w872155, add_comm]

theorem w885606 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ π : Perm (Fin 4)) (n : Fin 8) (hπ : ∀ k, π k = σ (w872155 n k))
    (w254759 : w (u (σ 0)) = w (u (σ 1))) (h23 : w (u (σ 2)) = w (u (σ 3))) :
    w (u (π 0)) = w (u (π 1)) ∧ w (u (π 2)) = w (u (π 3)) := by
  simp only [hπ]
  fin_cases n <;> simp [w872155, w254759, h23]

theorem w588810 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (σ π : Perm (Fin 4)) (n : Fin 8) (hπ : ∀ k, π k = σ (w872155 n k)) :
    w439130.w559789.o153732 D w (u ∘ π) = w439130.w559789.o153732 D w (u ∘ σ) := by
  unfold w439130.w559789.o153732
  simp only [w768261.w385867, hπ]
  have w754179 := w208549 D w u hu (σ 1) (σ 0)
  have h32 := w208549 D w u hu (σ 3) (σ 2)
  fin_cases n <;> simp [w872155, w754179, h32, max_comm]

theorem w060342 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ π : Perm (Fin 4)) (n : Fin 8) (hπ : ∀ k, π k = σ (w872155 n k)) :
    v081207 w (u ∘ π) = v081207 w (u ∘ σ) := by
  unfold v081207
  rw [w768261.w388916, w768261.w388916]
  simp only [Function.comp_apply, hπ]
  fin_cases n <;> simp [w872155, max_comm, min_comm]

theorem w279064 {K F : Type} [Field K] [Field F] [Algebra K F]
    {v : Valuation F Γ} (w573381 : w877358 K v) {x : F} (hx : x ≠ 0) : v x ≤ 1 ↔ 0 ≤ w875373 (v x) := by
  rw [w159508 ((Valuation.ne_zero_iff v).2 hx) one_ne_zero, w573381.1 x, w094607, w291038]
  simp

theorem w958727 {K F : Type} [Field K] [Field F] [Algebra K F]
    {v : Valuation F Γ} (w573381 : w877358 K v) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v x ≤ v y ↔ w875373 (v y) ≤ w875373 (v x) := by
  rw [w159508 ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy), w573381.1 x, w573381.1 y]
  simp

theorem w604374 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w875373 (w (x * y)) = w875373 (w x) + w875373 (w y) := by
  rw [Valuation.map_mul, w295601 ((Valuation.ne_zero_iff w).2 hx) ((Valuation.ne_zero_iff w).2 hy)]

theorem w102059 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {v : Valuation F Γ} (w573381 : w877358 K v) {t : F}
    (ht : w875373 (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ w875373 (v g) → 0 ≤ w875373 (v (D g))) ∧ -1 ≤ w875373 (v (D g)) - w875373 (v g))
    (hδ : ∀ g, v (δ g) ≤ v g) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) (hX : w403562 D δ g h ≠ 0) :
    -1 ≤ w875373 (v (w403562 D δ g h)) ∧ (w875373 (v g) = 0 → w875373 (v h) = 0 → 0 ≤ w875373 (v (w403562 D δ g h))) := by
  have w846707 : t ≠ 0 := by rintro rfl; simp [w875373] at ht
  have h2 : (2 : F) ≠ 0 := by intro h2; apply hX; simp [w403562, h2]
  have w291978 : v (2 : F) = 1 := by
    refine w089301 ((Valuation.ne_zero_iff v).2 h2) one_ne_zero (by rw [w573381.1, w094607]) ?_
    rw [w291038, show (2 : F) = algebraMap K F 2 from (map_ofNat _ 2).symm, w573381.2]
  have e : w403562 D δ g h = (δ g / g * (D h / h) - δ h / h * (D g / g)) / 2 := by
    simp only [w403562, symbol]; field_simp
  have hA : ∀ x, x ≠ 0 → v (δ x / x) ≤ 1 := fun x hx => by
    rw [map_div₀]; exact div_le_one_of_le₀ (hδ x) zero_le'
  have hB : ∀ x, x ≠ 0 → v (D x / x * t) ≤ 1 := fun x hx => by
    by_cases w252782 : D x = 0
    · simp [w252782]
    rw [w279064 w573381 (mul_ne_zero (div_ne_zero w252782 hx) w846707),
      w604374 v (div_ne_zero w252782 hx) w846707, w159499 v w252782 hx, ht]
    have := (hD x w252782).2; omega
  have hB0 : ∀ x, x ≠ 0 → w875373 (v x) = 0 → v (D x / x) ≤ 1 := fun x hx h0 => by
    by_cases w252782 : D x = 0
    · simp [w252782]
    rw [w279064 w573381 (div_ne_zero w252782 hx), w159499 v w252782 hx, h0]
    have := (hD x w252782).1 (le_of_eq h0.symm); omega
  constructor
  · have hle : v (w403562 D δ g h * t) ≤ 1 := by
      have e' : w403562 D δ g h * t = (δ g / g * (D h / h * t) - δ h / h * (D g / g * t)) / 2 := by
        rw [e]; ring
      rw [e', map_div₀, w291978, div_one]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [Valuation.map_mul]
      · exact mul_le_one' (hA g hg) (hB h hh)
      · exact mul_le_one' (hA h hh) (hB g hg)
    rw [w279064 w573381 (mul_ne_zero hX w846707), w604374 v hX w846707,
      ht] at hle
    omega
  · intro hg0 w767044
    have hle : v (w403562 D δ g h) ≤ 1 := by
      rw [e, map_div₀, w291978, div_one]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [Valuation.map_mul]
      · exact mul_le_one' (hA g hg) (hB0 h hh w767044)
      · exact mul_le_one' (hA h hh) (hB0 g hg hg0)
    exact (w279064 w573381 hX).1 hle

theorem w844951 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (a b : Fin 4) :
    u a + u b ∈ w083519 D δ u := by
  unfold w083519
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
    ⟨a, List.mem_finRange a,
      List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨b, rfl⟩))⟩))

theorem w117371 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i : Fin 3) :
    w793085 D δ (w694462 i u) ∈ w083519 D δ u := by
  unfold w083519
  exact List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩)

theorem w912970 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (w618899 : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (S : v895175 2 K F D) (q : F → F) (d : S.Dir)
    (hE : w910758 S q (w606219 D (S.δ d) q u) d) (i : Fin 3)
    (hN : w623087 D (S.w d) (w694462 i u))
    (w254759 : S.w d (w694462 i u 0) = S.w d (w694462 i u 1))
    (h23 : S.w d (w694462 i u 2) = S.w d (w694462 i u 3))
    (hj : w439130.w559789.w541482 D (S.w d) (S.δ d) (w694462 i u) ≠ 0) :
    0 ≤ w875373 (w439130.w559789.w541482 D (S.w d) (S.δ d) (w694462 i u)) := by
  obtain ⟨v, w940719, ⟨t, ht⟩, hD, w512609, w220495⟩ := hE
  have hu := w050337.ne
  set π := Equiv.swap (1 : Fin 4) i.succ with hπ
  have hc : w694462 i u = u ∘ π := rfl
  set c := w694462 i u with w839225
  set w := S.w d with w381514
  set δ := S.δ d with w930953
  have w960916 : ∀ k, c k = u (π k) := fun k => by rw [hc]; rfl
  have hc0 : ∀ k, c k ≠ 0 := fun k => by rw [w960916]; exact hu _
  have hmem : ∀ g ∈ w083519 D δ u, g ∈ w606219 D δ q u := fun g hg =>
    w439672 (by norm_num) (List.mem_append_left _ hg)
  have w847512 : ∀ k, w875373 (w (c k)) = w875373 (v (c k)) := fun k =>
    (w220495 _ (hmem _ (by rw [w960916]; exact w009693 D δ u _))).1
  have w022392 : c 0 + c 1 ≠ 0 := by
    rw [w960916, w960916]; exact w050337.off _ _ (π.injective.ne (by decide))
  have w954706 : w875373 (w (c 0 + c 1)) = w875373 (v (c 0 + c 1)) :=
    (w220495 _ (hmem _ (by rw [w960916, w960916]; exact w844951 D δ u _ _))).1
  have hjs : w439130.w559789.w541482 D w δ c = w ((∏ k, c k) * w793085 D δ c ^ 7) * n746359 w c ^ 3 := by
    unfold w439130.w559789.w541482; rw [if_pos hN]
  rw [hjs] at hj ⊢
  have w595136 : n746359 w c ≠ 0 := right_ne_zero_of_mul hj |> fun h => by
    intro h'; exact h (by rw [h']; simp)
  have w736210 : w ((∏ k, c k) * w793085 D δ c ^ 7) ≠ 0 := left_ne_zero_of_mul hj
  have w632629 : w793085 D δ c ≠ 0 := fun h => w736210 (by simp [h])
  have w419144 : w793085 D δ c = (c 0 + c 1) * w403562 D δ (c 1 / c 3) ((c 0 + c 1) / c 3) / (c 1 * c 3) := rfl
  have w966046 : w403562 D δ (c 1 / c 3) ((c 0 + c 1) / c 3) ≠ 0 := fun h => w632629 (by rw [w419144, h]; simp)
  have w628940 : w875373 (w (w793085 D δ c)) = w875373 (v (w793085 D δ c)) :=
    (w220495 _ (hmem _ (w117371 D δ u i))).1
  obtain ⟨w271445, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => v (u k))
  have w590860 : n746359 v u = v (u w271445) := hj0
  have hM : ∀ k, w875373 (v (u w271445)) ≤ w875373 (v (u k)) := fun k =>
    (w958727 w940719 (hu k) (hu w271445)).1 (by
      rw [← w590860]; exact Finset.le_sup (f := fun k => v (u k)) (Finset.mem_univ k))
  have hA : ∀ k, w875373 (v (c k)) - w875373 (v (u w271445)) = 0 ∨ 7 ≤ w875373 (v (c k)) - w875373 (v (u w271445)) := by
    intro k
    have := w618899 v w940719 ⟨t, ht⟩ (π k)
    simp only [w439130.w559789.v121985, w590860] at this
    rw [w960916]; exact this
  have w159613 : ∃ k, w875373 (v (c k)) = w875373 (v (u w271445)) :=
    ⟨π w271445, by rw [w960916, hπ, Equiv.swap_apply_self]⟩
  have w112245 : ∀ k, w875373 (v (u w271445)) ≤ w875373 (v (c k)) := fun k => by rw [w960916]; exact hM _
  have w796352 : w875373 (v (c 0)) = w875373 (v (c 1)) := by rw [← w847512, ← w847512, w254759]
  have w021022 : w875373 (v (c 2)) = w875373 (v (c 3)) := by rw [← w847512, ← w847512, h23]
  have w058217 : ∀ a b : Fin 4, w875373 (v (c a)) = w875373 (v (c b)) → v (c a) = v (c b) := fun a b h =>
    w089301 ((Valuation.ne_zero_iff v).2 (hc0 a)) ((Valuation.ne_zero_iff v).2 (hc0 b))
      (by rw [w940719.1, w940719.1]) h
  have w498260 : c 0 + c 1 = -(c 2 + c 3) := by
    have h := w050337.eq
    rw [← Equiv.sum_comp π] at h
    simp only [Fin.sum_univ_four] at h
    rw [w960916, w960916, w960916, w960916]; linear_combination h
  have hs1 : w875373 (v (c 0)) ≤ w875373 (v (c 0 + c 1)) := by
    refine (w958727 w940719 w022392 (hc0 0)).1 ?_
    exact (Valuation.map_add _ _ _).trans (max_le le_rfl (w058217 0 1 w796352).ge)
  have w344415 : w875373 (v (c 2)) ≤ w875373 (v (c 0 + c 1)) := by
    refine (w958727 w940719 w022392 (hc0 2)).1 ?_
    rw [w498260, Valuation.map_neg]
    exact (Valuation.map_add _ _ _).trans (max_le le_rfl (w058217 2 3 w021022).ge)
  have h13 : c 1 / c 3 ≠ 0 := div_ne_zero (hc0 1) (hc0 3)
  have w924906 : (c 0 + c 1) / c 3 ≠ 0 := div_ne_zero w022392 (hc0 3)
  obtain ⟨hX1, w759730⟩ := w102059 D δ w940719 ht hD (fun g => (w512609 g).1) h13 w924906 w966046
  rw [w159499 v (hc0 1) (hc0 3), w159499 v w022392 (hc0 3)]
    at w759730
  have w589625 : w875373 (v (w793085 D δ c)) = w875373 (v (c 0 + c 1)) +
      w875373 (v (w403562 D δ (c 1 / c 3) ((c 0 + c 1) / c 3))) - w875373 (v (c 1)) - w875373 (v (c 3)) := by
    rw [w419144, w159499 v (mul_ne_zero w022392 w966046) (mul_ne_zero (hc0 1) (hc0 3)),
      w604374 v w022392 w966046, w604374 v (hc0 1) (hc0 3)]
    ring
  obtain ⟨w630743, -, hj1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => w (u k))
  have w680776 : n746359 w c = w (u w630743) := by rw [hc, w768261.w388916]; exact hj1
  have w082346 : w875373 (n746359 w c) = w875373 (v (u w630743)) := by
    rw [w680776]; exact (w220495 _ (hmem _ (w009693 D δ u w630743))).1
  have hP0 : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).2 (hc0 k)
  have w728137 : ∏ k, c k = c 0 * c 1 * c 2 * c 3 := Fin.prod_univ_four _
  have w396272 : w875373 (w (∏ k, c k)) = w875373 (v (c 0)) + w875373 (v (c 1)) + w875373 (v (c 2)) + w875373 (v (c 3)) := by
    rw [w728137,
      w604374 w (mul_ne_zero (mul_ne_zero (hc0 0) (hc0 1)) (hc0 2)) (hc0 3),
      w604374 w (mul_ne_zero (hc0 0) (hc0 1)) (hc0 2),
      w604374 w (hc0 0) (hc0 1), w847512, w847512, w847512, w847512]
  have w034449 : (∏ k, c k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hc0 k
  rw [w295601 w736210 (pow_ne_zero _ w595136), w858947 w595136,
    w604374 w w034449 (pow_ne_zero _ w632629), Valuation.map_pow,
    w858947 ((Valuation.ne_zero_iff w).2 w632629), w396272, w628940, w589625, w082346]
  have w894151 := hM w630743
  obtain ⟨w450000, w532320⟩ := w159613
  have e0 := w112245 0; have e1 := w112245 1; have e2 := w112245 2; have w694113 := w112245 3
  have a0 := hA 0; have a2 := hA 2
  have hk : w875373 (v (c 0)) = w875373 (v (u w271445)) ∨ w875373 (v (c 2)) = w875373 (v (u w271445)) := by
    fin_cases w450000
    · exact .inl w532320
    · exact .inl (w796352.trans w532320)
    · exact .inr w532320
    · exact .inr (w021022.trans w532320)
  push_cast
  rcases hk with hk | hk
  · rcases a2 with a2 | a2
    · by_cases hs : w875373 (v (c 0 + c 1)) = w875373 (v (u w271445))
      · have := w759730 (by omega) (by omega); omega
      · omega
    · omega
  · rcases a0 with a0 | a0
    · by_cases hs : w875373 (v (c 0 + c 1)) = w875373 (v (u w271445))
      · have := w759730 (by omega) (by omega); omega
      · omega
    · omega

theorem w906942 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (w618899 : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w439130.w559789.v929462 u ⊆ B)
    (C : w280684 D B fun δ q => w606219 D δ q u) (hT : w020247 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, w439130.w559789.o153732 D (C.S x).w579066 (u ∘ σ) < w439130.w559789.f670928 D (C.S x).w579066 u)
    (w800715 : ∀ x, ∃ q0, w702175 (C.S x).w579066 (C.S x).δ0 q0 ∧ w135607 D (C.S x).w579066 (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir)
    (hE : w910758 (C.S y) (C.q y d) (w606219 D ((C.S y).δ d) (C.q y d) u) d)
    (hph : (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1)))
    (hn : w623087 D ((C.S y).w d) (u ∘ σ)) :
    w875373 (v081207 ((C.S y).w d) (u ∘ σ)) = 0 := by
  obtain ⟨i, n, hπ⟩ := w581287 σ
  set π := Equiv.swap (1 : Fin 4) i.succ with w340954
  have hc : w694462 i u = u ∘ π := rfl
  have hu := w050337.ne
  have h2 : (C.S y).w d 2 < 1 := by
    have h := w101069 (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have w061508 : w439130.w559789.w897359 D (u ∘ π) :=
    { eq := (Equiv.sum_comp π u).trans w050337.eq
      ne := fun _ => w050337.ne _
      off := fun _ _ h => w050337.off _ _ (π.injective.ne h)
      w727026 := have ⟨i, j, h⟩ := w050337.w727026; ⟨π.symm i, π.symm j, by simpa using h⟩ }
  obtain ⟨w941112, w729358, -⟩ := hG.1.2.1 K F D u w050337 _ _ _ h2 hap hfr
  have w415621 := w518486 hG K F D u w050337 B C hT w800715 y d
  have w473025 : w135607 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ π) := by
    intro σ' E w745764
    rw [w729358]
    exact w415621 (π * σ') E w745764
  set w := (C.S y).w d with w381514
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := w050337.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  obtain ⟨hnn, w242314, w333871⟩ := hn
  have w791474 : w (u (σ 0) + u (σ 1)) < w (u (σ 1)) := w242314
  have w433787 : w (u (σ 0) + u (σ 1)) < w (u (σ 3)) := w333871
  have h23 : w (u (σ 2)) = w (u (σ 3)) := by
    by_contra w713276
    have e : u (σ 0) + u (σ 1) = -(u (σ 2) + u (σ 3)) := by linear_combination hs
    have := Valuation.map_add_of_distinct_val w w713276
    rw [e, Valuation.map_neg, this] at w433787
    exact absurd w433787 (not_lt.2 (le_max_right _ _))
  have hlt : ∀ k, w (u (σ 0) + u (σ 1)) < w (u (σ k)) := by
    intro k
    fin_cases k
    · simpa [hph] using w791474
    · exact w791474
    · simpa [h23] using w433787
    · exact w433787
  have w073227 : w (u (π 0) + u (π 1)) = w (u (σ 0) + u (σ 1)) := by
    rcases w020442 u σ π n hπ with e | e
    · rw [e]
    · rw [e, show u (σ 2) + u (σ 3) = -(u (σ 0) + u (σ 1)) by linear_combination hs,
        Valuation.map_neg]
  have w898642 : w439130.w559789.o153732 D w (u ∘ π) < w439130.w559789.f670928 D w (u ∘ π) := by
    rw [w588810 D w u hu σ π n hπ, w846935,
      ← w846935 D w u σ]
    exact hnn
  have w245266 : w623087 D w (u ∘ π) := by
    refine ⟨w898642, ?_, ?_⟩
    · show w (u (π 0) + u (π 1)) < w (u (π 1))
      rw [w073227, hπ]; exact hlt _
    · show w (u (π 0) + u (π 1)) < w (u (π 3))
      rw [w073227, hπ]; exact hlt _
  obtain ⟨w298922, w237631⟩ := w885606 w u σ π n hπ hph h23
  have hti := hG.1.2.2.2.2.2 K F D (u ∘ π) w061508 _ _ _ h2 hap hfr w473025 w898642
  obtain ⟨hR, -⟩ := hti.2.2 w245266
  have w947021 : w875373 (w439130.w559789.w492462 D w ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  have w890153 : 0 ≤ w875373 (v081207 w (u ∘ σ)) := w702888 D u w050337 B C σ y d hE
  have hep : 0 ≤ w875373 (w439130.w559789.f670928 D w u) := w805966 D u w050337 w618899 B C y d hE
  rw [← w729358 π, hR, w060342 w u σ π n hπ, w846935]
    at w947021 w941112
  have w800745 : w439130.w559789.w541482 D w ((C.S y).δ d) (u ∘ π) ≠ 0 := fun h => w941112 (by rw [h]; simp)
  have hjs : 0 ≤ w875373 (w439130.w559789.w541482 D w ((C.S y).δ d) (u ∘ π)) :=
    w912970 D u w050337 w618899 (C.S y) (C.q y d) d hE i w245266 w298922 w237631 w800745
  have hsep : v081207 w (u ∘ σ) * w439130.w559789.f670928 D w u ≠ 0 := fun h => w941112 (by rw [h]; simp)
  rw [w295601 (pow_ne_zero _ hsep) (pow_ne_zero _ w800745), w858947 hsep,
    w858947 w800745, w295601 (left_ne_zero_of_mul hsep)
    (right_ne_zero_of_mul hsep)] at w947021
  push_cast at w947021
  omega

end w573090

theorem w934686 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (w618899 : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w439130.w559789.v929462 u ⊆ B)
    (C : w280684 D B fun δ q => w606219 D δ q u) (hT : w020247 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, w439130.w559789.o153732 D (C.S x).w579066 (u ∘ σ) < w439130.w559789.f670928 D (C.S x).w579066 u)
    (w800715 : ∀ x, ∃ q0, w702175 (C.S x).w579066 (C.S x).δ0 q0 ∧ w135607 D (C.S x).w579066 (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir)
    (hE : w910758 (C.S y) (C.q y d) (w606219 D ((C.S y).δ d) (C.q y d) u) d)
    (hph : (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1))) :
    w875373 (v081207 ((C.S y).w d) (u ∘ σ)) = 0 := by
  have h2 : (C.S y).w d 2 < 1 := by
    have h := w101069 (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have w022594 : w439130.w559789.w897359 D (u ∘ σ) :=
    { eq := (Equiv.sum_comp σ u).trans w050337.eq
      ne := fun _ => w050337.ne _
      off := fun _ _ h => w050337.off _ _ (σ.injective.ne h)
      w727026 := have ⟨i, j, h⟩ := w050337.w727026; ⟨σ.symm i, σ.symm j, by simpa using h⟩ }
  obtain ⟨w941112, w729358, -⟩ := hG.1.2.1 K F D u w050337 _ _ _ h2 hap hfr
  have w415621 := w573090.w518486 hG K F D u w050337 B C hT w800715 y d
  have w531281 : w135607 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) := by
    intro σ' E w745764
    rw [w729358]
    exact w415621 (σ * σ') E w745764
  have w305231 : w439130.w559789.o153732 D ((C.S y).w d) (u ∘ σ) < w439130.w559789.f670928 D ((C.S y).w d) (u ∘ σ) := by
    rw [w846935]
    exact w573090.w804292 D u w050337 (C.S y) σ (hz y) d
  by_cases hn : w623087 D ((C.S y).w d) (u ∘ σ)
  · exact w573090.w906942 hG K F D u w050337 w618899 B hB C hT σ hz w800715 y d hE
      hph hn
  have hti := hG.1.2.2.2.2.2 K F D (u ∘ σ) w022594 _ _ _ h2 hap hfr w531281 w305231
  obtain ⟨-, hR⟩ := hti.2.1 hn
  have w947021 : w875373 (w439130.w559789.w492462 D ((C.S y).w d) ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  have w890153 := w573090.w702888 D u w050337 B C σ y d hE
  have hep := w573090.w805966 D u w050337 w618899 B C y d hE
  rw [← w846935 D _ u σ] at hep
  rw [← w729358 σ, hR] at w947021 w941112
  have hsep : v081207 ((C.S y).w d) (u ∘ σ) * w439130.w559789.f670928 D ((C.S y).w d) (u ∘ σ) ≠ 0 :=
    fun h => w941112 (by rw [h]; simp)
  rw [w858947 hsep, w295601 (left_ne_zero_of_mul hsep)
    (right_ne_zero_of_mul hsep)] at w947021
  push_cast at w947021
  omega

theorem w834274 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (w618899 : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w439130.w559789.v929462 u ⊆ B)
    (C : w280684 D B fun δ q => w606219 D δ q u) (hT : w020247 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, w439130.w559789.o153732 D (C.S x).w579066 (u ∘ σ) < w439130.w559789.f670928 D (C.S x).w579066 u)
    (w800715 : ∀ x, ∃ q0, w702175 (C.S x).w579066 (C.S x).δ0 q0 ∧ w135607 D (C.S x).w579066 (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir)
    (hE : w910758 (C.S y) (C.q y d) (w606219 D ((C.S y).δ d) (C.q y d) u) d)
    (hph : (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1))) :
    v121985 ((C.S y).w d) u (σ 0) = 0 := by
  have w890153 := w934686 hG K F D u w050337 w618899 B hB C hT σ hz w800715 y d hE hph
  set w := (C.S y).w d with w381514
  have hu := w050337.ne
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have w595136 : n746359 w u ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu (σ 0)))) (hle _))
  simp only [w439130.w559789.v121985]
  rcases (hle (σ 0)).lt_or_eq with hlt | heq
  · have hB' : max (w (u (σ 2))) (w (u (σ 3))) = n746359 w u := by
      refine le_antisymm (max_le (hle _) (hle _)) (not_lt.1 fun h => ?_)
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => w (u i))
      have w264725 : ∀ i, w (u (σ i)) < n746359 w u := by
        intro i; fin_cases i
        · exact hlt
        · simpa [← hph] using hlt
        · exact lt_of_le_of_lt (le_max_left _ _) h
        · exact lt_of_le_of_lt (le_max_right _ _) h
      have := w264725 (σ.symm j)
      rw [Equiv.apply_symm_apply] at this
      have hN : n746359 w u = w (u j) := hj
      rw [← hN] at this
      exact lt_irrefl _ this
    have hs : v081207 w (u ∘ σ) = w (u (σ 0)) / n746359 w u := by
      unfold v081207
      rw [w768261.w388916]
      simp only [Function.comp_apply]
      rw [hB', ← hph, max_self, min_eq_left hlt.le]
    rw [hs] at w890153
    have h0 : w (u (σ 0)) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu _)
    have hm := w295601 (div_ne_zero h0 w595136) w595136
    rw [div_mul_cancel₀ _ w595136] at hm
    omega
  · rw [heq]; simp

theorem w573090 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (w618899 : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w439130.w559789.v929462 u ⊆ B)
    (C : w280684 D B fun δ q => w606219 D δ q u) (hT : w020247 u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (w157548 : v445937 u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, w439130.w559789.o153732 D (C.S x).w579066 (u ∘ σ) < w439130.w559789.f670928 D (C.S x).w579066 u)
    (w800715 : ∀ x, ∃ q0, w702175 (C.S x).w579066 (C.S x).δ0 q0 ∧ w135607 D (C.S x).w579066 (C.S x).δ0 q0 u)
    (x : C.V) (hx : w806043 K (C.S x).w579066 u σ)
    (w159613 : ∀ y, w806043 K (C.S y).w579066 u σ → C.height x ≤ C.height y) (w488808 : K)
    (hka : (C.S x).w579066 ((u (σ 0) + u (σ 1)) / (algebraMap K F w488808 * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.w336717 x)
    (hneg : w875373 ((C.S x).w d (u (σ 0) / u (σ 3))) < 0) (e : Σ y, (C.S y).Dir) (he : w098372 C x d e)
    (w890221 : ¬ ∃ e', C.Edge e e') :
    (k (σ 3) : ℤ) ∣ w875373 ((C.S e.1).w e.2 (u (σ 0) / u (σ 3))) ∧
      (k (σ 2) : ℤ) ∣ w875373 ((C.S e.1).w e.2 (u (σ 0) / u (σ 2))) := by
  have hu := w050337.ne
  have hph : ∀ f, w098372 C x d f → C.height f.1 ≤ C.height x ∧
      (C.S f.1).w f.2 (u (σ 0)) = (C.S f.1).w f.2 (u (σ 1)) := by
    intro f hf
    induction hf with
    | refl =>
      exact ⟨le_rfl, w642747 D u w050337 (C.S x) σ hx d
        (w464482 hG K F D u w050337 w618899 B hB C hT σ hz w800715 x hx d) hneg⟩
    | @tail e f _ hst ih =>
      obtain ⟨hh, hw⟩ := ih
      obtain ⟨⟨y, d'⟩, w681963, hlt, hf1⟩ := hst
      obtain ⟨f1, f2⟩ := f
      dsimp only at hf1 ⊢
      subst hf1
      have hg := w067933 D u hu (σ 1) (σ 0) ((C.S e.1).δ e.2) (C.q e.1 e.2)
      obtain ⟨-, -, len, -, ht⟩ := C.edge _ _ w681963
      obtain ⟨ho, hl, -⟩ := ht _ hg
      have hg0 : u (σ 1) / u (σ 0) ≠ 0 := div_ne_zero (hu _) (hu _)
      have h1 : (C.S e.1).w e.2 (u (σ 1) / u (σ 0)) = 1 := by
        rw [map_div₀, hw, div_self ((Valuation.ne_zero_iff _).2 (hu _))]
      rw [h1, w291038] at ho
      rw [h1, w291038, w094607] at hl
      have hy : (C.S f1).w579066 (u (σ 1) / u (σ 0)) = 1 := by
        refine w089301 ((Valuation.ne_zero_iff _).2 hg0) one_ne_zero ?_ ?_
        · rw [← (C.S f1).size d', hl, w094607]; simp
        · rw [(C.S f1).w342915, w291038]
      have heq : (C.S f1).w579066 (u (σ 0)) = (C.S f1).w579066 (u (σ 1)) := by
        rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 (hu _))] at hy
        exact hy.symm
      have hnb : ¬ w806043 K (C.S f1).w579066 u σ := fun hb => by
        have := w159613 f1 hb; simp only at hlt; omega
      obtain ⟨q0, hfr, hlo⟩ := w800715 f1
      obtain ⟨c, hc⟩ :=
        w128870 hG K F D u w050337 (C.S f1) σ (hz f1) q0 hfr hlo hnb heq
      refine ⟨by simp only at hlt ⊢; omega, ?_⟩
      exact w777315 (C.S f1) (hu _) (hu _) heq c hc f2
  obtain ⟨-, hw⟩ := hph e he
  have w179872 : ∀ i, w875373 ((C.S e.1).w e.2 (u (σ 0) / u i)) =
      v121985 ((C.S e.1).w e.2) u (σ 0) - v121985 ((C.S e.1).w e.2) u i := by
    intro i
    rw [w159499 _ (hu _) (hu _)]
    simp only [w439130.w559789.v121985]
    omega
  rcases C.kinds e.1 e.2 with hed | hF | hE
  · exact absurd hed w890221
  · obtain ⟨R, hR, hR'⟩ := hF
    have h0 : ∀ i, w875373 ((C.S e.1).w e.2 (u i)) = 0 := by
      intro i
      obtain ⟨hi, hi'⟩ := hR (u i) (hB (Or.inl ⟨i, rfl⟩))
      have a := (hR' _ hi).2.2.2
      have b := (hR' _ hi').2.2.2
      rw [← one_div, w159499 _ one_ne_zero (hu _), Valuation.map_one,
        w291038] at b
      omega
    refine ⟨?_, ?_⟩
    · rw [w159499 _ (hu _) (hu _), h0, h0]; simp
    · rw [w159499 _ (hu _) (hu _), h0, h0]; simp
  · have h0 := w834274 hG K F D u w050337 w618899 B hB C hT σ hz w800715 e.1 e.2 hE hw
    refine ⟨?_, ?_⟩
    · rw [w179872, h0, zero_sub, Int.dvd_neg]; exact w157548 e.1 e.2 hE (σ 3)
    · rw [w179872, h0, zero_sub, Int.dvd_neg]; exact w157548 e.1 e.2 hE (σ 2)

theorem w237407 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {B : Set F} (C : w280684 D B fun δ q => w606219 D δ q u)
    (x : C.V) (d : (C.S x).Dir) (hd : d ∉ C.w336717 x) (i j : Fin 4) (m : ℤ)
    (w890221 : ∀ e, w098372 C x d e → (¬ ∃ e', C.Edge e e') → m ∣ w875373 ((C.S e.1).w e.2 (u i / u j))) :
    m ∣ w875373 ((C.S x).w d (u i / u j)) :=
  w842031 C _ (w067933 D u hu i j) m (w098372 C x d)
    (fun _ e' he hlt hP _ => Relation.ReflTransGen.tail hP ⟨e', he, hlt, rfl⟩)
    (fun e hP => (Classical.em (∃ e', C.Edge e e')).imp id (w890221 e hP)) x d hd Relation.ReflTransGen.refl

end w348434

theorem w319036 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (w618899 : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w439130.w559789.v929462 u ⊆ B)
    (C : w280684 D B fun δ q => w606219 D δ q u) (hT : w020247 u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, w439130.w559789.o153732 D (C.S x).w579066 (u ∘ σ) < w439130.w559789.f670928 D (C.S x).w579066 u)
    (w800715 : ∀ x, ∃ q0, w702175 (C.S x).w579066 (C.S x).δ0 q0 ∧ w135607 D (C.S x).w579066 (C.S x).δ0 q0 u)
    (x : C.V) (hx : w806043 K (C.S x).w579066 u σ) :
    ∃ w488808 : K, (C.S x).w579066 ((u (σ 0) + u (σ 1)) / (algebraMap K F w488808 * u (σ 3)) - 1) < 1 := by
  have w713276 : (u (σ 0) + u (σ 1)) / u (σ 3) ≠ 0 :=
    div_ne_zero (w050337.off (σ 0) (σ 1) (σ.injective.ne (by decide))) (w050337.ne (σ 3))
  obtain ⟨w488808, hk⟩ := w348434.w077789 (C.S x) _ w713276
    (w348434.w464482 hG K F D u w050337 w618899 B hB C hT σ hz w800715 x hx)
  exact ⟨w488808, by rw [div_mul_eq_div_div_swap]; exact hk⟩

theorem w218763 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (w618899 : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w439130.w559789.v929462 u ⊆ B)
    (C : w280684 D B fun δ q => w606219 D δ q u) (hT : w020247 u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (w157548 : v445937 u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, w439130.w559789.o153732 D (C.S x).w579066 (u ∘ σ) < w439130.w559789.f670928 D (C.S x).w579066 u)
    (w800715 : ∀ x, ∃ q0, w702175 (C.S x).w579066 (C.S x).δ0 q0 ∧ w135607 D (C.S x).w579066 (C.S x).δ0 q0 u)
    (x : C.V) (hx : w806043 K (C.S x).w579066 u σ)
    (w159613 : ∀ y, w806043 K (C.S y).w579066 u σ → C.height x ≤ C.height y) (w488808 : K)
    (hka : (C.S x).w579066 ((u (σ 0) + u (σ 1)) / (algebraMap K F w488808 * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.w336717 x)
    (hneg : w875373 ((C.S x).w d (u (σ 0) / (algebraMap K F w488808 * u (σ 3)))) < 0) :
    (Nat.lcm (k (σ 2)) (k (σ 3)) : ℤ) ∣
      w875373 ((C.S x).w d (u (σ 0) / (algebraMap K F w488808 * u (σ 3)))) := by
  rw [w348434.w441909 D u w050337 (C.S x) σ w488808 hka d] at hneg ⊢
  have h3 : (k (σ 3) : ℤ) ∣ w875373 ((C.S x).w d (u (σ 0) / u (σ 3))) :=
    w348434.w237407 w050337.ne C x d hd _ _ _ fun e he w890221 =>
      (w348434.w573090 hG K F D u w050337 w618899 B hB C hT k hodd w157548 σ hz w800715 x hx w159613 w488808
        hka d hd hneg e he w890221).1
  have h2 : (k (σ 2) : ℤ) ∣ w875373 ((C.S x).w d (u (σ 0) / u (σ 2))) :=
    w348434.w237407 w050337.ne C x d hd _ _ _ fun e he w890221 =>
      (w348434.w573090 hG K F D u w050337 w618899 B hB C hT k hodd w157548 σ hz w800715 x hx w159613 w488808
        hka d hd hneg e he w890221).2
  rw [w348434.w393744 D u w050337 (C.S x) σ hx d] at h2
  exact Int.natCast_dvd.2 (Nat.lcm_dvd (Int.natCast_dvd.1 h2) (Int.natCast_dvd.1 h3))

theorem w721093 (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (w618899 : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w439130.w559789.v929462 u ⊆ B)
    (C : w280684 D B fun δ q => w606219 D δ q u) (hT : w020247 u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (w157548 : v445937 u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, w439130.w559789.o153732 D (C.S x).w579066 (u ∘ σ) < w439130.w559789.f670928 D (C.S x).w579066 u)
    (w800715 : ∀ x, ∃ q0, w702175 (C.S x).w579066 (C.S x).δ0 q0 ∧ w135607 D (C.S x).w579066 (C.S x).δ0 q0 u)
    (x : C.V) (hx : w806043 K (C.S x).w579066 u σ)
    (w159613 : ∀ y, w806043 K (C.S y).w579066 u σ → C.height x ≤ C.height y) (w488808 : K)
    (hka : (C.S x).w579066 ((u (σ 0) + u (σ 1)) / (algebraMap K F w488808 * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.w336717 x) (i : Fin 2)
    (hpos : 0 < w875373 ((C.S x).w d (u (σ 0) / (algebraMap K F w488808 * u (σ 3)) -
      algebraMap K F (![0, 1] i)))) :
    (k (σ (Fin.castLE (by norm_num) i)) : ℤ) ∣
      w875373 ((C.S x).w d (u (σ 0) / (algebraMap K F w488808 * u (σ 3)) - algebraMap K F (![0, 1] i))) := by
  fin_cases i
  · change 0 < w875373 ((C.S x).w d (u (σ 0) / (algebraMap K F w488808 * u (σ 3)) - algebraMap K F 0)) at hpos
    change (k (σ 0) : ℤ) ∣ w875373 ((C.S x).w d (u (σ 0) / (algebraMap K F w488808 * u (σ 3)) - algebraMap K F 0))
    rw [(algebraMap K F).map_zero, sub_zero, w348434.w441909 D u w050337 (C.S x) σ w488808 hka d] at hpos ⊢
    exact w348434.w237407 w050337.ne C x d hd _ _ _ fun e he w890221 =>
      w348434.w066008 hG K F D u w050337 w618899 B hB C hT k hodd w157548 σ hz w800715 x hx w159613 w488808
        hka d hd hpos e he w890221
  · change 0 < w875373 ((C.S x).w d (u (σ 0) / (algebraMap K F w488808 * u (σ 3)) - algebraMap K F 1)) at hpos
    change (k (σ 1) : ℤ) ∣ w875373 ((C.S x).w d (u (σ 0) / (algebraMap K F w488808 * u (σ 3)) - algebraMap K F 1))
    rw [(algebraMap K F).map_one, w348434.w058249 D u w050337 (C.S x) σ hx w488808 hka d] at hpos ⊢
    exact w348434.w237407 w050337.ne C x d hd _ _ _ fun e he w890221 =>
      w348434.w674761 hG K F D u w050337 w618899 B hB C hT k hodd w157548 σ hz w800715 x hx w159613 w488808
        hka d hd hpos e he w890221

theorem w348434 (hM : w950006) (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (w618899 : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w439130.w559789.v929462 u ⊆ B)
    (C : w280684 D B fun δ q => w606219 D δ q u) (hT : w020247 u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (w157548 : v445937 u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, w439130.w559789.o153732 D (C.S x).w579066 (u ∘ σ) < w439130.w559789.f670928 D (C.S x).w579066 u)
    (w800715 : ∀ x, ∃ q0, w702175 (C.S x).w579066 (C.S x).δ0 q0 ∧ w135607 D (C.S x).w579066 (C.S x).δ0 q0 u) (x : C.V) (hx : w806043 K (C.S x).w579066 u σ)
    (w159613 : ∀ y, w806043 K (C.S y).w579066 u σ → C.height x ≤ C.height y) :
    (1 : ℚ) ≤ 1 / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) := by
  obtain ⟨w488808, hka⟩ := w319036 hG K F D u w050337 w618899 B hB C hT σ hz w800715 x hx
  obtain ⟨hg1, w783857⟩ := w560397 D u w050337 (C.S x).w579066 σ hx w488808 hka
  have hl : Odd (Nat.lcm (k (σ 2)) (k (σ 3))) :=
    Odd.of_dvd_nat ((hodd _).mul (hodd _)) (Nat.lcm_dvd_mul _ _)
  have hc : ∀ i : Fin 2, (C.S x).w579066 (algebraMap K F (![(0 : K), 1] i)) ≤ 1 ∧ ∀ j, i ≠ j →
      (C.S x).w579066 (algebraMap K F (![(0 : K), 1] i - ![(0 : K), 1] j)) = 1 := by
    intro i
    fin_cases i
    · refine ⟨by simp, fun j hj => ?_⟩
      fin_cases j
      · exact absurd rfl hj
      · simp
    · refine ⟨by simp, fun j hj => ?_⟩
      fin_cases j
      · simp
      · exact absurd rfl hj
  have hk : ∀ i, Odd (![k (σ 0), k (σ 1)] i) := by
    intro i; fin_cases i <;> simp [hodd]
  have key := hM K F D u w050337 (C.S x) (C.w336717 x) (u (σ 0) / (algebraMap K F w488808 * u (σ 3))) 2
    ![0, 1] ![k (σ 0), k (σ 1)] (Nat.lcm (k (σ 2)) (k (σ 3))) (C.w928708 x) hg1 w783857 hk hl hc
    (by norm_num) (fun d hd => ⟨fun hneg => w218763 hG K F D u w050337 w618899 B hB C hT k
      hodd w157548 σ hz w800715 x hx w159613 w488808 hka d hd hneg, fun i hpos => by
        have := w721093 hG K F D u w050337 w618899 B hB C hT k hodd w157548 σ hz w800715 x hx w159613
          w488808 hka d hd i hpos
        fin_cases i <;> simpa using this⟩)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at key
  push_cast at key ⊢
  linarith

theorem v992182 (hM : w950006) (hG : w176095) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (w050337 : w439130.w559789.w897359 D u)
    (w618899 : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : w439130.w559789.v929462 u ⊆ B)
    (C : w280684 D B fun δ q => w606219 D δ q u) (hT : w020247 u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (w157548 : v445937 u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, w439130.w559789.o153732 D (C.S x).w579066 (u ∘ σ) < w439130.w559789.f670928 D (C.S x).w579066 u) :
    (1 : ℚ) ≤ 1 / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) := by
  have w800715 := w681441 hG K F D u w050337 w618899 B hB C hT
  obtain ⟨x0, hx0⟩ := w411399 hG K F D u w050337 w618899 B hB C hT σ hz w800715
  have hex : ∃ n, ∃ x, w806043 K (C.S x).w579066 u σ ∧ C.height x = n := ⟨_, x0, hx0, rfl⟩
  obtain ⟨x, hx, hxn⟩ := Nat.find_spec hex
  exact w348434 hM hG K F D u w050337 w618899 B hB C hT k hodd w157548 σ hz w800715 x hx
    (fun y hy => hxn ▸ Nat.find_min' hex ⟨y, hy, rfl⟩)

end w768261

open w768261 in
theorem w768261 : w695869 := by
  intro hG hM K F _ _ _ _ _ D u w050337 w618899 B hB C hT w512847 k hk w157548
  obtain ⟨i, hi⟩ := w432858 K F D u w050337 B C
    (fun w i j => w774184 K F D u w050337 w i j) w512847
  have w922698 : ∀ x, w439130.w559789.o153732 D (C.S x).w579066 (u ∘ (swap 1 i.succ : Perm (Fin 4))) <
      w439130.w559789.f670928 D (C.S x).w579066 u := hi
  have hz2 : ∀ x, w439130.w559789.o153732 D (C.S x).w579066
      (u ∘ (((swap 1 i.succ : Perm (Fin 4)) * w658122 : Perm (Fin 4)) : Fin 4 → Fin 4)) <
      w439130.w559789.f670928 D (C.S x).w579066 u :=
    fun x => by rw [w450151]; exact w922698 x
  have h1 := v992182 hM hG K F D u w050337 w618899 B hB C hT k hk.1 w157548 _ w922698
  have h2 := v992182 hM hG K F D u w050337 w618899 B hB C hT k hk.1 w157548 _ hz2
  simp only [Perm.coe_mul, Function.comp_apply, w091328, w866885, w871970, w067888] at h2
  rcases hk.2.2 (swap 1 i.succ) with h | h <;> linarith

end w439130.w559789

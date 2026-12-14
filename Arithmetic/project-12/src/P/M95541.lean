import P.M29179

noncomputable section

namespace w439130.w165290

open Classical w439130.w469703 w439130.w057554 w439130.w559789
open Equiv

namespace w440416

structure Loc {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (t : F) : Prop where
  t0 : t ≠ 0
  lt : v t < 1
  D1 : ∀ g, v (D g) ≤ v g * (v t)⁻¹
  w109557 : ∀ g, v g ≤ 1 → v (D g) ≤ 1
  δle : ∀ g, v (δ g) ≤ v g
  w220534 : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 1

end w440416

namespace w440416

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def mk (p : ℝ × ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex p) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem w857264 (p : ℝ × ℤ) : w553964 (mk p) = p.1 := by
  simp [w553964, mk]

theorem w318744 (p : ℝ × ℤ) : w875373 (mk p) = -p.2 := by
  simp [w875373, mk]

theorem v179638 (p : ℝ × ℤ) : mk p ≠ 0 := WithZero.coe_ne_zero

theorem v935861 (p q : ℝ × ℤ) : mk p * mk q = mk (p + q) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem w104479 (p : ℝ × ℤ) : (mk p)⁻¹ = mk (-p) := by
  unfold mk; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl

theorem v044283 : mk 0 = 1 := by
  unfold mk; rfl

theorem w968866 {a : Γ} (ha : a ≠ 0) : a = mk (w553964 a, -w875373 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  simp [mk, w553964, w875373]

theorem v104093 (p q : ℝ × ℤ) : mk p < mk q ↔ toLex p < toLex q := by
  unfold mk
  rw [WithZero.coe_lt_coe]
  exact Multiplicative.ofAdd_lt

theorem w802239 : w875373 (0 : Γ) = 0 := by simp [w875373]

theorem w299637 : w553964 (0 : Γ) = 0 := by simp [w553964]

theorem w295601 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a * b) = w875373 a + w875373 b := by
  rw [w968866 ha, w968866 hb, v935861]
  simp only [w318744, Prod.snd_add]; ring

theorem w309752 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a * b) = w553964 a + w553964 b := by
  rw [w968866 ha, w968866 hb, v935861]
  simp only [w857264, Prod.fst_add]

theorem w234412 (a : Γ) : w875373 a⁻¹ = -w875373 a := by
  by_cases ha : a = 0
  · simp [ha, w802239]
  · rw [w968866 ha, w104479]
    simp only [w318744, Prod.snd_neg]

theorem w012748 (a : Γ) : w553964 a⁻¹ = -w553964 a := by
  by_cases ha : a = 0
  · simp [ha, w299637]
  · rw [w968866 ha, w104479]
    simp only [w857264, Prod.fst_neg]

theorem w291038 : w875373 (1 : Γ) = 0 := by
  rw [← v044283, w318744]; simp

theorem w094607 : w553964 (1 : Γ) = 0 := by
  rw [← v044283, w857264]; simp

theorem w650837 (a : Γ) (n : ℕ) : w875373 (a ^ n) = n * w875373 a := by
  induction n with
  | zero => simp [w291038]
  | succ k ih =>
    by_cases ha : a = 0
    · simp [ha, w802239]
    · rw [pow_succ, w295601 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem w814998 (a : Γ) (n : ℕ) : w553964 (a ^ n) = n * w553964 a := by
  induction n with
  | zero => simp [w094607]
  | succ k ih =>
    by_cases ha : a = 0
    · simp [ha, w299637]
    · rw [pow_succ, w309752 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem w013426 (a : Γ) (n : ℤ) : w875373 (a ^ n) = n * w875373 a := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, w650837]
  | negSucc k => rw [zpow_negSucc, w234412, w650837, Int.negSucc_eq]; push_cast; ring

theorem w129929 (a : Γ) (n : ℤ) : w553964 (a ^ n) = n * w553964 a := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, w814998]; push_cast; ring
  | negSucc k => rw [zpow_negSucc, w012748, w814998, Int.negSucc_eq]; push_cast; ring

theorem w752792 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a / b) = w875373 a - w875373 b := by
  rw [div_eq_mul_inv, w295601 ha (inv_ne_zero hb), w234412]; ring

theorem w956040 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : w553964 a = w553964 b) (ho : w875373 a = w875373 b) :
    a = b := by
  rw [w968866 ha, w968866 hb, hl, ho]

theorem v120212 {a : Γ} (ha : a ≠ 0) : a < 1 ↔ w553964 a < 0 ∨ (w553964 a = 0 ∧ 0 < w875373 a) := by
  conv_lhs => rw [w968866 ha, ← v044283, v104093, Prod.Lex.toLex_lt_toLex]
  simp only [Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩

theorem w457133 {a : Γ} (ha : a ≠ 0) (h : w553964 a < 0) : a < 1 :=
  (v120212 ha).mpr (Or.inl h)

theorem w109515 {a : Γ} (ha : a ≠ 0) (h1 : a < 1) (h0 : w875373 a = 0) : w553964 a < 0 := by
  rcases (v120212 ha).mp h1 with h | ⟨_, h2⟩
  · exact h
  · omega

theorem w977495 {v : Valuation F Γ} (hP : ∀ g, w553964 (v g) = 0) {t : F} (ht : w875373 (v t) = 1) :
    t ≠ 0 ∧ v t < 1 := by
  have t0 : t ≠ 0 := by
    rintro rfl; rw [map_zero, w802239] at ht; exact absurd ht (by norm_num)
  refine ⟨t0, (v120212 ((Valuation.ne_zero_iff v).mpr t0)).mpr (Or.inr ⟨hP t, by omega⟩)⟩

theorem w778248 {v : Valuation F Γ} (hP : ∀ g, w553964 (v g) = 0) {t : F} (ht : w875373 (v t) = 1)
    {g : F} (hg : g ≠ 0) : v g = v t ^ w875373 (v g) := by
  have t0 := (w977495 hP ht).1
  refine w956040 ((Valuation.ne_zero_iff v).mpr hg)
    (zpow_ne_zero _ ((Valuation.ne_zero_iff v).mpr t0)) ?_ ?_
  · rw [w129929, hP, hP]; ring
  · rw [w013426, ht]; ring

theorem w495607 {v : Valuation F Γ} (hP : ∀ g, w553964 (v g) = 0) {t : F} (ht : w875373 (v t) = 1)
    {g : F} (hg : g ≠ 0) (n : ℤ) : v g ≤ v t ^ n ↔ n ≤ w875373 (v g) := by
  obtain ⟨t0, w344057⟩ := w977495 hP ht
  have w504903 : 0 < v t := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr t0)
  conv_lhs => rw [w778248 hP ht hg]
  exact zpow_le_zpow_iff_right_of_lt_one₀ w504903 w344057

theorem w769970 {D : Derivation K F F} {v : Valuation F Γ} {δ : F → F} {t : F}
    (hP : w877358 K v) (ht : w875373 (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ w875373 (v g) → 0 ≤ w875373 (v (D g))) ∧
      -1 ≤ w875373 (v (D g)) - w875373 (v g))
    (hδ : ∀ g, v (δ g) ≤ v g) : Loc D v δ t := by
  obtain ⟨t0, w344057⟩ := w977495 hP.1 ht
  have w482155 : v t ≠ 0 := (Valuation.ne_zero_iff v).mpr t0
  refine ⟨t0, w344057, fun g => ?_, fun g hg => ?_, hδ, fun c hc => ?_⟩
  · by_cases w105040 : D g = 0
    · rw [w105040, map_zero]; exact zero_le'
    have hg : g ≠ 0 := by rintro rfl; exact w105040 (map_zero D)
    have h1 := (hD g w105040).2
    have e : v g * (v t)⁻¹ = v t ^ (w875373 (v g) - 1) := by
      conv_lhs => rw [w778248 hP.1 ht hg]
      rw [zpow_sub₀ w482155, zpow_one, div_eq_mul_inv]
    rw [e, w495607 hP.1 ht w105040]; omega
  · by_cases w105040 : D g = 0
    · rw [w105040, map_zero]; exact zero_le'
    have hg0 : g ≠ 0 := by rintro rfl; exact w105040 (map_zero D)
    have h0 : 0 ≤ w875373 (v g) := by
      rw [← w495607 hP.1 ht hg0 0, zpow_zero]; exact hg
    have := (hD g w105040).1 h0
    rw [← zpow_zero (v t), w495607 hP.1 ht w105040]; exact this
  · have hc' : algebraMap K F c ≠ 0 := (map_ne_zero (algebraMap K F)).mpr hc
    rw [w778248 hP.1 ht hc', hP.2 c, zpow_zero]

def w062698 (w v : Valuation F Γ) (g : F) : Prop := w875373 (w g) = w875373 (v g)

theorem w062698.mul {w v : Valuation F Γ} {g h : F} (h1 : w062698 w v g) (h2 : w062698 w v h) :
    w062698 w v (g * h) := by
  unfold w062698 at *
  by_cases hg : g = 0
  · simp [hg]
  by_cases hh : h = 0
  · simp [hh]
  rw [map_mul, map_mul, w295601 ((Valuation.ne_zero_iff w).mpr hg)
    ((Valuation.ne_zero_iff w).mpr hh),
    w295601 ((Valuation.ne_zero_iff v).mpr hg) ((Valuation.ne_zero_iff v).mpr hh), h1, h2]

theorem w062698.v308409 {w v : Valuation F Γ} {g : F} (h1 : w062698 w v g) : w062698 w v g⁻¹ := by
  unfold w062698 at *
  rw [map_inv₀, map_inv₀, w234412, w234412, h1]

theorem w062698.v964276 {w v : Valuation F Γ} {g h : F} (h1 : w062698 w v g) (h2 : w062698 w v h) :
    w062698 w v (g / h) := by
  rw [div_eq_mul_inv]; exact h1.mul h2.v308409

theorem w062698.pow {w v : Valuation F Γ} {g : F} (h1 : w062698 w v g) (n : ℕ) : w062698 w v (g ^ n) := by
  unfold w062698 at *
  rw [map_pow, map_pow, w650837, w650837, h1]

theorem w062698.v480196 {w v : Valuation F Γ} {g : F} (h1 : w062698 w v g) : w062698 w v (-g) := by
  unfold w062698 at *
  rw [Valuation.map_neg, Valuation.map_neg]; exact h1

theorem w062698.v122109 {w v : Valuation F Γ} : w062698 w v (1 : F) := by
  unfold w062698; rw [map_one, map_one]

theorem w062698.w220534 {w v : Valuation F Γ} (hw : ∀ c : K, w875373 (w (algebraMap K F c)) = 0)
    (w573381 : ∀ c : K, w875373 (v (algebraMap K F c)) = 0) (c : K) : w062698 w v (algebraMap K F c) := by
  unfold w062698; rw [hw c, w573381 c]

theorem w062698.v284890 {w v : Valuation F Γ} (hw : ∀ c : K, w875373 (w (algebraMap K F c)) = 0)
    (w573381 : ∀ c : K, w875373 (v (algebraMap K F c)) = 0) (n : ℕ) : w062698 w v (n : F) := by
  rw [← map_natCast (algebraMap K F) n]; exact w062698.w220534 hw w573381 _

theorem w062698.v509348 {w v : Valuation F Γ} (hw : ∀ c : K, w875373 (w (algebraMap K F c)) = 0)
    (w573381 : ∀ c : K, w875373 (v (algebraMap K F c)) = 0) (n : ℕ) [n.AtLeastTwo] :
    w062698 w v (OfNat.ofNat n : F) := by
  rw [← map_ofNat (algebraMap K F) n]; exact w062698.w220534 hw w573381 _

theorem w493035 {L : List F} {x : F} (hx : x ∈ L) {N : ℕ} (hN : 1 ≤ N) :
    x ∈ w111896 N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
  · by_cases h : j = i <;> simp [h] <;> omega
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem w467370 {L : List F} {x y : F} (hx : x ∈ L) (hy : y ∈ L) (hy0 : y ≠ 0) {N : ℕ}
    (hN : 1 ≤ N) : x / y ∈ w111896 N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hy
  by_cases hij : i = j
  · subst hij
    exact ⟨fun _ => 0, fun _ => by simp, by simpa using hy0⟩
  refine ⟨fun k => if k = i then 1 else if k = j then -1 else 0, fun k => ?_, ?_⟩
  · have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
    by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2, Ne.symm hij] <;> omega
  · rw [Fintype.prod_eq_mul i j hij]
    · simp [Ne.symm hij, div_eq_mul_inv]
    · intro k hk; simp [hk.1, hk.2]

def w840301 (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) : List F :=
  w559789.w083519 D δ u ++ (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ =>
    w721339 D δ (u ∘ σ) :: w793085 D δ (u ∘ σ) :: [0, 1, 1 / 7, 1 / 8].flatMap fun c =>
      [v930430 D (u ∘ σ) c, w281531 D δ (u ∘ σ) c]

theorem w646208 (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) :
    v013067 D δ u = w111896 100 (w840301 D δ u) := rfl

variable {D : Derivation K F F} {δ : F → F} {u : Fin 4 → F}

theorem w143030 {g : F} (hg : g ∈ w840301 D δ u) : g ∈ v013067 D δ u := by
  rw [w646208]; exact w493035 hg (by norm_num)

theorem w948925 {x y : F} (hx : x ∈ w840301 D δ u) (hy : y ∈ w840301 D δ u) (hy0 : y ≠ 0) :
    x / y ∈ v013067 D δ u := by
  rw [w646208]; exact w467370 hx hy hy0 (by norm_num)

theorem w733616 (i : Fin 4) : u i ∈ w840301 D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))

theorem w641827 (i j : Fin 4) : u i + u j ∈ w840301 D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _
        (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))

theorem w563498 (i j : Fin 4) : v407895 D (u i / u j) ∈ w840301 D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _
        (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))

theorem w791705 (σ : Perm (Fin 4)) {g : F}
    (hg : g ∈ w721339 D δ (u ∘ σ) :: w793085 D δ (u ∘ σ) :: ([0, 1, 1 / 7, 1 / 8] : List F).flatMap
      fun c => [v930430 D (u ∘ σ) c, w281531 D δ (u ∘ σ) c]) : g ∈ w840301 D δ u := by
  unfold w840301
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨⇑σ, ?_, hg⟩)
  simp

theorem w394175 (σ : Perm (Fin 4)) : w721339 D δ (u ∘ σ) ∈ w840301 D δ u := w791705 σ (by simp)

theorem w621456 (σ : Perm (Fin 4)) : w793085 D δ (u ∘ σ) ∈ w840301 D δ u := w791705 σ (by simp)

theorem w625838 (σ : Perm (Fin 4)) {c : F} (hc : c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) :
    v930430 D (u ∘ σ) c ∈ w840301 D δ u :=
  w791705 σ (by rcases hc with rfl | rfl | rfl | rfl <;> simp)

theorem w256044 (σ : Perm (Fin 4)) {c : F} (hc : c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) :
    w281531 D δ (u ∘ σ) c ∈ w840301 D δ u :=
  w791705 σ (by rcases hc with rfl | rfl | rfl | rfl <;> simp)

end

end w440416


namespace w440416

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  {v : Valuation F Γ} {δ : F → F} {t : F}

theorem w796995 (H : Loc D v δ t) : 0 < v t ∧ 1 ≤ (v t)⁻¹ := by
  have h0 : v t ≠ 0 := (Valuation.ne_zero_iff v).2 H.t0
  have hp : 0 < v t := lt_of_le_of_ne zero_le (Ne.symm h0)
  exact ⟨hp, (one_le_inv₀ hp).2 H.lt.le⟩

theorem w140705 {x y : F} {a b : Γ} (hx : v x ≤ a) (hy : v y ≤ b) : v (x * y) ≤ a * b := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem w205072 {x y : F} (hy : v y = 1) : v (x / y) = v x := by
  rw [map_div₀, hy, div_one]

theorem w765578 {x : F} (hx : v x ≤ 1) : v (x / t) ≤ (v t)⁻¹ := by
  rw [map_div₀, div_eq_mul_inv]; exact mul_le_of_le_one_left' hx

theorem w648565 (H : Loc D v δ t) {n : ℕ} (hn : (n : F) ≠ 0) : v (n : F) = 1 := by
  have e : (n : F) = algebraMap K F (n : K) := (map_natCast (algebraMap K F) n).symm
  rw [e]
  exact H.w220534 _ (fun h => hn (by rw [e, h, map_zero]))

theorem w544051 [CharZero F] (H : Loc D v δ t) : v (2 : F) = 1 := by
  have h := w648565 H (n := 2) (by norm_num)
  simpa using h

theorem w052223 (H : Loc D v δ t) {g : F} (hg : g ≠ 0) : v (v407895 D g) ≤ (v t)⁻¹ := by
  have w573381 : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  unfold v407895
  rw [map_div₀, div_eq_mul_inv]
  calc v (D g) * (v g)⁻¹ ≤ v g * (v t)⁻¹ * (v g)⁻¹ := mul_le_mul' (H.D1 g) le_rfl
    _ = (v t)⁻¹ := by rw [mul_right_comm, mul_inv_cancel₀ w573381, one_mul]

theorem w738625 (H : Loc D v δ t) {g : F} (hg : v g = 1) : v (v407895 D g) ≤ 1 := by
  unfold v407895; rw [map_div₀, hg, div_one]; exact H.w109557 g hg.le

theorem w015698 (H : Loc D v δ t) {g : F} (hg : g ≠ 0) : v (δ g / g) ≤ 1 := by
  have w573381 : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  rw [map_div₀, div_eq_mul_inv]
  calc v (δ g) * (v g)⁻¹ ≤ v g * (v g)⁻¹ := mul_le_mul' (H.δle g) le_rfl
    _ = 1 := mul_inv_cancel₀ w573381

theorem w134118 {g G : F} (hg : g ≠ 0) (hG : G ≠ 0) :
    symbol D δ g G = δ g / g * v407895 D G - δ G / G * v407895 D g := by
  unfold symbol v407895; field_simp

theorem w669570 [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (hl : v (lam D b) = 1) (B : Γ) (hB : 1 ≤ B) (hom : v (v407895 D (b 0 / b 1)) ≤ B) :
    v (w721339 D δ b) ≤ B := by
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  unfold w721339 w403562
  rw [w205072 hl, w205072 (w544051 H), w134118 hg hG]
  apply Valuation.map_sub_le
  · calc _ ≤ 1 * 1 := w140705 (w015698 H hg) (show v (v407895 D (b 1 / b 3)) ≤ 1 from le_of_eq hl)
      _ ≤ B := by rw [one_mul]; exact hB
  · calc _ ≤ 1 * B := w140705 (w015698 H hG) hom
      _ = B := one_mul B

theorem w841339 (H : Loc D v δ t) (b : Fin 4 → F) (hl : v (lam D b) = 1)
    (htA : v (w563421 D b) ≤ (v t)⁻¹) (c : F) (hc : v c ≤ 1) :
    v (v930430 D b c) ≤ (v t)⁻¹ * (v t)⁻¹ := by
  have hP := (w796995 H).2
  unfold v930430
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · calc v (w563421 D b) ≤ (v t)⁻¹ * 1 := by rw [mul_one]; exact htA
      _ ≤ _ := mul_le_mul' le_rfl hP
  · rw [w205072 hl]
    calc v (D (w563421 D b)) ≤ v (w563421 D b) * (v t)⁻¹ := H.D1 _
      _ ≤ _ := mul_le_mul' htA le_rfl
  · calc _ ≤ 1 * ((v t)⁻¹ * (v t)⁻¹) :=
        w140705 hc (by rw [map_pow, sq]; exact mul_le_mul' htA htA)
      _ = _ := one_mul _

theorem w862072 (H : Loc D v δ t) (b : Fin 4 → F) (hl : v (lam D b) = 1)
    (htA : v (w563421 D b) ≤ 1) (c : F) (hc : v c ≤ 1) : v (v930430 D b c) ≤ 1 := by
  unfold v930430
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · exact htA
  · rw [w205072 hl]; exact H.w109557 _ htA
  · rw [map_mul, map_pow]; exact mul_le_one' hc (pow_le_one' htA 2)

theorem w111663 [CharZero F] (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) (c : F) :
    w281531 D δ b c = δ (w563421 D b) - δ (b 1 / b 3) / (b 1 / b 3) * (v930430 D b c - w563421 D b) +
      c * w563421 D b * (δ (b 0 / b 1) / (b 0 / b 1)) := by
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have w055743 := hb 0
  have hb1 := hb 1
  have w924906 := hb 3
  have e1 : v407895 D (b 1 / b 3) = lam D b := rfl
  have e2 : v407895 D (b 0 / b 1) = w563421 D b * lam D b := by
    show v407895 D (b 0 / b 1) = v407895 D (b 0 / b 1) / lam D b * lam D b
    field_simp
  unfold w281531 v930430 w721339 w403562
  rw [w134118 hg hG, e1, e2]
  generalize δ (w563421 D b) = w778853
  generalize D (w563421 D b) = w468464
  generalize w563421 D b = T
  field_simp
  ring

theorem w710097 [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (hl : v (lam D b) = 1) (B : Γ) (_hB : 1 ≤ B) (htA : v (w563421 D b) ≤ B) (c : F)
    (hc : v c ≤ 1) : v (w281531 D δ b c) ≤ max (v (v930430 D b c)) B := by
  have w308160 : lam D b ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hl]; exact one_ne_zero)
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  rw [w111663 b hb w308160 c]
  apply Valuation.map_add_le
  apply Valuation.map_sub_le
  · exact ((H.δle _).trans htA).trans (le_max_right _ _)
  · calc _ ≤ 1 * max (v (v930430 D b c)) B :=
        w140705 (w015698 H hG) (Valuation.map_sub_le v (le_max_left _ _) (htA.trans (le_max_right _ _)))
      _ = _ := one_mul _
  · calc _ ≤ 1 * B * 1 := w140705 (w140705 hc htA) (w015698 H hg)
      _ ≤ _ := by rw [one_mul, mul_one]; exact le_max_right _ _

theorem w609379 [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (m : ℕ)
    (hm0 : 0 < m) (hm : v (b 0 / b 1) = v t ^ m) (hl : v (lam D b) = 1) :
    v (v930430 D b ((m : F)⁻¹)) ≤ (v t)⁻¹ := by
  obtain ⟨hp, hP⟩ := w796995 H
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have w846707 := H.t0
  have w118301 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have w308160 : lam D b ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hl]; exact one_ne_zero)
  obtain ⟨h, hh⟩ : ∃ h, h = b 0 / b 1 / t ^ m := ⟨_, rfl⟩
  have w735866 : v h = 1 := by
    rw [hh, map_div₀, hm, map_pow, div_self (pow_ne_zero _ hp.ne')]
  have h0 : h ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [w735866]; exact one_ne_zero)
  have w923299 : b 0 / b 1 = t ^ m * h := by
    rw [hh]; field_simp
  obtain ⟨β, hβ⟩ : ∃ β, β = D h / h := ⟨_, rfl⟩
  have hO : v407895 D (b 0 / b 1) = m * D t / t + β := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hβ]
    unfold v407895
    rw [w923299, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have w886360 : D (v407895 D (b 0 / b 1)) = m * D (D t) / t - m * D t ^ 2 / t ^ 2 + D β := by
    rw [hO, map_add D, Derivation.leibniz_div, Derivation.leibniz, Derivation.map_natCast]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have w100591 : v930430 D b ((m : F)⁻¹) = (m * D t / t + β) / lam D b -
      (m * D t / t + β) * D (lam D b) / lam D b ^ 3 +
      (m * D (D t) / t + 2 * D t * β / t + D β + β ^ 2 / m) / lam D b ^ 2 := by
    have htA : w563421 D b = v407895 D (b 0 / b 1) / lam D b := rfl
    unfold v930430
    rw [htA, Derivation.leibniz_div, w886360, hO]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [w100591]
  have w378312 : v (D t) ≤ 1 := H.w109557 t H.lt.le
  have w777872 : v (D (D t)) ≤ 1 := H.w109557 _ w378312
  have w195375 : v β ≤ 1 := by rw [hβ, map_div₀, w735866, div_one]; exact H.w109557 h w735866.le
  have w509188 : v (D β) ≤ 1 := H.w109557 _ w195375
  have hvm : v (m : F) = 1 := w648565 H w118301
  have w594065 : v (m * D t / t + β) ≤ (v t)⁻¹ := by rw [← hO]; exact w052223 H hg
  have w785565 : v (D (lam D b)) ≤ 1 := H.w109557 _ hl.le
  have w491648 : v (lam D b ^ 3) = 1 := by rw [map_pow, hl, one_pow]
  have w667311 : v (lam D b ^ 2) = 1 := by rw [map_pow, hl, one_pow]
  apply Valuation.map_add_le
  apply Valuation.map_sub_le
  · rw [w205072 hl]; exact w594065
  · rw [w205072 w491648]
    calc _ ≤ (v t)⁻¹ * 1 := w140705 w594065 w785565
      _ = _ := mul_one _
  · rw [w205072 w667311]
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · apply w765578
      calc _ ≤ 1 * 1 := w140705 hvm.le w777872
        _ = 1 := one_mul 1
    · apply w765578
      calc _ ≤ 1 * 1 * 1 := w140705 (w140705 (w544051 H).le w378312) w195375
        _ = 1 := by rw [one_mul, one_mul]
    · exact w509188.trans hP
    · rw [map_div₀, hvm, div_one, map_pow]; exact (pow_le_one' w195375 2).trans hP

theorem w239382 [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (m : ℕ)
    (hm : v (b 0 / b 1) = v t ^ m) (w385820 : v (b 1 / b 3) = 1) (hl : v (lam D b) = 1) :
    v (w563421 D b) ≤ (v t)⁻¹ ∧ v (w721339 D δ b) ≤ (v t)⁻¹ ∧
    (∀ c : F, v c ≤ 1 → v (v930430 D b c) ≤ (v t ^ 2)⁻¹) ∧
    (∀ c : F, v c ≤ 1 → v (w281531 D δ b c) ≤ max (v (v930430 D b c)) (v t)⁻¹) ∧
    (m = 0 → v (w563421 D b) ≤ 1 ∧ v (w721339 D δ b) ≤ 1 ∧
      ∀ c : F, v c ≤ 1 → v (v930430 D b c) ≤ 1 ∧ v (w281531 D δ b c) ≤ 1) ∧
    (0 < m → v (v930430 D b ((m : F)⁻¹)) ≤ (v t)⁻¹) := by
  obtain ⟨hp, hP⟩ := w796995 H
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have htA : v (w563421 D b) ≤ (v t)⁻¹ := by
    show v (v407895 D (b 0 / b 1) / lam D b) ≤ _
    rw [w205072 hl]; exact w052223 H hg
  refine ⟨htA, w669570 H b hb hl _ hP (w052223 H hg), fun c hc => ?_,
    fun c hc => w710097 H b hb hl _ hP htA c hc, fun h0 => ?_,
    fun hm0 => w609379 H b hb m hm0 hm hl⟩
  · rw [← inv_pow, sq]; exact w841339 H b hl htA c hc
  · have hm1 : v (b 0 / b 1) = 1 := by rw [hm, h0, pow_zero]
    have hom : v (v407895 D (b 0 / b 1)) ≤ 1 := w738625 H hm1
    have w817560 : v (w563421 D b) ≤ 1 := by
      show v (v407895 D (b 0 / b 1) / lam D b) ≤ _
      rw [w205072 hl]; exact hom
    refine ⟨w817560, w669570 H b hb hl 1 le_rfl hom, fun c hc => ⟨w862072 H b hl w817560 c hc, ?_⟩⟩
    exact (w710097 H b hb hl 1 le_rfl w817560 c hc).trans (max_le (w862072 H b hl w817560 c hc) le_rfl)

end

end w440416

namespace w440416

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem v585129 {a : Γ} (h : a ≠ 0) : 0 < a := lt_of_le_of_ne zero_le' (Ne.symm h)

theorem w076531 (v : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w875373 (v (x * y)) = w875373 (v x) + w875373 (v y) := by
  rw [map_mul]; exact w295601 ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy)

theorem w751316 (v : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w875373 (v (x / y)) = w875373 (v x) - w875373 (v y) := by
  rw [map_div₀]; exact w752792 ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy)

theorem w845231 (v : Valuation F Γ) (x : F) (n : ℕ) : w875373 (v (x ^ n)) = n * w875373 (v x) := by
  rw [map_pow]; exact w650837 _ n


def w929975 : Perm (Fin 4) := swap 0 2 * swap 1 3

theorem w623313 (f : Fin 4 → F) : w023256 f = f ∘ w929975 := by
  funext i; fin_cases i <;> rfl

theorem w055391 (f : Fin 4 → F) : w023256 (w023256 f) = f := by
  funext i; fin_cases i <;> rfl

theorem w245505 (u : Fin 4 → F) (τ : Perm (Fin 4)) : w023256 (u ∘ τ) = u ∘ ⇑(τ * w929975) := by
  rw [w623313, Perm.coe_mul]; rfl

theorem w046069 (w : Valuation F Γ) (f : Fin 4 → F) (i : Fin 4) : w (f i) ≤ n746359 w f :=
  Finset.le_sup (f := fun j => w (f j)) (Finset.mem_univ i)

theorem w396304 (w : Valuation F Γ) (f : Fin 4 → F) : ∃ i, n746359 w f = w (f i) := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun j => w (f j))
  exact ⟨i, h⟩

theorem w641135 (w : Valuation F Γ) (f : Fin 4 → F) (τ : Perm (Fin 4)) :
    n746359 w (f ∘ τ) = n746359 w f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => w046069 w f (τ i)
  · refine Finset.sup_le fun i _ => ?_
    have := w046069 w (f ∘ τ) (τ.symm i)
    simpa using this

theorem w196516 {w : Valuation F Γ} {b : Fin 4 → F} (w254759 : w (b 0) ≤ w (b 1))
    (h23 : w (b 2) ≤ w (b 3)) : n746359 w b = w (b 1) ∨ n746359 w b = w (b 3) := by
  obtain ⟨i, hi⟩ := w396304 w b
  match i, hi with
  | 0, hi => exact Or.inl (le_antisymm (hi.trans_le w254759) (w046069 w b 1))
  | 1, hi => exact Or.inl hi
  | 2, hi => exact Or.inr (le_antisymm (hi.trans_le h23) (w046069 w b 3))
  | 3, hi => exact Or.inr hi

theorem w962355 {g : F} (hg : g ≠ 0) : v407895 D g⁻¹ = -v407895 D g := by
  simp only [v407895, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

structure v879065 (D : Derivation K F F) (w v : Valuation F Γ) (δ : F → F) (t : F)
    (u : Fin 4 → F) : Prop where
  loc : Loc D v δ t
  w835325 : ∀ g, w553964 (v g) = 0
  w326395 : w875373 (v t) = 1
  tr : ∀ g ∈ v013067 D δ u, w875373 (w g) = w875373 (v g) ∧ (w g ≤ 1 → v g ≤ 1)
  w127315 : ∀ c : K, w875373 (w (algebraMap K F c)) = 0
  w427383 : ∀ c : K, w875373 (v (algebraMap K F c)) = 0
  w372568 : w 7 = 1
  ne : ∀ i, u i ≠ 0
  off : ∀ i j, i ≠ j → u i + u j ≠ 0
  w156992 : ∀ i, w875373 (v (u i)) - w875373 (n746359 v u) = 0 ∨ 7 ≤ w875373 (v (u i)) - w875373 (n746359 v u)

section
variable [CharZero F] {w v : Valuation F Γ} {δ : F → F} {t : F} {u : Fin 4 → F}

theorem v879065.w330209 (E : v879065 D w v δ t u) {g : F} (hg : g ∈ w840301 D δ u) : w062698 w v g :=
  (E.tr g (w143030 hg)).1

theorem v879065.w902978 (E : v879065 D w v δ t u) (n : ℕ) : w062698 w v (n : F) := by
  have := w062698.w220534 E.w127315 E.w427383 (n : K); simpa using this

theorem v879065.v759039 (E : v879065 D w v δ t u) {x : F} (n : ℤ) :
    v x ≤ v t ^ n ↔ (x ≠ 0 → n ≤ w875373 (v x)) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [w495607 E.w835325 E.w326395 hx]; exact ⟨fun h _ => h, fun h => h hx⟩

theorem v879065.w947265 (E : v879065 D w v δ t u) {x : F} (h : v x ≤ 1) (hx : x ≠ 0) : 0 ≤ w875373 (v x) :=
  (E.v759039 0).1 (by rwa [zpow_zero]) hx

theorem v879065.w791527 (E : v879065 D w v δ t u) {x : F} (h : v x ≤ (v t)⁻¹) (hx : x ≠ 0) :
    -1 ≤ w875373 (v x) :=
  (E.v759039 (-1)).1 (by rwa [zpow_neg_one]) hx

theorem v879065.w878283 (E : v879065 D w v δ t u) {x : F} (h : v x ≤ (v t ^ 2)⁻¹) (hx : x ≠ 0) :
    -2 ≤ w875373 (v x) :=
  (E.v759039 (-2)).1 (by simpa [zpow_neg] using h) hx

theorem v879065.w687516 (E : v879065 D w v δ t u) {n : ℕ} (hn : n ≠ 0) : v (n : F) = 1 := by
  have ho : w875373 (v (n : F)) = 0 := by have := E.w427383 (n : K); simpa using this
  rw [w778248 E.w835325 E.w326395 (Nat.cast_ne_zero.2 hn), ho, zpow_zero]

theorem v879065.v746011 (E : v879065 D w v δ t u) {x y : F} (hx : x ∈ w840301 D δ u) (hy : y ∈ w840301 D δ u)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : w875373 (v y) < w875373 (v x)) : w x < w y := by
  by_contra hc
  simp only [not_lt] at hc
  have h1 : w (y / x) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (v585129 ((Valuation.ne_zero_iff w).2 hx0))]; exact hc
  have h2 := (E.tr _ (w948925 hy hx hx0)).2 h1
  have h3 := E.w947265 h2 (div_ne_zero hy0 hx0)
  rw [w751316 v hy0 hx0] at h3
  omega

theorem v879065.w345801 (E : v879065 D w v δ t u) {x y : F} (hx : x ∈ w840301 D δ u) (hy : y ∈ w840301 D δ u)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : w x ≤ w y) : w875373 (v y) ≤ w875373 (v x) := by
  by_contra hc; simp only [not_le] at hc
  exact absurd h (not_le.2 (E.v746011 hy hx hy0 hx0 hc))

theorem v879065.w933890 (E : v879065 D w v δ t u) {x : F} (hx : w062698 w v x)
    (h : x ≠ 0 → 0 ≤ w875373 (v x)) : 0 ≤ w875373 (w x) := by
  by_cases h0 : x = 0
  · rw [h0, map_zero, w802239]
  · rw [show w875373 (w x) = w875373 (v x) from hx]; exact h h0

theorem v879065.w354250 (E : v879065 D w v δ t u) {a c : F} (ha : w062698 w v a) (hc : w062698 w v c)
    (hac : w062698 w v (a + c)) (hlt : v a < v c) : w (a + c) = w c := by
  have ha' : w875373 (w a) = w875373 (v a) := ha
  have hc' : w875373 (w c) = w875373 (v c) := hc
  have w910096 : w875373 (w (a + c)) = w875373 (v (a + c)) := hac
  by_cases ha0 : a = 0
  · rw [ha0, zero_add]
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero] at hlt; exact not_lt_zero hlt
  have w641069 : v (a + c) = v c := Valuation.map_add_eq_of_lt_right v hlt
  have w088828 : w875373 (v a) ≠ w875373 (v c) := by
    intro h
    exact hlt.ne (w956040 ((Valuation.ne_zero_iff v).2 ha0) ((Valuation.ne_zero_iff v).2 hc0)
      (by rw [E.w835325, E.w835325]) h)
  rcases lt_trichotomy (w a) (w c) with h | h | h
  · exact Valuation.map_add_eq_of_lt_right w h
  · exact absurd (by rw [← ha', ← hc', h]) w088828
  · exfalso
    have h1 : w (a + c) = w a := Valuation.map_add_eq_of_lt_left w h
    apply w088828
    rw [← ha', ← h1, w910096, w641069]

theorem v879065.v485862 (E : v879065 D w v δ t u) (i : Fin 4) : w875373 (n746359 v u) ≤ w875373 (v (u i)) := by
  rcases E.w156992 i with h | h <;> omega

theorem v879065.v745486 (E : v879065 D w v δ t u) : ∃ j, w875373 (n746359 v u) = w875373 (v (u j)) := by
  obtain ⟨j, hj⟩ := w396304 v u; exact ⟨j, by rw [hj]⟩

theorem w812688 {δ : F → F} {b : Fin 4 → F} {τ : Perm (Fin 4)} (hb : b = u ∘ τ) (i : Fin 4) :
    b i ∈ w840301 D δ u := by
  rw [hb]; exact w733616 (τ i)

theorem v879065.w557745 (E : v879065 D w v δ t u) {b : Fin 4 → F} {τ : Perm (Fin 4)} (hb : b = u ∘ τ)
    (i : Fin 4) : b i ≠ 0 ∧ w875373 (n746359 v u) ≤ w875373 (v (b i)) ∧
      (w875373 (v (b i)) - w875373 (n746359 v u) = 0 ∨ 7 ≤ w875373 (v (b i)) - w875373 (n746359 v u)) := by
  subst hb; exact ⟨E.ne _, E.v485862 (τ i), E.w156992 (τ i)⟩

theorem v879065.w062016 (E : v879065 D w v δ t u) {b : Fin 4 → F} {τ : Perm (Fin 4)} (hb : b = u ∘ τ)
    {j : Fin 4} (hj : ∀ i, w (b i) ≤ w (b j)) : w875373 (v (b j)) = w875373 (n746359 v u) := by
  obtain ⟨k, hk⟩ := E.v745486
  have h1 : w875373 (v (b j)) ≤ w875373 (v (b (τ.symm k))) :=
    E.w345801 (w812688 hb _) (w812688 hb _) (E.w557745 hb _).1 (E.w557745 hb _).1 (hj _)
  have h2 : b (τ.symm k) = u k := by rw [hb]; simp
  rw [h2] at h1
  have := (E.w557745 hb j).2.1
  omega

theorem w837950 {v : Valuation F Γ} {δ : F → F} {t : F} (H : Loc D v δ t) (h2 : v (2 : F) = 1)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : v (w403562 D δ g h) ≤ (v t)⁻¹ := by
  have w173606 := (Valuation.ne_zero_iff v).2 hg
  have w735866 := (Valuation.ne_zero_iff v).2 hh
  have hnum : v (δ g * D h - δ h * D g) ≤ v g * v h * (v t)⁻¹ := by
    apply Valuation.map_sub_le
    · rw [map_mul]
      calc v (δ g) * v (D h) ≤ v g * (v h * (v t)⁻¹) := mul_le_mul' (H.δle g) (H.D1 h)
        _ = v g * v h * (v t)⁻¹ := (mul_assoc _ _ _).symm
    · rw [map_mul]
      calc v (δ h) * v (D g) ≤ v h * (v g * (v t)⁻¹) := mul_le_mul' (H.δle h) (H.D1 g)
        _ = v g * v h * (v t)⁻¹ := by rw [← mul_assoc, mul_comm (v h)]
  have hgh : v g * v h ≠ 0 := mul_ne_zero w173606 w735866
  simp only [w403562, symbol, map_div₀, map_mul, h2, div_one]
  calc v (δ g * D h - δ h * D g) / (v g * v h) ≤ v g * v h * (v t)⁻¹ / (v g * v h) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hnum le_rfl
    _ = (v t)⁻¹ := by rw [mul_comm (v g * v h), mul_div_assoc, div_self hgh, mul_one]

theorem v879065.w876683 (E : v879065 D w v δ t u) (τ : Perm (Fin 4)) {b : Fin 4 → F} (hb : b = u ∘ τ)
    {L Θ : Γ} (w254759 : w (b 0) ≤ w (b 1)) (h3 : w (b 3) = n746359 w b) (hH : w960669 D w δ b Θ)
    (hΘ : Θ ≠ 0) (w248932 : w875373 Θ = 0) (hL : w (lam D b) = L) (w270582 : w875373 L = 0) (w262360 : L ≠ 0) :
    w875373 (v (b 1)) = w875373 (v (b 3)) := by
  have w034423 : ∀ i, b i ∈ w840301 D δ u := w812688 hb
  have bne : ∀ i, b i ≠ 0 := fun i => (E.w557745 hb i).1
  have w058865 : ∀ i, w062698 w v (b i) := fun i => E.w330209 (w034423 i)
  have w492195 : w875373 (v (b 3)) = w875373 (n746359 v u) := E.w062016 hb (j := 3) (fun i => h3 ▸ w046069 w b i)
  have h13 : w875373 (v (b 3)) ≤ w875373 (v (b 1)) :=
    E.w345801 (w034423 1) (w034423 3) (bne 1) (bne 3) (h3 ▸ w046069 w b 1)
  have w754179 : w875373 (v (b 1)) ≤ w875373 (v (b 0)) := E.w345801 (w034423 0) (w034423 1) (bne 0) (bne 1) w254759
  have hk := (E.w557745 hb 1).2.2
  have w117642 : w875373 (w (b 1 / b 3)) = w875373 (v (b 1 / b 3)) := (w058865 1).v964276 (w058865 3)
  have w344057 : w875373 (w (lam D b)) = w875373 (v (lam D b)) := by
    have : w062698 w v (lam D b) := by rw [hb]; exact E.w330209 (w563498 (τ 1) (τ 3))
    exact this
  have w308160 : lam D b ≠ 0 := by intro h0; rw [h0, map_zero] at hL; exact w262360 hL.symm
  have hlo : w875373 (v (lam D b)) = 0 := by rw [← w344057, hL, w270582]
  have w890304 : w (b 1 / b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero (bne 1) (bne 3))
  have hlast := (hH h3).2.2.2.2
  split_ifs at hlast with hA
  · have w966046 : b 1 * w793085 D δ b / lam D b ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_pow two_ne_zero] at hlast
      exact mul_ne_zero hΘ w890304 hlast.symm
    have tX : w875373 (w (b 1 * w793085 D δ b / lam D b)) = w875373 (v (b 1 * w793085 D δ b / lam D b)) := by
      have : w062698 w v (w793085 D δ b) := by rw [hb]; exact E.w330209 (w621456 τ)
      have : w062698 w v (lam D b) := w344057
      exact ((w058865 1).mul ‹w062698 w v (w793085 D δ b)›).v964276 this
    have he := congrArg w875373 hlast
    rw [w650837, w295601 hΘ w890304, w248932, w117642, tX, w751316 v (bne 1) (bne 3)] at he
    have hs0 : b 0 + b 1 ≠ 0 := by rw [hb]; exact E.off _ _ (by simp)
    have w736210 : b 1 / b 3 ≠ 0 := div_ne_zero (bne 1) (bne 3)
    have w152520 : (b 0 + b 1) / b 3 ≠ 0 := div_ne_zero hs0 (bne 3)
    have hXe : b 1 * w793085 D δ b / lam D b =
        (b 0 + b 1) * w403562 D δ (b 1 / b 3) ((b 0 + b 1) / b 3) / (b 3 * lam D b) := by
      have := bne 1; have := bne 3
      simp only [w793085]; field_simp
    have hj0 : w403562 D δ (b 1 / b 3) ((b 0 + b 1) / b 3) ≠ 0 := by
      intro h0; apply w966046; rw [hXe, h0]; ring
    have w246939 := E.w791527 (w837950 E.loc (by simpa using E.w687516 (n := 2) (by norm_num)) w736210 w152520) hj0
    have w718680 : w875373 (v (b 1)) ≤ w875373 (v (b 0 + b 1)) := by
      refine (E.v759039 _).1 ?_ hs0
      apply Valuation.map_add_le
      · exact (E.v759039 _).2 (fun _ => w754179)
      · exact (E.v759039 _).2 (fun _ => le_refl _)
    rw [hXe, w751316 v (mul_ne_zero hs0 hj0) (mul_ne_zero (bne 3) w308160), w076531 v hs0 hj0,
      w076531 v (bne 3) w308160, hlo] at he
    omega
  · have he := congrArg w875373 hlast
    rw [w117642, w248932, w751316 v (bne 1) (bne 3)] at he
    omega

theorem v879065.w499420 (E : v879065 D w v δ t u) (τ : Perm (Fin 4)) {b : Fin 4 → F} (hb : b = u ∘ τ)
    {L Θ : Γ} (w254759 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (hS : w (b 0 + b 1) < n746359 w b) (hsum : w (b 2 + b 3) = w (b 0 + b 1))
    (hH : w960669 D w δ b Θ) (w837062 : w960669 D w δ (w023256 b) Θ) (hΘ : Θ ≠ 0) (w248932 : w875373 Θ = 0)
    (hL : w (lam D b) = L) (hL' : w (lam D (w023256 b)) = L) (w262360 : L ≠ 0) (w270582 : w875373 L = 0) :
    w875373 (w (b 1 / b 3)) = 0 ∧ 0 ≤ w875373 (w822701 D w δ b) ∧
    (8 ∣ w875373 (w (b 0 / b 1)) → 0 ≤ w875373 (w (b 0 / b 1 * w563421 D b ^ 8)) ∧
      0 ≤ w875373 (w (b 0 / b 1 * w721339 D δ b ^ 8))) ∧
    (w (b 0) < w (b 1) → w (b 2) = w (b 3)) ∧
    (w (b 2) = w (b 3) → 0 ≤ w875373 (w574720 D w b)) ∧
    (w875373 (w (b 0 / b 1)) ≠ 0 → w (b 0) < w (b 1) ∧
      (w822701 D w δ b ≠ 0 → w875373 (w822701 D w δ b) = 0 → w875373 (w (b 0 / b 1)) = 8 ∧
        w822701 D w δ b = w (b 0 * b 1 * (w563421 D b * w721339 D δ b / 4) ^ 4 / b 3 ^ 2) ∧
        w574720 D w b = w (b 0 * b 1 * (w563421 D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
      (w574720 D w b ≠ 0 → w875373 (w574720 D w b) = 0 → w875373 (w (b 0 / b 1)) = 8 ∧
        w574720 D w b = w (b 0 * b 1 * (w563421 D b ^ 2 / 8) ^ 4 / b 3 ^ 2))) := by
  have w034423 : ∀ i, b i ∈ w840301 D δ u := w812688 hb
  have bne : ∀ i, b i ≠ 0 := fun i => (E.w557745 hb i).1
  have w058865 : ∀ i, w062698 w v (b i) := fun i => E.w330209 (w034423 i)
  have hA : w875373 (v (b 1)) = w875373 (v (b 3)) := by
    rcases w196516 w254759 h23 with h | h
    · have hb' : w023256 b = u ∘ ⇑(τ * w929975) := by rw [hb, w245505]
      have hn : n746359 w (w023256 b) = n746359 w b := by rw [w623313, w641135]
      have h' := E.w876683 (τ * w929975) hb' (L := L)  (Θ := Θ) h23 (by rw [hn]; exact h.symm) w837062 hΘ
        w248932 hL' w270582 w262360
      exact h'.symm
    · exact E.w876683 τ hb w254759 h.symm hH hΘ w248932 hL w270582 w262360
  have w709795 : w875373 (v (b 1)) = w875373 (n746359 v u) := by
    rcases w196516 w254759 h23 with h | h
    · exact E.w062016 hb (j := 1) (fun i => h ▸ w046069 w b i)
    · rw [hA]; exact E.w062016 hb (j := 3) (fun i => h ▸ w046069 w b i)
  have w492195 : w875373 (v (b 3)) = w875373 (n746359 v u) := by rw [← hA]; exact w709795
  have w754179 : w875373 (v (b 1)) ≤ w875373 (v (b 0)) := E.w345801 (w034423 0) (w034423 1) (bne 0) (bne 1) w254759
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = w875373 (v (b 0)) - w875373 (n746359 v u) :=
    ⟨(w875373 (v (b 0)) - w875373 (n746359 v u)).toNat, Int.toNat_of_nonneg (by omega)⟩
  have w321957 : m = 0 ∨ 7 ≤ m := by have := (E.w557745 hb 0).2.2; omega
  have hom : w875373 (v (b 0 / b 1)) = m := by rw [w751316 v (bne 0) (bne 1), w709795, hm]
  have w554065 : w875373 (w (b 0 / b 1)) = m := by
    have : w875373 (w (b 0 / b 1)) = w875373 (v (b 0 / b 1)) := (w058865 0).v964276 (w058865 1)
    rw [this, hom]
  have hvm : v (b 0 / b 1) = v t ^ m := by
    rw [w778248 E.w835325 E.w326395 (div_ne_zero (bne 0) (bne 1)), hom, zpow_natCast]
  have w829577 : v (b 1 / b 3) = 1 := by
    rw [w778248 E.w835325 E.w326395 (div_ne_zero (bne 1) (bne 3)), w751316 v (bne 1) (bne 3), hA, sub_self,
      zpow_zero]
  have w445784 : w062698 w v (lam D b) := by rw [hb]; exact E.w330209 (w563498 (τ 1) (τ 3))
  have w308160 : lam D b ≠ 0 := by intro h0; rw [h0, map_zero] at hL; exact w262360 hL.symm
  have w013595 : v (lam D b) = 1 := by
    rw [w778248 E.w835325 E.w326395 w308160, ← show w875373 (w (lam D b)) = w875373 (v (lam D b)) from w445784, hL, w270582,
      zpow_zero]
  obtain ⟨w820271, w108479, w122606, w537877, w160042, w056814⟩ := w239382 E.loc b bne m hvm w829577 w013595
  have w892551 : w062698 w v (w563421 D b) := by
    rw [hb]; exact (E.w330209 (w563498 (τ 0) (τ 1))).v964276 (E.w330209 (w563498 (τ 1) (τ 3)))
  have w671277 : w062698 w v (w721339 D δ b) := by rw [hb]; exact E.w330209 (w394175 τ)
  have w186122 : ∀ c : F, (c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) → w062698 w v (v930430 D b c) := by
    intro c hc; rw [hb]; exact E.w330209 (w625838 τ hc)
  have w267890 : ∀ c : F, (c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) → w062698 w v (w281531 D δ b c) := by
    intro c hc; rw [hb]; exact E.w330209 (w256044 τ hc)
  have w121118 : v (1 / 7 : F) = 1 := by
    rw [map_div₀, map_one, show (7 : F) = ((7 : ℕ) : F) by norm_num, E.w687516 (by norm_num), div_one]
  have hv1 : v (1 : F) ≤ 1 := le_of_eq (map_one v)
  have w961853 : v (0 : F) ≤ 1 := by rw [map_zero]; exact zero_le'
  have hlt : 0 < m → w (b 0) < w (b 1) := fun h =>
    E.v746011 (w034423 0) (w034423 1) (bne 0) (bne 1) (by omega)
  have w031746 : m = 7 → v (v930430 D b (1 / 7)) ≤ (v t)⁻¹ := by
    intro h7; have := w056814 (by omega); subst h7; simpa [one_div] using this
  have w709293 : m = 8 → v (v930430 D b (1 / 8)) ≤ (v t)⁻¹ := by
    intro w376869; have := w056814 (by omega); subst w376869; simpa [one_div] using this
  have w124717 : v t ≠ 0 := (Valuation.ne_zero_iff v).2 E.loc.t0
  have hπ : (v t)⁻¹ ≤ (v t ^ 2)⁻¹ := by
    rw [inv_le_inv₀ (v585129 w124717) (v585129 (pow_ne_zero 2 w124717))]
    calc v t ^ 2 = v t * v t := sq _
      _ ≤ v t * 1 := mul_le_mul' le_rfl E.loc.lt.le
      _ = v t := mul_one _
  have w610826 : v t ^ (-1 : ℤ) < v t ^ (-2 : ℤ) :=
    zpow_lt_zpow_right_of_lt_one₀ (v585129 w124717) E.loc.lt (by norm_num)
  have w503594 : v (1 / 8 : F) = 1 := by
    rw [map_div₀, map_one, show (8 : F) = ((8 : ℕ) : F) by norm_num, E.w687516 (by norm_num), div_one]
  have w136275 : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (bne i)
  have w685987 : w062698 w v (56 : F) := by simpa using E.w902978 56
  have w801157 : w062698 w v (28 : F) := by simpa using E.w902978 28
  have w650696 : w875373 (v (56 : F)) = 0 := by
    rw [show (56 : F) = ((56 : ℕ) : F) by norm_num, E.w687516 (by norm_num), w291038]
  have w614429 : w875373 (v (28 : F)) = 0 := by
    rw [show (28 : F) = ((28 : ℕ) : F) by norm_num, E.w687516 (by norm_num), w291038]
  have Ha : w875373 (w (b 1 / b 3)) = 0 := by
    rw [show w875373 (w (b 1 / b 3)) = w875373 (v (b 1 / b 3)) from (w058865 1).v964276 (w058865 3),
      w751316 v (bne 1) (bne 3), hA, sub_self]
  have w902168 : w (b 0) < w (b 1) → n746359 w b = w (b 3) ∧ w (b 2) = w (b 3) := by
    intro h
    have e1 : w (b 0 + b 1) = w (b 1) := Valuation.map_add_eq_of_lt_right w h
    have hn : n746359 w b = w (b 3) := by
      rcases w196516 w254759 h23 with h' | h'
      · rw [e1, h'] at hS; exact absurd hS (lt_irrefl _)
      · exact h'
    refine ⟨hn, ?_⟩
    by_contra w713276
    have h2 : w (b 2) < w (b 3) := lt_of_le_of_ne h23 w713276
    have e2 : w (b 2 + b 3) = w (b 3) := Valuation.map_add_eq_of_lt_right w h2
    rw [e2, e1] at hsum
    rw [e1, hn, hsum] at hS
    exact lt_irrefl _ hS
  have w716904 : 0 ≤ w875373 (w822701 D w δ b) := by
    obtain ⟨j, hj, w813125⟩ : ∃ j, n746359 w b = w (b j) ∧ w875373 (v (b j)) = w875373 (n746359 v u) := by
      rcases w196516 w254759 h23 with h | h
      · exact ⟨1, h, w709795⟩
      · exact ⟨3, h, w492195⟩
    have key : ∀ c : F, (c = 0 ∨ c = 1 / 7) → (0 < m → c = 1 / 7) →
        0 ≤ w875373 (w (b 0 * b 1 * w281531 D δ b c ^ 4) / n746359 w b ^ 2) := by
      intro c hc w672386
      rw [hj, ← map_pow, ← map_div₀]
      have hvc : v c ≤ 1 := by rcases hc with rfl | rfl; exact w961853; exact w121118.le
      have w268332 : w062698 w v (w281531 D δ b c) := w267890 c (by rcases hc with rfl | rfl <;> simp)
      apply E.w933890 ((((w058865 0).mul (w058865 1)).mul (w268332.pow 4)).v964276 ((w058865 j).pow 2))
      intro hx
      have hy0 : w281531 D δ b c ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [w751316 v (mul_ne_zero (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hy0))
        (pow_ne_zero _ (bne j)), w076531 v (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hy0),
        w076531 v (bne 0) (bne 1), w845231, w845231, w813125, w709795]
      rcases w321957 with h0 | h7
      · have := E.w947265 ((w160042 h0).2.2 c hvc).2 hy0
        push_cast; omega
      · by_cases w585491 : m = 7
        · have w704080 := w672386 (by omega); subst w704080
          have h2 : v (w281531 D δ b (1 / 7)) ≤ (v t)⁻¹ :=
            (w537877 (1 / 7) w121118.le).trans (max_le (w031746 w585491) le_rfl)
          have := E.w791527 h2 hy0
          push_cast; omega
        · have h2 : v (w281531 D δ b c) ≤ (v t ^ 2)⁻¹ := (w537877 c hvc).trans (max_le (w122606 c hvc) hπ)
          have := E.w878283 h2 hy0
          push_cast; omega
    unfold w822701
    split_ifs with hc
    · exact key _ (Or.inr rfl) (fun _ => rfl)
    · exact key _ (Or.inl rfl) (fun h => absurd (hlt h) hc)
  have Hc : 8 ∣ w875373 (w (b 0 / b 1)) → 0 ≤ w875373 (w (b 0 / b 1 * w563421 D b ^ 8)) ∧
      0 ≤ w875373 (w (b 0 / b 1 * w721339 D δ b ^ 8)) := by
    intro w376869
    rw [w554065] at w376869
    have w683818 : m = 0 ∨ 8 ≤ m := by omega
    constructor
    · apply E.w933890 (((w058865 0).v964276 (w058865 1)).mul (w892551.pow 8))
      intro hx
      have h0 : w563421 D b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [w076531 v (div_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h0), w845231, hom]
      rcases w683818 with h | h
      · have := E.w947265 (w160042 h).1 h0; push_cast; omega
      · have := E.w791527 w820271 h0; push_cast; omega
    · apply E.w933890 (((w058865 0).v964276 (w058865 1)).mul (w671277.pow 8))
      intro hx
      have h0 : w721339 D δ b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [w076531 v (div_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h0), w845231, hom]
      rcases w683818 with h | h
      · have := E.w947265 (w160042 h).2.1 h0; push_cast; omega
      · have := E.w791527 w108479 h0; push_cast; omega
  have w134706 : w (b 2) = w (b 3) → 0 ≤ w875373 (w574720 D w b) := by
    intro w922609
    have h2n : w875373 (v (b 2)) = w875373 (n746359 v u) := by
      have := congrArg w875373 w922609
      rw [show w875373 (w (b 2)) = w875373 (v (b 2)) from w058865 2,
        show w875373 (w (b 3)) = w875373 (v (b 3)) from w058865 3] at this
      omega
    have key : ∀ c : F, (c = 1 ∨ c = 1 / 7) → (0 < m → c = 1 / 7) →
        0 ≤ w875373 (w (b 0 * b 1 * b 3 * v930430 D b c ^ 4 / b 2 ^ 3)) := by
      intro c hc w672386
      have hvc : v c ≤ 1 := by rcases hc with rfl | rfl; exact hv1; exact w121118.le
      have w268332 : w062698 w v (v930430 D b c) := w186122 c (by rcases hc with rfl | rfl <;> simp)
      apply E.w933890 (((((w058865 0).mul (w058865 1)).mul (w058865 3)).mul (w268332.pow 4)).v964276 ((w058865 2).pow 3))
      intro hx
      have w333658 : v930430 D b c ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      have w334632 := mul_ne_zero (bne 0) (bne 1)
      have w591227 := mul_ne_zero w334632 (bne 3)
      rw [w751316 v (mul_ne_zero w591227 (pow_ne_zero _ w333658)) (pow_ne_zero _ (bne 2)),
        w076531 v w591227 (pow_ne_zero _ w333658), w076531 v w334632 (bne 3), w076531 v (bne 0) (bne 1),
        w845231, w845231, w709795, w492195, h2n]
      rcases w321957 with h0 | h7
      · have := E.w947265 ((w160042 h0).2.2 c hvc).1 w333658
        push_cast; omega
      · by_cases w585491 : m = 7
        · have w704080 := w672386 (by omega); subst w704080
          have := E.w791527 (w031746 w585491) w333658
          push_cast; omega
        · have := E.w878283 (w122606 c hvc) w333658
          push_cast; omega
    unfold w574720
    split_ifs with hc
    · exact key _ (Or.inr rfl) (fun _ => rfl)
    · exact key _ (Or.inl rfl) (fun h => absurd (hlt h) hc)
  have w776185 : w875373 (w (b 0 / b 1)) ≠ 0 → w (b 0) < w (b 1) ∧
      (w822701 D w δ b ≠ 0 → w875373 (w822701 D w δ b) = 0 → w875373 (w (b 0 / b 1)) = 8 ∧
        w822701 D w δ b = w (b 0 * b 1 * (w563421 D b * w721339 D δ b / 4) ^ 4 / b 3 ^ 2) ∧
        w574720 D w b = w (b 0 * b 1 * (w563421 D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
      (w574720 D w b ≠ 0 → w875373 (w574720 D w b) = 0 → w875373 (w (b 0 / b 1)) = 8 ∧
        w574720 D w b = w (b 0 * b 1 * (w563421 D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) := by
    intro w183632
    rw [w554065] at w183632 ⊢
    have mpos : 0 < m := by omega
    have w384946 := hlt mpos
    obtain ⟨hn3, w922609⟩ := w902168 w384946
    have h2n : w875373 (v (b 2)) = w875373 (n746359 v u) := by
      have := congrArg w875373 w922609
      rw [show w875373 (w (b 2)) = w875373 (v (b 2)) from w058865 2,
        show w875373 (w (b 3)) = w875373 (v (b 3)) from w058865 3] at this
      omega
    have w445233 : w822701 D w δ b = w (b 0 * b 1 * w281531 D δ b (1 / 7) ^ 4 / b 3 ^ 2) := by
      unfold w822701; rw [if_pos w384946, hn3, ← map_pow, ← map_div₀]
    have w337609 : w574720 D w b = w (b 0 * b 1 * b 3 * v930430 D b (1 / 7) ^ 4 / b 2 ^ 3) := by
      unfold w574720; rw [if_pos w384946]
    have w688799 : v930430 D b (1 / 7) = v930430 D b (1 / 8) + w563421 D b ^ 2 / 56 := by unfold v930430; ring
    have w337752 : w281531 D δ b (1 / 7) = w281531 D δ b (1 / 8) + w563421 D b * w721339 D δ b / 28 := by
      unfold w281531; ring
    have w733480 := w186122 (1 / 7) (by simp)
    have w181502 := w186122 (1 / 8) (by simp)
    have w868122 := w267890 (1 / 7) (by simp)
    have w530144 := w267890 (1 / 8) (by simp)
    have w581717 : w062698 w v (w563421 D b ^ 2 / 56) := (w892551.pow 2).v964276 w685987
    have w515366 : w062698 w v (w563421 D b * w721339 D δ b / 28) := (w892551.mul w671277).v964276 w801157
    have dom : ∀ x : F, v x ≤ (v t)⁻¹ → ∀ y : F, y ≠ 0 → w875373 (v y) = -2 → v x < v y := by
      intro x hx y hy hyo
      rw [w778248 E.w835325 E.w326395 hy, hyo]
      exact lt_of_le_of_lt (by rwa [zpow_neg_one]) w610826
    have w931033 : m = 8 → w563421 D b ≠ 0 → w875373 (v (w563421 D b)) = -1 →
        w574720 D w b = w (b 0 * b 1 * (w563421 D b ^ 2 / 8) ^ 4 / b 3 ^ 2) := by
      intro w376869 w846707 hto
      have hy : w563421 D b ^ 2 / 56 ≠ 0 := div_ne_zero (pow_ne_zero _ w846707) (by norm_num)
      have hyo : w875373 (v (w563421 D b ^ 2 / 56)) = -2 := by
        rw [w751316 v (pow_ne_zero _ w846707) (by norm_num), w845231, hto, w650696]; norm_num
      have hW : w (v930430 D b (1 / 7)) = w (w563421 D b ^ 2 / 56) := by
        rw [w688799]
        exact E.w354250 w181502 w581717 (by rw [← w688799]; exact w733480) (dom _ (w709293 w376869) _ hy hyo)
      have e1 : b 0 * b 1 * b 3 * v930430 D b (1 / 7) ^ 4 / b 2 ^ 3 =
          b 0 * b 1 / b 3 ^ 2 * (b 3 / b 2) ^ 3 * v930430 D b (1 / 7) ^ 4 := by
        have := bne 2; have := bne 3; field_simp
      have e2 : b 0 * b 1 * (w563421 D b ^ 2 / 8) ^ 4 / b 3 ^ 2 =
          b 0 * b 1 / b 3 ^ 2 * (w563421 D b ^ 2 / 56 * 7) ^ 4 := by ring
      have h32 : w (b 3 / b 2) = 1 := by rw [map_div₀, w922609, div_self (w136275 3)]
      rw [w337609, e1, e2]
      simp only [map_mul, map_pow]
      rw [hW, h32, E.w372568]
      simp only [one_pow, mul_one]
    refine ⟨w384946, ?_, ?_⟩
    · intro hy0 hyo
      have w437627 : w281531 D δ b (1 / 7) ≠ 0 := by intro h0; apply hy0; rw [w445233, h0]; simp
      have w908484 : (m : ℤ) + 4 * w875373 (v (w281531 D δ b (1 / 7))) = 0 := by
        rw [w445233, show w875373 (w (b 0 * b 1 * w281531 D δ b (1 / 7) ^ 4 / b 3 ^ 2)) =
          w875373 (v (b 0 * b 1 * w281531 D δ b (1 / 7) ^ 4 / b 3 ^ 2)) from
          (((w058865 0).mul (w058865 1)).mul (w868122.pow 4)).v964276 ((w058865 3).pow 2)] at hyo
        rw [w751316 v (mul_ne_zero (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ w437627))
          (pow_ne_zero _ (bne 3)), w076531 v (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ w437627),
          w076531 v (bne 0) (bne 1), w845231, w845231, w709795, w492195] at hyo
        push_cast at hyo; omega
      have hy2 := E.w878283 ((w537877 _ w121118.le).trans (max_le (w122606 _ w121118.le) hπ)) w437627
      have w466528 : m = 7 → -1 ≤ w875373 (v (w281531 D δ b (1 / 7))) := fun h7 =>
        E.w791527 ((w537877 _ w121118.le).trans (max_le (w031746 h7) le_rfl)) w437627
      have w683818 : m = 8 := by
        by_cases h7 : m = 7
        · have := w466528 h7; omega
        · omega
      have w891650 : w875373 (v (w281531 D δ b (1 / 7))) = -2 := by omega
      have w634868 : v (w281531 D δ b (1 / 8)) ≤ (v t)⁻¹ :=
        (w537877 _ w503594.le).trans (max_le (w709293 w683818) le_rfl)
      have w219022 : v (w281531 D δ b (1 / 7)) = v t ^ (-2 : ℤ) := by
        rw [w778248 E.w835325 E.w326395 w437627, w891650]
      have w150494 : v (w281531 D δ b (1 / 8)) < v (w281531 D δ b (1 / 7)) := by
        rw [w219022]; exact lt_of_le_of_lt (by rwa [zpow_neg_one]) w610826
      have w271128 : v (w563421 D b * w721339 D δ b / 28) = v (w281531 D δ b (1 / 7)) := by
        have : w563421 D b * w721339 D δ b / 28 = w281531 D δ b (1 / 7) - w281531 D δ b (1 / 8) := by
          rw [w337752]; ring
        rw [this, Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_right v w150494]
      have w226117 : w563421 D b * w721339 D δ b / 28 ≠ 0 := by
        intro h0; rw [h0, map_zero] at w271128; exact w437627 ((Valuation.zero_iff v).1 w271128.symm)
      have w846707 : w563421 D b ≠ 0 := by intro h0; apply w226117; rw [h0]; ring
      have hj0 : w721339 D δ b ≠ 0 := by intro h0; apply w226117; rw [h0]; ring
      have w686053 : w875373 (v (w563421 D b)) + w875373 (v (w721339 D δ b)) = -2 := by
        have := congrArg w875373 w271128
        rw [w751316 v (mul_ne_zero w846707 hj0) (by norm_num), w076531 v w846707 hj0, w614429, w891650] at this
        omega
      have hto := E.w791527 w820271 w846707
      have w813125 := E.w791527 w108479 hj0
      have hW : w (w281531 D δ b (1 / 7)) = w (w563421 D b * w721339 D δ b / 28) := by
        rw [w337752]
        exact E.w354250 w530144 w515366 (by rw [← w337752]; exact w868122) (by rw [w271128]; exact w150494)
      refine ⟨by omega, ?_, w931033 w683818 w846707 (by omega)⟩
      have w694113 : b 0 * b 1 * w281531 D δ b (1 / 7) ^ 4 / b 3 ^ 2 =
          b 0 * b 1 / b 3 ^ 2 * w281531 D δ b (1 / 7) ^ 4 := by ring
      have w033666 : b 0 * b 1 * (w563421 D b * w721339 D δ b / 4) ^ 4 / b 3 ^ 2 =
          b 0 * b 1 / b 3 ^ 2 * (w563421 D b * w721339 D δ b / 28 * 7) ^ 4 := by ring
      rw [w445233, w694113, w033666]
      simp only [map_mul, map_pow]
      rw [hW, E.w372568]
      simp only [mul_one]
    · intro w333658 w884877
      have w985160 : v930430 D b (1 / 7) ≠ 0 := by intro h0; apply w333658; rw [w337609, h0]; simp
      have w334632 := mul_ne_zero (bne 0) (bne 1)
      have w591227 := mul_ne_zero w334632 (bne 3)
      have w908484 : (m : ℤ) + 4 * w875373 (v (v930430 D b (1 / 7))) = 0 := by
        rw [w337609, show w875373 (w (b 0 * b 1 * b 3 * v930430 D b (1 / 7) ^ 4 / b 2 ^ 3)) =
          w875373 (v (b 0 * b 1 * b 3 * v930430 D b (1 / 7) ^ 4 / b 2 ^ 3)) from
          ((((w058865 0).mul (w058865 1)).mul (w058865 3)).mul (w733480.pow 4)).v964276 ((w058865 2).pow 3)] at w884877
        rw [w751316 v (mul_ne_zero w591227 (pow_ne_zero _ w985160)) (pow_ne_zero _ (bne 2)),
          w076531 v w591227 (pow_ne_zero _ w985160), w076531 v w334632 (bne 3), w076531 v (bne 0) (bne 1),
          w845231, w845231, w709795, w492195, h2n] at w884877
        push_cast at w884877; omega
      have hz2 := E.w878283 (w122606 _ w121118.le) w985160
      have w766554 : m = 7 → -1 ≤ w875373 (v (v930430 D b (1 / 7))) := fun h7 => E.w791527 (w031746 h7) w985160
      have w683818 : m = 8 := by
        by_cases h7 : m = 7
        · have := w766554 h7; omega
        · omega
      have w442148 : w875373 (v (v930430 D b (1 / 7))) = -2 := by omega
      have htA : w563421 D b ≠ 0 ∧ w875373 (v (w563421 D b)) = -1 := by
        by_contra hc
        have hle : v (w563421 D b ^ 2 / 56) ≤ v t ^ (-1 : ℤ) := by
          rw [E.v759039]
          intro hx
          have w846707 : w563421 D b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
          have := E.w791527 w820271 w846707
          have h' : w875373 (v (w563421 D b)) ≠ -1 := fun h => hc ⟨w846707, h⟩
          rw [w751316 v (pow_ne_zero _ w846707) (by norm_num), w845231, w650696]
          push_cast; omega
        have hz : v (v930430 D b (1 / 7)) ≤ v t ^ (-1 : ℤ) := by
          rw [w688799]; exact Valuation.map_add_le v (by rw [zpow_neg_one]; exact w709293 w683818) hle
        have := (E.v759039 _).1 hz w985160
        omega
      exact ⟨by omega, w931033 w683818 htA.1 htA.2⟩
  exact ⟨Ha, w716904, Hc, fun h => (w902168 h).2, w134706, w776185⟩

end

theorem w660663 (w : Valuation F Γ) (u : Fin 4 → F) :
    w859662 w u 0 = if w (u 1) < w (u 0) then u 1 else u 0 := by
  unfold w859662; split_ifs <;> rfl

theorem w697846 (w : Valuation F Γ) (u : Fin 4 → F) :
    w859662 w u 1 = if w (u 1) < w (u 0) then u 0 else u 1 := by
  unfold w859662; split_ifs <;> rfl

theorem w203872 (w : Valuation F Γ) (u : Fin 4 → F) :
    w859662 w u 2 = if w (u 3) < w (u 2) then u 3 else u 2 := by
  unfold w859662; split_ifs <;> rfl

theorem w634347 (w : Valuation F Γ) (u : Fin 4 → F) :
    w859662 w u 3 = if w (u 3) < w (u 2) then u 2 else u 3 := by
  unfold w859662; split_ifs <;> rfl

theorem w799276 (w : Valuation F Γ) (u : Fin 4 → F) : ∃ τ : Perm (Fin 4),
    w859662 w u = u ∘ ⇑τ ∧ w (w859662 w u 0) ≤ w (w859662 w u 1) ∧ w (w859662 w u 2) ≤ w (w859662 w u 3) ∧
    w859662 w u 0 + w859662 w u 1 = u 0 + u 1 ∧ w859662 w u 2 + w859662 w u 3 = u 2 + u 3 ∧
    (w (w859662 w u 2) = w (w859662 w u 3) ↔ w (u 2) = w (u 3)) := by
  refine ⟨(if w (u 1) < w (u 0) then swap 0 1 else 1) *
    (if w (u 3) < w (u 2) then swap 2 3 else 1), by unfold w859662; rw [Perm.coe_mul], ?_⟩
  rw [w660663, w697846, w203872, w634347]
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    simp only [h1, h2, ↓reduceIte]
  · exact ⟨h1.le, h2.le, add_comm _ _, add_comm _ _, eq_comm⟩
  · exact ⟨h1.le, not_lt.1 h2, add_comm _ _, trivial, trivial⟩
  · exact ⟨not_lt.1 h1, h2.le, trivial, add_comm _ _, eq_comm⟩
  · exact ⟨not_lt.1 h1, not_lt.1 h2, trivial, trivial, trivial⟩

theorem v044035 : w938812 := by
  unfold w938812 w439130.w165290.w142417 w775528
  intro K F _ _ _ _ _ D u hu S L Θ hN w552858 d q hE
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨w262360, w270582, w423507, w248932, -, -, w313416⟩ := hN
  obtain ⟨w605702, hS, hH, w837062⟩ := w313416 d
  obtain ⟨v, w940719, ⟨t, ht⟩, w889214, w576830, w674706⟩ := hE
  have w372568 : S.w d 7 = 1 := by
    have w942951 : (7 : F) = algebraMap K F 7 := (map_ofNat (algebraMap K F) 7).symm
    have w852979 : (7 : F) ≠ 0 := by norm_num
    have hw0 : S.w579066 7 = 1 := by
      have h2 : S.w579066 2 < 1 := S.small
      have w376869 : S.w579066 8 < 1 := by
        rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
        exact pow_lt_one₀ zero_le' h2 (by norm_num)
      rw [show (7 : F) = 8 - 1 by norm_num,
        Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one]), map_one]
    apply w956040 ((Valuation.ne_zero_iff _).2 w852979) one_ne_zero
    · rw [S.size, hw0, w094607]
    · rw [w942951, S.const d, w291038]
  have E : v879065 D (S.w d) v (S.δ d) t u :=
    { loc := w769970 w940719 ht w889214 (fun g => (w576830 g).1)
      w835325 := w940719.1
      w326395 := ht
      tr := w674706
      w127315 := S.const d
      w427383 := w940719.2
      w372568 := w372568
      ne := hu.ne
      off := hu.off
      w156992 := fun i => by have := w552858 v w940719 ⟨t, ht⟩ i; exact this }
  obtain ⟨τ, hB, w254759, h23, w411156, w249091, -⟩ := w799276 (S.w d) u
  have w265392 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have hnB : n746359 (S.w d) (w859662 (S.w d) u) = n746359 (S.w d) u := by rw [hB, w641135]
  have hnA : n746359 (S.w d) (w023256 (w859662 (S.w d) u)) = n746359 (S.w d) u := by
    rw [w623313, w641135, hnB]
  have hsB : S.w d (w859662 (S.w d) u 2 + w859662 (S.w d) u 3) =
      S.w d (w859662 (S.w d) u 0 + w859662 (S.w d) u 1) := by
    rw [w411156, w249091, show u 2 + u 3 = -(u 0 + u 1) by linear_combination w265392, Valuation.map_neg]
  have hSB : S.w d (w859662 (S.w d) u 0 + w859662 (S.w d) u 1) < n746359 (S.w d) (w859662 (S.w d) u) := by
    rw [w411156, hnB]; exact hS
  have w403622 : S.w d (lam D (w023256 (w859662 (S.w d) u))) = L := by
    have w713276 : w859662 (S.w d) u 1 / w859662 (S.w d) u 3 ≠ 0 := by
      rw [hB]; exact div_ne_zero (hu.ne _) (hu.ne _)
    have : lam D (w023256 (w859662 (S.w d) u)) = -lam D (w859662 (S.w d) u) := by
      show v407895 D (w859662 (S.w d) u 3 / w859662 (S.w d) u 1) = -v407895 D (w859662 (S.w d) u 1 / w859662 (S.w d) u 3)
      rw [← inv_div, w962355 w713276]
    rw [this, Valuation.map_neg, w605702]
  have hA' : w023256 (w859662 (S.w d) u) = u ∘ ⇑(τ * w929975) := by rw [hB, w245505]
  have w506671 := E.w499420 τ hB w254759 h23 hSB hsB hH w837062 w423507 w248932 w605702 w403622 w262360 w270582
  have w379299 := E.w499420 (τ * w929975) hA' h23 w254759
    (by rw [hnA]; exact hsB.trans_lt (by rw [w411156]; exact hS))
    hsB.symm w837062 (by rw [w055391]; exact hH) w423507 w248932 w403622
    (by rw [w055391]; exact w605702) w262360 w270582
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · obtain ⟨w833697, w542467, w007812, -, -, w583508⟩ := w506671
    exact ⟨w833697, w542467, w007812, fun hm h1 h2 => ⟨((w583508 hm).2.1 h1 h2).1, ((w583508 hm).2.1 h1 h2).2.1⟩⟩
  · obtain ⟨w833697, w542467, w007812, -, -, w583508⟩ := w379299
    exact ⟨w833697, w542467, w007812, fun hm h1 h2 => ⟨((w583508 hm).2.1 h1 h2).1, ((w583508 hm).2.1 h1 h2).2.1⟩⟩

end w440416

theorem w440416 : w938812 := by
  exact w440416.v044035

end w439130.w165290

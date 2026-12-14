import P.M60787

noncomputable section

namespace w439130.w376741

open Classical w439130.w469703 w439130.w057554 IntermediateField

namespace w105876

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem w153852 {u : Valuation F Γ} (hu : w877358 K u) {c : K} (hc : c ≠ 0) :
    u (algebraMap K F c) = 1 := by
  have h0 : u (algebraMap K F c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc
  have hl := hu.1 (algebraMap K F c)
  have ho := hu.2 c
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp h0
  rw [← hg] at hl ho ⊢
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  have h2 : ofLex (Multiplicative.toAdd g) = 0 := Prod.ext hl (by simpa using ho)
  have h3 : Multiplicative.toAdd g = 0 := by simpa using congrArg toLex h2
  simpa using congrArg Multiplicative.ofAdd h3

theorem w890174 [CharZero K] {u : Valuation F Γ} (hu : w877358 K u) {n : ℕ} (hn : n ≠ 0) :
    u (n : F) = 1 := by
  rw [← map_natCast (algebraMap K F)]
  exact w153852 hu (Nat.cast_ne_zero.2 hn)

variable (D : Derivation K F F)

theorem w985023 (c : K) (x : F) : D (algebraMap K F c * x) = algebraMap K F c * D x := by
  rw [Derivation.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

theorem w994395 (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem w146858 (x : F) : D (x ^ 5) = 5 * x ^ 4 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem w079083 (x y : F) : D (x * y) = x * D y + y * D x := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem w810266 (hF : v078632 D) {x y : F} (hx : x ≠ 0) (h : x * D y = y * D x) :
    ∃ r : K, y = algebraMap K F r * x := by
  have hD : D (y / x) = 0 := by
    have e : y = y / x * x := by field_simp
    have e2 := congrArg D e
    rw [w079083] at e2
    have : x * (y / x * D x + x * D (y / x) - D y) = 0 := by rw [← e2]; ring
    have w694113 : x * (y / x) = y := by field_simp
    have h5 : x * x * D (y / x) = 0 := by linear_combination this + h - D x * w694113
    simpa [hx] using h5
  obtain ⟨r, hr⟩ := hF.ker _ hD
  exact ⟨r, by rw [← hr]; field_simp⟩

theorem w296127 [CharZero K] : CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem w296335 {a b : Γ} (hb : b ≠ 0) (h : b * a ≤ b) : a ≤ 1 :=
  calc a = b⁻¹ * (b * a) := by rw [inv_mul_cancel_left₀ hb]
    _ ≤ b⁻¹ * b := mul_le_mul_of_nonneg_left h zero_le
    _ = 1 := inv_mul_cancel₀ hb

def v054334 (g : K) (x y z : F) : F := (x * D y - y * D x) / (algebraMap K F g * z ^ 7)


theorem w659940 [CharZero K] {α β γ : K} {x y z : F}
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    algebraMap K F α * x ^ 7 * D x + algebraMap K F β * y ^ 7 * D y
      + algebraMap K F γ * z ^ 7 * D z = 0 := by
  have := w296127 (K := K) (F := F)
  have h1 := congrArg D h
  rw [map_zero, map_add, map_add, w985023, w985023, w985023, w994395, w994395, w994395] at h1
  have w376869 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ w376869
  linear_combination h1

theorem w326689 [CharZero K] {α β γ : K} (hα : α ≠ 0) (hγ : γ ≠ 0) {x y z : F} (hx : x ≠ 0)
    (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    v054334 D γ x y z = v054334 D α y z x := by
  have e1 := w659940 D h
  unfold v054334
  rw [div_eq_div_iff (mul_ne_zero ((map_ne_zero _).2 hγ) (pow_ne_zero _ hz))
    (mul_ne_zero ((map_ne_zero _).2 hα) (pow_ne_zero _ hx))]
  linear_combination (-y) * e1 + D y * h

theorem w668555 {α β γ : K} {x y z : F}
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 + algebraMap K F α * x ^ 8 = 0 := by
  linear_combination h

theorem w836708 (g : K) {h : F} (hh : h ≠ 0) (x y z : F) :
    v054334 D g (h * x) (h * y) (h * z) = v054334 D g x y z / h ^ 5 := by
  unfold v054334
  rw [w079083, w079083]
  have e : h * x * (h * D y + y * D h) - h * y * (h * D x + x * D h)
      = h ^ 2 * (x * D y - y * D x) := by ring
  rw [e, mul_pow]
  field_simp

theorem w983049 {u : Valuation F Γ} (hu : w877358 K u) (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    {g : K} (hg : g ≠ 0) {x y : F} (hx : u x ≤ 1) (hy : u y ≤ 1) : u (v054334 D g x y 1) ≤ 1 := by
  unfold v054334
  rw [one_pow, mul_one, map_div₀, w153852 hu hg, div_one]
  apply Valuation.map_sub_le
  · rw [map_mul]; exact mul_le_one' hx (hreg y hy)
  · rw [map_mul]; exact mul_le_one' hy (hreg x hx)

theorem w240907 {u : Valuation F Γ} (hu : w877358 K u) (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    {γ : K} (hγ : γ ≠ 0) {x y z : F} (hz : z ≠ 0) (hxz : u x ≤ u z) (hyz : u y ≤ u z) :
    u (v054334 D γ x y z * x ^ 5) ≤ 1 ∧ u (v054334 D γ x y z * y ^ 5) ≤ 1 ∧
      u (v054334 D γ x y z * z ^ 5) ≤ 1 := by
  have w769121 : u z ≠ 0 := (Valuation.ne_zero_iff u).2 hz
  obtain ⟨x', rfl⟩ : ∃ x', x = z * x' := ⟨x / z, by field_simp⟩
  obtain ⟨y', rfl⟩ : ∃ y', y = z * y' := ⟨y / z, by field_simp⟩
  have hx1 : u x' ≤ 1 := w296335 w769121 (by rw [← map_mul]; exact hxz)
  have hy1 : u y' ≤ 1 := w296335 w769121 (by rw [← map_mul]; exact hyz)
  have f670928 : v054334 D γ (z * x') (z * y') z = v054334 D γ x' y' 1 / z ^ 5 := by
    rw [← w836708 D γ hz, mul_one]
  have hp := w983049 D hu hreg hγ hx1 hy1
  have w574061 : ∀ a c : F, a / z ^ 5 * (z * c) ^ 5 = a * c ^ 5 := by
    intro a c; rw [mul_pow]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [f670928, w574061, map_mul, map_pow]
    exact mul_le_one' hp (pow_le_one' hx1 _)
  · rw [f670928, w574061, map_mul, map_pow]
    exact mul_le_one' hp (pow_le_one' hy1 _)
  · rw [f670928, div_mul_cancel₀ _ (pow_ne_zero _ hz)]
    exact hp

theorem w313543 [CharZero K] {u : Valuation F Γ} (hu : w877358 K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    u (v054334 D γ x y z * x ^ 5) ≤ 1 ∧ u (v054334 D γ x y z * y ^ 5) ≤ 1 ∧
      u (v054334 D γ x y z * z ^ 5) ≤ 1 := by
  have c1 := w326689 D hα hγ hx hz h
  have c2 := w326689 D hβ hα hy hx (w668555 h)
  rcases le_total (u x) (u z) with hxz | hzx
  · rcases le_total (u y) (u z) with hyz | hzy
    · exact w240907 D hu hreg hγ hz hxz hyz
    · have := w240907 D hu hreg hβ hy hzy (hxz.trans hzy) (x := z) (y := x) (z := y)
      rw [c1, c2]; exact ⟨this.2.1, this.2.2, this.1⟩
  · rcases le_total (u y) (u x) with hyx | hxy
    · have := w240907 D hu hreg hα hx hyx hzx (x := y) (y := z) (z := x)
      rw [c1]; exact ⟨this.2.2, this.1, this.2.1⟩
    · have := w240907 D hu hreg hβ hy (hzx.trans hxy) hxy (x := z) (y := x) (z := y)
      rw [c1, c2]; exact ⟨this.2.1, this.2.2, this.1⟩

theorem v395425 [CharZero K] (hF : v078632 D) {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    x * D y = y * D x ∧ y * D z = z * D y := by
  have := w296127 (K := K) (F := F)
  have key : v054334 D γ x y z = 0 := by
    by_contra w713276
    obtain ⟨w456038, w578897⟩ := hF.const (v054334 D γ x y z * x ^ 5)
      (fun u hu => (w313543 D hu (hF.reg u hu) hα hβ hγ hx hy hz h).1)
    obtain ⟨w475049, w053627⟩ := hF.const (v054334 D γ x y z * y ^ 5)
      (fun u hu => (w313543 D hu (hF.reg u hu) hα hβ hγ hx hy hz h).2.1)
    have e : algebraMap K F w456038 * y ^ 5 = algebraMap K F w475049 * x ^ 5 := by
      rw [← w578897, ← w053627]; ring
    have e' := congrArg D e
    rw [w985023, w985023, w146858, w146858] at e'
    have hk : algebraMap K F w456038 ≠ 0 := by
      rw [← w578897]; exact mul_ne_zero w713276 (pow_ne_zero _ hx)
    have h0 : (5 : F) * algebraMap K F w456038 * y ^ 4 * (x * D y - y * D x) = 0 := by
      linear_combination x * e' - 5 * D x * e
    have h1 : x * D y - y * D x = 0 := by
      simpa [hk, hy] using h0
    exact w713276 (by unfold v054334; rw [h1, zero_div])
  have hd : ∀ (g : K) (a b c : F), g ≠ 0 → c ≠ 0 → v054334 D g a b c = 0 → a * D b = b * D a := by
    intro g a b c hg hc hp
    unfold v054334 at hp
    rw [div_eq_zero_iff, or_iff_left (mul_ne_zero ((map_ne_zero _).2 hg) (pow_ne_zero _ hc))] at hp
    exact sub_eq_zero.1 hp
  exact ⟨hd γ x y z hγ hz key, hd α y z x hα hx (by rw [← w326689 D hα hγ hx hz h]; exact key)⟩

def U (c : Fin 4 → K) (a : Fin 4 → F) (i : Fin 4) : F := algebraMap K F (c i) * a i ^ 8

theorem v537254 [CharZero K] (hF : v078632 D) (c : Fin 4 → K) (a : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hoff : ∀ i j, i ≠ j → U c a i + U c a j ≠ 0)
    {i j k l : Fin 4} (hij : i ≠ j) (hcov : ∀ p, p = i ∨ p = j ∨ p = k ∨ p = l)
    (hsum : U c a i + U c a j + U c a k + U c a l = 0) (w618899 : v132842 D a i j = 0) :
    ∀ p q, v132842 D a p q = 0 := by
  unfold v132842 at w618899
  obtain ⟨r, hr⟩ := w810266 D hF (hc i).2 (sub_eq_zero.1 w618899)
  have w713276 : c i + c j * r ^ 8 ≠ 0 := by
    intro h0
    apply hoff i j hij
    unfold U
    rw [hr, show c i = -(c j * r ^ 8) by linear_combination h0]
    simp only [map_neg, map_mul, map_pow]; ring
  have h3 : algebraMap K F (c i + c j * r ^ 8) * a i ^ 8 + algebraMap K F (c k) * a k ^ 8
      + algebraMap K F (c l) * a l ^ 8 = 0 := by
    unfold U at hsum
    rw [hr] at hsum
    simp only [map_add, map_mul, map_pow] at hsum ⊢
    linear_combination hsum
  have t1 := v395425 D hF w713276 (hc k).1 (hc l).1 (hc i).2 (hc k).2 (hc l).2 h3
  have t2 := v395425 D hF (hc l).1 w713276 (hc k).1 (hc l).2 (hc i).2 (hc k).2
    (by linear_combination h3)
  have w264725 : ∀ p, a i * D (a p) = a p * D (a i) := by
    intro p
    rcases hcov p with rfl | rfl | rfl | rfl
    · rfl
    · rw [hr, w985023]; ring
    · exact t1.1
    · exact t2.1.symm
  intro p q
  unfold v132842
  have h5 : a i * (a p * D (a q) - a q * D (a p)) = 0 := by
    linear_combination a p * w264725 q - a q * w264725 p
  simpa [(hc i).2] using h5

theorem w273131 [CharZero K] (hF : v078632 D) (c : Fin 4 → K) (a : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hoff : ∀ i j, i ≠ j → U c a i + U c a j ≠ 0)
    (hsum : ∑ i, U c a i = 0) {i j : Fin 4} (hij : i ≠ j) (w618899 : v132842 D a i j = 0) :
    ∀ p q, v132842 D a p q = 0 := by
  rw [Fin.sum_univ_four] at hsum
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at w618899 hij ⊢ <;>
  first
    | exact absurd rfl hij
    | exact v537254 D hF c a hc hoff (k := 0) (l := 1) (by decide) (by decide)
        (by linear_combination hsum) w618899
    | exact v537254 D hF c a hc hoff (k := 0) (l := 2) (by decide) (by decide)
        (by linear_combination hsum) w618899
    | exact v537254 D hF c a hc hoff (k := 0) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) w618899
    | exact v537254 D hF c a hc hoff (k := 1) (l := 2) (by decide) (by decide)
        (by linear_combination hsum) w618899
    | exact v537254 D hF c a hc hoff (k := 1) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) w618899
    | exact v537254 D hF c a hc hoff (k := 2) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) w618899

def v778588 (x y z : F) : F :=
  x * (D y * D (D z) - D z * D (D y)) - y * (D x * D (D z) - D z * D (D x)) +
    z * (D x * D (D y) - D y * D (D x))

def v414535 (t : F) : F := t * D t

def v725549 (t : F) : F := 7 * D t ^ 2 + t * D (D t)

def w770535 (x y z : F) : F :=
  x ^ 2 * (v414535 D y * v725549 D z - v414535 D z * v725549 D y) - y ^ 2 * (v414535 D x * v725549 D z - v414535 D z * v725549 D x) +
    z ^ 2 * (v414535 D x * v725549 D y - v414535 D y * v725549 D x)

theorem w705883 (x : F) : D (x ^ 7) = 7 * x ^ 6 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem w155765 (c : K) (x : F) :
    D (algebraMap K F c * x ^ 8) = algebraMap K F (8 * c) * (x ^ 7 * D x) := by
  rw [w985023, w994395, map_mul, map_ofNat]; ring

theorem w259664 (c : K) (x : F) : D (algebraMap K F (8 * c) * (x ^ 7 * D x)) =
    algebraMap K F (8 * c) * (x ^ 7 * D (D x) + D x * (7 * x ^ 6 * D x)) := by
  rw [w985023, w079083, w705883]

theorem w802958 (w040329 w093081 w684624 : K) (x y z : F) :
    v778588 D (algebraMap K F w040329 * x ^ 8) (algebraMap K F w093081 * y ^ 8) (algebraMap K F w684624 * z ^ 8) =
      64 * algebraMap K F (w040329 * w093081 * w684624) * (x * y * z) ^ 6 * w770535 D x y z := by
  unfold v778588 w770535 v414535 v725549
  rw [w155765, w155765, w155765, w259664, w259664, w259664]
  simp only [map_mul, map_ofNat]
  ring

theorem w803182 (x0 x1 w838305 w862646 : F) (h : x0 + x1 + w838305 + w862646 = 0) :
    v778588 D x0 x1 w862646 = -v778588 D x0 x1 w838305 ∧ v778588 D x0 w838305 w862646 = v778588 D x0 x1 w838305 ∧
      v778588 D x1 w838305 w862646 = -v778588 D x0 x1 w838305 := by
  rw [show w862646 = -(x0 + x1 + w838305) by linear_combination h]
  unfold v778588
  simp only [map_neg, map_add]
  refine ⟨by ring, by ring, by ring⟩

theorem w269712 (h x y z : F) : w770535 D (h * x) (h * y) (h * z) = h ^ 6 * w770535 D x y z := by
  unfold w770535 v414535 v725549
  simp only [w079083, map_add]
  ring

theorem w259281 (x y z : F) : w770535 D x y z =
    x ^ 2 * (v414535 D y * v725549 D z) + -(x ^ 2 * (v414535 D z * v725549 D y)) + -(y ^ 2 * (v414535 D x * v725549 D z)) +
      y ^ 2 * (v414535 D z * v725549 D x) + z ^ 2 * (v414535 D x * v725549 D y) + -(z ^ 2 * (v414535 D y * v725549 D x)) := by
  unfold w770535; ring

theorem w500968 (u : Valuation F Γ) {M : Γ} (t1 t2 w823203 w748634 w874698 w673434 : F) (h1 : u t1 ≤ M)
    (h2 : u t2 ≤ M) (h3 : u w823203 ≤ M) (h4 : u w748634 ≤ M) (h5 : u w874698 ≤ M) (w911673 : u w673434 ≤ M) :
    u (t1 + -t2 + -w823203 + w748634 + w874698 + -w673434) ≤ M := by
  rw [← Valuation.map_neg u t2, ← Valuation.map_neg u w823203, ← Valuation.map_neg u w673434] at *
  exact u.map_add_le (u.map_add_le (u.map_add_le (u.map_add_le (u.map_add_le h1 h2) h3) h4) h5) w911673

theorem w740388 (u : Valuation F Γ) {M : Γ} (t1 t2 w823203 w748634 w874698 w673434 : F) (h1 : u t1 < M)
    (h2 : u t2 < M) (h3 : u w823203 < M) (h4 : u w748634 < M) (h5 : u w874698 < M) (w911673 : u w673434 < M) :
    u (t1 + -t2 + -w823203 + w748634 + w874698 + -w673434) < M := by
  rw [← Valuation.map_neg u t2, ← Valuation.map_neg u w823203, ← Valuation.map_neg u w673434] at *
  exact u.map_add_lt (u.map_add_lt (u.map_add_lt (u.map_add_lt (u.map_add_lt h1 h2) h3) h4) h5) w911673

theorem w510239 [CharZero K] {u : Valuation F Γ} (hu : w877358 K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {p q r : F} (hp : u p ≤ 1) (hr : u r ≤ 1) :
    u (p ^ 2 * (v414535 D q * v725549 D r)) ≤ u p * (u q * u (D q)) := by
  have h2 : u (v725549 D r) ≤ 1 := by
    unfold v725549
    apply u.map_add_le
    · have h7 : u (7 : F) = 1 := by
        have := w890174 hu (n := 7) (by norm_num); simpa using this
      rw [map_mul, h7, one_mul, map_pow]
      exact pow_le_one' (hreg r hr) _
    · rw [map_mul]; exact mul_le_one' hr (hreg _ (hreg r hr))
  rw [map_mul, map_mul, map_pow]
  unfold v414535
  rw [map_mul]
  calc u p ^ 2 * (u q * u (D q) * u (v725549 D r)) ≤ u p * (u q * u (D q) * 1) := by
        apply mul_le_mul' _ (mul_le_mul_of_nonneg_left h2 zero_le)
        rw [sq]; exact mul_le_of_le_one_right' hp
    _ = u p * (u q * u (D q)) := by rw [mul_one]

theorem w951071 [CharZero K] {u : Valuation F Γ} (hu : w877358 K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {x y z : F} (hx : u x ≤ 1) (hy : u y ≤ 1)
    (hz : u z ≤ 1) {M : Γ} (h1 : u x * (u y * u (D y)) ≤ M) (h2 : u x * (u z * u (D z)) ≤ M)
    (h3 : u y * (u x * u (D x)) ≤ M) (h4 : u y * (u z * u (D z)) ≤ M)
    (h5 : u z * (u x * u (D x)) ≤ M) (w911673 : u z * (u y * u (D y)) ≤ M) : u (w770535 D x y z) ≤ M := by
  rw [w259281]
  exact w500968 u _ _ _ _ _ _ ((w510239 D hu hreg hx hz).trans h1)
    ((w510239 D hu hreg hx hy).trans h2) ((w510239 D hu hreg hy hz).trans h3)
    ((w510239 D hu hreg hy hx).trans h4) ((w510239 D hu hreg hz hy).trans h5)
    ((w510239 D hu hreg hz hx).trans w911673)

theorem w612361 [CharZero K] {u : Valuation F Γ} (hu : w877358 K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {x y z : F} (hx : u x ≤ 1) (hy : u y ≤ 1)
    (hz : u z ≤ 1) {M : Γ} (h1 : u x * (u y * u (D y)) < M) (h2 : u x * (u z * u (D z)) < M)
    (h3 : u y * (u x * u (D x)) < M) (h4 : u y * (u z * u (D z)) < M)
    (h5 : u z * (u x * u (D x)) < M) (w911673 : u z * (u y * u (D y)) < M) : u (w770535 D x y z) < M := by
  rw [w259281]
  exact w740388 u _ _ _ _ _ _ ((w510239 D hu hreg hx hz).trans_lt h1)
    ((w510239 D hu hreg hx hy).trans_lt h2) ((w510239 D hu hreg hy hz).trans_lt h3)
    ((w510239 D hu hreg hy hx).trans_lt h4) ((w510239 D hu hreg hz hy).trans_lt h5)
    ((w510239 D hu hreg hz hx).trans_lt w911673)

theorem w958237 {a b : Γ} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hb (zero_le (a := a))) ha

theorem w220087 {a b : Γ} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 := by
  rw [mul_comm]; exact w958237 hb ha

theorem w570899 (h x y z : F) : v778588 D (h * x) (h * y) (h * z) = h ^ 3 * v778588 D x y z := by
  unfold v778588
  simp only [w079083, map_add]
  ring

theorem v616128 (hF : v078632 D) {x y z : F} (hx : x ≠ 0) (hw : v778588 D x y z = 0) :
    (∃ l : K, y = algebraMap K F l * x) ∨
      ∃ k m : K, z = algebraMap K F k * y + algebraMap K F m * x := by
  set v1 := y / x
  set v2 := z / x
  have w445233 : y = x * v1 := by simp only [v1]; field_simp
  have w337609 : z = x * v2 := by simp only [v2]; field_simp
  have w503105 : D v1 * D (D v2) - D v2 * D (D v1) = 0 := by
    have := w570899 D x 1 v1 v2
    rw [mul_one, ← w445233, ← w337609, hw] at this
    unfold v778588 at this
    rw [Derivation.map_one_eq_zero, map_zero] at this
    have h3 : x ^ 3 ≠ 0 := pow_ne_zero _ hx
    have : x ^ 3 * (D v1 * D (D v2) - D v2 * D (D v1)) = 0 := by linear_combination -this
    simpa [h3] using this
  by_cases h1 : D v1 = 0
  · obtain ⟨l, hl⟩ := hF.ker _ h1
    left; exact ⟨l, by rw [w445233, ← hl]; ring⟩
  · right
    have hr : D (D v2 / D v1) = 0 := by
      have e : D v2 = D v2 / D v1 * D v1 := by field_simp
      have e2 := congrArg D e
      rw [w079083] at e2
      have w694113 : D v1 * (D v2 / D v1) = D v2 := by field_simp
      have : D v1 * D v1 * D (D v2 / D v1) = 0 := by
        linear_combination (-(D v1)) * e2 + w503105 - D (D v1) * w694113
      simpa [h1] using this
    obtain ⟨k, hk⟩ := hF.ker _ hr
    have hs : D (v2 - algebraMap K F k * v1) = 0 := by
      rw [map_sub, w985023, ← hk, div_mul_cancel₀ _ h1, sub_self]
    obtain ⟨m, hm⟩ := hF.ker _ hs
    exact ⟨k, m, by rw [w337609, w445233, show v2 = algebraMap K F k * v1 + algebraMap K F m by
      rw [← hm]; ring]; ring⟩

def G (c : Fin 4 → K) (a : Fin 4 → F) : F :=
  v778588 D (U c a 0) (U c a 1) (U c a 2) / (a 0 * a 1 * a 2 * a 3) ^ 6

theorem w712966 (c : Fin 4 → K) (a : Fin 4 → F) {x y z m : Fin 4} (hm : a m ≠ 0)
    (hx : a x ≠ 0) (hy : a y ≠ 0) (hz : a z ≠ 0) :
    v778588 D (U c a x) (U c a y) (U c a z) / (a x * a y * a z * a m) ^ 6 =
      64 * algebraMap K F (c x * c y * c z) * w770535 D (a x / a m) (a y / a m) (a z / a m) := by
  unfold U
  rw [w802958]
  have := w269712 D (a m) (a x / a m) (a y / a m) (a z / a m)
  have e : ∀ t : F, a m * (t / a m) = t := fun t => by field_simp
  rw [e, e, e] at this
  rw [this]
  field_simp

theorem w644633 [CharZero K] {u : Valuation F Γ} (hu : w877358 K u) (c : Fin 4 → K) (a : Fin 4 → F)
    (hca : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hsum : ∑ i, U c a i = 0) (m : Fin 4) :
    ∃ x y z : Fin 4, (x ≠ m ∧ y ≠ m ∧ z ≠ m ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧
      u (G D c a) = u (w770535 D (a x / a m) (a y / a m) (a z / a m)) := by
  rw [Fin.sum_univ_four] at hsum
  obtain ⟨w247127, w187560, w850106⟩ := w803182 D _ _ _ _ hsum
  have w107972 : ∀ x y z : Fin 4, (v778588 D (U c a x) (U c a y) (U c a z) =
      v778588 D (U c a 0) (U c a 1) (U c a 2) ∨ v778588 D (U c a x) (U c a y) (U c a z) =
      -v778588 D (U c a 0) (U c a 1) (U c a 2)) → a 0 * a 1 * a 2 * a 3 = a x * a y * a z * a m →
      u (G D c a) = u (w770535 D (a x / a m) (a y / a m) (a z / a m)) := by
    intro x y z hw hp
    have w008945 : u (64 * algebraMap K F (c x * c y * c z)) = 1 := by
      have h1 : u (64 : F) = 1 := by
        have := w890174 hu (n := 64) (by norm_num); simpa using this
      rw [map_mul, h1, one_mul]
      exact w153852 hu (mul_ne_zero (mul_ne_zero (hca x).1 (hca y).1) (hca z).1)
    have ht := w712966 D c a (hca m).2 (hca x).2 (hca y).2 (hca z).2
    unfold G
    rw [hp]
    rcases hw with h | h
    · rw [← h, ht, map_mul, w008945, one_mul]
    · rw [show v778588 D (U c a 0) (U c a 1) (U c a 2) = -v778588 D (U c a x) (U c a y) (U c a z) by
        rw [h, neg_neg], neg_div, Valuation.map_neg, ht, map_mul, w008945, one_mul]
  obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
  · exact ⟨1, 2, 3, by decide, w107972 1 2 3 (Or.inr w850106) (by ring)⟩
  · exact ⟨0, 2, 3, by decide, w107972 0 2 3 (Or.inl w187560) (by ring)⟩
  · exact ⟨0, 1, 3, by decide, w107972 0 1 3 (Or.inr w247127) (by ring)⟩
  · exact ⟨0, 1, 2, by decide, w107972 0 1 2 (Or.inl rfl) (by ring)⟩

theorem v248192 : ∀ x y z m i j : Fin 4, x ≠ m → y ≠ m → z ≠ m → x ≠ y → x ≠ z → y ≠ z →
    i ≠ j → i ≠ m → j ≠ m → ((x = i ∨ x = j) ∧ (y = i ∨ y = j)) ∨
      ((x = i ∨ x = j) ∧ (z = i ∨ z = j)) ∨ ((y = i ∨ y = j) ∧ (z = i ∨ z = j)) := by
  decide

theorem w096179 [CharZero K] (c : Fin 4 → K) (a : Fin 4 → F) {i j : Fin 4} (hc : c j ≠ 0)
    (ha : a j ≠ 0) {l : K} (h : U c a j = algebraMap K F l * U c a i) : v132842 D a i j = 0 := by
  have := w296127 (K := K) (F := F)
  have e1 := congrArg D h
  unfold U at h e1
  rw [w155765, w985023, w155765] at e1
  simp only [map_mul, map_ofNat] at e1
  have e : 8 * algebraMap K F (c j) * a j ^ 7 * v132842 D a i j = 0 := by
    unfold v132842; linear_combination a i * e1 - 8 * D (a i) * h
  simpa [hc, ha] using e

theorem w955176 {u : Valuation F Γ} {s t : F} (ht : t ≠ 0) (h : u s ≤ u t) : u (s / t) ≤ 1 :=
  w296335 ((Valuation.ne_zero_iff u).2 ht) (by rw [← map_mul, mul_div_cancel₀ _ ht]; exact h)

theorem w757660 {u : Valuation F Γ} {s t : F} (ht : t ≠ 0) (h : u s < u t) : u (s / t) < 1 := by
  by_contra h1
  push Not at h1
  have : u t * 1 ≤ u t * u (s / t) := mul_le_mul_of_nonneg_left h1 zero_le
  rw [mul_one, ← map_mul, mul_div_cancel₀ _ ht] at this
  exact absurd h (not_lt.2 this)

end w105876

theorem w105876 : w208598 := by
  intro K F _ _ _ _ D c a hF hca hsum hoff w248070
  have w067121 : ∑ i, w105876.U c a i = 0 := hsum
  have w560346 : ∀ i j, i ≠ j → w105876.U c a i + w105876.U c a j ≠ 0 := hoff
  have w618899 : ∀ i j, i ≠ j → v132842 D a i j ≠ 0 := by
    intro i j hij h0
    obtain ⟨p, q, hpq⟩ := w248070
    exact hpq (w105876.w273131 D hF c a hca w560346 w067121 hij h0 p q)
  have hmax : ∀ u : Valuation F Γ, ∃ m, ∀ i, u (a i) ≤ u (a m) := by
    intro u
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => u (a i))
      Finset.univ_nonempty
    exact ⟨m, fun i => hm i (Finset.mem_univ i)⟩
  have w808951 : ∀ u, w877358 K u → u (w105876.G D c a) ≤ 1 := by
    intro u hu
    obtain ⟨m, hm⟩ := hmax u
    obtain ⟨x, y, z, -, w573381⟩ := w105876.w644633 D hu c a hca w067121 m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => w105876.w955176 (hca m).2 (hm i)
    have hr := hF.reg u hu
    have hp : ∀ p q, u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) ≤ 1 :=
      fun p q => mul_le_one' (hb p) (mul_le_one' (hb q) (hr _ (hb q)))
    rw [w573381]
    exact w105876.w951071 D hu hr (hb x) (hb y) (hb z) (hp x y) (hp x z) (hp y x) (hp y z)
      (hp z x) (hp z y)
  obtain ⟨κ, hκ⟩ := hF.const _ w808951
  have w736210 : w105876.G D c a ≠ 0 := by
    intro h0
    have hw : w105876.v778588 D (w105876.U c a 0) (w105876.U c a 1)
        (w105876.U c a 2) = 0 := by
      unfold w105876.G at h0
      rw [div_eq_zero_iff] at h0
      refine h0.resolve_right (pow_ne_zero _ ?_)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hca 0).2 (hca 1).2) (hca 2).2) (hca 3).2
    have w416294 : w105876.U c a 0 ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).2 (hca 0).1) (pow_ne_zero _ (hca 0).2)
    rcases w105876.v616128 D hF w416294 hw with ⟨l, hl⟩ | ⟨k, m, w815056⟩
    · exact w618899 0 1 (by decide) (w105876.w096179 D c a (hca 1).1 (hca 1).2 hl)
    · by_cases hm : m = 0
      · rw [hm, map_zero, zero_mul, add_zero] at w815056
        exact w618899 1 2 (by decide) (w105876.w096179 D c a (hca 2).1 (hca 2).2 w815056)
      by_cases hk : k = 0
      · rw [hk, map_zero, zero_mul, zero_add] at w815056
        exact w618899 0 2 (by decide) (w105876.w096179 D c a (hca 2).1 (hca 2).2 w815056)
      obtain ⟨t, -⟩ := w105876.v395425 D hF (mul_ne_zero hm (hca 0).1)
        (mul_ne_zero hk (hca 1).1) (neg_ne_zero.2 (hca 2).1) (hca 0).2 (hca 1).2 (hca 2).2
        (by unfold w105876.U at w815056; simp only [map_mul, map_neg]; linear_combination -w815056)
      exact w618899 0 1 (by decide) (by unfold v132842; rw [t, sub_self])
  have w336326 : κ ≠ 0 := by rintro rfl; rw [map_zero] at hκ; exact w736210 hκ
  have hu1 : ∀ u, w877358 K u → u (w105876.G D c a) = 1 := fun u hu => by
    rw [hκ]; exact w105876.w153852 hu w336326
  refine ⟨w618899, ?_, ?_⟩
  · intro u hu i j hij
    obtain ⟨m, hm⟩ := hmax u
    have hnA : n746359 u a = u (a m) :=
      le_antisymm (Finset.sup_le fun i _ => hm i) (Finset.le_sup (f := fun i => u (a i))
        (Finset.mem_univ m))
    rw [hnA]
    apply le_antisymm (max_le (hm i) (hm j))
    by_contra hlt
    push Not at hlt
    have hi := max_lt_iff.1 hlt
    have w588651 : i ≠ m := by rintro rfl; exact lt_irrefl _ hi.1
    have hjm : j ≠ m := by rintro rfl; exact lt_irrefl _ hi.2
    obtain ⟨x, y, z, ⟨h1, h2, h3, h4, h5, w911673⟩, w573381⟩ := w105876.w644633 D hu c a hca w067121 m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => w105876.w955176 (hca m).2 (hm i)
    have hs : ∀ p, (p = i ∨ p = j) → u (a p / a m) < 1 := by
      rintro p (rfl | rfl)
      · exact w105876.w757660 (hca m).2 hi.1
      · exact w105876.w757660 (hca m).2 hi.2
    have hr := hF.reg u hu
    have hp : ∀ p q, ((p = i ∨ p = j) ∨ (q = i ∨ q = j)) →
        u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) < 1 := by
      rintro p q (hq | hq)
      · exact w105876.w958237 (hs p hq) (mul_le_one' (hb q) (hr _ (hb q)))
      · exact w105876.w220087 (hb p)
          (w105876.w958237 (hs q hq) (hr _ (hb q)))
    have w242314 : u (w105876.w770535 D (a x / a m) (a y / a m) (a z / a m)) < 1 := by
      rcases w105876.v248192 x y z m i j h1 h2 h3 h4 h5 w911673 hij w588651 hjm with
        ⟨hx, hy⟩ | ⟨hx, hz⟩ | ⟨hy, hz⟩
      · exact w105876.w612361 D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inl hx))
          (hp _ _ (Or.inl hx)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inr hx))
          (hp _ _ (Or.inr hy))
      · exact w105876.w612361 D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inl hx))
          (hp _ _ (Or.inl hx)) (hp _ _ (Or.inr hx)) (hp _ _ (Or.inr hz)) (hp _ _ (Or.inl hz))
          (hp _ _ (Or.inl hz))
      · exact w105876.w612361 D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inr hy))
          (hp _ _ (Or.inr hz)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hz))
          (hp _ _ (Or.inl hz))
    rw [← w573381, hu1 u hu] at w242314
    exact lt_irrefl _ w242314
  · intro u hu
    by_contra hno
    push Not at hno
    have hr := hF.reg u hu
    have hD : ∀ g, u g ≤ 1 → u (D g) < 1 := fun g hg => lt_of_le_of_ne (hr g hg) (hno g hg)
    obtain ⟨m, hm⟩ := hmax u
    obtain ⟨x, y, z, -, w573381⟩ := w105876.w644633 D hu c a hca w067121 m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => w105876.w955176 (hca m).2 (hm i)
    have hp : ∀ p q, u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) < 1 := fun p q =>
      w105876.w220087 (hb p) (w105876.w220087 (hb q) (hD _ (hb q)))
    have w242314 := w105876.w612361 D hu hr (hb x) (hb y) (hb z) (hp x y) (hp x z) (hp y x)
      (hp y z) (hp z x) (hp z y)
    rw [← w573381, hu1 u hu] at w242314
    exact lt_irrefl _ w242314

end w439130.w376741

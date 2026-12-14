import P.M91299
import P.M31026

noncomputable section
namespace w439130.w165290.w013338
open Classical w439130.w469703 w439130.w057554 w439130.w559789 Equiv

macro "mon" : tactic => `(tactic| (apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; module))

theorem w857491 {a b : Γ} (h : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n := pow_le_pow_left₀ zero_le' h n

theorem drop {a b c : Γ} (e : c = a * b) (h : b ≤ 1) : c ≤ a := e ▸ mul_le_of_le_one_right' h

theorem w178372 {a b : Γ} (h : a ^ 7 ≤ b ^ 7) : a ≤ b := (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 h

theorem v193183 {a b c : Γ} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b := le_of_mul_le_mul_right h (zero_lt_iff.2 hc)

theorem low {a t τ Θ μ : Γ} (ha : a ≤ 1) (hτ : τ ≤ 1) (h1 : Θ ≤ 1) (h2 : Θ ≤ μ)
    (h : a * t ^ 7 ≤ max (τ ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7)) {n : ℕ} (hn : n ≤ 7) : a * t ^ n ≤ 1 := by
  rcases le_total t 1 with z | z
  · exact mul_le_one' ha (pow_le_one₀ zero_le' z)
  refine (mul_le_mul' le_rfl (pow_le_pow_right₀ z hn)).trans (h.trans (max_le (div_le_one_of_le₀ ?_ zero_le')
    (pow_le_one₀ zero_le' h1)))
  exact (drop (mul_comm _ _) (pow_le_one₀ zero_le' hτ)).trans ((drop (pow_succ Θ 3) h1).trans (w857491 h2 3))

theorem v321794 {τ Θ μ L y l : Γ} (h0 : Θ ≠ 0) (h1 : Θ ≤ 1) (h2 : Θ ≤ μ) (hl : l ≤ L)
    (h : μ ^ 2 * y ^ 7 ≤ τ ^ 7 * Θ ^ 4 * L ^ 7) : μ ^ 2 * (τ * l * y ^ 2) ^ 4 ≤ τ ^ 12 * Θ ^ 2 * L ^ 12 := by
  have q : Θ ^ 2 ≤ 1 := pow_le_one₀ zero_le' h1
  have hy : y ≤ τ * L := w178372 (v193183 (pow_ne_zero 2 h0) (((mul_le_mul' le_rfl (w857491 h2 2)).trans_eq
    (mul_comm _ _)).trans (h.trans (drop (by mon) q))))
  calc μ ^ 2 * (τ * l * y ^ 2) ^ 4 = τ ^ 4 * l ^ 4 * (μ ^ 2 * y ^ 7) * y := by mon
    _ ≤ τ ^ 4 * L ^ 4 * (τ ^ 7 * Θ ^ 4 * L ^ 7) * (τ * L) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (w857491 hl 4)) h) hy
    _ ≤ _ := drop (by mon) q

theorem v113116 {a τ Θ L k z : Γ} (hk : k ≤ L) (h : a * z ^ 4 ≤ L ^ 4) :
    a * Θ ^ 2 * (τ * L * k * z) ^ 4 ≤ τ ^ 4 * Θ ^ 2 * L ^ 12 :=
  calc a * Θ ^ 2 * (τ * L * k * z) ^ 4 = τ ^ 4 * Θ ^ 2 * L ^ 4 * k ^ 4 * (a * z ^ 4) := by mon
    _ ≤ τ ^ 4 * Θ ^ 2 * L ^ 4 * L ^ 4 * L ^ 4 := mul_le_mul' (mul_le_mul' le_rfl (w857491 hk 4)) h
    _ = _ := by mon

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
  (b : Fin 4 → F) (κ : F)
def w802905 : F := v407895 D (b 0 / b 1)
def w065886 (c : F) : F :=
  lam D b ^ 2 * w802905 D b + (lam D b * D (w802905 D b) - w802905 D b * D (lam D b)) + c * lam D b * w802905 D b ^ 2
def wt : F := b 0 / b 1 * ((b 1 / b 3) ^ 2 / (b 2 / b 3) ^ 3)
def w485201 : F := 6 / 7 * lam D b * (w802905 D b + κ) ^ 2
def w284578 : F := wt b * w065886 D b 1 ^ 4
def v071449 : F := wt b * (w065886 D b 1 - w485201 D b κ) ^ 4
def w214124 : F := lam D b * w802905 D b ^ 2 / 56
def w255345 : F := b 0 / b 3 * (b 1 / b 3) / (b 2 / b 3) * (w802905 D b + κ) ^ 7
def w344057 : List F :=
  [κ, lam D b, (w802905 D b + κ) ^ 7, w255345 D b κ, v071449 D b κ, w214124 D b / (w065886 D b 1 - w485201 D b κ - w214124 D b)]
def w899098 (m : Fin 4) : Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 2, 3], ![2, 3, 0, 1], ![3, 2, 0, 1]] m
def v157470 (m : Fin 4) : Fin 4 → F := fun j => b (w899098 m j)
def v458770 (m : Fin 4) : F := ![κ, -κ, -κ, κ] m
def v409239 (x y z : F) : F := x * (D y * D (D z) - D z * D (D y)) - y * (D x * D (D z) - D z * D (D x)) +
  z * (D x * D (D y) - D y * D (D x))
def w915899 : Prop := w (b 0) < w (b 3) ∧ w (b 1) < w (b 3)
structure w117227 (N : Γ) : Prop where
  le : ∀ i, w (b i) ≤ N
  t0 : w (b 0) = N ↔ w (b 1) = N
  t2 : w (b 2) = N ↔ w (b 3) = N
  ex : w (b 1) = N ∨ w (b 3) = N

theorem w078474 : ∀ m i, ∃ j, w899098 m j = i := by decide

theorem w765890 (a x y : F) (n : ℕ) : w (a * (x + y) ^ n) ≤ max (w (a * x ^ n)) (w (a * y ^ n)) := by
  simp only [map_mul, map_pow]
  exact (le_max_iff.1 (w.map_add x y)).elim (fun h => le_max_of_le_left (mul_le_mul' le_rfl (w857491 h n)))
    fun h => le_max_of_le_right (mul_le_mul' le_rfl (w857491 h n))

variable {D w b κ}
theorem w902724 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : v407895 D (x / y) = v407895 D x - v407895 D y := by
  rw [v407895, v407895, v407895, D.leibniz_div]; simp only [smul_eq_mul]; field_simp

theorem v202846 {x : F} (hx : x ≠ 0) : D (v407895 D x) = D (D x) / x - v407895 D x ^ 2 := by
  rw [v407895, D.leibniz_div]; simp only [smul_eq_mul]; field_simp

theorem v481252 (hb : ∀ i, b i ≠ 0) (h : ∃ i j, D (b i / b j) ≠ 0) :
    D (b 2 / b 0) ≠ 0 ∨ D (b 3 / b 0) ≠ 0 ∨ D (b 3 / b 1) ≠ 0 := by
  by_contra z
  simp only [not_or, not_not] at z
  have e : ∀ i j, D (b i / b j) = 0 ↔ v407895 D (b i) = v407895 D (b j) := fun i j => by
    rw [← sub_eq_zero (a := v407895 D (b i)), ← w902724 (hb i) (hb j), v407895, div_eq_zero_iff,
      or_iff_left (div_ne_zero (hb i) (hb j))]
  obtain ⟨i, j, h⟩ := h
  rw [e, e, e] at z
  have a : ∀ i, v407895 D (b i) = v407895 D (b 0) := fun i => by
    fin_cases i
    exacts [rfl, z.2.2.symm.trans z.2.1, z.1, z.2.1]
  exact h ((e i j).2 ((a i).trans (a j).symm))

theorem w774054 (hb : ∀ i, b i ≠ 0) (w702372 : lam D b ≠ 0) : w574720 D w b * w (lam D b) ^ 12 =
    w (wt b * w065886 D b (if w (b 0) < w (b 1) then 1 / 7 else 1) ^ 4) := by
  have e : ∀ c, v930430 D b c = w065886 D b c / lam D b ^ 3 := fun c => by
    rw [v930430, w563421, D.leibniz_div, w065886, w802905]; simp only [smul_eq_mul]; field_simp
  have := hb 1
  have := hb 2
  have := hb 3
  rw [w574720, e, ← map_pow, ← map_mul, wt]
  congr 1; field_simp

theorem w490247 (hb : ∀ i, b i ≠ 0) : w284578 D b = v409239 D (b 0) (b 1) (b 3) ^ 4 / (b 0 * b 1 * (b 2 * b 3)) ^ 3 := by
  have := hb 0
  have := hb 1
  have := hb 2
  have := hb 3
  have e : v409239 D (b 0) (b 1) (b 3) = -(b 0 * b 1 * b 3 * w065886 D b 1) := by
    rw [w065886, lam, w802905, w902724 (hb 0) (hb 1), w902724 (hb 1) (hb 3), map_sub, map_sub, v202846 (hb 0), v202846 (hb 1), v202846 (hb 3), v409239]
    simp only [v407895]; field_simp; ring
  rw [e, w284578, wt]; field_simp

theorem w018493 (s : w559789.w897359 D b) (m : Fin 4) : (∀ i, v157470 b m i ≠ 0) ∧ v157470 b m 0 + v157470 b m 1 + v157470 b m 2 + v157470 b m 3 = 0 ∧
    w284578 D (v157470 b m) = w284578 D b := by
  have e := s.eq
  rw [Fin.sum_univ_four] at e
  have e2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination e
  have n : ∀ i, v157470 b m i ≠ 0 := fun _ => s.ne _
  refine ⟨n, ?_, ?_⟩
  · fin_cases m
    exacts [e, (by ring : b 1 + b 0 + b 2 + b 3 = _).trans e, (by ring : b 2 + b 3 + b 0 + b 1 = _).trans e,
      (by ring : b 3 + b 2 + b 0 + b 1 = _).trans e]
  rw [w490247 n, w490247 s.ne]
  have a1 : v409239 D (b 1) (b 0) (b 3) = -v409239 D (b 0) (b 1) (b 3) := by simp only [v409239]; ring
  have a2 : v409239 D (b 2) (b 3) (b 1) = v409239 D (b 0) (b 1) (b 3) := by simp only [v409239, e2, map_neg, map_add]; ring
  have a3 : v409239 D (b 3) (b 2) (b 1) = -v409239 D (b 0) (b 1) (b 3) := by simp only [v409239, e2, map_neg, map_add]; ring
  fin_cases m
  · rfl
  · show v409239 D (b 1) (b 0) (b 3) ^ 4 / (b 1 * b 0 * (b 2 * b 3)) ^ 3 = _
    rw [a1]; ring
  · show v409239 D (b 2) (b 3) (b 1) ^ 4 / (b 2 * b 3 * (b 0 * b 1)) ^ 3 = _
    rw [a2]; ring
  · show v409239 D (b 3) (b 2) (b 1) ^ 4 / (b 3 * b 2 * (b 0 * b 1)) ^ 3 = _
    rw [a3]; ring

theorem w562150 {x y : F} {N : Γ} (hy : w y ≤ N) (h : w (x + y) < N) (e : w x = N) : w y = N :=
  hy.eq_of_not_lt fun z => h.ne (by rw [Valuation.map_add_eq_of_lt_left _ (e ▸ z), e])

theorem w826661 (s : w559789.w897359 D b) (h : w (b 0 + b 1) < n746359 w b) : w117227 w b (n746359 w b) := by
  have le : ∀ i, w (b i) ≤ n746359 w b := fun i => Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h' : w (b 2 + b 3) < n746359 w b := by
    have e := s.eq
    rw [Fin.sum_univ_four] at e
    rwa [show b 2 + b 3 = -(b 0 + b 1) by linear_combination e, w.map_neg]
  refine ⟨le, ⟨w562150 (le 1) h, w562150 (le 0) (add_comm (b 0) _ ▸ h)⟩, ⟨w562150 (le 3) h', w562150 (le 2) (add_comm (b 2) _ ▸ h')⟩, ?_⟩
  obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (b i)
  fin_cases i
  exacts [.inl (w562150 (le 1) h e.symm), .inl e.symm, .inr (w562150 (le 3) h' e.symm), .inr e.symm]

variable {N : Γ} (h : w117227 w b N)
include h
theorem w117227.v157470 (m : Fin 4) : w117227 w (v157470 b m) N := by
  fin_cases m
  exacts [⟨fun _ => h.le _, h.t0, h.t2, h.ex⟩, ⟨fun _ => h.le _, h.t0.symm, h.t2, h.ex.imp_left h.t0.2⟩,
    ⟨fun _ => h.le _, h.t2, h.t0, h.ex.symm⟩, ⟨fun _ => h.le _, h.t2.symm, h.t0, h.ex.symm.imp_left h.t2.2⟩]

theorem w117227.w173738 : n746359 w b = N := le_antisymm (Finset.sup_le fun i _ => h.le i) (h.ex.elim
  (fun e => e ▸ Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))
  fun e => e ▸ Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3))

theorem w117227.small (z : w (b 0) < N) : w (b 1) < N ∧ w (b 2) = N ∧ w (b 3) = N :=
  have a := fun e => z.ne (h.t0.2 e)
  ⟨(h.le 1).lt_of_ne a, h.t2.2 (h.ex.resolve_left a), h.ex.resolve_left a⟩

theorem w117227.v383748 (z : w (b 0) < w (b 1)) : w (b 1) < N ∧ w (b 2) = N ∧ w (b 3) = N := h.small (z.trans_le (h.le 1))

theorem w117227.all (z : ¬ w915899 w b) (e : w (b 3) = N) (i : Fin 4) : w (b i) = N := by
  have a : w (b 0) = N := (h.le 0).eq_of_not_lt fun y => z ⟨e ▸ y, e ▸ (h.small y).1⟩
  fin_cases i
  exacts [a, h.t0.1 a, h.t2.2 e, e]

theorem w117227.v584265 {m m' : Fin 4} (s : w (w013338.v157470 b m 0) < w (w013338.v157470 b m 1)) (s' : w (w013338.v157470 b m' 0) < w (w013338.v157470 b m' 1)) :
    m = m' := by
  have a := (h.v157470 m).v383748 s
  have a' := (h.v157470 m').v383748 s'
  fin_cases m <;> fin_cases m' <;>
    first | rfl | exact (lt_asymm s s').elim | exact absurd a'.2.1 a.1.ne | exact absurd a'.2.2 a.1.ne

theorem w117227.w859662 {m : Fin 4} (s : w (w013338.v157470 b m 0) < w (w013338.v157470 b m 1)) :
    w013338.v157470 b m = if w (b 2) = w (b 3) then w859662 w b else w023256 (w859662 w b) := by
  have a := (h.v157470 m).v383748 s
  have e := a.2.1.trans a.2.2.symm
  unfold w559789.w859662
  fin_cases m
  · rw [if_pos (show w (b 2) = w (b 3) from e), if_neg (show ¬ w (b 1) < w (b 0) from s.not_gt),
      if_neg (show ¬ w (b 3) < w (b 2) from e.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_pos (show w (b 2) = w (b 3) from e), if_pos (show w (b 1) < w (b 0) from s),
      if_neg (show ¬ w (b 3) < w (b 2) from e.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_neg (show ¬ w (b 2) = w (b 3) from s.ne), if_neg (show ¬ w (b 1) < w (b 0) from e.not_gt),
      if_neg (show ¬ w (b 3) < w (b 2) from s.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_neg (show ¬ w (b 2) = w (b 3) from s.ne'), if_neg (show ¬ w (b 1) < w (b 0) from e.not_gt),
      if_pos (show w (b 3) < w (b 2) from s)]
    funext i; fin_cases i <;> rfl

omit h in
theorem w594551 (z : ¬ ∃ m, w (v157470 b m 0) < w (v157470 b m 1)) : w859662 w b = b ∧ w (b 0) = w (b 1) ∧ w (b 2) = w (b 3) := by
  have a : ∀ m, w (v157470 b m 1) ≤ w (v157470 b m 0) := fun m => not_lt.1 fun y => z ⟨m, y⟩
  refine ⟨?_, le_antisymm (a 1) (a 0), le_antisymm (a 3) (a 2)⟩
  unfold w859662
  rw [if_neg (show ¬ w (b 1) < w (b 0) from (a 1).not_gt), if_neg (show ¬ w (b 3) < w (b 2) from (a 3).not_gt)]
  rfl

theorem w117227.v037707 {c : Fin 4 → F} (hc : c ∈ [w559789.w859662 w b, w023256 (w559789.w859662 w b)]) (n : w (c 0) ≠ w (c 1)) :
    ∃ m, w (w013338.v157470 b m 0) < w (w013338.v157470 b m 1) ∧ c = w013338.v157470 b m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  by_cases z : ∃ m, w (w013338.v157470 b m 0) < w (w013338.v157470 b m 1)
  · obtain ⟨m, s⟩ := z
    have a := (h.v157470 m).v383748 s
    have e := a.2.1.trans a.2.2.symm
    have r := h.w859662 s
    refine ⟨m, s, ?_⟩
    split_ifs at r <;> rw [r] at e ⊢ <;> rcases hc with rfl | rfl
    exacts [rfl, absurd e n, absurd e n, rfl]
  · obtain ⟨a, a1, a2⟩ := w594551 z
    rw [a] at hc
    rcases hc with rfl | rfl
    exacts [absurd a1 n, absurd a2 n]
end

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ}
  {δ : F → F} {u b : Fin 4 → F} {κ : F} {L Θ : Γ}

theorem w372568 (h : w 2 < 1) : w 7 = 1 ∧ w (6 / 7) = w 2 := by
  have a : w 3 = 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have c : w 6 = w 2 := by rw [show (6 : F) = 2 * 3 by norm_num, map_mul, a, mul_one]
  have e : w 7 = 1 := by
    rw [show (7 : F) = 1 + 6 by norm_num, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one, c]), map_one]
  exact ⟨e, by rw [map_div₀, e, c, div_one]⟩

omit [CharZero F] in
theorem w177947 {x y : F} (hy : y ≠ 0) (e : w x = w y) : w (x / y) = 1 := by
  rw [map_div₀, e, div_self ((Valuation.ne_zero_iff w).2 hy)]

omit [CharZero F] in
theorem w337596 {x y : F} (e : w x ≤ w y) : w (x / y) ≤ 1 := by
  rw [map_div₀]; exact div_le_one_of_le₀ e zero_le'

omit [CharZero F] in
theorem w704313 (s : w559789.w897359 D u) (h : One D w δ u L Θ) {m : Fin 4} (z : w (v157470 u m 0) < w (v157470 u m 1)) :
    v157470 u m ∈ [w859662 w u, w023256 (w859662 w u)] ∧ w476996 D w u = w574720 D w (v157470 u m) ∧ w (lam D (v157470 u m)) = L ∧
      w960669 D w δ (v157470 u m) Θ := by
  have r := (w826661 s h.2.1).w859662 z
  have n : ∀ i, w859662 w u i ≠ 0 := fun _ => s.ne _
  unfold w476996
  split_ifs at r ⊢ <;> rw [r]
  · exact ⟨by simp, rfl, h.1, h.2.2.1⟩
  · refine ⟨by simp, rfl, ?_, h.2.2.2⟩
    rw [← h.1, ← w.map_neg, lam, lam, w902724 (n 1) (n 3)]
    show w (-v407895 D (w859662 w u 3 / w859662 w u 1)) = _
    rw [w902724 (n 3) (n 1), neg_sub]

theorem w841343 (hb : ∀ i, b i ≠ 0) (h2 : w 2 < 1) (e0 : w (b 0) = w (b 1)) (e2 : w (b 2) = w (b 3)) (h0 : Θ ≠ 0)
    (h1 : Θ ≤ 1) (hμ : Θ ≤ w (b 1 / b 3)) (hl : w (lam D b) ≤ L) (h : w (w255345 D b κ) ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 7) :
    w (wt b * w485201 D b κ ^ 4) ≤ w 2 ^ 12 * Θ ^ 2 * L ^ 12 := by
  have e : w (b 0 / b 3) = w (b 1 / b 3) := by rw [map_div₀, map_div₀, e0]
  rw [w255345, map_mul, map_div₀ w (_ * _), map_mul, map_pow, w177947 (hb 3) e2, div_one, e, ← sq] at h
  rw [wt, w485201, map_mul, map_mul, map_div₀ w (_ ^ 2), map_pow, map_pow, map_pow, map_mul, map_mul, map_pow,
    w177947 (hb 3) e2, w177947 (hb 1) e0, (w372568 h2).2, one_pow, div_one, one_mul]
  exact v321794 h0 h1 hμ hl h

omit [CharZero F] in
theorem w856438 (hb : ∀ i, b i ≠ 0) (e : b 0 + b 1 + b 2 + b 3 = 0) (h2 : w 2 < 1) {N : Γ} (z : w117227 w b N)
    (w254759 : w (b 0) ≤ w (b 1)) (w694113 : w (b 3) = N) (w702372 : lam D b ≠ 0) (h1 : Θ ≤ 1) (h : w960669 D w δ b Θ) :
    w (v407895 D (b 2 / b 3)) ≤ w (lam D b) := by
  obtain ⟨c1, -, w915672, -⟩ := h (w694113.trans z.w173738.symm)
  have n0 := hb 0
  have n1 := hb 1
  have w074350 := hb 3
  have w287158 : D (b 1 / b 3) = b 1 / b 3 * lam D b := by rw [lam, v407895]; field_simp
  have dA : D (b 0 / b 1) = b 0 / b 1 * lam D b * w563421 D b := by rw [w563421, v407895]; field_simp
  have d2 : D (b 2 / b 3) = -(lam D b * (b 1 / b 3 * (1 + b 0 / b 1 + b 0 / b 1 * w563421 D b))) := by
    rw [show b 2 / b 3 = -(1 + b 1 / b 3 * (1 + b 0 / b 1)) by field_simp; linear_combination e, map_neg, map_add,
      D.map_one_eq_zero, D.leibniz, map_add, D.map_one_eq_zero, dA, w287158, smul_eq_mul, smul_eq_mul]
    ring
  rw [map_mul, map_pow] at w915672
  have a := low (w337596 w254759) h2.le h1 c1 w915672 (n := 1) (by norm_num)
  rw [pow_one, ← map_mul] at a
  rw [v407895, map_div₀, w177947 w074350 ((z.t2.2 w694113).trans w694113.symm), div_one, d2, w.map_neg, map_mul, map_mul]
  exact drop rfl (mul_le_one' (w337596 (w694113 ▸ z.le 1)) (w.map_add_le (w.map_add_le w.map_one.le (w337596 w254759)) a))

theorem w430473 (hb : ∀ i, b i ≠ 0) (h2 : w 2 < 1) {N : Γ} (z : w117227 w b N) (s : w (b 0) < w (b 1)) (w763331 : L ≠ 0)
    (hl : w (lam D b) = L) (h1 : Θ ≤ 1) (h : w960669 D w δ b Θ) (hk : w κ ≤ L)
    (hp : w (v071449 D b κ) ≤ w 2 ^ 12 * Θ ^ 2 * L ^ 12) : w574720 D w b ≤ w 2 ^ 4 * Θ ^ 2 := by
  obtain ⟨-, e2, w694113⟩ := z.v383748 s
  obtain ⟨c1, -, w915672, -, w383179⟩ := h (w694113.trans z.w173738.symm)
  rw [if_neg (Valuation.map_add_eq_of_lt_right _ s).not_lt] at w383179
  have w702372 : lam D b ≠ 0 := fun e => w763331 (by rw [← hl, e, map_zero])
  refine v193183 (pow_ne_zero 12 w763331) ?_
  have e := w774054 (w := w) hb w702372
  rw [hl, if_pos s, show w065886 D b (1 / 7) = w065886 D b 1 - w485201 D b κ + 6 / 7 * lam D b * κ * (2 * w802905 D b + κ) by
    simp only [w065886, w485201]; ring] at e
  rw [map_mul, map_pow] at w915672
  refine e.trans_le ((w765890 w _ _ _ 4).trans (max_le (hp.trans (mul_le_mul' (mul_le_mul'
    (pow_le_pow_of_le_one zero_le' h2.le (by norm_num)) le_rfl) le_rfl)) ?_))
  rw [wt, map_mul, map_mul, map_div₀ w (_ ^ 2), map_pow, map_pow, map_pow, map_mul, map_mul, map_mul,
    w177947 (hb 3) (e2.trans w694113.symm), (w372568 h2).2, one_pow, div_one, w383179, hl]
  refine v113116 hk ?_
  rw [← map_pow, ← map_mul]
  refine (w765890 w _ _ _ 4).trans (max_le ?_ ?_)
  · rw [show b 0 / b 1 * (2 * w802905 D b) ^ 4 = lam D b ^ 4 * (2 ^ 4 * (b 0 / b 1 * w563421 D b ^ 4)) by
      rw [w563421, w802905]; field_simp, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hl]
    exact drop rfl (mul_le_one' (pow_le_one₀ zero_le' h2.le) (low (w337596 s.le) h2.le h1 c1 w915672 (by norm_num)))
  · rw [map_mul, map_pow]
    exact (drop (mul_comm _ _) (w337596 s.le)).trans (w857491 hk 4)

end w439130.w165290.w013338

import P.M57042

noncomputable section
namespace w439130.w057554
open w439130.w469703 Classical
namespace w526362

theorem w527108 (x : Γ) (hx : x ≠ 0) :
    x = ((Multiplicative.ofAdd (toLex (w553964 x, -w875373 x)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  unfold w553964 w875373
  rw [dif_neg hx, dif_neg hx, neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero hx]
  rfl

theorem w208018 (r : ℝ) (n : ℤ) :
    w553964 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold w553964
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem w238621 (r : ℝ) (n : ℤ) :
    w875373 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold w875373
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem w912952 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (x * y) = w553964 x + w553964 y ∧ w875373 (x * y) = w875373 x + w875373 y := by
  rw [w527108 x hx, w527108 y hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, w208018, w238621]
  exact ⟨trivial, by ring⟩

theorem w601652 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ w553964 x < w553964 y ∨ (w553964 x = w553964 y ∧ w875373 y ≤ w875373 x) := by
  rw [w527108 x hx, w527108 y hy, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [w208018, w238621, neg_le_neg_iff]

theorem w180954 : w553964 1 = 0 ∧ w875373 1 = 0 := by
  have h : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, w208018, w238621]
  simp

theorem w313436 : w553964 0 = 0 ∧ w875373 0 = 0 := by
  unfold w553964 w875373
  simp

theorem w246087 {x : Γ} (hx : x ≠ 0) (h0 : w553964 x = 0) : x ≤ 1 ↔ 0 ≤ w875373 x := by
  rw [w601652 hx one_ne_zero, w180954.1, w180954.2, h0]
  simp

theorem w442561 {x : Γ} (hx : x ≠ 0) (h0 : w553964 x = 0) (h1 : w875373 x = 0) : x = 1 := by
  rw [w527108 x hx, h0, h1, neg_zero]
  rfl

theorem w618293 {F : Type} [Field F] (v : Valuation F Γ) {x : F} (h : v (x - 1) < 1) :
    v x = 1 := by
  have e : x = (x - 1) + 1 := by ring
  rw [e, Valuation.map_add_eq_of_lt_right v (by rw [map_one]; exact h), map_one]


theorem w357261 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (z : F)
    (P : Polynomial K) : Polynomial.aeval z P =
      algebraMap K F P.leadingCoeff * (P.roots.map fun α => z - algebraMap K F α).prod := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun α _ => ?_
  simp


theorem w681386 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : v930451 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : t ≠ 0) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 ∧
      w553964 (H.v a ρ (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  refine ⟨?_, H.norm a ρ t⟩
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact ht

theorem w725582 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : v930451 D z c) (a ρ : PadicAlgCl p) {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact lt_of_le_of_ne zero_le' (w681386 H a ρ ht).1.symm
  rw [← not_le]
  intro hle
  rw [w601652 (w681386 H a ρ ht).1 (w681386 H a ρ hs).1,
    (w681386 H a ρ ht).2, (w681386 H a ρ hs).2] at hle
  have := Real.log_lt_log (norm_pos_iff.2 hs) h
  rcases hle with hle | ⟨hle, -⟩ <;> linarith

theorem w683152 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  simp

theorem w767148 (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    t ^ q.den < (p : ℝ) ^ q.num ↔ Real.log t < q * Real.log p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (pow_pos ht _) (zpow_pos hp _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem w493485 (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    (p : ℝ) ^ q.num < t ^ q.den ↔ q * Real.log p < Real.log t := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (zpow_pos hp _) (pow_pos ht _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, div_lt_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem w960891 (p : ℕ) [Fact p.Prime] (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    ∃ ρ : PadicAlgCl p, x < ‖ρ‖ ∧ ‖ρ‖ < y := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have w159769 : 0 < Real.log p := Real.log_pos hp1
  have hy : 0 < y := hx.trans hxy
  obtain ⟨q, w094685, w423175⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right w159769).2 (Real.log_lt_log hx hxy))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (((p : PadicAlgCl p)⁻¹) ^ q.num) q.den_pos
  have hnorm : ‖ρ‖ ^ q.den = (p : ℝ) ^ q.num := by
    rw [← norm_pow, hρ, norm_zpow, norm_inv, w683152, inv_inv]
  refine ⟨ρ, lt_of_pow_lt_pow_left₀ q.den (norm_nonneg _) ?_,
    lt_of_pow_lt_pow_left₀ q.den hy.le ?_⟩
  · rw [hnorm, w767148 p q x hx]
    exact (div_lt_iff₀ w159769).1 w094685
  · rw [hnorm, w493485 p q y hy]
    exact (lt_div_iff₀ w159769).1 w423175


section Germ
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
  (H : w289150 l D z c) {a ρ : PadicAlgCl p} (h : w668408 c a ρ) (o : Bool)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem w411635 (v : Valuation F Γ) {g : F} (hg : g ≠ 0) : v g ≠ 0 := by rwa [Ne, Valuation.zero_iff]

theorem w023522 {g k : F} {σ : K} (hk : k ≠ 0) (hg : g ≠ 0) :
    H.v a σ k < H.v a σ g ↔ w553964 (H.v a σ k) < w553964 (H.v a σ g) := by
  rw [← not_le, w601652 (w411635 _ hg) (w411635 _ hk), H.real, H.real]
  constructor
  · intro h; by_contra h'; exact h ((not_lt.1 h').lt_or_eq.imp id fun e => ⟨e, le_rfl⟩)
  · rintro h (h' | h') <;> linarith [h'] <;> linarith [h'.1]

include h in
theorem w022252 (α : K) : H.v a ρ (z - ι α) = H.v a ρ (ι (if ‖α - a‖ ≤ ‖ρ‖ then ρ else α - a)) := by
  have hρ : ι ρ ≠ 0 := by simpa using h.2.1
  have lo : ∀ β : K, H.v a ρ (ι ρ) ≤ H.v a ρ (z - ι β) := fun β => by
    have e := H.w290733 a ρ h (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β))
    have e' : Polynomial.aeval ((z - ι a) / ι ρ) (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)) =
        z - ι β := by simp; field_simp; ring
    have c1 : (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)).coeff 1 = ρ := by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
    rw [← e', e]
    refine le_trans (le_of_eq (by rw [c1])) (Finset.le_sup (f := fun n => H.v a ρ (ι
      ((Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)).coeff n))) (b := 1) ?_)
    rw [Polynomial.mem_support_iff, c1]; exact h.2.1
  have s : H.v a ρ (z - ι a) = H.v a ρ (ι ρ) := by
    have e := H.w290733 a ρ h Polynomial.X
    rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
      map_one, map_one, map_div₀] at e
    exact (div_eq_one_iff_eq (w411635 _ hρ)).1 e
  have e : z - ι α = (z - ι a) - ι (α - a) := by rw [map_sub]; ring
  split_ifs with hα
  · refine le_antisymm ?_ (lo α)
    rw [e]
    refine (Valuation.map_sub _ _ _).trans (max_le s.le (not_lt.1 fun hlt => ?_))
    have h0 : α - a ≠ 0 := fun h0 => by simp [h0] at hlt
    rw [w023522 H hρ ((map_ne_zero _).2 h0), H.norm, H.norm] at hlt
    exact absurd (Real.log_le_log (norm_pos_iff.2 h0) hα) (not_le.2 hlt)
  · rw [e, Valuation.map_sub_eq_of_lt_right _ (s ▸ w725582 H.tov930451 a ρ (not_le.1 hα))]

include H h in
theorem w159714 (α : K) : z - ι α ≠ 0 := fun e => by
  have := w022252 H h α
  rw [e, map_zero, eq_comm, Valuation.zero_iff, map_eq_zero] at this
  split_ifs at this with hα
  · exact h.2.1 this
  · exact hα (by simp [this])

include h in
theorem v777704 (M : F → Prop) (m1 : ∀ t : K, t ≠ 0 → M (ι t)) (w066881 : ∀ α : K, M (z - ι α))
    (w894543 : ∀ x, (∀ b σ, w668408 c b σ → H.v b σ (x - 1) < 1) → M x)
    (w258653 : ∀ x y, x ≠ 0 → y ≠ 0 → M x → M y → M (x * y)) (w743280 : ∀ x, x ≠ 0 → M x → M x⁻¹) (g : F) (hg : g ≠ 0) :
    M g := by
  have ms : ∀ s : Multiset K, (s.map fun α => z - ι α).prod ≠ 0 ∧ M (s.map fun α => z - ι α).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using m1 1 one_ne_zero
    | cons α s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact ⟨mul_ne_zero (w159714 H h α) ih.1, w258653 _ _ (w159714 H h α) ih.1 (w066881 α) ih.2⟩
  have mp : ∀ P : Polynomial K, Polynomial.aeval z P ≠ 0 → M (Polynomial.aeval z P) := fun P hP => by
    have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 fun e => hP (by simp [e])
    rw [w357261]
    exact w258653 _ _ (by simpa using hl) (ms _).1 (m1 _ hl) (ms _).2
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  have hx : g * Polynomial.aeval z Q / Polynomial.aeval z P ≠ 0 := fun e => by
    have := h1 a ρ h
    simp [e] at this
  have hP : Polynomial.aeval z P ≠ 0 := fun e => hx (by simp [e])
  have hQ : Polynomial.aeval z Q ≠ 0 := fun e => hx (by simp [e])
  have := w258653 _ _ (mul_ne_zero hx hP) (inv_ne_zero hQ) (w258653 _ _ hx hP (w894543 _ h1) (mp P hP)) (w743280 _ hQ (mp Q hQ))
  rwa [div_mul_cancel₀ _ hP, mul_inv_cancel_right₀ hQ] at this

def w820043 (c a ρ : K) (o : Bool) (P : K → Prop) : Prop := ∃ ε > (0 : ℝ), ∀ σ, w668408 c a σ →
  (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) → |Real.log ‖σ‖ - Real.log ‖ρ‖| < ε → P σ

variable {o} in
theorem w820043.v873474 {P P' : K → Prop} (h1 : w820043 c a ρ o P) (h2 : w820043 c a ρ o P') : w820043 c a ρ o fun σ => P σ ∧ P' σ := by
  obtain ⟨ε, e, h1⟩ := h1
  obtain ⟨ε', e', h2⟩ := h2
  exact ⟨min ε ε', lt_min e e', fun σ x y t =>
    ⟨h1 σ x y (t.trans_le (min_le_left _ _)), h2 σ x y (t.trans_le (min_le_right _ _))⟩⟩

variable {o} in
include h in
theorem w820043.v601682 {P : K → Prop} (h1 : w820043 c a ρ o P) :
    ∃ σ, w668408 c a σ ∧ 0 < |Real.log ‖σ‖ - Real.log ‖ρ‖| ∧ P σ := by
  obtain ⟨ε, e, h1⟩ := h1
  have w575353 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have e1 : 1 < Real.exp ε := Real.one_lt_exp_iff.2 e
  cases o
  · have hc : (if ‖c‖ < ‖a‖ then 0 else ‖c‖) < ‖ρ‖ := by
      split_ifs with h'
      exacts [w575353, (lt_max_iff.1 h.2.2.2).resolve_left h']
    have q0 : 0 < ‖ρ‖ / Real.exp ε := by positivity
    obtain ⟨σ, s1, s2⟩ := w960891 p _ _ (lt_max_of_lt_left q0) (max_lt (div_lt_self w575353 e1) hc)
    rw [max_lt_iff] at s1
    have s0 := q0.trans s1.1
    have l1 := Real.log_lt_log s0 s2
    have w079641 := Real.log_lt_log q0 s1.1
    rw [Real.log_div w575353.ne' (Real.exp_ne_zero _), Real.log_exp] at w079641
    have ad : w668408 c a σ := ⟨h.1, norm_pos_iff.1 s0, s2.trans h.2.2.1, by
      have := s1.2
      split_ifs at this with h'
      exacts [lt_max_of_lt_left h', lt_max_of_lt_right this]⟩
    exact ⟨σ, ad, abs_pos.2 (by linarith), h1 σ ad (by simpa using s2) (abs_lt.2 ⟨by linarith, by linarith⟩)⟩
  · obtain ⟨σ, s1, s2⟩ := w960891 p _ _ w575353 (lt_min h.2.2.1 (lt_mul_of_one_lt_right w575353 e1))
    rw [lt_min_iff] at s2
    have l1 := Real.log_lt_log w575353 s1
    have w079641 := Real.log_lt_log (w575353.trans s1) s2.2
    rw [Real.log_mul w575353.ne' (Real.exp_ne_zero _), Real.log_exp] at w079641
    have ad : w668408 c a σ := ⟨h.1, norm_pos_iff.1 (w575353.trans s1), s2.1, h.2.2.2.trans_le (max_le_max le_rfl s1.le)⟩
    exact ⟨σ, ad, abs_pos.2 (by linarith), h1 σ ad (by simpa using s1) (abs_lt.2 ⟨by linarith, by linarith⟩)⟩

variable (a ρ) in
def w812906 (g : F) (n : ℤ) : Prop := w820043 c a ρ o fun σ =>
  w553964 (H.v a σ g) = w553964 (H.v a ρ g) - n * |Real.log ‖σ‖ - Real.log ‖ρ‖|

theorem w681958 {x y : F} {m n : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : w812906 H a ρ o x m) (h2 : w812906 H a ρ o y n) :
    w812906 H a ρ o (x * y) (m + n) := by
  obtain ⟨ε, e, h3⟩ := h1.v873474 h2
  refine ⟨ε, e, fun σ s1 s2 w624511 => ?_⟩
  obtain ⟨e1, e2⟩ := h3 σ s1 s2 w624511
  rw [map_mul, map_mul, (w912952 (w411635 _ hx) (w411635 _ hy)).1, (w912952 (w411635 _ hx) (w411635 _ hy)).1, e1, e2]
  push_cast; ring

theorem w592753 (v : Valuation F Γ) {x : F} (hx : x ≠ 0) : w553964 (v x⁻¹) = -w553964 (v x) ∧ w875373 (v x⁻¹) = -w875373 (v x) := by
  have := w912952 (w411635 v hx) (w411635 v (inv_ne_zero hx))
  rw [← map_mul, mul_inv_cancel₀ hx, map_one, w180954.1, w180954.2] at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem w461952 (t : K) : w812906 H a ρ o (ι t) 0 := ⟨1, one_pos, fun σ _ _ _ => by simp [H.norm]⟩

include h in
theorem w299717 {x : F} (hx : ∀ b σ, w668408 c b σ → H.v b σ (x - 1) < 1) : w812906 H a ρ o x 0 :=
  ⟨1, one_pos, fun σ s _ _ => by simp [w618293 _ (hx a σ s), w618293 _ (hx a ρ h)]⟩

include h in
theorem w205785 (α : K) : w812906 H a ρ o (z - ι α)
    (if o then (if ‖α - a‖ ≤ ‖ρ‖ then -1 else 0) else if ‖α - a‖ < ‖ρ‖ then 1 else 0) := by
  have w575353 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  refine ⟨if α - a = 0 ∨ ‖α - a‖ = ‖ρ‖ then 1 else |Real.log ‖α - a‖ - Real.log ‖ρ‖|, ?_, fun σ s1 s2 w624511 => ?_⟩
  · split_ifs with h'
    · exact one_pos
    · push_neg at h'
      exact abs_pos.2 (sub_ne_zero.2 fun e => h'.2 (Real.log_injOn_pos (norm_pos_iff.2 h'.1) w575353 e))
  have s0 : 0 < ‖σ‖ := norm_pos_iff.2 s1.2.1
  beta_reduce
  rw [w022252 H s1, w022252 H h, H.norm, H.norm]
  cases o
  · have s2 : ‖σ‖ < ‖ρ‖ := by simpa using s2
    have l1 := Real.log_lt_log s0 s2
    rw [abs_of_neg (by linarith)] at w624511 ⊢
    rcases lt_trichotomy ‖α - a‖ ‖ρ‖ with t | t | t
    · have : ‖α - a‖ ≤ ‖σ‖ := not_lt.1 fun t' => by
        have w079641 := Real.log_lt_log s0 t'
        have w166225 := Real.log_lt_log (s0.trans t') t
        rw [if_neg (not_or.2 ⟨norm_pos_iff.1 (s0.trans t'), t.ne⟩), abs_of_neg (by linarith)] at w624511
        linarith
      simp [this, t, t.le]
    · simp [t, s2.not_ge]
    · simp [t.not_ge, (s2.trans t).not_ge, t.not_gt]
  · have s2 : ‖ρ‖ < ‖σ‖ := by simpa using s2
    have l1 := Real.log_lt_log w575353 s2
    rw [abs_of_pos (by linarith)] at w624511 ⊢
    by_cases t : ‖α - a‖ ≤ ‖ρ‖
    · simp [t, t.trans s2.le]
    · have t' := not_le.1 t
      have : ¬ ‖α - a‖ ≤ ‖σ‖ := fun t'' => by
        have w079641 := Real.log_le_log (w575353.trans t') t''
        have w166225 := Real.log_lt_log w575353 t'
        rw [if_neg (not_or.2 ⟨norm_pos_iff.1 (w575353.trans t'), t'.ne'⟩), abs_of_pos (by linarith)] at w624511
        linarith
      simp [t, this]

include h in
theorem w449926 (g : F) (hg : g ≠ 0) : ∃ n, w812906 H a ρ o g n := by
  refine v777704 H h (fun g => ∃ n, w812906 H a ρ o g n) (fun t _ => ⟨_, w461952 H o t⟩) (fun α => ⟨_, w205785 H h o α⟩)
    (fun x hx => ⟨_, w299717 H h o hx⟩) (fun x y hx hy ⟨_, h1⟩ ⟨_, h2⟩ => ⟨_, w681958 H o hx hy h1 h2⟩) ?_ g hg
  rintro x hx ⟨n, ε, e, h1⟩
  refine ⟨-n, ε, e, fun σ s1 s2 w624511 => ?_⟩
  beta_reduce
  rw [(w592753 _ hx).1, (w592753 _ hx).1, h1 σ s1 s2 w624511]
  push_cast; ring

def w341874 (g : F) : Γ := if hg : g = 0 then 0 else
  ((Multiplicative.ofAdd (toLex (w553964 (H.v a ρ g), -(w449926 H h o g hg).choose)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem w308750 {g : F} (hg : g ≠ 0) : w341874 H h o g ≠ 0 ∧ w553964 (w341874 H h o g) = w553964 (H.v a ρ g) ∧
    w812906 H a ρ o g (w875373 (w341874 H h o g)) ∧ ∀ n, w812906 H a ρ o g n → w875373 (w341874 H h o g) = n := by
  have s := (w449926 H h o g hg).choose_spec
  rw [w341874, dif_neg hg, w208018, w238621, neg_neg]
  refine ⟨WithZero.coe_ne_zero, rfl, s, fun n hn => ?_⟩
  obtain ⟨σ, -, t, e1, e2⟩ := (s.v873474 hn).v601682 h
  exact_mod_cast mul_right_cancel₀ t.ne' (sub_right_injective (e1.symm.trans e2))

theorem w744434 {g k : F} (hlt : w341874 H h o k < w341874 H h o g) : w820043 c a ρ o fun σ =>
    0 < |Real.log ‖σ‖ - Real.log ‖ρ‖| → H.v a σ k < H.v a σ g := by
  have hg : g ≠ 0 := fun e => by simp [e, w341874] at hlt
  by_cases hk : k = 0
  · exact ⟨1, one_pos, fun σ _ _ _ _ => by rw [hk, map_zero]; exact zero_lt_iff.2 (w411635 _ hg)⟩
  obtain ⟨w586492, g1, g2, -⟩ := w308750 H h o hg
  obtain ⟨w450000, w456038, w475049, -⟩ := w308750 H h o hk
  rw [← not_le, w601652 w586492 w450000, g1, w456038, not_or, not_lt, not_and, not_le] at hlt
  obtain ⟨ε, e, h3⟩ := g2.v873474 w475049
  set N : ℝ := (w875373 (w341874 H h o g) : ℝ) - w875373 (w341874 H h o k) with hN
  rcases hlt.1.lt_or_eq with t | t
  · refine ⟨min ε ((w553964 (H.v a ρ g) - w553964 (H.v a ρ k)) / (|N| + 1)), lt_min e (by
      have := sub_pos.2 t; positivity), fun σ s1 s2 w624511 w886459 => ?_⟩
    obtain ⟨e1, e2⟩ := h3 σ s1 s2 (w624511.trans_le (min_le_left _ _))
    have w407511 := (lt_div_iff₀ (by positivity)).1 (w624511.trans_le (min_le_right _ _))
    rw [w023522 H hk hg, e1, e2]
    nlinarith [le_abs_self N]
  · refine ⟨ε, e, fun σ s1 s2 w624511 w886459 => ?_⟩
    obtain ⟨e1, e2⟩ := h3 σ s1 s2 w624511
    have : (w875373 (w341874 H h o g) : ℝ) < w875373 (w341874 H h o k) := by exact_mod_cast hlt.2 t.symm
    rw [w023522 H hk hg, e1, e2, t]
    nlinarith

theorem w784138 {x y k : F} (w573381 : ∀ σ, w668408 c a σ → H.v a σ k ≤ max (H.v a σ x) (H.v a σ y)) :
    w341874 H h o k ≤ max (w341874 H h o x) (w341874 H h o y) := by
  by_contra hn
  rw [not_le, max_lt_iff] at hn
  obtain ⟨σ, s, t, e1, e2⟩ := ((w744434 H h o hn.1).v873474 (w744434 H h o hn.2)).v601682 h
  exact absurd (w573381 σ s) (not_le.2 (max_lt (e1 t) (e2 t)))

def w942977 : Valuation F Γ where
  toFun := w341874 H h o
  map_zero' := dif_pos rfl
  map_one' := w442561 (w308750 H h o one_ne_zero).1 (by rw [(w308750 H h o one_ne_zero).2.1, map_one, w180954.1])
    ((w308750 H h o one_ne_zero).2.2.2 0 (by simpa using w461952 (a := a) (ρ := ρ) H o 1))
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx, w341874]
    by_cases hy : y = 0
    · simp [hy, w341874]
    obtain ⟨x0, x1, w838305, -⟩ := w308750 H h o hx
    obtain ⟨w253539, w223984, y2, -⟩ := w308750 H h o hy
    obtain ⟨w450000, w456038, -, w475049⟩ := w308750 H h o (mul_ne_zero hx hy)
    rw [w527108 _ w450000, w527108 _ (mul_ne_zero x0 w253539), (w912952 x0 w253539).1, (w912952 x0 w253539).2, w456038,
      w475049 _ (w681958 H o hx hy w838305 y2), x1, w223984, map_mul, (w912952 (w411635 _ hx) (w411635 _ hy)).1]
  map_add_le_max' x y := w784138 H h o fun σ _ => Valuation.map_add _ _ _

theorem w065704 : v090508 p (w942977 H h o) (H.δ a) := by
  refine ⟨fun x y => ?_, fun x y => ?_, ?_⟩
  · rw [mul_max, ← map_mul, ← map_mul]
    exact w784138 H h o fun σ s => by rw [map_mul, map_mul, ← mul_max]; exact (H.ap a σ s).add x y
  · rw [← map_mul, ← map_mul, ← max_self (w942977 H h o (_ * _))]
    exact w784138 H h o fun σ s => by rw [max_self, map_mul, map_mul]; exact (H.ap a σ s).mul x y
  · rw [← map_mul, ← max_self (w942977 H h o (_ * _))]
    exact w784138 H h o fun σ s => by rw [max_self, map_mul]; exact (H.ap a σ s).prime
end Germ

end w526362

end w439130.w057554

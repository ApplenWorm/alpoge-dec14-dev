import P.M29818
set_option autoImplicit false

namespace w258468.w909347.C
open w803620 w740347.w196953.J

section
variable {K L : Type} [Field K] [Field L] {O : ValuationSubring K} {π π' : K}
theorem w321856 (φ : K →+* L) (O : ValuationSubring L) (a b : K) :
    (O.comap φ).valuation a ≤ (O.comap φ).valuation b ↔ O.valuation (φ a) ≤ O.valuation (φ b) :=
  Valuation.isEquiv_of_val_le_one (v := (O.comap φ).valuation) (v' := O.valuation.comap φ) (fun x => by
    rw [Valuation.comap_apply, O.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff]; rfl) a b
theorem w198004 (a : w369767 O π) (b : w369767 O π') : O.valuation π = O.valuation π' := (b.2.2 _ a.2.1).antisymm (a.2.2 _ b.2.1)
theorem w630540 (d : IsDiscreteValuationRing O) : ∃ π, w369767 O π ∧ ∀ a ≠ 0, a ∈ O → ∃ e : ℕ, O.valuation a = O.valuation π ^ e := by
  obtain ⟨π, i⟩ := IsDiscreteValuationRing.exists_irreducible O
  have l := (O.valuation_lt_one_iff π).1 i.not_isUnit
  have h : ∀ a ≠ 0, a ∈ O → ∃ e : ℕ, O.valuation a = O.valuation π ^ e := fun a n m => by
    obtain ⟨e, u, q⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := ⟨a, m⟩) (fun z => n (congrArg Subtype.val z)) i
    exact ⟨e, by rw [show a = (u : O) * (π : K) ^ e from congrArg Subtype.val q, map_mul, O.valuation_unit, one_mul, map_pow]⟩
  refine ⟨π, ⟨fun z => i.ne_zero (Subtype.ext z), l, fun a q => ?_⟩, h⟩
  by_cases n : a = 0
  · simp [n]
  obtain ⟨e, r⟩ := h a n ((O.valuation_le_one_iff a).1 q.le)
  exact r.trans_le (pow_le_of_le_one zero_le l.le fun z => q.ne (by rw [r, z, pow_zero]))
theorem w938749 (u : w369767 O π) {a b : K} (h : O.valuation a < O.valuation b) : O.valuation a ≤ O.valuation (π * b) := by
  have p := zero_le.trans_lt h
  have := u.2.2 (a / b) (by rwa [map_div₀, div_lt_one₀ p])
  rwa [map_div₀, div_le_iff₀ p, ← map_mul] at this
end
theorem w408590 {K L : Type} [Field K] [Field L] (φ : K →+* L) {U : ValuationSubring L} {π : K} (u : w369767 (U.comap φ) π) :
    U.valuation (φ π) < 1 ∧ ¬ ∀ a, φ a ∈ U := ⟨by simpa using mt (w321856 φ U 1 π).2 (by simpa using u.2.1), fun t => by
  have := ((U.comap φ).valuation_le_one_iff π⁻¹).2 (t _)
  rw [map_inv₀, inv_le_one₀ ((U.comap φ).valuation.pos_iff.2 u.1)] at this
  exact this.not_gt u.2.1⟩
theorem v510590 (m μ : ℕ) : m ⌈/⌉ μ ≤ m := μ.eq_zero_or_pos.elim (fun z => by simp [z]) fun p =>
  (ceilDiv_le_iff_le_mul p).2 (Nat.le_mul_of_pos_left m p)
theorem v952775 {w r μ e c m : ℕ} (w575353 : 0 < r) (w310890 : 0 < μ) (a : w ⌈/⌉ r = c + 1) (b : w ⌈/⌉ μ ≤ e * c) :
    m ⌈/⌉ μ ≤ e * (m ⌈/⌉ (r + 1)) := by
  have p := not_le.1 (mt (ceilDiv_le_iff_le_mul (b := w) (c := c) w575353).2 (by omega))
  rw [ceilDiv_le_iff_le_mul w310890, ← mul_assoc] at b ⊢
  exact ((ceilDiv_le_iff_le_mul r.succ_pos).1 le_rfl).trans (Nat.mul_le_mul_right _ (lt_of_mul_lt_mul_right' (p.trans_le b)))

variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}
  {O : ValuationSubring K} {π : K} {m : ℕ}
theorem all (t : ∀ a, w588642 D O 1 a 1) (m0 : 0 < m) (a : K) : w588642 D O m a 1 := by
  obtain ⟨b, hb⟩ := O.valuation_surjective (max 1 (O.valuation a))
  obtain ⟨u, p, q⟩ := t b
  rw [hb, one_mul, pow_one, max_le_iff] at q
  exact ⟨u, p, q.2.trans ((le_self_pow q.1 m0.ne').trans_eq (one_mul _).symm)⟩
theorem w972648 {a b : K} (h : w588642 D O m a 1) (l : O.valuation b ≤ O.valuation a) : w588642 D O m b 1 := h.imp fun _ q => ⟨q.1, l.trans q.2⟩
theorem swap {E : Type} [Field E] (φ : E →+* K) (un : w369767 O π) {ϖ a : E} (u : w369767 (O.comap φ) ϖ) {s : ℕ}
    (h : w588642 D O m (φ a * π ^ s) 1) : w588642 D O m (φ (a * ϖ ^ s)) 1 := w972648 h (by
  simp only [map_mul, map_pow]
  exact mul_le_mul_right (pow_le_pow_left' (un.2.2 _ (w408590 φ u).1) s) _)

variable [CharZero k] (w676138 : w846000) (w824676 : w999701) (w102785 : w866873) (w840570 : w931621) (f : w387038 z D)
include w676138 w824676 w102785 w840570 f
theorem w553964 (w726233 : w927134 k O) (un : w369767 O π) (m0 : 0 < m) {c : ℕ} (cm : c ≤ m) (g : K) :
    w588642 D O m (g * π ^ (m - c)) 1 ↔ ∃ u : σ → K, O.valuation g ≤ O.valuation (π ^ c * (w707046 D u / ∏ i, u i) ^ m) := by
  have p0 := O.valuation.pos_iff.2 un.1
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le cm
  rw [Nat.add_sub_cancel_left]
  simp only [map_mul, map_pow]
  rcases w824676 k K f.fg σ z D f O w726233 with t | ⟨u, i, w269440, w615437⟩
  · refine iff_of_true (all t m0 _) ?_
    obtain ⟨u, p, q⟩ := all t m0 (g / π ^ c)
    rw [one_mul, map_div₀, map_pow, div_le_iff₀ (pow_pos p0 c), mul_comm] at q
    refine ⟨u, q.trans (mul_le_mul_right (pow_le_pow_left' ?_ _) _)⟩
    by_cases n : ∏ i, u i = 0
    · obtain ⟨j, -, e⟩ := Finset.prod_eq_zero_iff.1 n
      rw [show w707046 D u = 0 from Matrix.det_eq_zero_of_column_eq_zero j fun a => (congrArg (D a) e).trans (map_zero _), zero_div]
    · rw [map_div₀, le_div_iff₀ (O.valuation.pos_iff.2 n)]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (prod_mem fun j _ => p j))
  obtain ⟨-, w736026, -, -, q, -⟩ := w102785 k K f.fg σ O u i w269440
  have e : ∀ x, O.valuation π ^ c * x ^ (c + s) * O.valuation π ^ s = (x * O.valuation (u i)) ^ (c + s) := fun x => by
    rw [w198004 w615437 un, mul_pow, mul_right_comm, ← pow_add, mul_comm]
  rw [(w840570 k K f.fg σ z D f O w726233).2.1 u i _ _ _ w269440 w615437, one_mul, map_mul, map_pow]
  refine ⟨fun h => ⟨u, le_of_mul_le_mul_right (h.trans ((pow_le_pow_left' ?_ _).trans_eq (e _).symm)) (pow_pos p0 s)⟩,
    fun ⟨y, h⟩ => (mul_le_mul_left h _).trans ((e _).trans_le (pow_le_pow_left' ?_ _))⟩
  · rw [map_div₀, div_mul_eq_mul_div, le_div_iff₀ (O.valuation.pos_iff.2 (Finset.prod_ne_zero_iff.2 fun j _ => w269440.1.1.ne_zero j)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul]
    exact mul_le_mul_right (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (prod_mem fun j _ => w736026 j))) _
  · obtain ⟨⟨E, g, -⟩, ch⟩ := w676138 k K f.fg σ u w269440.1
    rw [map_div₀, div_mul_eq_mul_div, (ch z D f).2 E g y, map_mul, mul_assoc, ← map_mul, map_prod, mul_div_assoc]
    exact mul_le_of_le_one_right' (div_le_one_of_le₀ (q E g y).1 zero_le)

variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F L] {z' : σ → L} {D' : σ → Derivation F L L} (f' : w387038 z' D')
  (φ : K →+* L) (w874362 : ∀ u, w707046 D' (φ ∘ u) = φ (w707046 D u)) {U : ValuationSubring L} {ϖ : L} (w726233 : w927134 F U) (un : w369767 U ϖ)
include w874362
omit w676138 w824676 w102785 w840570 [CharZero k] [CharZero F] in
theorem triv (t : ∀ a, φ a ∈ U) (l : U.valuation ϖ < 1) (g : K) (s : ℕ) : w588642 D' U m (φ g * ϖ ^ s) 1 := ⟨φ ∘ z, fun _ => t _, by
  rw [w874362, show w707046 D z = 1 from (congrArg Matrix.det (Matrix.ext f.dual)).trans Matrix.det_one, map_one, map_one, one_pow, one_mul]
  exact (U.valuation_le_one_iff _).2 (mul_mem (t g) (pow_mem ((U.valuation_le_one_iff _).1 l.le) s))⟩
include f' w726233 un
theorem up (w899273 : w927134 k (U.comap φ)) {g : K} {c c' : ℕ} (le : c' ≤ c) (cm : c ≤ m)
    (h : ∀ π, w369767 (U.comap φ) π → w588642 D (U.comap φ) m (g * π ^ (m - c)) 1) : w588642 D' U m (φ g * ϖ ^ (m - c')) 1 := by
  obtain ⟨π, u0, -⟩ := w630540 w899273.1
  rcases m.eq_zero_or_pos with rfl | m0
  · obtain ⟨u, p, q⟩ := h π u0
    simp only [Nat.zero_sub, pow_zero, mul_one, ValuationSubring.valuation_le_one_iff] at q
    exact ⟨φ ∘ u, p, by simpa using q⟩
  obtain ⟨u, q⟩ := (w553964 w676138 w824676 w102785 w840570 f w899273 u0 m0 cm g).1 (h π u0)
  have l := un.2.2 _ (w408590 φ u0).1
  refine (w553964 w676138 w824676 w102785 w840570 f' w726233 un m0 (le.trans cm) _).2 ⟨φ ∘ u, ((w321856 φ U _ _).1 q).trans ?_⟩
  simp only [w874362, map_mul, map_pow, map_div₀ φ, map_prod φ, Function.comp_apply]
  exact mul_le_mul_left ((pow_le_pow_left' l c).trans (pow_le_pow_right_of_le_one' un.2.1.le le)) _

theorem v761359 (w899273 : w927134 k (U.comap φ)) {g b : K} {r μ w : ℕ} (w575353 : 0 < r) (w310890 : 0 < μ) (w579066 : 0 < w)
    (h : ∀ π, w369767 (U.comap φ) π → w588642 D (U.comap φ) m (g * π ^ (m - m ⌈/⌉ (r + 1))) 1) (u0 : w369767 (U.comap φ) π)
    (nb : ¬ w588642 D (U.comap φ) w (b * π ^ (w - w ⌈/⌉ r)) 1) (hb : w588642 D' U w (φ b * ϖ ^ (w - w ⌈/⌉ μ)) 1) :
    w588642 D' U m (φ g * ϖ ^ (m - m ⌈/⌉ μ)) 1 := by
  rcases m.eq_zero_or_pos with rfl | m0
  · exact up w676138 w824676 w102785 w840570 f f' φ w874362 w726233 un w899273 (by simp) (v510590 _ _) h
  obtain ⟨u, q⟩ := (w553964 w676138 w824676 w102785 w840570 f w899273 u0 m0 (v510590 _ _) g).1 (h π u0)
  obtain ⟨y, p⟩ := (w553964 w676138 w824676 w102785 w840570 f' w726233 un w579066 (v510590 _ _) _).1 hb
  have n := w938749 u0 (not_le.1 fun a => nb ((w553964 w676138 w824676 w102785 w840570 f w899273 u0 w579066 (v510590 _ _) b).2 ⟨u, a⟩))
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero fun a : w ⌈/⌉ r = 0 => w579066.not_ge ((ceilDiv_le_iff_le_mul w575353).1 a.le)
  obtain ⟨w778160, u', w857491⟩ := w630540 w726233.1
  obtain ⟨e, he⟩ := w857491 (φ π) ((map_ne_zero φ).2 u0.1) (((U.comap φ).valuation_le_one_iff π).1 u0.2.1.le)
  have p0 := U.valuation.pos_iff.2 un.1
  have J : w707046 D' (φ ∘ u) / ∏ i, (φ ∘ u) i = φ (w707046 D u / ∏ i, u i) := by rw [w874362, map_div₀, map_prod]; rfl
  rw [w321856] at q n
  rw [w553964 w676138 w824676 w102785 w840570 f' w726233 un m0 (v510590 _ _)]
  simp only [map_mul, map_pow, he, w198004 u' un, hc] at q n p ⊢
  rcases lt_or_ge (U.valuation (φ (w707046 D u / ∏ i, u i))) (U.valuation (w707046 D' y / ∏ i, y i)) with l | l
  · refine ⟨y, q.trans ((mul_le_of_le_one_left' (pow_le_one' (pow_le_one' un.2.1.le _) _)).trans
      ((pow_le_pow_left' (w938749 un l) m).trans ?_))⟩
    rw [map_mul, mul_pow]
    exact mul_le_mul_left (pow_le_pow_right_of_le_one' un.2.1.le (v510590 _ _)) _
  refine ⟨φ ∘ u, q.trans ?_⟩
  rw [J]
  rcases eq_zero_or_pos (U.valuation (φ (w707046 D u / ∏ i, u i))) with o | o
  · rw [o, zero_pow m0.ne', mul_zero, mul_zero]
  rw [pow_succ', mul_assoc] at n
  have := le_of_mul_le_mul_right ((le_of_mul_le_mul_left n (pow_pos p0 e)).trans
    (p.trans (mul_le_mul_right (pow_le_pow_left' l w) _))) (pow_pos o w)
  rw [← pow_mul, pow_le_pow_iff_right_of_lt_one₀ p0 un.2.1] at this
  rw [← pow_mul]
  exact mul_le_mul_left (pow_le_pow_right_of_le_one' un.2.1.le (v952775 w575353 w310890 hc this)) _

end w258468.w909347.C

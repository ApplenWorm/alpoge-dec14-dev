import P.M38588

namespace w823596.w188379

open Polynomial

variable {K K' : Type} [Field K] [Field K'] {p : ℕ} [hp : Fact p.Prime] {O : ValuationSubring K}
  {O' : ValuationSubring K'} {k : Type} [Field k] [Algebra k K] [Algebra k K']

local notation "v" => ValuationSubring.valuation O
local notation "v'" => ValuationSubring.valuation O'
local notation "ι" => algebraMap k K
local notation "ι'" => algebraMap k K'

theorem w817902 (hr : w280684 O) {I : Type} [Countable I] [Nonempty I] (g h : I → K[X]) (n : I → ℕ)
    (c : I → K) (H : ∀ S : Finset I, ∃ x, ∀ i ∈ S, v ((g i).eval x) < v ((h i).eval x) ∧
      ∃ y, y ^ n i = c i * x) :
    ∃ x, ∀ i, v ((g i).eval x) < v ((h i).eval x) ∧ ∃ y, y ^ n i = c i * x := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat I
  obtain ⟨x, hx⟩ := hr (g ∘ e) (h ∘ e) (n ∘ e) (c ∘ e) fun m => (H ((Finset.range m).image e)).imp
    fun x hx i hi => hx _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi))
  exact ⟨x, he.forall.2 hx⟩

variable (h : w896417 p O) (h' : w896417 p O')
  (hs : ∀ c : k, w694117 (algebraMap k K c) (algebraMap k K' c))
  (hmax : ∀ (y : K) (y' : K'), IsAlgebraic k y →
    (∀ g : k[X], w694117 (aeval y g) (aeval y' g)) → y ∈ Set.range (algebraMap k K))
  (hr : w280684 O') [Countable k]
include h h' hs hmax hr

theorem w523780 {y : K} (hy : ∀ c, v y ≠ v (ι c)) (h1 : v (ι 1) < v y) : ∃ y', w694117 y y' ∧
    ∀ c, (v (ι c) < v y → v' (ι' c) < v' y') ∧ (v y < v (ι c) → v' y' < v' (ι' c)) := by
  classical
  have w253539 := v267889 h1
  choose d t d0 e using fun N : ℕ => w841282 h (Nat.add_one_ne_zero N) y
  obtain ⟨y', H⟩ := w817902 hr (I := k × ℕ) (fun i => if v (ι i.1) < v y then C (ι' i.1) else X)
    (fun i => if v (ι i.1) < v y then X else C (ι' i.1)) (fun i => i.2 + 1)
    (fun i => (d i.2 : K')⁻¹) fun S => by
      have M0 : ∏ i ∈ S, (i.2 + 1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => Nat.succ_ne_zero _
      obtain ⟨c, s, c0, w410163⟩ := w841282 h M0 y
      obtain ⟨α, w317976, w321127⟩ := Finset.exists_max_image
        ((insert 1 (S.image Prod.fst)).filter fun c => v (ι c) < v y) (fun c => v (ι c))
        ⟨1, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, h1⟩⟩
      have α0 : ι α ≠ 0 := fun e => by
        simpa [e] using w321127 1 (Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, h1⟩)
      obtain ⟨j, -, w, hw⟩ := w036810 h h' hs hmax M0 (α / (c * p))
      obtain ⟨b, hb⟩ : ∃ b, b = c * w ^ ∏ i ∈ S, (i.2 + 1) := ⟨_, rfl⟩
      have w747348 : v (ι α) = v (p ^ (j + 1) * ι b) := by
        rw [map_div₀, map_div₀, div_eq_iff ((v).ne_zero_iff.2 (by
          simpa using ⟨w134549 h c0, w569489 h⟩)), ← map_mul] at hw
        rw [hw, hb]
        congr 1
        simp only [map_mul, map_pow, map_natCast]
        ring
      have w583709 : v (ι α) < v (ι b) := by
        have := right_ne_zero_of_mul ((v).ne_zero_iff.1 (w747348 ▸ (v).ne_zero_iff.2 α0))
        rw [w747348, pow_succ, mul_assoc]
        exact (w682903 (w984014 _ _ _) _).trans_lt (w215425 h this)
      have w462446 : v (ι b) < v y := by
        by_contra h2
        obtain ⟨i, hi⟩ := v890808 h (w747348 ▸ (Finset.mem_filter.1 w317976).2.le) (not_lt.1 h2)
        exact hy (p ^ i * b) (by rw [hi, map_mul ι, map_pow, map_natCast])
      refine ⟨ι' b, fun i hi => ⟨?_, ?_⟩⟩
      · split_ifs with h2
        · rw [eval_C, eval_X, ← v599491 h h' hs]
          exact (w321127 _ (Finset.mem_filter.2
            ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi), h2⟩)).trans_lt w583709
        · rw [eval_C, eval_X, ← v599491 h h' hs]
          exact w462446.trans_le (not_lt.1 h2)
      · obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun i : k × ℕ => i.2 + 1) hi
        have := (hs ((d i.2 : k)⁻¹ * b)).v485831 h h' i.2.succ_ne_zero ⟨t i.2 * (ι w / s) ^ q, by
          have s0 := right_ne_zero_of_mul (w410163 ▸ w253539)
          have := w134549 h (d0 i.2)
          rw [mul_pow, ← pow_mul, mul_comm q, Nat.succ_eq_add_one, ← hq, hb, div_pow]
          simp only [map_mul, map_pow, map_natCast, map_inv₀]
          field_simp
          linear_combination ι w ^ (∏ i ∈ S, (i.2 + 1)) * ((e i.2).symm.trans w410163)⟩
        simpa using this
  have cut : ∀ c, (v (ι c) < v y → v' (ι' c) < v' y') ∧ (v y < v (ι c) → v' y' < v' (ι' c)) :=
    fun c => ⟨fun h2 => by simpa [h2] using (H (c, 0)).1,
      fun h2 => by simpa [h2.not_gt] using (H (c, 0)).1⟩
  refine ⟨y', ⟨iff_of_false w253539 (v267889 ((cut 1).1 h1)), fun n hn => ?_⟩, cut⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨z, hz⟩ := (H (0, n)).2
  exact ⟨d n, t n, z, d0 n, e n, by rw [hz, mul_inv_cancel_left₀ (w134549 h' (d0 n))]⟩

omit hp h h' hs hmax hr in
theorem w688817 {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : w a⁻¹ < w b⁻¹ ↔ w b < w a := by
  rw [map_inv₀, map_inv₀,
    inv_lt_inv₀ (zero_lt_iff.2 (w.ne_zero_iff.2 ha)) (zero_lt_iff.2 (w.ne_zero_iff.2 hb))]

theorem w587619 {y : K} (hy : ∀ c, v y ≠ v (ι c)) : ∃ y', w694117 y y' ∧
    ∀ c, (v (ι c) < v y → v' (ι' c) < v' y') ∧ (v y < v (ι c) → v' y' < v' (ι' c)) := by
  have w253539 : y ≠ 0 := by rintro rfl; simpa using hy 0
  rcases (hy 1).lt_or_gt with h1 | h1
  swap
  · exact w523780 h h' hs hmax hr hy h1
  obtain ⟨z, s, cut⟩ := w523780 h h' hs hmax hr (y := y⁻¹)
    (fun c e => hy c⁻¹ (by rw [map_inv₀, map_inv₀, ← e, map_inv₀, inv_inv]))
    (by rwa [← inv_one, map_inv₀ ι, w688817 _ (by simp) w253539])
  obtain ⟨z, rfl⟩ : ∃ w, z = w⁻¹ := ⟨z⁻¹, (inv_inv z).symm⟩
  have s' : w694117 y z := by simpa using s.v308409 h h'
  have z0 := mt s'.1.2 w253539
  refine ⟨z, s', fun c => ?_⟩
  rcases eq_or_ne c 0 with rfl | c0
  · simp [zero_lt_iff, z0]
  have c1 := (_root_.map_ne_zero ι).2 c0
  have c2 := (_root_.map_ne_zero ι').2 c0
  have := cut c⁻¹
  rw [map_inv₀ ι, map_inv₀ ι', w688817 _ c1 w253539, w688817 _ w253539 c1, w688817 _ c2 z0, w688817 _ z0 c2] at this
  exact this.symm

theorem w811350 {y : K} (hy : ∀ c, v y ≠ v (ι c)) :
    ∃ y' : K', ∀ g : k[X], w694117 (aeval y g) (aeval y' g) := by
  have w253539 : y ≠ 0 := by rintro rfl; simpa using hy 0
  obtain ⟨y', s, cut⟩ := w587619 h h' hs hmax hr hy
  refine ⟨y', fun g => v202846 h h' hs s w253539 (fun m m0 _ c e =>
    (v451400 h h' hs hmax ⟨m, m0, c, e⟩).elim hy) (fun m m0 c => ?_) g.natDegree.lt_succ_self⟩
  obtain ⟨i, hi, w, e⟩ := w036810 h h' hs hmax m0 c
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi.le
  have l1 : v (ι c) ≤ v (ι (w ^ (i + j))) := by
    rw [e, map_mul ι, map_pow, map_natCast]; exact w682903 (w984014 _ _ _) _
  have w079641 : v (ι ((p * w) ^ (i + j))) ≤ v (ι c) := by
    rw [e, show (p * w) ^ (i + j) = p ^ j * (p ^ i * w ^ (i + j)) by ring, map_mul ι, map_pow,
      map_natCast]
    exact w682903 (w984014 _ _ _) _
  have w850354 := (v171196 h h' hs _ _).1 l1
  have w585468 := (v171196 h h' hs _ _).1 w079641
  rw [map_pow (algebraMap k _)] at l1 w079641 w850354 w585468
  have w166225 : v y < v (ι w) → v y < v (ι (p * w)) := fun h2 =>
    ((w739387 h h2).trans_eq (by rw [map_mul ι, map_natCast])).lt_of_ne (hy _)
  refine ⟨fun h2 => w850354.trans_lt ((w165315 m0).2 ((cut w).1 ?_)),
    fun h2 => ((w165315 m0).2 ((cut _).2 (w166225 ((w165315 m0).1 (h2.trans_le l1))))).trans_le w585468⟩
  exact (hy w).lt_or_gt.resolve_left fun h3 => (w166225 h3).not_gt ((w165315 m0).1 (w079641.trans_lt h2))

end w823596.w188379

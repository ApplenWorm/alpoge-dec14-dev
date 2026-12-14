import P.M93429

noncomputable section
namespace w439130.w057554
open w439130.w469703 Classical
namespace w526362


theorem w949761 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : w877358 K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  refine w442561 ?_ (hu.1 _) (hu.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact hc


theorem w008421 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : v930451 D z c) {a : PadicAlgCl p} (ha : w231743 c a) (b : PadicAlgCl p) :
    H.u a (z - algebraMap (PadicAlgCl p) F b) ≠ 0 ∧
      w875373 (H.u a (z - algebraMap (PadicAlgCl p) F b)) = if b = a then 1 else 0 := by
  obtain ⟨w618899, h1⟩ := H.place a ha
  have w713276 : H.u a (z - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
    intro h0
    rw [h0, w313436.2] at h1
    exact absurd h1 (by norm_num)
  by_cases hb : b = a
  · subst hb
    simp [w713276, h1]
  · have hlt : H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
      refine lt_of_le_of_ne ((w246087 w713276 (w618899.1 _)).2 (by rw [h1]; norm_num)) ?_
      intro h
      rw [h, w180954.2] at h1
      exact absurd h1 (by norm_num)
    have hc : H.u a (algebraMap (PadicAlgCl p) F (a - b)) = 1 :=
      w949761 w618899 (sub_ne_zero.2 (Ne.symm hb))
    have e : z - algebraMap (PadicAlgCl p) F b =
        (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F (a - b) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact hlt), hc, if_neg hb]
    exact ⟨one_ne_zero, w180954.2⟩


section w923560
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : v420879 l D} {j : A.I}
  {a ρ : PadicAlgCl p} {o : Bool} {w : Valuation F Γ}
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem v441415.v620471 {c σ : K} (h : v441415 c a ρ true) (h1 : ‖ρ‖ < ‖σ‖) (h2 : ‖σ‖ < 1) : w668408 c a σ := by
  have s0 : 0 < ‖σ‖ := (norm_nonneg _).trans_lt h1
  refine ⟨h.1, norm_pos_iff.1 s0, h2, ?_⟩
  rcases h.1 with hi | rfl
  · exact hi.2.elim (fun e => lt_max_of_lt_right (by simpa [e] using s0)) lt_max_of_lt_left
  · have := h.2.2
    rw [if_pos rfl, norm_zero, max_eq_right (norm_nonneg _)] at this
    exact lt_max_of_lt_right (this.2.trans_lt h1)

theorem v886155.v377247 (hw : v886155 A j a ρ o w) (h0 : ρ ≠ 0) {g : F} (hg : g ≠ 0) {r x : ℝ} {n : ℤ} (w575353 : 0 < r)
    (hr : if o then ‖ρ‖ < r else r < ‖ρ‖)
    (w573381 : ∀ τ : K, min r ‖ρ‖ < ‖τ‖ → ‖τ‖ < max r ‖ρ‖ → w668408 (A.c j) a τ ∧ w553964 ((A.H j).v a τ g) = x + n * Real.log ‖τ‖) :
    w553964 (w g) = x + n * Real.log ‖ρ‖ ∧ w875373 (w g) = if o then -n else n := by
  obtain ⟨ε, e, hs⟩ := hw g hg
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h0
  have e1 : 1 < Real.exp ε := Real.one_lt_exp_iff.2 e
  cases o
  · have hr : r < ‖ρ‖ := by simpa using hr
    rw [min_eq_left hr.le, max_eq_right hr.le] at w573381
    have q0 : 0 < ‖ρ‖ / Real.exp ε := by positivity
    have key : ∀ τ : K, max r (‖ρ‖ / Real.exp ε) < ‖τ‖ → ‖τ‖ < ‖ρ‖ →
        x + n * Real.log ‖τ‖ = w553964 (w g) - w875373 (w g) * (Real.log ‖ρ‖ - Real.log ‖τ‖) := fun τ t1 t2 => by
      rw [max_lt_iff] at t1
      have l1 := Real.log_lt_log (w575353.trans t1.1) t2
      have w079641 := Real.log_lt_log q0 t1.2
      rw [Real.log_div p0.ne' (Real.exp_ne_zero _), Real.log_exp] at w079641
      rw [← (w573381 τ t1.1 t2).2, hs τ (w573381 τ t1.1 t2).1 (by simpa using t2) (abs_lt.2 ⟨by linarith, by linarith⟩),
        abs_of_neg (by linarith), neg_sub]
    obtain ⟨τ, t1, t2⟩ := w960891 p _ _ (lt_max_of_lt_left w575353) (max_lt hr (div_lt_self p0 e1))
    have t0 := (lt_max_of_lt_left w575353).trans t1
    obtain ⟨τ', w823203, w748634⟩ := w960891 p _ _ t0 t2
    have w456038 := key τ t1 t2
    have w475049 := key τ' (t1.trans w823203) w748634
    have w166225 := Real.log_lt_log t0 w823203
    have : (w875373 (w g) : ℝ) = n := mul_right_cancel₀ (sub_pos.2 w166225).ne' (by linarith)
    exact ⟨by rw [this] at w456038; linarith, by simpa using this⟩
  · have hr : ‖ρ‖ < r := by simpa using hr
    rw [min_eq_right hr.le, max_eq_left hr.le] at w573381
    have key : ∀ τ : K, ‖ρ‖ < ‖τ‖ → ‖τ‖ < min r (‖ρ‖ * Real.exp ε) →
        x + n * Real.log ‖τ‖ = w553964 (w g) - w875373 (w g) * (Real.log ‖τ‖ - Real.log ‖ρ‖) := fun τ t1 t2 => by
      rw [lt_min_iff] at t2
      have l1 := Real.log_lt_log p0 t1
      have w079641 := Real.log_lt_log (p0.trans t1) t2.2
      rw [Real.log_mul p0.ne' (Real.exp_ne_zero _), Real.log_exp] at w079641
      rw [← (w573381 τ t1 t2.1).2, hs τ (w573381 τ t1 t2.1).1 (by simpa using t1) (abs_lt.2 ⟨by linarith, by linarith⟩),
        abs_of_pos (by linarith)]
    obtain ⟨τ, t1, t2⟩ := w960891 p _ _ p0 (lt_min hr (lt_mul_of_one_lt_right p0 e1))
    obtain ⟨τ', w823203, w748634⟩ := w960891 p _ _ p0 t1
    have w456038 := key τ t1 t2
    have w475049 := key τ' w823203 (w748634.trans t2)
    have w166225 := Real.log_lt_log (p0.trans w823203) w748634
    have : (w875373 (w g) : ℝ) = -n := mul_right_cancel₀ (sub_pos.2 w166225).ne' (by linarith)
    exact ⟨by rw [this] at w456038; linarith, by rw [if_pos rfl]; exact_mod_cast this⟩
end w923560

theorem v629579 (n : ℤ) {x s t : ℝ} (hst : s < t) (h : n ≠ 0 → ∃ u, x + n * u = 0 ∧ (u ≤ s ∨ t ≤ u)) :
    (x + n * s < 0 ∨ (x + n * s = 0 ∧ 0 ≤ -n)) ↔ (x + n * t < 0 ∨ (x + n * t = 0 ∧ 0 ≤ n)) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨u, e, hu⟩ := h hn.ne
    have n0 : (n : ℝ) < 0 := by exact_mod_cast hn
    refine ⟨fun h' => Or.inl (by rcases h' with h' | ⟨h', -⟩ <;> nlinarith), fun h' => ?_⟩
    have h1 := h'.resolve_right fun h => absurd h.2 hn.not_ge
    have h2 : u ≤ s := hu.resolve_right fun h => by nlinarith
    exact (show x + n * s ≤ 0 by nlinarith).lt_or_eq.imp id fun e => ⟨e, by omega⟩
  · simp
  · obtain ⟨u, e, hu⟩ := h hn.ne'
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨fun h' => ?_, fun h' => Or.inl (by rcases h' with h' | ⟨h', -⟩ <;> nlinarith)⟩
    have h1 := h'.resolve_right fun h => absurd h.2 (by omega)
    have h2 : t ≤ u := hu.resolve_left fun h => by nlinarith
    exact (show x + n * t ≤ 0 by nlinarith).lt_or_eq.imp id fun e => ⟨e, hn.le⟩

section w189010
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem v485831 (q : K × ℤ) : ∃ r : K, q.1 ≠ 0 → q.2 ≠ 0 → r ≠ 0 ∧ Real.log ‖q.1‖ + q.2 * Real.log ‖r‖ = 0 := by
  obtain ⟨k, n⟩ := q
  by_cases h : n = 0
  · exact ⟨0, fun _ h' => absurd h h'⟩
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq k (Int.natAbs_pos.2 h)
  have e : Real.log ‖k‖ = (n.natAbs : ℤ) * Real.log ‖r‖ := by rw [← hr, norm_pow, Real.log_pow]; simp
  have w575353 : k ≠ 0 → r ≠ 0 := fun hk h0 => hk (by rw [← hr, h0, zero_pow (Int.natAbs_ne_zero.2 h)])
  rcases Int.natAbs_eq n with h' | h'
  · exact ⟨r⁻¹, fun hk _ => ⟨inv_ne_zero (w575353 hk), by rw [e, ← h', norm_inv, Real.log_inv]; ring⟩⟩
  · refine ⟨r, fun hk _ => ⟨w575353 hk, ?_⟩⟩
    rw [e, show (n.natAbs : ℤ) = -n by omega]; push_cast; ring

theorem v746011 {R : Set K} (hR : R.Finite) {w253539 : ℝ} (h : 0 < w253539) : ∃ y > 0, y ≤ w253539 ∧ ∀ r ∈ R, r ≠ 0 → y ≤ ‖r‖ := by
  induction R, hR using Set.Finite.induction_on with
  | empty => exact ⟨w253539, h, le_rfl, by simp⟩
  | @insert r R _ _ ih =>
    obtain ⟨y, h1, h2, h3⟩ := ih
    by_cases w575353 : r = 0
    · exact ⟨y, h1, h2, fun s hs s0 => h3 s (hs.resolve_left (w575353 ▸ s0)) s0⟩
    · exact ⟨min y ‖r‖, lt_min h1 (norm_pos_iff.2 w575353), (min_le_left _ _).trans h2, fun s hs s0 =>
        hs.elim (fun e => e ▸ min_le_right _ _) fun hs => (min_le_left _ _).trans (h3 s hs s0)⟩

def w353565 {z : F} {c : K} (H : w289150 l D z c) (a : K) (g : F) : Prop := ∃ (R : Set K) (S : Set (K × ℤ)), R.Finite ∧
  S.Finite ∧ ∀ x y : ℝ, (∀ r ∈ R, ¬ (x < ‖r‖ ∧ ‖r‖ < y)) → ∃ q ∈ S, q.1 ≠ 0 ∧
    (x = 0 → w231743 c a → w875373 (H.u a g) = q.2) ∧ ∀ τ, w668408 c a τ → x < ‖τ‖ → ‖τ‖ < y →
      w553964 (H.v a τ g) = Real.log ‖q.1‖ + q.2 * Real.log ‖τ‖

theorem w857491 {z : F} {c : K} (H : w289150 l D z c) {a ρ : K} (h : w668408 c a ρ) (g : F) (hg : g ≠ 0) : w353565 H a g := by
  have m1 : ∀ t : K, t ≠ 0 → w353565 H a (ι t) := fun t ht => ⟨∅, {(t, 0)}, Set.finite_empty, Set.finite_singleton _,
    fun x y _ => ⟨_, rfl, ht, fun _ hi => (H.place a hi).1.2 t, fun τ _ _ _ => by simp [H.norm]⟩⟩
  have w066881 : ∀ α : K, w353565 H a (z - ι α) := fun α => by
    refine ⟨{α - a}, {(1, 1), (α - a, 0)}, Set.finite_singleton _, Set.toFinite _, fun x y hr => ?_⟩
    by_cases hx : ‖α - a‖ ≤ max x 0
    · refine ⟨(1, 1), Or.inl rfl, one_ne_zero, fun e hi => ?_, fun τ s t _ => ?_⟩
      · obtain rfl : α = a := by simpa [e, sub_eq_zero] using hx
        exact (H.place α hi).2
      · rw [w022252 H s, if_pos (hx.trans (max_le t.le (norm_nonneg _))), H.norm]; simp
    · rw [not_le, max_lt_iff] at hx
      have h0 := norm_pos_iff.1 hx.2
      refine ⟨(α - a, 0), Or.inr rfl, h0, fun _ hi => ?_, fun τ s _ t => ?_⟩
      · rw [(w008421 H.tov930451 hi α).2, if_neg (sub_ne_zero.1 h0)]
      · rw [w022252 H s, if_neg fun h' => hr _ rfl ⟨hx.1, h'.trans_lt t⟩, H.norm]; simp
  have w258653 : ∀ x y, x ≠ 0 → y ≠ 0 → w353565 H a x → w353565 H a y → w353565 H a (x * y) := by
    rintro f g w085608 w586492 ⟨R, S, r1, s1, h1⟩ ⟨R', S', r2, s2, h2⟩
    refine ⟨R ∪ R', Set.image2 (fun q q' => (q.1 * q'.1, q.2 + q'.2)) S S', r1.union r2, s1.image2 _ s2,
      fun x y hr => ?_⟩
    obtain ⟨q, a1, a2, a3, w560602⟩ := h1 x y fun r h => hr r (Or.inl h)
    obtain ⟨q', w747348, w583709, w462446, w810668⟩ := h2 x y fun r h => hr r (Or.inr h)
    refine ⟨_, Set.mem_image2_of_mem a1 w747348, mul_ne_zero a2 w583709, fun e hi => ?_, fun τ s t t' => ?_⟩
    · rw [map_mul, (w912952 (w411635 _ w085608) (w411635 _ w586492)).2, a3 e hi, w462446 e hi]
    · rw [map_mul, (w912952 (w411635 _ w085608) (w411635 _ w586492)).1, w560602 τ s t t', w810668 τ s t t', norm_mul,
        Real.log_mul (norm_ne_zero_iff.2 a2) (norm_ne_zero_iff.2 w583709)]
      push_cast; ring
  have w743280 : ∀ x, x ≠ 0 → w353565 H a x → w353565 H a x⁻¹ := by
    rintro f w085608 ⟨R, S, r1, s1, h1⟩
    refine ⟨R, (fun q => (q.1⁻¹, -q.2)) '' S, r1, s1.image _, fun x y hr => ?_⟩
    obtain ⟨q, a1, a2, a3, w560602⟩ := h1 x y hr
    refine ⟨_, Set.mem_image_of_mem _ a1, inv_ne_zero a2, fun e hi => ?_, fun τ s t t' => ?_⟩
    · rw [(w592753 _ w085608).2, a3 e hi]
    · rw [(w592753 _ w085608).1, w560602 τ s t t', norm_inv, Real.log_inv]
      push_cast; ring
  have ms : ∀ s : Multiset K, (s.map fun α => z - ι α).prod ≠ 0 ∧ w353565 H a (s.map fun α => z - ι α).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using m1 1 one_ne_zero
    | cons α s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact ⟨mul_ne_zero (w159714 H h α) ih.1, w258653 _ _ (w159714 H h α) ih.1 (w066881 α) ih.2⟩
  have mp : ∀ P : Polynomial K, Polynomial.aeval z P ≠ 0 → w353565 H a (Polynomial.aeval z P) := fun P hP => by
    have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 fun e => hP (by simp [e])
    rw [w357261]
    exact w258653 _ _ (by simpa using hl) (ms _).1 (m1 _ hl) (ms _).2
  obtain ⟨P, Q, h1, h2⟩ := H.split g hg
  have hx : g * Polynomial.aeval z Q / Polynomial.aeval z P ≠ 0 := fun e => by
    have := h1 a ρ h
    simp [e] at this
  have hP : Polynomial.aeval z P ≠ 0 := fun e => hx (by simp [e])
  have hQ : Polynomial.aeval z Q ≠ 0 := fun e => hx (by simp [e])
  have w894543 : w353565 H a (g * Polynomial.aeval z Q / Polynomial.aeval z P) := by
    refine ⟨∅, {(1, 0)}, Set.finite_empty, Set.finite_singleton _, fun x y _ =>
      ⟨_, rfl, one_ne_zero, fun _ hi => ?_, fun τ s _ _ => by rw [w618293 _ (h1 a τ s), w180954.1]; simp⟩⟩
    obtain ⟨t, ht, hu⟩ := h2 a hi
    have t0 : 1 + t ≠ 0 := fun e => by
      rw [eq_neg_of_add_eq_zero_right e] at ht; simp at ht
    have e1 := w949761 (H.place a hi).1 t0
    rw [sub_sub, ← map_one ι, ← map_add, ← e1] at hu
    rw [Valuation.map_eq_of_sub_lt _ hu, e1, w180954.2]
  have := w258653 _ _ (mul_ne_zero hx hP) (inv_ne_zero hQ) (w258653 _ _ hx hP w894543 (mp P hP)) (w743280 _ hQ (mp Q hQ))
  rwa [div_mul_cancel₀ _ hP, mul_inv_cancel_right₀ hQ] at this

theorem w970044 (A : v420879 l D) (j : A.I) (a : K) (T : Set F) (hT : T.Finite) : ∃ R : Set K, R.Finite ∧
    ∀ σ w', v441415 (A.c j) a σ false → v886155 A j a σ false w' → (∀ ρ w, v441415 (A.c j) a ρ true → v886155 A j a ρ true w →
      ‖ρ‖ < ‖σ‖ → (∀ r ∈ R, ¬ (‖ρ‖ < ‖r‖ ∧ ‖r‖ < ‖σ‖)) → w502244 T w w') ∧
    (w231743 (A.c j) a → (∀ r ∈ R, r ≠ 0 → ‖σ‖ ≤ ‖r‖) → A.w222322 T (j, a) w') := by
  by_cases ha : w231743 (A.c j) a ∨ a = 0
  swap
  · exact ⟨∅, Set.finite_empty, fun σ w' d => absurd d.1 ha⟩
  obtain ⟨w873201, w087246, w105579⟩ := w960891 p (max ‖A.c j‖ (1 / 2)) 1 (lt_max_of_lt_right one_half_pos)
    (max_lt (A.H j).thin one_half_lt_one)
  rw [max_lt_iff] at w087246
  choose! R S hR hS hP using w857491 (A.H j) (a := a)
    ⟨ha, norm_pos_iff.1 (one_half_pos.trans w087246.2), w105579, lt_max_of_lt_right w087246.1⟩
  choose w022064 w098450 using v485831 (p := p)
  refine ⟨⋃ g ∈ T \ {0}, R g ∪ w022064 '' S g, (hT.diff).biUnion fun g hg => (hR g hg.2).union ((hS g hg.2).image _),
    fun σ w' d s => ?_⟩
  have s0 : 0 < ‖σ‖ := norm_pos_iff.2 d.2.1
  have s1 : ‖σ‖ ≤ 1 := by have := d.2.2; rw [if_neg Bool.false_ne_true] at this; exact this.1
  refine ⟨fun ρ w d' s' hlt hr => ?_, fun hi hr => ⟨hi, fun g hg => ?_⟩⟩
  · have w575353 : 0 < ‖ρ‖ := norm_pos_iff.2 d'.2.1
    have w446746 := Real.log_lt_log w575353 hlt
    refine ⟨Real.log ‖σ‖ - Real.log ‖ρ‖, sub_pos.2 w446746, fun g hg => ?_⟩
    by_cases w586492 : g = 0
    · simp [w586492, w313436.1, w313436.2]
    obtain ⟨q, a1, a2, -, w560602⟩ := hP g w586492 ‖ρ‖ ‖σ‖ fun r h => hr r (Set.mem_biUnion (x := g) ⟨hg, w586492⟩ (Or.inl h))
    have w573381 : ∀ τ : K, ‖ρ‖ < ‖τ‖ → ‖τ‖ < ‖σ‖ → w668408 (A.c j) a τ ∧ w553964 ((A.H j).v a τ g) =
        Real.log ‖q.1‖ + q.2 * Real.log ‖τ‖ := fun τ t t' =>
      ⟨d'.v620471 t (t'.trans_le s1), w560602 τ (d'.v620471 t (t'.trans_le s1)) t t'⟩
    obtain ⟨w747348, w583709⟩ := s'.v377247 d'.2.1 w586492 s0 hlt (by rwa [min_eq_right hlt.le, max_eq_left hlt.le])
    obtain ⟨c1, c2⟩ := s.v377247 d.2.1 w586492 w575353 hlt (by rwa [min_eq_left hlt.le, max_eq_right hlt.le])
    rw [if_pos rfl] at w583709
    rw [if_neg Bool.false_ne_true] at c2
    rw [w601652 (w411635 _ w586492) one_ne_zero, w601652 (w411635 _ w586492) one_ne_zero, w747348, w583709, c1, c2, w180954.1, w180954.2]
    refine ⟨(neg_neg _).symm, by push_cast; ring, v629579 _ w446746 fun n0 => ⟨_, (w098450 q a2 n0).2, ?_⟩⟩
    have := hr _ (Set.mem_biUnion (x := g) ⟨hg, w586492⟩ (Or.inr ⟨q, a1, rfl⟩))
    rw [not_and_or, not_lt, not_lt] at this
    exact this.imp (Real.log_le_log (norm_pos_iff.2 (w098450 q a2 n0).1)) (Real.log_le_log s0)
  have pl := ((A.H j).place a hi).1
  by_cases w586492 : g = 0
  · refine ⟨by simp [w586492], by simp [w586492], fun t t0 h => ?_⟩
    rw [w586492, zero_sub, Valuation.map_neg, w949761 pl t0] at h
    exact absurd h (lt_irrefl _)
  have ad : ∀ τ : K, 0 < ‖τ‖ → ‖τ‖ < ‖σ‖ → w668408 (A.c j) a τ := fun τ t t' => ⟨ha, norm_pos_iff.1 t, t'.trans_le s1,
    hi.2.elim (fun e => lt_max_of_lt_right (by simpa [e] using t)) lt_max_of_lt_left⟩
  have w293067 : ∀ (f : F) (x : ℝ) (n : ℤ), f ≠ 0 → (∀ τ, w668408 (A.c j) a τ → 0 < ‖τ‖ → ‖τ‖ < ‖σ‖ →
      w553964 ((A.H j).v a τ f) = x + n * Real.log ‖τ‖) → w553964 (w' f) = x + n * Real.log ‖σ‖ ∧ w875373 (w' f) = n :=
    fun f x n w085608 hf => s.v377247 d.2.1 w085608 (half_pos s0) (half_lt_self s0) fun τ t t' => by
      rw [max_eq_right (half_lt_self s0).le] at t'
      have t0 := (lt_min (half_pos s0) s0).trans t
      exact ⟨ad τ t0 t', hf τ (ad τ t0 t') t0 t'⟩
  obtain ⟨q, a1, a2, a3, w560602⟩ := hP g w586492 0 ‖σ‖ fun r h h' => absurd h'.2 (not_lt.2
    (hr r (Set.mem_biUnion (x := g) ⟨hg, w586492⟩ (Or.inl h)) (norm_pos_iff.1 h'.1)))
  obtain ⟨c1, c2⟩ := w293067 g _ _ w586492 w560602
  refine ⟨c2.trans (a3 rfl hi).symm, fun h => ?_, fun t t0 h => ?_⟩
  · rw [w246087 (w411635 _ w586492) (pl.1 g), a3 rfl hi]
    rw [w601652 (w411635 _ w586492) one_ne_zero, c1, c2, w180954.1, w180954.2] at h
    refine h.elim (fun h => not_lt.1 fun n0 => ?_) (·.2)
    obtain ⟨e0, e⟩ := w098450 q a2 n0.ne
    have := Real.log_le_log s0 (hr _ (Set.mem_biUnion (x := g) ⟨hg, w586492⟩ (Or.inr ⟨q, a1, rfl⟩)) e0)
    have n1 : (q.2 : ℝ) < 0 := by exact_mod_cast n0
    nlinarith
  by_cases gt : g = ι t
  · rw [gt]
  have t1 : ι t ≠ 0 := (map_ne_zero _).2 t0
  have e1 := w949761 pl t0
  have n0 : q.2 = 0 := by
    rw [← a3 rfl hi, Valuation.map_eq_of_sub_lt _ (e1 ▸ h), e1, w180954.2]
  have w085608 : g / ι t - 1 ≠ 0 := sub_ne_zero.2 fun e => gt ((div_eq_one_iff_eq t1).1 e)
  obtain ⟨y, w253539, w223984, y2⟩ := v746011 ((hR _ w085608).union ((hS _ w085608).image w022064)) s0
  obtain ⟨q', w747348, w583709, w462446, w810668⟩ := hP _ w085608 0 y fun r h h' => absurd h'.2 (not_lt.2
    (y2 r (Or.inl h) (norm_pos_iff.1 h'.1)))
  have n1 : 0 < q'.2 := by
    have hu : (A.H j).u a (g / ι t - 1) < 1 := by rw [div_sub_one t1, map_div₀, e1, div_one]; exact h
    rw [← w462446 rfl hi]
    exact lt_of_le_of_ne ((w246087 (w411635 _ w085608) (pl.1 _)).1 hu.le) fun e =>
      hu.ne (w442561 (w411635 _ w085608) (pl.1 _) e.symm)
  obtain ⟨τ, t2, w823203⟩ := w960891 p _ _ (half_pos w253539) (half_lt_self w253539)
  have w748634 := (half_pos w253539).trans t2
  have w874698 := ad τ w748634 (w823203.trans_le w223984)
  obtain ⟨e0, e⟩ := w098450 q' w583709 n1.ne'
  have l1 := Real.log_lt_log w748634 (w823203.trans_le (y2 _ (Or.inr ⟨q', w747348, rfl⟩) e0))
  have w570428 : (0 : ℝ) < q'.2 := by exact_mod_cast n1
  have v1 : (A.H j).v a τ (g / ι t) = 1 := w618293 _ (by
    rw [← map_one ((A.H j).v a τ), w023522 _ w085608 one_ne_zero, map_one, w180954.1, w810668 τ w874698 w748634 w823203]; nlinarith)
  rw [map_div₀, div_eq_one_iff_eq (w411635 _ t1)] at v1
  have x1 := w560602 τ w874698 w748634 (w823203.trans_le w223984)
  rw [v1, (A.H j).norm, n0] at x1
  obtain ⟨d1, d2⟩ := w293067 (ι t) (Real.log ‖t‖) 0 t1 fun τ _ _ _ => by simp [(A.H j).norm]
  rw [w527108 _ (w411635 w' w586492), w527108 _ (w411635 w' t1), c1, c2, d1, d2, n0, x1]
  simp
end w189010

end w526362

end w439130.w057554

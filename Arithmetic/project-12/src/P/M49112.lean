import P.M93429

noncomputable section
namespace w439130.w057554
open w439130.w469703 Classical
namespace w526362

section Star
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
  (H : w289150 l D z c) {a ρ : PadicAlgCl p} (h : w668408 c a ρ) (o : Bool)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem w522695 (g : F) : w553964 (w942977 H h o g) = w553964 (H.v a ρ g) := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero]
  · exact (w308750 H h o hg).2.1

theorem w820802 {g : F} (hg : g ≠ 0) {n : ℤ} (hn : w812906 H a ρ o g n) : w875373 (w942977 H h o g) = n :=
  (w308750 H h o hg).2.2.2 n hn

theorem w399047 (t : K) : w875373 (w942977 H h o (ι t)) = 0 := by
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero]; exact w313436.2
  · exact w820802 H h o ((map_ne_zero _).2 ht) (w461952 H o t)

theorem w248369 {x : F} (hx : H.v a ρ x < 1) : w942977 H h o x < 1 := by
  by_cases h0 : x = 0
  · rw [h0, map_zero]; exact zero_lt_one
  rw [← map_one (H.v a ρ), w023522 H h0 one_ne_zero, map_one, w180954.1] at hx
  rw [← not_le, w601652 one_ne_zero (w411635 _ h0), w522695, w180954.1]
  rintro (h' | h')
  exacts [absurd h' hx.not_gt, absurd h'.1 hx.ne']

theorem w013426 (w : Valuation F Γ) {s : F} (hs : s ≠ 0) (n : ℤ) : w875373 (w (s ^ n)) = n * w875373 (w s) := by
  induction n using Int.induction_on with
  | zero => simp [w180954.2]
  | succ n ih =>
    rw [zpow_add_one₀ hs, map_mul, (w912952 (w411635 _ (zpow_ne_zero _ hs)) (w411635 _ hs)).2, ih]; ring
  | pred n ih =>
    rw [zpow_sub_one₀ hs, map_mul, (w912952 (w411635 _ (zpow_ne_zero _ hs)) (w411635 _ (inv_ne_zero hs))).2, ih,
      (w592753 w hs).2]; ring

theorem w192338 (g : F) (hg : w942977 H h o g ≤ 1) : ∃ t : K, w942977 H h o (g - ι t) < 1 := by
  rcases hg.lt_or_eq with hg | hg
  · exact ⟨0, by simpa using hg⟩
  have w586492 : g ≠ 0 := fun e => by simp [e] at hg
  have s0 := w159714 H h a
  have w415444 : w875373 (w942977 H h o (z - ι a)) ≠ 0 := by
    rw [w820802 H h o s0 (w205785 H h o a)]
    have := norm_pos_iff.2 h.2.1
    cases o <;> simp [this]
  have key := v777704 H h (fun g => ∃ (t : K) (n : ℤ) (x : F), t ≠ 0 ∧ w942977 H h o (x - 1) < 1 ∧
      g = ι t * (z - ι a) ^ n * x) (fun t ht => ⟨t, 0, 1, ht, by simp, by simp⟩) ?_
    (fun x hx => ⟨1, 0, x, one_ne_zero, w248369 H h o (hx a ρ h), by simp⟩) ?_ ?_ g w586492
  · obtain ⟨t, n, x, ht, hx, e⟩ := key
    have t0 : ι t ≠ 0 := (map_ne_zero _).2 ht
    have e1 : w942977 H h o (ι t) * w942977 H h o ((z - ι a) ^ n) = 1 := by
      rw [← hg, e, map_mul, map_mul, w618293 _ hx, mul_one]
    have e2 := (w912952 (w411635 (w942977 H h o) t0) (w411635 (w942977 H h o) (zpow_ne_zero n s0))).2
    rw [e1, w180954.2, w399047, w013426 _ s0, zero_add, eq_comm, mul_eq_zero] at e2
    obtain rfl := e2.resolve_right w415444
    rw [zpow_zero, map_one, mul_one] at e1
    refine ⟨t, ?_⟩
    rw [e, zpow_zero, mul_one, ← mul_sub_one, map_mul, e1, one_mul]
    exact hx
  · intro α
    rcases lt_trichotomy (w942977 H h o (ι (a - α))) (w942977 H h o (z - ι a)) with t | t | t
    · refine ⟨1, 1, 1 + ι (a - α) / (z - ι a), one_ne_zero, ?_, ?_⟩
      · rw [add_sub_cancel_left, map_div₀]
        exact (div_lt_one₀ (zero_lt_iff.2 (w411635 _ s0))).2 t
      · rw [map_one, one_mul, zpow_one, mul_add, mul_one, mul_div_cancel₀ _ s0, map_sub]; ring
    · exact absurd (t ▸ w399047 H h o _) w415444
    · have t0 : ι (a - α) ≠ 0 := fun e => by rw [e, map_zero] at t; exact not_lt_zero' t
      refine ⟨a - α, 0, 1 + (z - ι a) / ι (a - α), (map_ne_zero ι).1 t0, ?_, ?_⟩
      · rw [add_sub_cancel_left, map_div₀]
        exact (div_lt_one₀ (zero_lt_iff.2 (w411635 _ t0))).2 t
      · rw [zpow_zero, mul_one, mul_add, mul_one, mul_div_cancel₀ _ t0, map_sub]; ring
  · rintro _ _ - - ⟨t, n, x, ht, hx, rfl⟩ ⟨t', n', x', ht', hx', rfl⟩
    refine ⟨t * t', n + n', x * x', mul_ne_zero ht ht', ?_, by rw [map_mul, zpow_add₀ s0]; ring⟩
    have e : x * x' - 1 = x * (x' - 1) + (x - 1) := by ring
    rw [e]
    exact Valuation.map_add_lt _ (by rw [map_mul, w618293 _ hx, one_mul]; exact hx') hx
  · rintro _ - ⟨t, n, x, ht, hx, rfl⟩
    have x1 := w618293 _ hx
    have x0 : x ≠ 0 := fun e => by simp [e] at x1
    refine ⟨t⁻¹, -n, x⁻¹, inv_ne_zero ht, ?_, by rw [map_inv₀, zpow_neg, mul_inv, mul_inv]⟩
    have e : x⁻¹ - 1 = -((x - 1) / x) := by field_simp; ring
    rw [e, Valuation.map_neg, map_div₀, x1, div_one]
    exact hx

include h in
theorem w422023 (g : F) : ∃ t : K, H.v a ρ g = H.v a ρ (ι t) := by
  by_cases w586492 : g = 0
  · exact ⟨0, by simp [w586492]⟩
  refine v777704 H h (fun g => ∃ t : K, H.v a ρ g = H.v a ρ (ι t)) (fun t _ => ⟨t, rfl⟩) (fun α => ⟨_, w022252 H h α⟩)
    (fun x hx => ⟨1, by rw [w618293 _ (hx a ρ h), map_one, map_one]⟩) ?_ ?_ g w586492
  · rintro x y - - ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s * t, by rw [map_mul, map_mul, map_mul, hs, ht]⟩
  · rintro x - ⟨s, hs⟩
    exact ⟨s⁻¹, by rw [map_inv₀, map_inv₀, map_inv₀, hs]⟩

variable (pick : PadicAlgCl p → PadicAlgCl p)
  (h1 : ∀ b, ‖b - a‖ ≤ ‖ρ‖ → ‖pick b - b‖ < ‖ρ‖ ∧ (w231743 c (pick b) ∨ pick b = 0))
  (h2 : ∀ b b', ‖b - b'‖ < ‖ρ‖ → pick b = pick b')

variable (a ρ) in
abbrev w927134 : Type := Option {b : PadicAlgCl p // ‖b - a‖ ≤ ‖ρ‖ ∧ pick b = b}
def w927134.w130284 (d : w927134 a ρ pick) : K := Option.elim d a (·.1)

include h h1 in
theorem w927134.v620471 (d : w927134 a ρ pick) : w668408 c (w927134.w130284 pick d) ρ ∧ ‖a - w927134.w130284 pick d‖ ≤ ‖ρ‖ := by
  rcases d with _ | ⟨b, hb, e⟩
  · exact ⟨h, by simp [w927134.w130284]⟩
  · have hb' : ‖a - b‖ ≤ ‖ρ‖ := by rwa [norm_sub_rev]
    have hi := (h1 b hb).2
    rw [e] at hi
    exact ⟨⟨hi, h.2.1, h.2.2.1, move h.2.2.2 hb'⟩, hb'⟩

def w927134.w807418 (b : K) : w927134 a ρ pick := if hb : ‖b - a‖ ≤ ‖ρ‖ then
  some ⟨pick b, (w881442 _ b a).trans (max_le (h1 b hb).1.le hb), h2 _ _ (h1 b hb).1⟩ else none

def w927134.v204373 (d : w927134 a ρ pick) : Valuation F Γ := w942977 H (w927134.v620471 h pick h1 d).1 (Option.isNone d)

include h2 in
theorem w927134.v078602 (g : F) (hg : g ≠ 0) : (Function.support fun d => w875373 (w927134.v204373 H h pick h1 d g)).Finite ∧
    ∑ᶠ d, w875373 (w927134.v204373 H h pick h1 d g) = 0 := by
  have zero : ∀ g : F, (∀ d, w875373 (w927134.v204373 H h pick h1 d g) = 0) →
      (Function.support fun d => w875373 (w927134.v204373 H h pick h1 d g)).Finite ∧ ∑ᶠ d, w875373 (w927134.v204373 H h pick h1 d g) = 0 :=
    fun g e => by simp [e]
  refine v777704 H h (fun g => (Function.support fun d => w875373 (w927134.v204373 H h pick h1 d g)).Finite ∧
    ∑ᶠ d, w875373 (w927134.v204373 H h pick h1 d g) = 0) (fun t _ => zero _ fun d => w399047 H _ _ t) (fun α => ?_)
    (fun x hx => zero _ fun d => (congrArg w875373 (w618293 (w927134.v204373 H h pick h1 d)
      (w248369 H (w927134.v620471 h pick h1 d).1 _ (hx _ _ (w927134.v620471 h pick h1 d).1)))).trans w180954.2) ?_ ?_ g hg
  · have e : ∀ d, w875373 (w927134.v204373 H h pick h1 d (z - ι α)) = if Option.isNone d then
        (if ‖α - w927134.w130284 pick d‖ ≤ ‖ρ‖ then -1 else 0) else if ‖α - w927134.w130284 pick d‖ < ‖ρ‖ then 1 else 0 := fun d =>
      w820802 H (w927134.v620471 h pick h1 d).1 _ (w159714 H h α) (w205785 H (w927134.v620471 h pick h1 d).1 _ α)
    by_cases hα : ‖α - a‖ ≤ ‖ρ‖
    · have sub : (Function.support fun d => w875373 (w927134.v204373 H h pick h1 d (z - ι α))) ⊆
          ({none, w927134.w807418 pick h1 h2 α} : Finset (w927134 a ρ pick)) := by
        rintro (_ | ⟨b, hb, w779527⟩) hd
        · simp
        · have : ‖α - b‖ < ‖ρ‖ := by_contra fun hn => hd ((e _).trans (if_neg hn))
          simp [w927134.w807418, hα, h2 _ _ this, w779527]
      refine ⟨(Finset.finite_toSet _).subset sub, ?_⟩
      have hp : ‖α - pick α‖ < ‖ρ‖ := by rw [norm_sub_rev]; exact (h1 α hα).1
      rw [finsum_eq_sum_of_support_subset _ sub, Finset.sum_pair (by simp [w927134.w807418, hα]), e, e]
      simp [w927134.w807418, w927134.w130284, hα, hp]
    · refine zero _ ?_
      rintro (_ | ⟨b, hb, w779527⟩)
      · simp [e, w927134.w130284, hα]
      · have : ¬ ‖α - b‖ < ‖ρ‖ := fun hn => hα ((w881442 α b a).trans (max_le hn.le hb))
        simp [e, w927134.w130284, this]
  · rintro x y hx hy ⟨f1, s1⟩ ⟨f2, s2⟩
    have e : (fun d => w875373 (w927134.v204373 H h pick h1 d (x * y))) =
        fun d => w875373 (w927134.v204373 H h pick h1 d x) + w875373 (w927134.v204373 H h pick h1 d y) :=
      funext fun d => by rw [map_mul, (w912952 (w411635 _ hx) (w411635 _ hy)).2]
    beta_reduce
    rw [e, finsum_add_distrib f1 f2, s1, s2]
    exact ⟨(f1.union f2).subset (Function.support_add _ _), rfl⟩
  · rintro x hx ⟨f1, s1⟩
    have e : (fun d => w875373 (w927134.v204373 H h pick h1 d x⁻¹)) = fun d => -w875373 (w927134.v204373 H h pick h1 d x) :=
      funext fun d => (w592753 _ hx).2
    beta_reduce
    rw [e, finsum_neg_distrib, s1]
    exact ⟨f1.subset fun d hd e => hd (by simp only [e, neg_zero]), rfl⟩

theorem w927134.size (d : w927134 a ρ pick) (g : F) : w553964 (w927134.v204373 H h pick h1 d g) = w553964 (H.v a ρ g) := by
  rw [H.w118672 a ρ _ ρ h (w927134.v620471 h pick h1 d).1 rfl (w927134.v620471 h pick h1 d).2]
  exact w522695 H _ _ g

include h2 in
theorem w927134.v110816 (g : F) (hg : ∀ d, w927134.v204373 H h pick h1 d g ≤ 1) : ∃ t : K, H.v a ρ (g - ι t) < 1 := by
  obtain ⟨t, ht⟩ : ∃ t : K, w927134.v204373 H h pick h1 none (g - ι t) < 1 := w192338 H _ _ g (hg none)
  refine ⟨t, not_le.1 fun hn => ?_⟩
  have w586492 : g - ι t ≠ 0 := fun e => by simp [e] at hn
  have w130284 : ∀ d, w927134.v204373 H h pick h1 d (ι t) ≤ 1 := fun d => by
    have e : ι t = g - (g - ι t) := by ring
    have h0 : w927134.v204373 H h pick h1 none (ι t) ≤ 1 := by
      rw [e]; exact Valuation.map_sub_le _ (hg none) ht.le
    by_cases t0 : ι t = 0
    · simp [t0]
    have o : ∀ d, w875373 (w927134.v204373 H h pick h1 d (ι t)) = 0 := fun d => w399047 H _ _ t
    rw [w601652 (w411635 _ t0) one_ne_zero, w927134.size, o] at h0 ⊢
    exact h0
  rw [w601652 one_ne_zero (w411635 _ w586492), w180954.1] at hn
  rw [← not_le, w601652 one_ne_zero (w411635 _ w586492), w180954.1, w180954.2, w927134.size, not_or, not_and, not_le] at ht
  have w702372 := (hn.resolve_left ht.1).1
  obtain ⟨f, s⟩ := w927134.v078602 H h pick h1 h2 _ w586492
  have := single_le_finsum none f fun d => (w246087 (w411635 _ w586492) ((w927134.size H h pick h1 d _).trans w702372.symm)).1
    (Valuation.map_sub_le _ (hg d) (w130284 d))
  exact absurd (ht.2 w702372) (not_lt.2 (s ▸ this))

def w927134.star : v895175 p K F D where
  Dir := w927134 a ρ pick
  w579066 := H.v a ρ
  w := w927134.v204373 H h pick h1
  δ0 := H.δ a
  δ d := H.δ (w927134.w130284 pick d)
  small := by
    have := w725582 H.tov930451 a ρ (s := (p : K)) (t := 1) (by
      rw [w683152, norm_one]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
    simpa using this
  w342915 := H.real a ρ
  size := w927134.size H h pick h1
  const d t := w399047 H _ _ t
  scale := w422023 H h
  value d g hg := w192338 H _ _ g hg
  fin g := by
    by_cases w586492 : g = 0
    · simp [w586492, w313436.2]
    · exact (w927134.v078602 H h pick h1 h2 g w586492).1
  sum g := by
    by_cases w586492 : g = 0
    · simp [w586492, w313436.2]
    · exact (w927134.v078602 H h pick h1 h2 g w586492).2
  regular := w927134.v110816 H h pick h1 h2
  w121116 := H.ap a ρ h
  ap d := w065704 H _ _
  compat d := H.compat a _ ρ h (w927134.v620471 h pick h1 d).1 (w927134.v620471 h pick h1 d).2
end Star

theorem w800920 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : v420879 l D) (j : A.I)
    {a ρ : PadicAlgCl p} (h : w668408 (A.c j) a ρ) (pick : PadicAlgCl p → PadicAlgCl p)
    (h1 : ∀ b, ‖b - a‖ ≤ ‖ρ‖ → ‖pick b - b‖ < ‖ρ‖ ∧ (w231743 (A.c j) (pick b) ∨ pick b = 0))
    (h2 : ∀ b b', ‖b - b'‖ < ‖ρ‖ → pick b = pick b') : Nonempty (w756959 A j a ρ pick) := by
  refine ⟨{
    S := w927134.star (A.H j) h pick h1 h2
    w219048 := w927134.w130284 pick
    top := none
    w807418 := w927134.w807418 pick h1 h2
    w579066 := rfl
    side := fun d => ⟨?_, rfl⟩
    w037405 := rfl
    w258752 := fun b hb => by rw [w927134.w807418, dif_pos hb]; exact ⟨Option.some_ne_none _, rfl⟩
    all := ?_ }⟩
  · have key : v886155 A j (w927134.w130284 pick d) ρ (Option.isNone d) (w927134.v204373 (A.H j) h pick h1 d) := fun g hg => by
      obtain ⟨-, e1, e2, -⟩ := w308750 (A.H j) (w927134.v620471 h pick h1 d).1 (Option.isNone d) hg
      rw [w812906, ← e1] at e2
      exact e2
    convert key using 1
    · rcases d with _ | b
      · exact decide_eq_true rfl
      · exact decide_eq_false (Option.some_ne_none _)
    · rfl
  · rintro (_ | ⟨b, hb, e⟩) hd
    · exact absurd rfl hd
    · refine ⟨hb, ?_⟩
      show _ = w927134.w807418 pick h1 h2 b
      rw [w927134.w807418, dif_pos hb]
      exact congrArg some (Subtype.ext e.symm)

end w526362

end w439130.w057554

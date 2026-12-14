module

public import P.M08541

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.Lift
open w903466 v767560

def w790105 {Γ : Type} (Z : w131897 → Γ) (I : Finset v642603) : Subgroup w328301 where
  carrier := {g | w205776 g Z = Z ∧ Renaming g.1 I}
  mul_mem' hg hh := ⟨w361524.2 (mul_mem (w361524.1 hg.1) (w361524.1 hh.1)), hg.2.mul hh.2⟩
  one_mem' := ⟨rfl, Renaming.v122109 I⟩
  inv_mem' hg := ⟨w361524.2 (inv_mem (w361524.1 hg.1)), hg.2.v308409⟩

theorem w107745 {Γ : Type} (Z : w131897 → Γ) (I : Finset v642603) : Finite (w790105 Z I) :=
  have := w843063 I
  Finite.of_injective (fun g : w790105 Z I => (⟨g.1.1, g.2.2⟩ : w250782 I))
    fun _ _ e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))

section Cone
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] [MulAction w328301 X] [IsIsometricSMul w328301 X]
  [SMulCommClass w328301 ℝ≥0 X]

abbrev w123375 (S : Subgroup w328301) (u : X) : X := proj {y | ∀ g ∈ S, g • y = y} u

theorem w642648 (S : Subgroup w328301) : w248633 {y : X | ∀ g ∈ S, g • y = y} :=
  (w822078 (S : Set w328301)).1.w014900 (w822078 _).2

theorem w099553 (S : Subgroup w328301) (u u' : X) : dist (w123375 S u) (w123375 S u') ≤ dist u u' := by
  simpa only [NNReal.coe_one, one_mul] using (w576907 (w642648 (X := X) S)).dist_le_mul u u'

theorem w933342 {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I in atTop, dist (w123375 (w790105 Z I) u) (w831599 Z u) ≤ ε := by
  obtain ⟨I, -, h⟩ := w171519 w512847 u hε ∅
  refine eventually_atTop.2 ⟨I, fun I' hI' => ?_⟩
  have e : {y : X | ∀ g ∈ w790105 Z I', g • y = y} =
      {y | ∀ g : w328301, w205776 g Z = Z → Renaming g.1 I' → g • y = y} :=
    Set.ext fun y => ⟨fun h g hg hr => h g ⟨hg, hr⟩, fun h g hg => h g hg.1 hg.2⟩
  rw [w123375, e]
  exact h I' hI'

def w341542 {S : Subgroup w328301} {N : ℕ} (θ : Fin N → S) (u : X) (i : ℕ) : X :=
  if h : i < N then (θ ⟨i, h⟩).1 • u else u

theorem w791886 (S : Subgroup w328301) [Fintype S] {u : X} {R : ℝ} (hu : w225675 u ≤ R) {N : ℕ}
    (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (w114542 (w341542 θ u) N) (w123375 S u) ^ 2) ≤ R ^ 2 / N := by
  have h0 : 0 ≤ w225675 u := dist_nonneg
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]
  exact (w857492 S u hN).trans (by gcongr)

end Cone

variable {A : v746865} {d : v622112 A} {C : ℝ} {C₀ : ℕ}

theorem w298275 (P) {S : Subgroup w328301} {N : ℕ} (θ : Fin N → S) (v : A.M.F) (i : ℕ) :
    A.w420401 P (w341542 θ v i) = w341542 θ (A.w420401 P v) i := by
  unfold w341542
  split_ifs
  exacts [w484024 P _ v, rfl]

private theorem w564575 {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have x0 : 0 < l ^ c := pow_pos (by linarith) c
  have e : l ^ (5 * c + 1) = (l ^ c) ^ 5 * l := by rw [← pow_mul, pow_succ, mul_comm c]
  have w314287 : 0 < N := by nlinarith [pow_pos x0 5]
  have key : 3 * (R ^ 2 / N) * (l ^ c) ^ 3 ≤ 1 := by
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_one w314287]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hR 2) (pow_pos x0 3).le,
      pow_pos x0 5]
  rw [inv_pow, div_le_iff₀ (inv_pos.2 x0), show (l ^ c)⁻¹ ^ 2 * (l ^ c)⁻¹ = 1 / (l ^ c) ^ 3 by ring,
    le_div_iff₀ (by positivity)]
  exact key

theorem w319040 (hA : w339979 d C) (h₀ : 10 ≤ C₀) (c : ℕ) :
    ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (S : Subgroup w328301) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (w123375 S v) ≤ 2 * s.w109547 c ∧
      w953472 (2 * s.w109547 c) fun p : w353565 C₀ s.J =>
        dist (A.w420401 p.1 w) (w123375 S (A.w420401 p.1 v)) ≤ 2 * s.w109547 c := by
  obtain ⟨C', ops⟩ := w298244 hA h₀ (5 * c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [ops, w194841 3, w705811] with s ops hl ⟨_, _, pos, anti⟩ S _ v R B w573381 hR hB
  have := Fintype.ofFinite S
  have w733006 := (w573381.range.w847700 (w280452 A)).1
  obtain ⟨N, hN, hN'⟩ : ∃ N : ℕ, s.lam ^ (5 * c + 1) ≤ N ∧ (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have := Nat.ceil_lt_add_one (pow_pos (by linarith : (0 : ℝ) < s.lam) (5 * c + 1)).le
    have := one_le_pow₀ (n := 5 * c + 1) (by linarith : (1 : ℝ) ≤ s.lam)
    exact ⟨_, Nat.le_ceil _, by nlinarith [pow_succ s.lam (5 * c + 1)]⟩
  have w314287 : 0 < N := Nat.cast_pos.1 ((pow_pos (by linarith) _).trans_le hN)
  have w942729 : 3 * (R ^ 2 / N) / s.w109547 c ≤ s.w109547 c ^ 2 :=
    w564575 hl (dist_nonneg.trans w733006) hR hN
  have t1 : s.w109547 c ≤ 1 := by simpa [Sc.w109547] using anti (Nat.zero_le c)
  have w874698 : s.w109547 (5 * c + 2) ≤ s.w109547 c := anti (by omega)
  have sq : ∀ x : ℝ, x ^ 2 ≤ 3 * (R ^ 2 / N) / s.w109547 c → 0 ≤ x → x ≤ s.w109547 c := fun x hx h =>
    (pow_le_pow_iff_left₀ h (pos c).le two_ne_zero).1 (hx.trans w942729)
  obtain ⟨θ, w914436, hθ⟩ := w953472.choice
    (fun θ : Fin N → S => dist (w114542 (w341542 θ v) N) (w123375 S v) ^ 2)
    (fun θ p => dist (w114542 (w341542 θ (A.w420401 p.1 v)) N) (w123375 S (A.w420401 p.1 v)) ^ 2)
    (fun _ => by positivity) (fun _ _ => by positivity) (w791886 S w733006 w314287) (pos c)
    (w953472.v586705 (le_refl 0) fun p => w791886 S ((w194888 p.1 v).2.trans_le w733006) w314287)
  obtain ⟨w, rat, w305471, w072617⟩ := ops (w341542 θ v) N R B w314287
    (fun i hi => by rw [w341542, dif_pos hi]; exact w573381.g hA _) hN'
    (hR.trans (pow_le_pow_right₀ (by linarith) (by omega))) hB
  have w085608 := sq _ (w914436.trans (le_div_self (by positivity) (pos c) t1)) dist_nonneg
  refine ⟨w, rat, (dist_triangle _ _ _).trans (by linarith),
    (w072617.v873474 hθ).mono (by linarith) fun p hp => ?_⟩
  rw [congrArg (w114542 · N) (funext (w298275 p.1 θ v))] at hp
  linarith [sq _ hp.2 dist_nonneg,
    dist_triangle (A.w420401 p.1 w) (w114542 (w341542 θ (A.w420401 p.1 v)) N) (w123375 S (A.w420401 p.1 v))]

end w357961.w080701.Lift

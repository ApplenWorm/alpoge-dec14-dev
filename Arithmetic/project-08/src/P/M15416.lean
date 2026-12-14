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
  haveI := w843063 I
  Finite.of_injective (fun g : w790105 Z I => (⟨g.1.1, g.2.2⟩ : w250782 I)) fun _ _ h =>
    Subtype.ext (Subtype.ext (Subtype.mk.inj h))

section Cone
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] [MulAction w328301 X] [IsIsometricSMul w328301 X]
  [SMulCommClass w328301 ℝ≥0 X]

abbrev w123375 (S : Subgroup w328301) (u : X) : X := proj {y | ∀ g ∈ S, g • y = y} u

theorem w642648 (S : Subgroup w328301) : w248633 {y : X | ∀ g ∈ S, g • y = y} :=
  (w822078 (S : Set w328301)).1.w014900 (w822078 (S : Set w328301)).2
theorem w099553 (S : Subgroup w328301) (u u' : X) : dist (w123375 S u) (w123375 S u') ≤ dist u u' := by
  simpa only [NNReal.coe_one, one_mul] using (w576907 (w642648 S)).dist_le_mul u u'

theorem w933342 {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I in atTop, dist (w123375 (w790105 Z I) u) (w831599 Z u) ≤ ε := by
  obtain ⟨I, -, hI⟩ := w171519 w512847 u hε ∅
  filter_upwards [eventually_ge_atTop I] with I' hI'
  have e : {y : X | ∀ g ∈ w790105 Z I', g • y = y} = {y | ∀ g : w328301, w205776 g Z = Z → Renaming g.1 I' → g • y = y} :=
    Set.ext fun _ => ⟨fun h g h₁ h₂ => h g ⟨h₁, h₂⟩, fun h g hg => h g hg.1 hg.2⟩
  rw [w123375, e]
  exact hI I' hI'

def w341542 {S : Subgroup w328301} {N : ℕ} (θ : Fin N → S) (u : X) (i : ℕ) : X :=
  if h : i < N then (θ ⟨i, h⟩).1 • u else u

theorem w791886 (S : Subgroup w328301) [Fintype S] {u : X} {R : ℝ} (hu : w225675 u ≤ R) {N : ℕ} (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (w114542 (w341542 θ u) N) (w123375 S u) ^ 2) ≤ R ^ 2 / N := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine (w857492 S u hN).trans ?_
  gcongr
  exact w603083 u
end Cone

variable {A : v746865} {d : v622112 A} {C : ℝ} {C₀ : ℕ}

theorem w298275 (P) {S : Subgroup w328301} {N : ℕ} (θ : Fin N → S) (v : A.M.F) (i : ℕ) :
    A.w420401 P (w341542 θ v i) = w341542 θ (A.w420401 P v) i := by
  unfold w341542
  split_ifs
  exacts [w484024 P _ v, rfl]

private theorem w564575 {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have w308160 : 0 < l := by linarith
  have w595136 : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ l * ((l ^ c) ^ 2 / l ^ (5 * c + 1)) / l⁻¹ ^ c := by gcongr
    _ = (l⁻¹ ^ c) ^ 2 := by
      simp only [inv_pow]
      field_simp
      ring

theorem w319040 (hA : w339979 d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (S : Subgroup w328301) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (w123375 S v) ≤ 2 * s.w109547 c ∧
      w953472 (2 * s.w109547 c) fun p : w353565 C₀ s.J => dist (A.w420401 p.1 w) (w123375 S (A.w420401 p.1 v)) ≤ 2 * s.w109547 c := by
  obtain ⟨C', hC'⟩ := w298244 hA h₀ (5 * c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [hC', w194841 3, w705811] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B w573381 hR hB
  have := Fintype.ofFinite S
  have h1 : 1 ≤ s.lam := by linarith
  set N := ⌈s.lam ^ (5 * c + 1)⌉₊
  have low : s.lam ^ (5 * c + 1) ≤ N := Nat.le_ceil _
  have hN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have up : (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have : (N : ℝ) < s.lam ^ (5 * c + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 1 ≤ s.lam ^ (5 * c + 1) := one_le_pow₀ h1
    rw [pow_succ s.lam (5 * c + 1)]
    nlinarith
  have w961853 : w225675 v ≤ R := (w573381.range.w847700 A.mass).1
  have small := w564575 hl ((w603083 v).trans w961853) hR low
  have w565506 : s.w109547 c ≤ 1 := by simpa [Sc.w109547] using anti (Nat.zero_le c)
  have w937692 : s.w109547 (5 * c + 2) ≤ s.w109547 c := anti (by omega)
  obtain ⟨θ, hθ, w948415⟩ := w953472.choice (C₀ := C₀) (J := s.J) (ε' := 0)
    (fun θ : Fin N → S => dist (w114542 (w341542 θ v) N) (w123375 S v) ^ 2)
    (fun θ p => dist (w114542 (w341542 θ (A.w420401 p.1 v)) N) (w123375 S (A.w420401 p.1 v)) ^ 2)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (w791886 S w961853 hN) (pos c)
    (w953472.v586705 le_rfl fun p => w791886 S ((w194888 p.1 v).2.trans_le w961853) hN)
  have rat : ∀ i < N, IsRat d (w341542 θ v i) R B := fun i hi => by
    rw [w341542, dite_eq_left hi]
    exact w573381.g hA _
  obtain ⟨w, hw, w305471, w610937⟩ := mean _ N R B hN rat up (hR.trans (pow_le_pow_right₀ h1 (by omega))) hB
  refine ⟨w, hw, ?_, (w610937.v873474 w948415).mono (by linarith) fun p ⟨h₁, h₂⟩ => ?_⟩
  · have : dist (w114542 (w341542 θ v) N) (w123375 S v) ≤ s.w109547 c :=
      (sq_le_sq₀ dist_nonneg (pos c).le).1 (hθ.trans ((le_div_self (by positivity) (pos c) w565506).trans small))
    linarith [dist_triangle w (w114542 (w341542 θ v) N) (w123375 S v)]
  · simp only [w298275] at h₁
    have := (sq_le_sq₀ dist_nonneg (pos c).le).1 (h₂.trans small)
    linarith [dist_triangle (A.w420401 p.1 w) (w114542 (w341542 θ (A.w420401 p.1 v)) N) (w123375 S (A.w420401 p.1 v))]

end w357961.w080701.Lift

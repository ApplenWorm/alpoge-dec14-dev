import P.M19956
import P.M04188

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703

theorem w159508 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : x ≤ y ↔ w553964 x < w553964 y ∨ w553964 x = w553964 y ∧ w875373 y ≤ w875373 x := by
  lift x to Multiplicative (ℝ ×ₗ ℤ) using hx
  lift y to Multiplicative (ℝ ×ₗ ℤ) using hy
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp [w553964, w875373]

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D)
local notation "ι" => algebraMap K F

theorem w997937 {g h : F} (d : S.Dir) (a : S.w d g ≤ S.w d h) : S.w579066 g ≤ S.w579066 h := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hh : h ≠ 0 := by rintro rfl; simp [hg] at a
  rw [w159508 (by simpa using hg) (by simpa using hh)] at a ⊢
  rw [S.size, S.size] at a
  rw [S.w342915, S.w342915]
  exact a.imp id fun b => ⟨b.1, le_rfl⟩
theorem w197283 {g h : F} (d : S.Dir) (a : S.w579066 g < S.w579066 h) : S.w d g < S.w d h :=
  lt_of_not_ge fun b => a.not_ge (w997937 S d b)
theorem w500199 {g : F} (d : S.Dir) (a : S.w579066 g < 1) : S.w d g < 1 := by
  simpa using w197283 S (h := 1) d (by simpa using a)
theorem w773954 {g : F} {c : K} (d : S.Dir) (hg : g ≠ 0) (a : S.w579066 g = S.w579066 (ι c)) :
    S.w d g ≤ S.w d (ι c) ↔ 0 ≤ w875373 (S.w d g) := by
  have hc : ι c ≠ 0 := fun e => by simp [e, hg] at a
  rw [w159508 (by simpa using hg) ((S.w d).ne_zero_iff.2 hc), S.size, S.size, a, S.const]
  simp

abbrev w533961 : Type := IsLocalRing.ResidueField S.w579066.valuationSubring
def w398963 (f : F) : w533961 S := if h : S.w579066 f ≤ 1 then IsLocalRing.residue S.w579066.valuationSubring ⟨f, h⟩ else 0
variable {S} {f g : F}
theorem w579117 (a : S.w579066 f ≤ 1) : w398963 S f = IsLocalRing.residue S.w579066.valuationSubring ⟨f, a⟩ := dif_pos a
theorem w571952 (a : S.w579066 f ≤ 1) (b : S.w579066 g ≤ 1) : w398963 S (f + g) = w398963 S f + w398963 S g := by
  rw [w579117 a, w579117 b, w579117 (S.w579066.map_add_le a b), ← map_add]; rfl
theorem v908994 (a : S.w579066 f ≤ 1) (b : S.w579066 g ≤ 1) : S.w579066 (f * g) ≤ 1 := by rw [map_mul]; exact mul_le_one' a b
theorem w485818 (a : S.w579066 f ≤ 1) (b : S.w579066 g ≤ 1) : w398963 S (f * g) = w398963 S f * w398963 S g := by
  rw [w579117 a, w579117 b, w579117 (v908994 a b), ← map_mul]; rfl
theorem w499298 : w398963 S 1 = 1 := by rw [w579117 (by simp)]; exact map_one _
theorem w360410 (a : S.w579066 f ≤ 1) : w398963 S f = 0 ↔ S.w579066 f < 1 := by
  rw [w579117 a, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
theorem w735626 (a : S.w579066 f < 1) : w398963 S f = 0 := (w360410 a.le).2 a
theorem w332196 (a : S.w579066 f ≤ 1) (b : S.w579066 g ≤ 1) : w398963 S (f - g) = w398963 S f - w398963 S g := by
  rw [eq_sub_iff_add_eq, ← w571952 (S.w579066.map_sub_le a b) b, sub_add_cancel]
theorem w625997 (a : S.w579066 f ≤ 1) (b : S.w579066 g ≤ 1) : w398963 S f = w398963 S g ↔ S.w579066 (f - g) < 1 := by
  rw [← w360410 (S.w579066.map_sub_le a b), w332196 a b, sub_eq_zero]
theorem w806458 (x : w533961 S) : ∃ f, S.w579066 f ≤ 1 ∧ w398963 S f = x := by
  obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective x
  exact ⟨f, f.2, w579117 f.2⟩
def up (x : w533961 S) : F := (w806458 x).choose
theorem v536413 (x : w533961 S) : S.w579066 (up x) ≤ 1 := (w806458 x).choose_spec.1
theorem w366451 (a : S.w579066 f ≤ 1) : S.w579066 (up (w398963 S f) - f) < 1 := (w625997 (v536413 _) a).1 (w806458 _).choose_spec.2
def w340883 (d : S.Dir) (x : w533961 S) : Γ := if x = 0 then 0 else S.w d (up x)
theorem w572552 (d : S.Dir) (a : S.w579066 f = 1) : w340883 d (w398963 S f) = S.w d f := by
  rw [w340883, if_neg (fun e => ((w360410 a.le).1 e).ne a)]
  exact (S.w d).map_eq_of_sub_lt (w197283 S d (a ▸ w366451 a.le))
theorem w536257 (d : S.Dir) : w340883 d 0 = 0 := if_pos rfl
theorem w647833 (d : S.Dir) (a : S.w579066 f ≤ 1) : w340883 d (w398963 S f) ≤ S.w d f := by
  rcases a.lt_or_eq with b | b
  · rw [w735626 b, w536257]; exact zero_le'
  · exact (w572552 d b).le
theorem w627383 (x : w533961 S) : x = 0 ∨ ∃ f, S.w579066 f = 1 ∧ w398963 S f = x := by
  obtain ⟨f, a, rfl⟩ := w806458 x
  exact a.lt_or_eq.imp w735626 fun b => ⟨f, b, rfl⟩
def val (d : S.Dir) : Valuation (w533961 S) Γ where
  toFun := w340883 d
  map_zero' := w536257 d
  map_one' := by rw [← w499298, w572552 d (by simp), map_one]
  map_mul' x y := by
    rcases w627383 x with rfl | ⟨f, a, rfl⟩
    · rw [zero_mul, w536257, zero_mul]
    rcases w627383 y with rfl | ⟨g, b, rfl⟩
    · rw [mul_zero, w536257, mul_zero]
    rw [← w485818 a.le b.le, w572552 d a, w572552 d b, w572552 d (by rw [map_mul, a, b, one_mul]), map_mul]
  map_add_le_max' x y := by
    show w340883 d (x + y) ≤ max (w340883 d x) (w340883 d y)
    rcases w627383 x with rfl | ⟨f, a, rfl⟩
    · rw [zero_add]; exact le_max_right _ _
    rcases w627383 y with rfl | ⟨g, b, rfl⟩
    · rw [add_zero]; exact le_max_left _ _
    rw [← w571952 a.le b.le, w572552 d a, w572552 d b]
    exact (w647833 d (S.w579066.map_add_le a.le b.le)).trans ((S.w d).map_add f g)
theorem v161983 (d : S.Dir) (x : w533961 S) : val d x = w340883 d x := rfl
variable (S) in
def w220534 : Subfield (w533961 S) where
  carrier := {x | ∃ c : K, S.w579066 (ι c) ≤ 1 ∧ w398963 S (ι c) = x}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, by rw [map_mul]; exact v908994 ha hb, by rw [map_mul, w485818 ha hb]⟩
  one_mem' := ⟨1, by simp, by rw [map_one, w499298]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, by rw [map_add]; exact S.w579066.map_add_le ha hb, by rw [map_add, w571952 ha hb]⟩
  zero_mem' := ⟨0, by simp, w735626 (by simp)⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨-a, by simpa using ha, ?_⟩
    rw [map_neg, ← zero_sub, w332196 (by simp) ha, w735626 (by simp), zero_sub]
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    rcases ha.lt_or_eq with b | b
    · exact ⟨0, by simp, by rw [w735626 b, inv_zero, w735626 (by simp)]⟩
    · have h0 : ι a ≠ 0 := fun e => by simp [e] at b
      have h1 : S.w579066 (ι a⁻¹) ≤ 1 := by rw [map_inv₀, map_inv₀, b, inv_one]
      refine ⟨a⁻¹, h1, eq_inv_of_mul_eq_one_left ?_⟩
      rw [← w485818 h1 ha, map_inv₀, inv_mul_cancel₀ h0, w499298]

theorem w652699 : S.w579066 2 < 1 := by simpa using S.small
theorem w702315 (a : S.w579066 f < 1) (b : S.w579066 g ≤ 1) : S.w579066 (f * g) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le a b

theorem w866793 (h : w559789.w505239 S ∅) : ∃ c : K, c ≠ 0 ∧ (∀ g, S.w579066 (D g / ι c) ≤ S.w579066 g) ∧
    (∀ g, S.w579066 g ≤ 1 → S.w579066 (D g / ι c) < 1 → ∃ a, S.w579066 a ≤ 1 ∧ S.w579066 (g - a * a) < 1) ∧
    ∀ g d, S.w579066 g = 1 → S.w579066 (D g / ι c) = 1 → S.w d g ≤ 1 → S.w d (D g / ι c) ≤ 1 := by
  obtain ⟨τ, ⟨⟨h0, h1, h2⟩, h3⟩, h4, h5⟩ := h
  obtain ⟨c, hc⟩ := S.scale (D τ / τ)
  have c0 : ι c ≠ 0 := fun e => by simp [e, h0, h4] at hc
  have p1 : 0 < S.w579066 (ι c) := zero_lt_iff.2 (S.w579066.ne_zero_iff.2 c0)
  have p2 : 0 < S.w579066 τ := zero_lt_iff.2 (S.w579066.ne_zero_iff.2 h0)
  have e : S.w579066 (D τ) = S.w579066 (ι c) * S.w579066 τ := by rw [← hc, ← map_mul, div_mul_cancel₀ _ h0]
  have hE : ∀ g, S.w579066 (D g / ι c) ≤ S.w579066 g := fun g => by
    have := h3 g
    rw [map_mul, e, ← mul_assoc] at this
    rw [map_div₀, div_le_iff₀ p1]; exact le_of_mul_le_mul_right this p2
  refine ⟨c, fun z => c0 (by rw [z, map_zero]), hE, fun g hg hD => ?_, fun g d hg hD hd => ?_⟩
  · obtain ⟨a, b, hr⟩ := h2 g
    have r1 : S.w579066 (g - a ^ 2 - τ * b ^ 2) < 1 := hr.trans_lt (mul_lt_one_of_lt_of_le w652699 hg)
    have r2 : S.w579066 (a ^ 2 + τ * b ^ 2) ≤ 1 := by
      have := S.w579066.map_sub_le hg r1.le
      rwa [show g - (g - a ^ 2 - τ * b ^ 2) = a ^ 2 + τ * b ^ 2 by ring] at this
    rw [h1, max_le_iff] at r2
    have ha : S.w579066 a ≤ 1 := (pow_le_one_iff_of_nonneg zero_le' two_ne_zero).1 r2.1
    have hb : S.w579066 (τ * b * (D b / ι c)) ≤ 1 := by
      refine le_trans ?_ r2.2
      rw [map_mul, map_mul, mul_assoc, pow_two]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hE b))
    have w080042 : S.w579066 (D τ / ι c * b ^ 2) < 1 := by
      have := S.w579066.map_sub_lt (S.w579066.map_sub_lt (S.w579066.map_sub_lt hD ((hE _).trans_lt r1))
        (w702315 w652699 (v908994 ha ((hE a).trans ha)))) (w702315 w652699 hb)
      convert this using 2
      simp only [map_sub, pow_two, Derivation.leibniz, smul_eq_mul]; ring
    rw [map_mul, map_div₀, e, mul_div_cancel_left₀ _ p1.ne', ← map_mul] at w080042
    refine ⟨a, ha, ?_⟩
    have := S.w579066.map_add_lt r1 w080042
    rwa [show g - a ^ 2 - τ * b ^ 2 + τ * b ^ 2 = g - a * a by ring] at this
  · have w586492 : g ≠ 0 := fun z => by simp [z] at hg
    rw [map_div₀, div_eq_one_iff_eq      p1.ne'] at hD
    have d0 : D g ≠ 0 := fun z => by     rw [z, map_zero] at hD; exact p1.ne hD
    have := (h5 g w586492 (by rw [map_mul, hD, hg, one_mul, e]) d).2.1
      ((w773954 S (c := 1) d w586492 (by simpa using hg)).1 (by simpa using hd))
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((S.w d).ne_zero_iff.2 c0))]
    exact (w773954 S d d0 hD).2 this

theorem w754902 {c : K} (hE : ∀ g, S.w579066 (D g / ι c) ≤ S.w579066 g) (a : S.w579066 f ≤ 1) :
    w398963 S (D (up (w398963 S f)) / ι c) = w398963 S (D f / ι c) := by
  rw [w625997 ((hE _).trans (v536413 _)) ((hE _).trans a), ← sub_div, ← map_sub]
  exact (hE _).trans_lt (w366451 a)

def tow265480 (h : w559789.w505239 S ∅) : w265480 (w533961 S) where
  D := S.Dir
  v := val
  C := w220534 S
  two := by rw [← one_add_one_eq_two, ← w499298, ← w571952 (by simp) (by simp), one_add_one_eq_two, w735626 w652699]
  const := by
    rintro d _ ⟨c, hc, rfl⟩
    refine (w647833 d hc).trans ?_
    rcases hc.lt_or_eq with b | b
    · exact (w500199 S d b).le
    · simpa using (w773954 S (c := 1) d (fun z => by simp [z] at b) (by simpa using b)).2 (S.const d c).ge
  reg x hx := by
    rcases w627383 x with rfl | ⟨f, a, rfl⟩
    · exact (w220534 S).zero_mem
    obtain ⟨c, hc⟩ := S.regular f fun d => w572552 d a ▸ hx d
    have h1 : S.w579066 (ι c) ≤ 1 := by simpa using S.w579066.map_sub_le a.le hc.le
    exact ⟨c, h1, ((w625997 a.le h1).2 hc).symm⟩
  w107538 x := w398963 S (D (up x) / ι (w866793 h).choose)
  w444829 x y := by
    have hE := (w866793 h).choose_spec.2.1
    obtain ⟨f, a, rfl⟩ := w806458 x
    obtain ⟨g, b, rfl⟩ := w806458 y
    rw [← w571952 a b, w754902 hE a, w754902 hE b, w754902 hE (S.w579066.map_add_le a b), map_add, add_div,
      w571952 ((hE _).trans a) ((hE _).trans b)]
  w962162 x y := by
    have hE := (w866793 h).choose_spec.2.1
    obtain ⟨f, a, rfl⟩ := w806458 x
    obtain ⟨g, b, rfl⟩ := w806458 y
    have a2 := v908994 a a
    rw [pow_two, ← w485818 a a, ← w485818 a2 b, w754902 hE b, w754902 hE (v908994 a2 b), ← w485818 a2 ((hE _).trans b),
      w625997 ((hE _).trans (v908994 a2 b)) (v908994 a2 ((hE _).trans b))]
    convert w702315 w652699 (v908994 (v908994 a b) ((hE f).trans a)) using 2
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  w414594 := by
    rw [← w499298, w754902 (w866793 h).choose_spec.2.1 (by simp)]; exact w735626 (by simp)
  ker x hx := by
    obtain ⟨-, hE, h2, -⟩ := (w866793 h).choose_spec
    obtain ⟨f, a, rfl⟩ := w806458 x
    rw [w754902 hE a, w360410 ((hE _).trans a)] at hx
    obtain ⟨b, hb, e⟩ := h2 f a hx
    exact ⟨w398963 S b, by rw [pow_two, ← w485818 hb hb, w625997 a (v908994 hb hb)]; exact e⟩
  w910817 d x hx := by
    obtain ⟨-, hE, -, h3⟩ := (w866793 h).choose_spec
    obtain ⟨f, a, rfl⟩ := w806458 x
    rw [w754902 hE a]
    refine (w647833 d ((hE _).trans a)).trans ?_
    rcases ((hE f).trans a).lt_or_eq with b | b
    · exact (w500199 S d b).le
    · have a1 : S.w579066 f = 1 := le_antisymm a (b ▸ hE f)
      exact h3 f d a1 b (w572552 d a1 ▸ hx)

end w439130.w208215

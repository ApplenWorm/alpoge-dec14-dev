module

public import P.M80458
public import P.M59972
public import P.M04957

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w098739
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : w541013 L)

theorem w544105 {t t' : ℕ} (h : t ≠ t') {μ : ℝ} (h1 : μ ∈ E.g.w158275 t) (h2 : μ ∈ E.g.w158275 t') :
    False := by
  wlog hlt : t < t' generalizing t t'
  · exact this (Ne.symm h) h2 h1 (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm h))
  simp only [w566519.w158275, Set.mem_Ioc] at h1 h2
  have hη := E.g.w890138
  have hβ := E.g.w751549
  have hc : (t : ℝ) + 1 ≤ t' := by exact_mod_cast Nat.succ_le_of_lt hlt
  have : E.g.β * Real.exp ((t + 1) * E.g.η) ≤ E.g.β * Real.exp (t' * E.g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc hη.le)) hβ.le
  linarith [h1.2, h2.1]

theorem w043571 {i j j' : ℕ} (h : i ∈ E.v205952 j) (h' : i ∈ E.v205952 j') : j = j' := by
  simp only [w541013.v205952, Finset.mem_Ico] at h h'
  have key : ∀ a b : ℕ, i ∈ Finset.Ico (a * E.N₁) ((a + 1) * E.N₁ - 1) → b * E.N₁ ≤ i → ¬ a < b := by
    intro a b ha hb hab
    rw [Finset.mem_Ico] at ha
    have h3 : (a + 1) * E.N₁ ≤ b * E.N₁ := Nat.mul_le_mul_right _ hab
    exact lt_irrefl i (lt_of_lt_of_le (lt_of_lt_of_le ha.2 (Nat.sub_le _ _)) (h3.trans hb))
  rcases lt_trichotomy j j' with hl | he | hg
  · exact absurd hl (key j j' (Finset.mem_Ico.2 h) h'.1)
  · exact he
  · exact absurd hg (key j' j (Finset.mem_Ico.2 h') h.1)

theorem w362046 {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.w158275 i) : μ ∈ E.w317654 j ↔ i ∈ E.v205952 j := by
  simp only [w541013.w317654, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    by_cases hti : t = i
    · exact hti ▸ ht
    · exact (w544105 E hti hμt hμ).elim
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem w489913 {j j' : ℕ} (h : j ≠ j') {μ : ℝ} (h1 : μ ∈ E.w317654 j) (h2 : μ ∈ E.w317654 j') :
    False := by
  simp only [w541013.w317654, Set.mem_iUnion, exists_prop] at h1
  obtain ⟨t, ht, hμ⟩ := h1
  exact h (w043571 E ht ((w362046 E hμ).1 h2))

theorem w147858 (j : ℕ) : MeasurableSet (E.w317654 j) :=
  Finset.measurableSet_biUnion _ fun t _ => by unfold w566519.w158275; exact measurableSet_Ioc

theorem w750106 {t j : ℕ} (ht : t ∈ E.v205952 j) (hj : j < E.w646443) : t < E.g.K := by
  simp only [w541013.v205952, Finset.mem_Ico] at ht
  have h3 : (j + 1) * E.N₁ ≤ E.w646443 * E.N₁ := Nat.mul_le_mul_right _ hj
  rw [E.w749008, mul_comm]
  exact lt_of_lt_of_le (lt_of_lt_of_le ht.2 (Nat.sub_le _ _)) h3

theorem w442990 {j w271445 : ℕ} {μ : ℝ} (h0 : μ ∈ E.w317654 w271445) (hj : j ≠ w271445) :
    (E.w317654 j).indicator (1 : ℝ → ℝ≥0) μ = 0 :=
  Set.indicator_of_notMem (fun h => w489913 E hj h h0) _

theorem w705608 (v : w556548 L) {τ : L ≃ₐ[ℚ] L} {k w271445 : ℕ} {μ : ℝ} (hj0 : w271445 < E.w646443)
    (h0 : μ ∈ E.w317654 w271445) : E.w740982 v τ k μ = v τ w271445 k := by
  unfold w541013.w740982
  rw [Finset.sum_eq_single w271445]
  · rw [Set.indicator_of_mem h0, Pi.one_apply, mul_one]
  · intro j _ hj
    rw [w442990 E h0 hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hj0) h

theorem w306738 (v : w556548 L) {τ : L ≃ₐ[ℚ] L} {k : ℕ} {μ : ℝ} (h : ∀ j < E.w646443, μ ∉ E.w317654 j) :
    E.w740982 v τ k μ = 0 :=
  Finset.sum_eq_zero fun j hj => by rw [Set.indicator_of_notMem (h j (Finset.mem_range.1 hj)), mul_zero]

theorem w088656 (f : w263970 L) {τ : L ≃ₐ[ℚ] L} {k w271445 : ℕ} {μ : ℝ} (hj0 : w271445 < E.w646443)
    (h0 : μ ∈ E.w317654 w271445) : E.v500975 f τ k μ = if k < f τ w271445 then 1 else 0 := by
  unfold w541013.v500975
  rw [Finset.sum_eq_single w271445]
  · by_cases hk : k < f τ w271445
    · rw [if_pos hk, if_pos hk, Set.indicator_of_mem h0, Pi.one_apply]
    · rw [if_neg hk, if_neg hk]
  · intro j _ hj
    by_cases hk : k < f τ j
    · rw [if_pos hk, w442990 E h0 hj]
    · rw [if_neg hk]
  · intro h
    exact absurd (Finset.mem_range.2 hj0) h

theorem w123567 (f : w263970 L) {τ : L ≃ₐ[ℚ] L} {k : ℕ} {μ : ℝ} (h : ∀ j < E.w646443, μ ∉ E.w317654 j) :
    E.v500975 f τ k μ = 0 :=
  Finset.sum_eq_zero fun j hj => by
    by_cases hk : k < f τ j
    · rw [if_pos hk, Set.indicator_of_notMem (h j (Finset.mem_range.1 hj))]
    · rw [if_neg hk]

theorem w637108 (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : j < E.w646443) : E.w889942 (τ, j) ∈ E.v908082 := by
  classical
  unfold w541013.v908082
  exact Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩)

open Classical in
theorem w544661 (f : w263970 L) (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : j < E.w646443) (x : ℕ) :
    E.v333875 (Function.update f τ (Function.update (f τ) j x)) + f τ j = E.v333875 f + x := by
  have h1 : ∀ g : w263970 L, E.v333875 g = (∑ j' ∈ Finset.range E.w646443, g τ j') +
      ∑ τ' ∈ Finset.univ.erase τ, ∑ j' ∈ Finset.range E.w646443, g τ' j' :=
    fun g => (Finset.add_sum_erase _ _ (Finset.mem_univ τ)).symm
  have h2 : ∀ φ : ℕ → ℕ, ∑ j' ∈ Finset.range E.w646443, φ j' = φ j + ∑ j' ∈ (Finset.range E.w646443).erase j, φ j' :=
    fun φ => (Finset.add_sum_erase _ _ (Finset.mem_range.2 hj)).symm
  rw [h1 (Function.update f τ (Function.update (f τ) j x)), h1 f,
    h2 (Function.update f τ (Function.update (f τ) j x) τ), h2 (f τ)]
  have e1 : ∑ τ' ∈ Finset.univ.erase τ, ∑ j' ∈ Finset.range E.w646443,
      Function.update f τ (Function.update (f τ) j x) τ' j' =
      ∑ τ' ∈ Finset.univ.erase τ, ∑ j' ∈ Finset.range E.w646443, f τ' j' :=
    Finset.sum_congr rfl fun τ' hτ' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hτ')]
  have e2 : ∑ j' ∈ (Finset.range E.w646443).erase j, Function.update f τ (Function.update (f τ) j x) τ j' =
      ∑ j' ∈ (Finset.range E.w646443).erase j, f τ j' :=
    Finset.sum_congr rfl fun j' hj' => by
      rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj')]
  rw [e1, e2, Function.update_self, Function.update_self]
  ring

theorem w260679 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z / 4 := by
  have hc : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card E.w.D := by
    rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank,
      Module.finrank_eq_card_basis E.w.b]
  have h5 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.w982104
  have hP : (5 : ℝ) ^ Fintype.card E.w.D ≤ E.Z :=
    (pow_le_pow_left₀ (by norm_num) h5 _).trans E.pow_le
  have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 4) (Fintype.card E.w.D)
  norm_num at hb
  rw [hc]
  linarith

theorem w341248 : (E.w646443 : ℝ) ≤ E.Z / 2 := by
  have h1 : 2 * E.w646443 ≤ E.g.K := by
    rw [E.w749008]
    exact Nat.mul_le_mul_right _ E.w477225
  have h2 : (2 * E.w646443 : ℝ) ≤ E.g.K := by exact_mod_cast h1
  linarith [E.w755441]

theorem w329311 : (E.υ : ℝ) ≤ 1 + 2 * E.Z := by
  have w019127 : (0 : ℝ) ≤ E.Z := by linarith [E.w472339]
  have w460004 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.w982104
  have w094430 : (0 : ℝ) < E.P := by linarith
  have w011886 : 1 ≤ Real.log E.P := by
    rw [Real.le_log_iff_exp_le w094430]
    have := Real.exp_one_lt_d9
    linarith
  have w462571 : (E.P : ℝ) ^ E.υ ≤ E.P * E.sc.lo ^ 2 := E.w059964
  have hpos : 0 < (E.P : ℝ) ^ E.υ := pow_pos w094430 _
  have hlo : E.sc.lo ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at w462571
    linarith
  have hl := Real.log_le_log hpos w462571
  rw [Real.log_pow, Real.log_mul w094430.ne' hlo, Real.log_pow] at hl
  have hs : Real.sqrt E.Z ≤ E.Z := by
    nlinarith [Real.sq_sqrt w019127, Real.sqrt_nonneg E.Z, mul_self_nonneg (Real.sqrt E.Z - 1), E.w472339]
  have w888618 : Real.log E.sc.lo ≤ E.Z := E.w717163.trans hs
  by_contra hc
  push_neg at hc
  have h3 := mul_lt_mul_of_pos_right hc (lt_of_lt_of_le one_pos w011886)
  have h4 := mul_le_mul_of_nonneg_left w011886 w019127
  push_cast at hl h3
  nlinarith

theorem w639632 {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith [E.w472339]
  exact Nat.cast_le.1 ((hr.trans (pow_le_pow_right₀ w081952 (by norm_num))).trans (Nat.le_ceil _))

theorem w662881 (r : ℕ) {q : ℕ} (X : w131897 → w778835 E.w.D q) (o : w131897) (j : E.w.D) :
    E.v163401 r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  simp only [w541013.v163401, w909024, w883580.Field.w577046, Int.cast_natCast]

theorem v385934 {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : E.top = E.P ^ r * E.w430760 r := by
  unfold w541013.top w541013.w430760
  rw [← pow_add, Nat.add_sub_cancel' (w639632 E hr)]

theorem w162601 {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (X : w131897 → w778835 E.w.D E.top)
    (H : w131897 → w778835 E.w.D (E.w430760 r)) (h : w369767 (fun o => (X o, H o))) : w369767 (v908891 (E.v163401 r X) H) := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have htop := v385934 E hr
  have hres : E.v163401 r X = fun o => w035907 (E.P ^ r) (X o) := by
    funext o j
    rw [w662881]
    rfl
  have hbij := w685983.w794053 E.w.D (E.P ^ r) (E.w430760 r) htop
  have hf : Function.Bijective (fun p : w778835 E.w.D E.top × w778835 E.w.D (E.w430760 r) =>
      ((w035907 (E.P ^ r) p.1, p.2), w625435 (E.P ^ r) (E.w430760 r) p.1)) := by
    constructor
    · rintro ⟨x, y⟩ ⟨x', y'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨h1, h2⟩, h3⟩ := he
      have hx : x = x' := hbij.1 (Prod.ext h1 h3)
      rw [hx, h2]
    · rintro ⟨⟨a, y⟩, t⟩
      obtain ⟨x, hx⟩ := hbij.2 (a, t)
      simp only [Prod.mk.injEq] at hx
      exact ⟨(x, y), by simp [hx.1, hx.2]⟩
  have hU := w685983.w439253 h hf
  rw [hres]
  exact w063112.w812984 (E := fun o => (w035907 (E.P ^ r) (X o), H o))
    (E' := fun o => w625435 (E.P ^ r) (E.w430760 r) (X o)) hU

end w920300.w541013.w098739

end


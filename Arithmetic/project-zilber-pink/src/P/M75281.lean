import P.M05799
import P.M39948
import P.M73985

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.w623941
open Matrix Complex
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open MeasureTheory Metric

theorem w855738 {a T : ℝ} {j : ℕ} (a0 : 0 ≤ a) (h : a ≤ T.exp) (l : j ≤ T) : a ^ j ≤ (T ^ 2).exp := by
  refine (pow_le_pow_left₀ a0 h j).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, sq]
  exact mul_le_mul_of_nonneg_right l ((Nat.cast_nonneg j).trans l)

theorem v558972 {R n c P : ℕ} {A A₁ : ℝ} (r : 8192 ≤ R) (l : n ≤ R) (l' : c ≤ R) (w188036 : P = (c + 1) * n)
    (eA : A = 2 ^ n * (4 * c * 4 ^ c + 1) ^ n) (w535452 : A₁ = 3 ^ P * (8 * c) ^ (P + 1) * (P + 1).factorial) :
    (1 + 2 * (A * A₁)) * Real.exp c ≤ w399838.w059462.X 2 R ∧ ((4 * (P + 1) + 2 : ℕ) : ℝ) ≤ w399838.w059462.X 2 R := by
  have r' : (8192 : ℝ) ≤ R := by exact_mod_cast r
  have n1 : (n : ℝ) ≤ R := Nat.cast_le.2 l
  have c1 : (c : ℝ) ≤ R := Nat.cast_le.2 l'
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 * R ^ 2 := ⟨_, rfl⟩
  have t1 : 16 * (R : ℝ) ≤ T := by nlinarith
  have m1 : ((P + 1 : ℕ) : ℝ) ≤ T := by
    rw [w188036]; push_cast; nlinarith [mul_le_mul c1 n1 n0 (c0.trans c1)]
  have ex : ∀ {a T : ℝ}, a ≤ T → a ≤ T.exp := fun {a T} h => by linarith [Real.add_one_le_exp T]
  have t2 : T ≤ T ^ 2 := by nlinarith
  have w823203 : 7 * T ^ 2 ≤ Real.exp R := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp R (by linarith) 5)
    rw [hT, le_div_iff₀ (by positivity), show ((Nat.factorial 5 : ℕ) : ℝ) = 120 by norm_num [Nat.factorial]]
    nlinarith [mul_le_mul_of_nonneg_right r' (show 0 ≤ (R : ℝ) ^ 4 by positivity), show 0 ≤ (R : ℝ) ^ 4 by positivity]
  refine ⟨?_, ex (le_trans (by push_cast at m1 ⊢; linarith) w823203)⟩
  have u1 := w855738 (a := 2) (j := n) (T := T) (by norm_num) (ex (by linarith)) (by linarith)
  have w780697 := w855738 (a := 4 * c * 4 ^ c + 1) (j := n) (T := T) (by positivity) (by
    have a : (4 : ℝ) ^ c ≤ Real.exp (c * 4) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) (ex le_rfl) c
    have d : (1 : ℝ) ≤ 4 ^ c := one_le_pow₀ (by norm_num)
    calc _ ≤ (4 * (c : ℝ) + 1) * 4 ^ c := by rw [add_mul, one_mul]; linarith
      _ ≤ Real.exp (4 * c) * Real.exp (c * 4) :=
        mul_le_mul (Real.add_one_le_exp _) a (by positivity) (by positivity)
      _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith) (by linarith)
  have w991243 := w855738 (a := 3) (j := P) (T := T) (by norm_num) (ex (by linarith)) (by push_cast at m1; linarith)
  have u4 := w855738 (a := 8 * c) (j := P + 1) (T := T) (by positivity) (ex (by linarith)) m1
  have w801816 : ((P + 1).factorial : ℝ) ≤ (T ^ 2).exp := le_trans (by exact_mod_cast Nat.factorial_le_pow (P + 1))
    (w855738 (a := (P + 1 : ℕ)) (j := P + 1) (by positivity) (ex m1) m1)
  have w287050 : Real.exp c ≤ (T ^ 2).exp := Real.exp_le_exp.2 (by linarith)
  have w886201 : 3 ≤ (T ^ 2).exp := ex (by linarith)
  have w355283 : (T ^ 2).exp ^ 7 ≤ w399838.w059462.X 2 R := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by exact_mod_cast w823203)
  generalize (T ^ 2).exp = U at u1 w780697 w991243 u4 w801816 w287050 w886201 w355283
  have u0 : 0 ≤ U := by linarith
  have w976103 : 1 ≤ U ^ 5 := one_le_pow₀ (by linarith)
  calc _ ≤ (U ^ 5 + 2 * (U * U * (U * U * U))) * U := by rw [eA, w535452]; gcongr
    _ = 3 * U ^ 6 := by ring
    _ ≤ U * U ^ 6 := by gcongr
    _ ≤ _ := by rw [← pow_succ']; exact w355283

theorem w615137 (c P : ℕ) (hc : 1 ≤ c) : ∃ A₁ : ℝ, 0 < A₁ ∧ A₁ = 3 ^ P * (8 * c) ^ (P + 1) * (P + 1).factorial ∧
    ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
    (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (c * k)) ^ (k / 2) := by
  set m := P + 1
  refine ⟨3 ^ P * (8 * c) ^ m * m.factorial, by positivity, rfl, fun k hk X hX => ?_⟩
  set N := k / 2
  have w194011 : 2 * m ≤ N := by omega
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have w942730 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  set u := X / (c * k)
  have hu : 0 ≤ u := by positivity
  have hb := w246836 N m (by omega) hu
  have hN1 : (N : ℝ) / 2 ≤ ((N + 1 - m : ℕ) : ℝ) := by
    have : N / 2 ≤ N + 1 - m := by omega
    have h2 : ((N : ℝ) / 2) ≤ ((N / 2 : ℕ) : ℝ) + 1 / 2 := by
      have := Nat.div_add_mod N 2
      have hlt := Nat.mod_lt N (by norm_num : 0 < 2)
      rw [div_le_iff₀ (by norm_num)]
      have : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
      have w304552 : ((N % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : N % 2 ≤ 1)
      linarith
    have h3 : ((N / 2 : ℕ) : ℝ) + 1 ≤ ((N + 1 - m : ℕ) : ℝ) := by exact_mod_cast (by omega : N / 2 + 1 ≤ N + 1 - m)
    linarith
  have w624311 : (k : ℝ) / 4 ≤ N := by
    have := Nat.div_add_mod k 2
    have : (k : ℝ) = 2 * (N : ℝ) + ((k % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
    have w304552 : ((k % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : k % 2 ≤ 1)
    linarith
  have w036682 : X / (8 * c) ≤ ((N + 1 - m : ℕ) : ℝ) * u := by
    have w960916 : (0 : ℝ) < c * k := by positivity
    calc X / (8 * c) = ((k : ℝ) / 4 / 2) * (X / (c * k)) := by field_simp; ring
      _ ≤ ((N : ℝ) / 2) * u := by gcongr
      _ ≤ _ := by gcongr
  have w800715 : (X / (8 * c)) ^ m / m.factorial ≤ (1 + u) ^ N := by
    refine le_trans ?_ hb
    rw [div_mul_eq_mul_div, ← mul_pow]
    gcongr
  have w966046 : 0 < X := by linarith
  calc (1 + 2 * X) ^ P ≤ (3 * X) ^ P := by gcongr; linarith
    _ = 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial) := by
        have e1 : (8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m = X ^ m := by
          rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
        have hf : (m.factorial : ℝ) ≠ 0 := by positivity
        symm
        calc 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial)
            = 3 ^ P * ((8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m) * ((m.factorial : ℝ) / m.factorial) / X := by ring
          _ = 3 ^ P * X ^ m / X := by rw [e1, div_self hf, mul_one]
          _ = (3 * X) ^ P := by
            rw [show m = P + 1 from rfl, pow_succ, mul_pow]; field_simp
    _ ≤ _ := by gcongr

section
variable (D : w063846)
def w342394 : Type := {c : ℕ // 0 < c ∧ w399838.w059462.w373012 c D}
def w789071 (w356157 : w342394 D) : ℕ := w356157.1

theorem w934597 (w356157 : w342394 D) : 0 < w789071 D w356157 := w356157.2.1

theorem w555970 (w356157 : w342394 D) {x y : w295602 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) : 0 < w687699 D x y :=
  (w356157.2.2 x hx y hy).1

theorem w599801 (w356157 : w342394 D) {x y : w295602 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    w687699 D x y * (1 + v974390 D y x / w789071 D w356157) ≤ 1 :=
  (w356157.2.2 x hx y hy).2.1

theorem w048452 (w356157 : w342394 D) {x y : w295602 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    1 ≤ w687699 D x y * (1 + v974390 D y x) ^ w789071 D w356157 :=
  (w356157.2.2 x hx y hy).2.2.1

theorem w347325 (w356157 : w342394 D) {x y : w295602 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) (v : w295602 D.n ℝ) :
    w770535 D x v ≤ (1 + √(v974390 D y x)) ^ w789071 D w356157 * w770535 D y v :=
  (w356157.2.2 x hx y hy).2.2.2.1 v

theorem w056396 {ν : Measure (w523590 D.n)} (hH : v880193 D ν) (w205450 : w738794) (w282145 : v508713) (w356157 : w342394 D) (w700616 : w879153)
    {r s : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hs : 0 ≤ s) :
    ν {g | w290045 D g ≤ s} ≤ (⌊(2 * √s / √(r / (w789071 D w356157 * 2 ^ w789071 D w356157 *
      (1 + √s) ^ w789071 D w356157)) + 1) ^ D.n⌋₊ : ENNReal) * ν {g | w290045 D g ≤ r} := by
  set c := w789071 D w356157 with w839225
  have hc : 0 < c := w934597 D w356157
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK1 : 1 ≤ K := by
    have h2 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (1 + √s) ^ c := one_le_pow₀ (by linarith [Real.sqrt_nonneg s])
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ K := by rw [hK]; gcongr
  have hpos : 0 < r / K := div_pos hr0 (by linarith)
  set δ := √(r / K) with w930953
  have hδ : 0 < δ := Real.sqrt_pos.2 hpos
  have hδ2 : δ ^ 2 = r / K := Real.sq_sqrt hpos.le
  set B := (2 * √s / δ + 1) ^ D.n with hB
  have hQ : (D.w569409 D.y₀).PosDef := D.mem.2
  have hy0 := w197183 D
  have hnq := w227825 D D.mem
  have w809679 : ∀ v, w770535 D D.y₀ (-v) = w770535 D D.y₀ v := by intro v; simp [w770535, Matrix.mulVec_neg]
  let O : Set (w295602 D.n ℝ) := {x | (∃ h ∈ w997872 D, x = h *ᵥ D.y₀) ∧ w770535 D D.y₀ (x - D.y₀) ≤ s}
  let Sep : Finset (w295602 D.n ℝ) → Prop := fun F =>
    (↑F ⊆ O) ∧ ∀ x ∈ F, ∀ x' ∈ F, x ≠ x' → δ ^ 2 ≤ w770535 D D.y₀ (x - x')
  have hbound : ∀ F, Sep F → (F.card : ℝ) ≤ B := by
    intro F hF
    have hP := w700616 D.n ((δ ^ 2)⁻¹ • D.w569409 D.y₀) (√s / δ) (F.image (· - D.y₀))
      (hQ.smul (by positivity)) (by positivity) ?_
    · rw [Finset.card_image_of_injective _ (sub_left_injective)] at hP
      rw [hB, mul_div_assoc]; exact hP
    · intro v w573381
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 w573381
      refine ⟨?_, ?_⟩
      · have h1 : w770535 D D.y₀ (x - D.y₀) ≤ s := (hF.1 hx).2
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, div_pow, Real.sq_sqrt hs]
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      · intro w hw hvw
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hw
        have hxx : x ≠ x' := fun h => hvw (by rw [h])
        have h1 := hF.2 x hx x' hx' hxx
        rw [sub_sub_sub_cancel_right, smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_eq_div,
          le_div_iff₀ (by positivity), one_mul]
        exact h1
  have hex : ∃ F, Sep F ∧ ∀ F', Sep F' → F'.card ≤ F.card := by
    let S : Set ℕ := {k | ∃ F, Sep F ∧ F.card = k}
    have hbdd : BddAbove S := ⟨⌊B⌋₊, fun k ⟨F, hF, hk⟩ => hk ▸ Nat.le_floor (hbound F hF)⟩
    have w713276 : S.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    obtain ⟨F, hF, hk⟩ := Nat.sSup_mem w713276 hbdd
    exact ⟨F, hF, fun F' hF' => hk ▸ le_csSup hbdd ⟨F', hF', rfl⟩⟩
  obtain ⟨F, hF, hmax⟩ := hex
  have w752278 : ∀ x ∈ O, ∃ x' ∈ F, w770535 D D.y₀ (x - x') < δ ^ 2 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hxF : x ∉ F := fun h => by
      have := hcon x h
      simp [w770535] at this
      linarith [pow_pos hδ 2]
    have hsep : Sep (insert x F) := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.1 hz with h | h
        · rw [h]; exact hx
        · exact hF.1 h
      · intro z hz z' hz' w713276
        rcases Finset.mem_insert.1 hz with h | h <;> rcases Finset.mem_insert.1 hz' with h' | h'
        · exact absurd (h.trans h'.symm) w713276
        · rw [h]; exact hcon z' h'
        · rw [h', ← w809679, neg_sub]; exact hcon z h
        · exact hF.2 z h z' h' w713276
    have := hmax _ hsep
    rw [Finset.card_insert_of_notMem hxF] at this
    omega
  have w023467 : ∀ x' ∈ F, ∃ h ∈ w997872 D, x' = h *ᵥ D.y₀ := fun x' hx' => (hF.1 hx').1
  choose! hh w739744 hhx using w023467
  have hsub : {g : w523590 D.n | w290045 D g ≤ s} ⊆ (w997872 D : Set (w523590 D.n))ᶜ ∪
      ⋃ x' ∈ F, {g : w523590 D.n | w290045 D (of ((hh x')⁻¹ * of g)) ≤ r} := by
    intro g hg
    by_cases w839725 : g ∈ (w997872 D : Set (w523590 D.n))
    · right
      set x := of g *ᵥ D.y₀ with w099048
      have w538510 : x ∈ O := ⟨⟨of g, w839725, rfl⟩, hg⟩
      obtain ⟨x', w895565, hlt⟩ := w752278 x w538510
      refine Set.mem_iUnion₂.2 ⟨x', w895565, ?_⟩
      set h := hh x' with w730680
      have w857696 : h ∈ w997872 D := w739744 x' w895565
      have w038371 : x' = h *ᵥ D.y₀ := hhx x' w895565
      have w993616 := w124238 D w857696
      have w756406 : h⁻¹ ∈ w997872 D := ((w282145 D).2.2.1 h w857696).2.1
      have w884878 := w124238 D w756406
      have w912682 : x ∈ D.X := (w124238 D w839725).2 D.y₀ hy0
      have hpX : x' ∈ D.X := w038371 ▸ w993616.2 D.y₀ hy0
      have hix : h⁻¹ *ᵥ x ∈ D.X := w884878.2 x w912682
      have hip : h⁻¹ *ᵥ x' = D.y₀ := by
        rw [w038371, mulVec_mulVec, nonsing_inv_mul _ w993616.1.1, one_mulVec]
      show v974390 D D.y₀ (of ((hh x')⁻¹ * of g) *ᵥ D.y₀) ≤ r
      have w495259 : of ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x := by
        show ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x
        rw [← mulVec_mulVec]
      rw [w495259]
      have ha : v974390 D x' x ≤ (1 + √s) ^ c * δ ^ 2 := by
        have h4 := w347325 D w356157 hpX hy0 (x - x')
        have hs' : v974390 D D.y₀ x' ≤ s := (hF.1 w895565).2
        calc v974390 D x' x = w770535 D x' (x - x') := rfl
          _ ≤ (1 + √(v974390 D D.y₀ x')) ^ c * w770535 D D.y₀ (x - x') := h4
          _ ≤ (1 + √s) ^ c * δ ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) c) hlt.le (hnq _) (by positivity)
      have w430520 : (1 + √s) ^ c * δ ^ 2 = r / (c * 2 ^ c) := by
        rw [hδ2, hK]; field_simp
      have w846707 : 0 ≤ v974390 D x' x := w227825 D (w447102 D hpX) _
      have w038255 : v974390 D x' x ≤ r / (c * 2 ^ c) := ha.trans w430520.le
      have w009678 : (1 : ℝ) ≤ c * 2 ^ c := by
        have : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
        nlinarith
      have w833424 : v974390 D x' x ≤ 1 := w038255.trans ((div_le_one (by linarith)).2 (hr1.trans w009678))
      have hb1 := w599801 D w356157 hix hy0
      rw [← hip, w409107 D w205450 (w817237.v952775 w205450) w884878 w912682 hpX] at hb1
      rw [hip] at hb1
      have hb2 := w048452 D w356157 w912682 hpX
      have w055743 := w555970 D w356157 w912682 hpX
      have hle : 1 + v974390 D D.y₀ (h⁻¹ *ᵥ x) / c ≤ (1 + v974390 D x' x) ^ c :=
        le_of_mul_le_mul_left (hb1.trans hb2) w055743
      have hbe := w647921 c w846707 w833424
      have w957186 : (2 : ℝ) ^ c * v974390 D x' x ≤ r / c := by
        calc (2 : ℝ) ^ c * v974390 D x' x ≤ 2 ^ c * (r / (c * 2 ^ c)) := by gcongr
          _ = r / c := by field_simp
      have hfin : v974390 D D.y₀ (h⁻¹ *ᵥ x) / c ≤ r / c := by linarith
      have hcpos : (0 : ℝ) < c := by linarith
      exact (div_le_div_iff_of_pos_right hcpos).1 hfin
    · left; exact w839725
  have hqm : Measurable (w290045 D) := (w266597 D).measurable
  have hU : ∀ x' ∈ F, ν {g : w523590 D.n | w290045 D (of ((hh x')⁻¹ * of g)) ≤ r} = ν {g | w290045 D g ≤ r} := by
    intro x' hx'
    have hinv := ((w282145 D).2.2.1 _ (w739744 x' hx')).2.1
    have hm : @Measure.map (w523590 D.n) (w523590 D.n) _ _ (fun g : w523590 D.n => ((hh x')⁻¹ * of g : w427199 D.n ℝ)) ν = ν :=
      hH.2.1 _ hinv
    have hL : @Measurable (w523590 D.n) (w523590 D.n) _ _ fun g : w523590 D.n => ((hh x')⁻¹ * of g : w427199 D.n ℝ) :=
      (continuous_const.matrix_mul (continuous_id (X := w523590 D.n))).measurable
    have w536209 : MeasurableSet {g : w523590 D.n | w290045 D g ≤ r} := measurableSet_le hqm measurable_const
    calc ν {g : w523590 D.n | w290045 D (of ((hh x')⁻¹ * of g)) ≤ r}
        = (@Measure.map (w523590 D.n) (w523590 D.n) _ _ (fun g : w523590 D.n => ((hh x')⁻¹ * of g : w427199 D.n ℝ)) ν)
          {g | w290045 D g ≤ r} := (Measure.map_apply hL w536209).symm
      _ = ν {g | w290045 D g ≤ r} := by rw [hm]
  have w736210 : ν (w997872 D : Set (w523590 D.n))ᶜ = 0 := hH.1
  calc ν {g | w290045 D g ≤ s}
      ≤ ν ((w997872 D : Set (w523590 D.n))ᶜ ∪ ⋃ x' ∈ F, {g : w523590 D.n | w290045 D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_mono hsub
    _ ≤ ν (w997872 D : Set (w523590 D.n))ᶜ + ν (⋃ x' ∈ F, {g : w523590 D.n | w290045 D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_union_le _ _
    _ ≤ 0 + ∑ x' ∈ F, ν {g : w523590 D.n | w290045 D (of ((hh x')⁻¹ * of g)) ≤ r} :=
        add_le_add (le_of_eq w736210) (measure_biUnion_finset_le _ _)
    _ = F.card * ν {g | w290045 D g ≤ r} := by
        rw [zero_add, Finset.sum_congr rfl hU, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (⌊B⌋₊ : ENNReal) * ν {g | w290045 D g ≤ r} := by
        gcongr
        exact_mod_cast Nat.le_floor (hbound F hF)

theorem w467960 {ν : Measure (w523590 D.n)} (hH : v880193 D ν) (w205450 : w738794) (w282145 : v508713) (w356157 : w342394 D) (w700616 : w879153) :
    ∃ A : ℝ, 0 < A ∧ ∃ P : ℕ, (A = 2 ^ D.n * (4 * w789071 D w356157 * 4 ^ w789071 D w356157 + 1) ^ D.n ∧
      P = (w789071 D w356157 + 1) * D.n) ∧ ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | w290045 D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | w290045 D g ≤ 1 / k} := by
  set c := w789071 D w356157
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast w934597 D w356157
  refine ⟨2 ^ D.n * (4 * c * 4 ^ c + 1) ^ D.n, by positivity, (c + 1) * D.n, ⟨rfl, rfl⟩, fun k hk s hs => ?_⟩
  have w942730 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr0 : (0 : ℝ) < 1 / k := by positivity
  have hr1 : (1 : ℝ) / k ≤ 1 := by rw [div_le_one (by linarith)]; exact w942730
  refine (w056396 D hH w205450 w282145 w356157 w700616 hr0 hr1 hs).trans ?_
  gcongr
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK0 : 0 < K := by positivity
  set Z := 2 * √s / √(1 / k / K) with w512847
  have w019127 : 0 ≤ Z := by positivity
  have hZ2 : Z ^ 2 = 4 * (k * s) * K := by
    rw [w512847, div_pow, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hsq : √s ≤ 1 + k * s := by
    nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg s, sq_nonneg (√s - 1)]
  have h1s : 1 + √s ≤ 2 * (1 + k * s) := by nlinarith
  have w594884 : K ≤ c * 4 ^ c * (1 + k * s) ^ c := by
    have h2 : (1 + √s) ^ c ≤ 2 ^ c * (1 + k * s) ^ c := by
      rw [← mul_pow]; gcongr
    calc K = c * 2 ^ c * (1 + √s) ^ c := hK
      _ ≤ c * 2 ^ c * (2 ^ c * (1 + k * s) ^ c) := by gcongr
      _ = c * 4 ^ c * (1 + k * s) ^ c := by
        rw [show (4 : ℝ) ^ c = 2 ^ c * 2 ^ c by rw [← mul_pow]; norm_num]; ring
  have w099518 : 0 ≤ k * s := by positivity
  have w945622 : Z ^ 2 + 1 ≤ (4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1) := by
    have h1 : (1 : ℝ) ≤ (1 + k * s) ^ (c + 1) := one_le_pow₀ (by linarith)
    have h2 : k * s * (1 + k * s) ^ c ≤ (1 + k * s) ^ (c + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ 1 + k * s) c]
    rw [hZ2]
    calc 4 * (k * s) * K + 1 ≤ 4 * (k * s) * (c * 4 ^ c * (1 + k * s) ^ c) + 1 := by gcongr
      _ = 4 * c * 4 ^ c * (k * s * (1 + k * s) ^ c) + 1 := by ring
      _ ≤ 4 * c * 4 ^ c * (1 + k * s) ^ (c + 1) + (1 + k * s) ^ (c + 1) := by gcongr
      _ = _ := by ring
  have w081952 : Z + 1 ≤ 2 * (Z ^ 2 + 1) := by nlinarith
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ((Nat.floor_le (by positivity)).trans ?_)
  calc (Z + 1) ^ D.n ≤ (2 * (Z ^ 2 + 1)) ^ D.n := by gcongr
    _ ≤ (2 * ((4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1))) ^ D.n := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]; ring

theorem w800918 (w356157 : w342394 D) {g : w523590 D.n} (hg : g ∈ (w997872 D : Set (w523590 D.n))) :
    0 < v376252 D (of g *ᵥ D.y₀) ∧ v376252 D (of g *ᵥ D.y₀) * (1 + w290045 D g / w789071 D w356157) ≤ 1 ∧
      1 ≤ v376252 D (of g *ᵥ D.y₀) * (1 + w290045 D g) ^ w789071 D w356157 ∧ 0 ≤ w290045 D g := by
  have hy0 := w197183 D
  have hx : of g *ᵥ D.y₀ ∈ D.X := (w124238 D hg).2 D.y₀ hy0
  have hr := w110745 D (w447102 D hx)
  refine ⟨?_, ?_, ?_, w227825 D D.mem _⟩
  · rw [← hr]; exact w555970 D w356157 hx hy0
  · rw [← hr]; exact w599801 D w356157 hx hy0
  · rw [← hr]; exact w048452 D w356157 hx hy0

theorem w752255 {ν : Measure (w523590 D.n)} (hH : v880193 D ν) (w356157 : w342394 D) {A A₁ : ℝ} (hA : 0 < A) (hA₁ : 0 < A₁)
    {P : ℕ} (w846333 : ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | w290045 D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | w290045 D g ≤ 1 / k})
    (w036682 : ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
      (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (w789071 D w356157 * k)) ^ (k / 2))
    {k : ℕ} (hk : 4 * (P + 1) + 2 ≤ k) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ g in {g | R ≤ k * w290045 D g}, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      2 * ENNReal.ofReal (A * A₁ / R) * ν {g | w290045 D g ≤ 1 / k} := by
  set c := w789071 D w356157
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast w934597 D w356157
  have w578897 : 1 ≤ k := by omega
  have w942730 : (1 : ℝ) ≤ k := by exact_mod_cast w578897
  have w532320 : (0 : ℝ) < k := by linarith
  set ρ := R / k with hρ
  have w401770 : 0 < ρ := by positivity
  have hqm : Measurable (w290045 D) := (w266597 D).measurable
  set S : ℕ → Set (w523590 D.n) := fun j => {g | ρ * 2 ^ j ≤ w290045 D g ∧ w290045 D g ≤ ρ * 2 ^ (j + 1)}
  set m := ν {g | w290045 D g ≤ 1 / k}
  have hsub : {g : w523590 D.n | R ≤ k * w290045 D g} ⊆ ⋃ j, S j := by
    intro g hg
    have w192077 : ρ ≤ w290045 D g := by
      rw [hρ, div_le_iff₀ w532320, mul_comm]; exact hg
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (w290045 D g / ρ) (by norm_num : (1 : ℝ) < 2)
    have hex : ∃ j, w290045 D g ≤ ρ * 2 ^ (j + 1) := by
      refine ⟨n, ?_⟩
      rw [div_lt_iff₀ w401770] at hn
      have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    classical
    refine Set.mem_iUnion.2 ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero, mul_one]; exact w192077
    · have h := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [e] at h
      exact (not_le.1 h).le
  have hG := w928109 D hH
  have w220495 : ∀ j, ∫⁻ g in S j, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
    intro j
    set X := R * 2 ^ j with hX
    have hX1 : 1 ≤ X := by
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have w966046 : 0 < X := by linarith
    set F := ((1 + ρ * 2 ^ j / c) ^ (k / 2))⁻¹ with hF
    have w826622 : 1 + ρ * 2 ^ j / c = 1 + X / (c * k) := by rw [hρ, hX]; field_simp
    have hbase : 0 < 1 + ρ * 2 ^ j / c := by positivity
    have w898539 : MeasurableSet (S j) :=
      (measurableSet_le measurable_const hqm).inter (measurableSet_le hqm measurable_const)
    have hae : ∀ᵐ g ∂(ν.restrict (S j)), ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ≤ ENNReal.ofReal F := by
      filter_upwards [ae_restrict_mem w898539, ae_restrict_of_ae hG] with g w044020 w839725
      obtain ⟨h0, h1, -, w190203⟩ := w800918 D w356157 w839725
      refine ENNReal.ofReal_le_ofReal ?_
      have w094685 : 1 ≤ 1 + w290045 D g / c := le_add_of_nonneg_right (by positivity)
      have w399561 : v376252 D (of g *ᵥ D.y₀) ≤ 1 := by nlinarith
      have hgi : v376252 D (of g *ᵥ D.y₀) ≤ (1 + w290045 D g / c)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by linarith)]; exact h1
      calc √(v376252 D (of g *ᵥ D.y₀) ^ k) ≤ v376252 D (of g *ᵥ D.y₀) ^ (k / 2) := w803732 h0.le w399561 k
        _ ≤ ((1 + w290045 D g / c)⁻¹) ^ (k / 2) := by gcongr
        _ = ((1 + w290045 D g / c) ^ (k / 2))⁻¹ := inv_pow _ _
        _ ≤ F := by
          rw [hF]
          apply inv_anti₀ (by positivity)
          gcongr
          exact w044020.1
    calc ∫⁻ g in S j, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν
        ≤ ∫⁻ _ in S j, ENNReal.ofReal F ∂ν := lintegral_mono_ae hae
      _ = ENNReal.ofReal F * ν (S j) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal F * ν {g | w290045 D g ≤ ρ * 2 ^ (j + 1)} := by
          gcongr; exact fun g hg => hg.2
      _ ≤ ENNReal.ofReal F * (ENNReal.ofReal (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P) * m) := by
          gcongr; exact w846333 k w578897 _ (by positivity)
      _ = ENNReal.ofReal (F * (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P)) * m := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
          gcongr ENNReal.ofReal ?_ * m
          have w057751 : k * (ρ * 2 ^ (j + 1)) = 2 * X := by rw [hρ, hX, pow_succ]; field_simp
          rw [w057751]
          have hk' := w036682 k hk X hX1
          have hpos : 0 < (1 + X / (c * k)) ^ (k / 2) := by positivity
          calc F * (A * (1 + 2 * X) ^ P) ≤ F * (A * (A₁ / X * (1 + X / (c * k)) ^ (k / 2))) := by
                gcongr
            _ = A * A₁ / X := by
                rw [hF, w826622]; field_simp
            _ = A * A₁ / R * (2⁻¹) ^ j := by rw [hX, inv_pow]; field_simp
  have w969259 : ∑' j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = 2 * ENNReal.ofReal (A * A₁ / R) := by
    have e : ∀ j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = ENNReal.ofReal (A * A₁ / R) * (2⁻¹) ^ j := by
      intro j
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    simp only [e]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]
  calc ∫⁻ g in {g | R ≤ k * w290045 D g}, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν
      ≤ ∫⁻ g in ⋃ j, S j, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_mono_set hsub
    _ ≤ ∑' j, ∫⁻ g in S j, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := ENNReal.tsum_le_tsum w220495
    _ = 2 * ENNReal.ofReal (A * A₁ / R) * m := by rw [ENNReal.tsum_mul_right, w969259]
end

theorem v569334 (w205450 : w738794) (w282145 : v508713) (w700616 : w879153) : w399838.w059462.w220639 := by
  intro D ν R₀ hH ⟨w575353, r1, c₀, r2, _, _, c1, c2⟩ k hk'
  obtain ⟨w356157, w080042⟩ : ∃ h : w342394 D, w789071 D h ≤ R₀ := ⟨⟨c₀, c1, (c2 D le_rfl).1⟩, r2⟩
  obtain ⟨A, hA, P, ⟨eA, w188036⟩, w846333⟩ := w467960 D hH w205450 w282145 w356157 w700616
  obtain ⟨A₁, hA₁, w535452, w036682⟩ := w615137 (w789071 D w356157) P (w934597 D w356157)
  obtain ⟨w747348, w583709⟩ := v558972 w575353 r1 w080042 w188036 eA w535452
  have hk : 4 * (P + 1) + 2 ≤ k := by exact_mod_cast w583709.trans hk'
  clear eA w188036 w535452 w583709 hk'
  generalize w399838.w059462.X 2 (R₀ : ℝ) = Y at w747348 ⊢
  set c := w789071 D w356157 with w839225
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast w934597 D w356157
  set E := Real.exp c with hE
  have w076856 : 0 < E := Real.exp_pos _
  dsimp only
  have w578897 : 1 ≤ k := by omega
  have w942730 : (1 : ℝ) ≤ k := by exact_mod_cast w578897
  have w532320 : (0 : ℝ) < k := by linarith
  set m := ν {g | w290045 D g ≤ 1 / k} with w358442
  have hm : 0 < m ∧ m < ⊤ := hH.2.2 (1 / k) (by positivity)
  have hG := w928109 D hH
  have hqm : Measurable (w290045 D) := (w266597 D).measurable
  have hcont : Continuous fun g : w523590 D.n => of g *ᵥ D.y₀ :=
    (continuous_id (X := w523590 D.n)).matrix_mulVec continuous_const
  have hgm : Measurable fun g : w523590 D.n => v376252 D (of g *ᵥ D.y₀) := (w644974 D).comp hcont.measurable
  have w554065 : Measurable fun g : w523590 D.n => v376252 D (of g *ᵥ D.y₀) ^ k := hgm.pow_const k
  have w387345 : Measurable fun g : w523590 D.n => √(v376252 D (of g *ᵥ D.y₀) ^ k) := w554065.sqrt
  have w789554 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / k)) ^ k := by
          gcongr; linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; field_simp
  have w167635 : ∀ᵐ g ∂ν, 0 ≤ v376252 D (of g *ᵥ D.y₀) ^ k ∧
      v376252 D (of g *ᵥ D.y₀) ^ k ≤ √(v376252 D (of g *ᵥ D.y₀) ^ k) ∧ √(v376252 D (of g *ᵥ D.y₀) ^ k) ≤ 1 ∧
        (w290045 D g ≤ 1 / k → E⁻¹ ≤ v376252 D (of g *ᵥ D.y₀) ^ k) := by
    filter_upwards [hG] with g hg
    obtain ⟨h0, h1, h2, w190203⟩ := w800918 D w356157 hg
    set a := v376252 D (of g *ᵥ D.y₀)
    have w350689 : a ≤ 1 := by
      have : 1 ≤ 1 + w290045 D g / c := le_add_of_nonneg_right (by positivity)
      nlinarith
    have hak : a ^ k ≤ 1 := pow_le_one₀ h0.le w350689
    have w869008 : 0 ≤ a ^ k := by positivity
    refine ⟨w869008, ?_, ?_, ?_⟩
    · calc a ^ k = √((a ^ k) ^ 2) := (Real.sqrt_sq w869008).symm
        _ ≤ √(a ^ k) := Real.sqrt_le_sqrt (by nlinarith)
    · calc √(a ^ k) ≤ √1 := Real.sqrt_le_sqrt hak
        _ = 1 := Real.sqrt_one
    · intro hq
      have hb : ((1 + w290045 D g) ^ c)⁻¹ ≤ a := by
        rw [inv_le_comm₀ (by positivity) h0, ← one_div, div_le_iff₀ h0]; linarith [mul_comm a ((1 + w290045 D g) ^ c)]
      have hb2 : ((1 + w290045 D g) ^ c) ^ k ≤ E := by
        calc ((1 + w290045 D g) ^ c) ^ k ≤ ((1 + 1 / (k : ℝ)) ^ c) ^ k := by gcongr
          _ = ((1 + 1 / (k : ℝ)) ^ k) ^ c := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (Real.exp 1) ^ c := by gcongr
          _ = E := by rw [hE, ← Real.exp_nat_mul, mul_one]
      calc E⁻¹ ≤ (((1 + w290045 D g) ^ c) ^ k)⁻¹ := inv_anti₀ (by positivity) hb2
        _ = (((1 + w290045 D g) ^ c)⁻¹) ^ k := (inv_pow _ _).symm
        _ ≤ a ^ k := by gcongr
  have hS : MeasurableSet {g : w523590 D.n | 1 ≤ k * w290045 D g} :=
    measurableSet_le measurable_const (measurable_const.mul hqm)
  have w536209 : MeasurableSet {g : w523590 D.n | w290045 D g ≤ 1 / k} := measurableSet_le hqm measurable_const
  have w280896 := w752255 D hH w356157 hA hA₁ w846333 w036682 hk (le_refl (1 : ℝ))
  have hIs : ∫⁻ g, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
    rw [← lintegral_add_compl _ hS]
    have w359813 : ∫⁻ g in {g : w523590 D.n | 1 ≤ k * w290045 D g}ᶜ, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ m := by
      calc _ ≤ ∫⁻ _ in {g : w523590 D.n | 1 ≤ k * w290045 D g}ᶜ, 1 ∂ν :=
            lintegral_mono_ae (ae_restrict_of_ae (w167635.mono fun g h => ENNReal.ofReal_le_one.2 h.2.2.1))
        _ = ν {g : w523590 D.n | 1 ≤ k * w290045 D g}ᶜ := by rw [setLIntegral_const, one_mul]
        _ ≤ m := by
          refine measure_mono fun g hg => ?_
          have h : k * w290045 D g < 1 := not_le.1 hg
          show w290045 D g ≤ 1 / k
          rw [le_div_iff₀ w532320]; linarith [mul_comm (w290045 D g) (k : ℝ)]
    calc _ ≤ 2 * ENNReal.ofReal (A * A₁ / 1) * m + m := add_le_add w280896 w359813
      _ = ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
        have e : ENNReal.ofReal (1 + 2 * (A * A₁)) = 1 + 2 * ENNReal.ofReal (A * A₁) := by
          rw [ENNReal.ofReal_add zero_le_one (mul_nonneg zero_le_two (mul_pos hA hA₁).le), ENNReal.ofReal_one,
            ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        rw [div_one, e]
        ring
  have w767968 : ∫⁻ g, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν < ⊤ :=
    hIs.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2)
  have hint : Integrable (fun g : w523590 D.n => √(v376252 D (of g *ᵥ D.y₀) ^ k)) ν :=
    ⟨w387345.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun g => Real.sqrt_nonneg _)).2 w767968⟩
  have w094659 : ∫⁻ g, ENNReal.ofReal (v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ∫⁻ g, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν :=
    lintegral_mono_ae (w167635.mono fun g h => ENNReal.ofReal_le_ofReal h.2.1)
  have w281944 : ENNReal.ofReal E⁻¹ * m ≤ ∫⁻ g, ENNReal.ofReal (v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν := by
    calc ENNReal.ofReal E⁻¹ * m = ∫⁻ _ in {g : w523590 D.n | w290045 D g ≤ 1 / k}, ENNReal.ofReal E⁻¹ ∂ν :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ g in {g : w523590 D.n | w290045 D g ≤ 1 / k}, ENNReal.ofReal (v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem w536209, ae_restrict_of_ae w167635] with g hg h
          exact ENNReal.ofReal_le_ofReal (h.2.2.2 hg)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hW : ∫ g, v376252 D (of g *ᵥ D.y₀) ^ k ∂ν = (∫⁻ g, ENNReal.ofReal (v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (w167635.mono fun g h => h.1) w554065.aestronglyMeasurable
  have w641307 : ∫ g, √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν = (∫⁻ g, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) w387345.aestronglyMeasurable
  have w636861 := w094659.trans_lt w767968
  have w670618 : 0 < m.toReal := ENNReal.toReal_pos hm.1.ne' hm.2.ne
  have w212454 : E⁻¹ * m.toReal ≤ ∫ g, v376252 D (of g *ᵥ D.y₀) ^ k ∂ν := by
    rw [hW]
    have := ENNReal.toReal_mono w636861.ne w281944
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  refine ⟨hint, lt_of_lt_of_le (by positivity) w212454, ?_, ?_⟩
  · rw [w641307]
    have h1 := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2).ne hIs
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    calc _ ≤ (1 + 2 * (A * A₁)) * m.toReal := h1
      _ = (1 + 2 * (A * A₁)) * E * (E⁻¹ * m.toReal) := by field_simp
      _ ≤ (1 + 2 * (A * A₁)) * E * ∫ g, v376252 D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right w747348 (le_trans (by positivity) w212454)
  · intro R hR1
    have w221876 : 0 < R := by linarith
    obtain ⟨ε, w936624⟩ : ∃ ε, ε = Y / R := ⟨_, rfl⟩
    have hε : 0 < ε := w936624 ▸ div_pos (lt_of_lt_of_le (by positivity) w747348) w221876
    rw [← w936624]
    have ht := w752255 D hH w356157 hA hA₁ w846333 w036682 hk hR1
    have hT : MeasurableSet {g : w523590 D.n | R ≤ k * w290045 D g} :=
      measurableSet_le measurable_const (measurable_const.mul hqm)
    have w706548 : ∫ g in {g : w523590 D.n | R ≤ k * w290045 D g}, √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν =
        (∫⁻ g in {g : w523590 D.n | R ≤ k * w290045 D g}, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) w387345.aestronglyMeasurable
    show ∫ g in {g : w523590 D.n | R ≤ k * w290045 D g}, √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ε * ∫ g, v376252 D (of g *ᵥ D.y₀) ^ k ∂ν
    rw [w706548]
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top) hm.2).ne ht
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at h1
    have w066149 : 2 * (A * A₁ / R) ≤ ε * E⁻¹ := by
      rw [le_mul_inv_iff₀ w076856, w936624, ← mul_div_assoc, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) w221876.le
    calc _ ≤ 2 * (A * A₁ / R) * m.toReal := h1
      _ ≤ ε * E⁻¹ * m.toReal := by gcongr
      _ = ε * (E⁻¹ * m.toReal) := by ring
      _ ≤ ε * ∫ g, v376252 D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr

end w581521.w926680.w623941

module
public import P.M44372
public import P.M45469
public import P.M50202
public import P.M70160
public import P.M42149
public import P.M45982
public import P.M76776
public import P.M60725
public import P.M03771
public import P.M72014
public import P.M96030
public import P.M13029
public import P.M05796
public import P.M42796
public import P.M77931
public import P.M52649
public import P.M82276
public import P.M75943
public import P.M17391
public import P.M75330
public import P.M03058

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field w883580.v088177 w883580.w548397

section w116301
variable {κ : ℕ} {ω : v052466} {g : w566519} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA w563421 : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
private theorem w920902 (w907243 : w264242 κ ω g Lp m h k Y ℓ S G wd)
    (hT : w760944 g Lp m (2 ^ h) k wd r iA w563421) (hE : w878463 g Lp m h ℓ wd iA w563421)
    (w105730 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (P : Nat.Primes) :
    ∑ x : σ, Cone.w521941 (P : ℕ) (2 * m)
        (w085832 m (2 ^ h) k wd (r (w105730 x).1) (w794037 g Lp m ℓ wd)
          (w347701 hT (w105730 x).1 (w105730 x).2 (w105730 x).1.isLt) (w105730 x).1 (w105730 x).2)
        ((w347701 hT (w105730 x).1 (w105730 x).2 (w105730 x).1.isLt).w114037 (iA (w105730 x).1)) ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have key : ∀ x : σ, Cone.w521941 (P : ℕ) (2 * m)
        (w085832 m (2 ^ h) k wd (r (w105730 x).1) (w794037 g Lp m ℓ wd)
          (w347701 hT (w105730 x).1 (w105730 x).2 (w105730 x).1.isLt) (w105730 x).1 (w105730 x).2)
        ((w347701 hT (w105730 x).1 (w105730 x).2 (w105730 x).1.isLt).w114037 (iA (w105730 x).1)) ≤
      ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((w085832 m (2 ^ h) k wd (r (w105730 x).1) (w794037 g Lp m ℓ wd)
            (w347701 hT (w105730 x).1 (w105730 x).2 (w105730 x).1.isLt) (w105730 x).1 (w105730 x).2 d μ : ℝ) -
            ((w347701 hT (w105730 x).1 (w105730 x).2 (w105730 x).1.isLt).w114037 (iA (w105730 x).1) d μ : ℝ)) ^ 2 / μ := by
    intro x
    set α := (w105730 x).1
    set a := (w105730 x).2
    set t := w347701 hT α a α.isLt
    have hst := w751088 (ℓ := ℓ) hT α a
    refine w455941 (P : ℕ) (2 * m) (lo := g.β)
      (hi := max (2 * ((m : ℝ) ^ 2 * wd)) (g.β * Real.exp (iA α * g.η))) (C := (iA α : ℝ) + 1)
      g.w751549 hst.1 ?_ ?_ ?_
    · intro d
      unfold v298554.w114037
      refine Finset.measurable_sum _ fun i _ => ?_
      split_ifs
      · exact measurable_one.indicator measurableSet_Ioc
      · exact measurable_const
    · intro d μ
      constructor
      · have := w025204 m (2 ^ h) k wd (r α) (w794037 g Lp m ℓ wd) t α a d μ
        have h1 : ((w085832 m (2 ^ h) k wd (r α) (w794037 g Lp m ℓ wd) t α a d μ : ℝ)) ≤ 1 := by
          exact_mod_cast this
        have : (0 : ℝ) ≤ iA α := Nat.cast_nonneg _
        linarith
      · unfold v298554.w114037
        push_cast
        calc (∑ i ∈ Finset.range (iA α), ((if d < t.w721853 i then (g.w158275 i).indicator 1 μ else 0 : ℝ≥0) : ℝ))
            ≤ ∑ i ∈ Finset.range (iA α), (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              split_ifs
              · by_cases hμ : μ ∈ g.w158275 i
                · simp [Set.indicator_of_mem hμ]
                · simp [Set.indicator_of_notMem hμ]
              · simp
          _ = iA α := by simp
          _ ≤ iA α + 1 := by linarith
    · intro d μ w713276
      rcases w713276 with w713276 | w713276
      · have hb : ¬ (μ ≤ g.β ∨ 2 * ((m : ℝ) ^ 2 * wd) < μ) := fun hμ =>
          w713276 (w433605 w907243 hT hE α a d hμ)
        push Not at hb
        exact ⟨hb.1.le, le_max_of_le_left hb.2⟩
      · unfold v298554.w114037 at w713276
        obtain ⟨i, hi, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero w713276
        have hi' : i < iA α := Finset.mem_range.mp hi
        split_ifs at hne' with hd
        · have hμ : μ ∈ g.w158275 i := by
            by_contra hμ
            exact hne' (Set.indicator_of_notMem hμ _)
          obtain ⟨h1, h2⟩ := hμ
          have e1 : g.β ≤ g.β * Real.exp (i * g.η) := by
            have : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity [g.w890138.le])
            nlinarith [g.w751549]
          have e2 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (iA α * g.η) := by
            have : ((i : ℝ) + 1) ≤ iA α := by exact_mod_cast hi'
            gcongr
            · exact g.w751549.le
            · exact g.w890138.le
          exact ⟨(e1.trans h1.le), le_max_of_le_right (h2.trans e2)⟩
        · exact absurd rfl hne'
  calc _ ≤ ∑ x : σ, ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((w085832 m (2 ^ h) k wd (r (w105730 x).1) (w794037 g Lp m ℓ wd)
            (w347701 hT (w105730 x).1 (w105730 x).2 (w105730 x).1.isLt) (w105730 x).1 (w105730 x).2 d μ : ℝ) -
            ((w347701 hT (w105730 x).1 (w105730 x).2 (w105730 x).1.isLt).w114037 (iA (w105730 x).1) d μ : ℝ)) ^ 2 / μ :=
        Finset.sum_le_sum fun x _ => key x
    _ = ∑ y : Fin (2 ^ h) × Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((w085832 m (2 ^ h) k wd (r y.1) (w794037 g Lp m ℓ wd)
            (w347701 hT y.1 y.2 y.1.isLt) y.1 y.2 d μ : ℝ) -
            ((w347701 hT y.1 y.2 y.1.isLt).w114037 (iA y.1) d μ : ℝ)) ^ 2 / μ :=
        Fintype.sum_equiv w105730 _ _ fun x => rfl
    _ = _ := Fintype.sum_prod_type _
    _ ≤ _ := w327157 w907243 hT hE

private theorem w593179 (hT : w760944 g Lp m (2 ^ h) k wd r iA w563421) (α a : Fin (2 ^ h)) :
    w849085 (2 * m) (fun i μ => (v117186 (2 ^ h) a (w698318 m k wd (r α) μ i / w039292 (w592532 m))).toNNReal) ∧
      ∀ i μ, ((v117186 (2 ^ h) a (w698318 m k wd (r α) μ i / w039292 (w592532 m))).toNNReal : ℝ) ≤ 1 := by
  exact ⟨w883580.w548397.w554089 hT α a, fun i μ => by exact_mod_cast w883580.w548397.w195650 _ _ _⟩

private theorem w090350 (hm : 1 ≤ m) (α : ℕ) :
    w849085 (2 * m) (w710744 fun ν => (v117186 (2 ^ h) α (w794037 g Lp m ℓ wd ν)).toNNReal) ∧
      ∀ i μ, (w710744 (fun ν => (v117186 (2 ^ h) α (w794037 g Lp m ℓ wd ν)).toNNReal) i μ : ℝ) ≤ 1 := by
  exact ⟨w883580.w548397.w837991 (by omega) (w883580.w548397.w455611 g Lp m (2 ^ h) α ℓ wd)
    (fun μ => w883580.w548397.w195650 _ _ _),
    fun i μ => w883580.w548397.w652929 (fun μ => w883580.w548397.w195650 _ _ _) i μ⟩

private theorem w580823 (hT : w760944 g Lp m (2 ^ h) k wd r iA w563421) (α a : Fin (2 ^ h)) :
    w849085 (2 * m) ((w347701 hT α a α.isLt).w114037 Lp) ∧
      ∀ i μ, (((w347701 hT α a α.isLt).w114037 Lp i μ : ℝ≥0) : ℝ) ≤ 1 := by
  exact ⟨w883580.w548397.w511936 hT α a, fun i μ => by exact_mod_cast w883580.w548397.w803384 _ _ _ _⟩

end w116301

theorem w894937 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hL : w222413 L) (hP : w932320 L) (hR : w127755 L) : ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : w178017 L) (ω : v052466) (β : L ≃ₐ[ℚ] L) (g : w566519) (Lp m h k Y : ℕ) (ℓ S G wd : ℝ) (sc : w816080)
      (iA w563421 : ℕ → ℕ) (r : ℕ → ℝ) (hT : w760944 g Lp m (2 ^ h) k wd r iA w563421)
      {σ : Type} [Fintype σ] [DecidableEq σ] (w105730 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (q : ℕ) [NeZero q],
      w.w911064 κ ω g Lp m h k Y ℓ S G wd → w878463 g Lp m h ℓ wd iA w563421 →
      sc.ω = ω → sc.n = 2 * m → sc.lo = Y → sc.Y ≤ 4 * Y → S ^ 3 ≤ sc.T → sc.τ ≤ v918804 S → sc.e ≤ ((m : ℝ) ^ 30)⁻¹ →
      w755899 κ ω m ℓ S wd (2 * m) q →
      ∀ J : ∀ x, w.w514595 sc β q
          ((w347701 hT (w105730 x).1 (w105730 x).2 (w105730 x).1.isLt).w114037 (iA (w105730 x).1)),
        w.w839363 J (S ^ 3) (Fintype.card σ * m * (m * wd) * (200 * ℓ) ^ (κ + 3)) ((m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨κ₁, hκ₁, H₁⟩ := w883580.Field.v690086.w190454 L hR
  obtain ⟨κ₂, hκ₂, H₂⟩ := w883580.Field.v690086.w679706 L hL
  obtain ⟨κ₃, w488986, H₃⟩ := w883580.Field.v690086.w356502 L hP
  refine ⟨max κ₁ (max κ₂ κ₃), le_trans hκ₁ (le_max_left _ _), ?_⟩
  intro w ω β g Lp m h k Y ℓ S G wd sc iA w563421 r hT σ _ _ w105730 q _ w907243 hE hω hn hlo hY w578794 hτ he hq J
  have w169478 : κ₁ ≤ max κ₁ (max κ₂ κ₃) := le_max_left _ _
  have w690720 : κ₂ ≤ max κ₁ (max κ₂ κ₃) := le_trans (le_max_left _ _) (le_max_right _ _)
  have w505829 : κ₃ ≤ max κ₁ (max κ₂ κ₃) := le_trans (le_max_right _ _) (le_max_right _ _)
  set κ := max κ₁ (max κ₂ κ₃) with w493070
  subst hω
  have w572288 := w907243.1
  have hS : (100 : ℝ) ≤ S := w572288.w219248.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) w572288.m_ge
  have w848464 : (1 : ℝ) ≤ 200 * ℓ := by linarith [w572288.w378657]
  have w807260 : 0 < wd := lt_of_lt_of_le (by positivity) (w883580.w548397.w930348 w572288)
  have w671926 : (0 : ℝ) < 2 ^ h := by positivity
  have w907166 := w883580.Field.v690086.w548397.w055547 (w := w) w907243 hT w105730 hq (fun α => w883580.Field.v690086.w178017.v753664.mono'
    (H₁ w sc.ω β g Lp m h k Y q ℓ S G wd (r α) (w907243.mono hκ₁ w169478)
      ⟨by linarith [(hT.w058798 α α.isLt).1], (hT.w058798 α α.isLt).2⟩ (w883580.w548397.w323483 w572288 w169478 hq))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w848464 w169478) (by positivity)) le_rfl)
  have w800715 := w883580.Field.v690086.w548397.w853585 (w := w) w907243 hT w105730 hq (fun x => H₂ w sc.ω β g Lp m h k Y q ℓ S G wd
    (w347701 hT (w105730 x).1 (w105730 x).2 (w105730 x).1.isLt) (w907243.mono hκ₂ w690720)
    (by rw [w689377 hT]; exact w058764 hT _ (w105730 x).2.isLt) (w883580.w548397.w323483 w572288 w690720 hq))
  have hlo := w883580.Field.v690086.w548397.w091274 (w := w) w907243 hE w105730 hq w488986 w505829
    (fun j₁ j₂ h1 h2 h3 h4 h5 => H₃ w sc.ω β g Lp m h k Y q ℓ S G wd j₁ j₂ h1 h2 h3 h4 h5)
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr w105730, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have w604799 := w907243.w949667 hq w907243.v582706 σ
  have w413779 : 2 * (Fintype.card σ : ℝ) ≤ S := by
    rw [hcard]
    have h1 := w572288.w349825
    have h2 : (2 : ℝ) ^ h * 2 ^ h ≤ (2 * (m : ℝ) ^ 6) * (2 * (m : ℝ) ^ 6) := mul_le_mul h1 h1 w671926.le (by positivity)
    have h3 : (m : ℝ) ^ 13 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by omega)
    have h4 : 8 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
      have : (8 : ℝ) ≤ m := by linarith [w572288.m_ge]
      calc 8 * (m : ℝ) ^ 12 ≤ m * (m : ℝ) ^ 12 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = (m : ℝ) ^ 13 := by ring
    nlinarith [w572288.w414919]
  have w293533 : 1 ≤ m := by exact_mod_cast hm1
  obtain ⟨w297803, w808111, w527030⟩ := w883580.w548397.w002239 w572288
  obtain ⟨he₁, w567686, w634647, w681963, hfin⟩ := w883580.w548397.w412144 w572288 sc.w126749.le he
  have w875988 := w883580.Field.v690086.w178017.v753664.w308518 w907243.w219248 w604799.1 w413779 (fun P hP _ => w604799.2 P hP)
    (by
      intro i hi P _ x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact (w593179 hT (w105730 x).1 (w105730 x).2).1
      · exact (w090350 w293533 _).1
      · exact (w580823 hT (w105730 x).1 (w105730 x).2).1)
    (by
      intro P x i μ
      simp only [Pi.add_apply, NNReal.coe_add]
      linarith [(w593179 hT (w105730 x).1 (w105730 x).2).2 i μ, (w090350 (g := g) (Lp := Lp) (ℓ := ℓ) (wd := wd) (h := h) w293533
        (2 ^ h - 1 - ((w105730 x).1 : ℕ))).2 i μ, (w580823 hT (w105730 x).1 (w105730 x).2).2 i μ])
    (by rw [hcard] at *; linarith) (by positivity) (by positivity) (by positivity) he₁ he₁ (by rw [hcard]; exact w567686)
    (by rw [hcard]; linarith) w907166 hlo w800715
  rw [hcard] at w875988
  have w969127 := w883580.Field.v690086.w178017.v753664.mono' w875988 w808111 le_rfl
  have hA : 0 < 2 ^ h := Nat.two_pow_pos h
  have : Nonempty σ := ⟨w105730.symm (⟨0, hA⟩, ⟨0, hA⟩)⟩
  intro X hX
  rw [← hn] at w969127
  have hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T := by
    have h5 : 5 * S ≤ S ^ 3 := by
      have : (5 : ℝ) ≤ S ^ 2 := by nlinarith
      calc 5 * S ≤ S ^ 2 * S := mul_le_mul_of_nonneg_right this (by linarith)
        _ = S ^ 3 := by ring
    linarith
  have hST : S ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) w578794
  have hap := w883580.Field.v690086.w178017.w515271 w (sc := sc) w969127 J
    (fun P _ x => by rw [hn]; exact w751088 hT (w105730 x).1 (w105730 x).2)
    (fun P x i μ => w025204 _ _ _ _ _ _ _ _ _ _ _)
    (Real.sqrt_nonneg (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2))
    (fun P _ => by
      rw [Real.sq_sqrt (by positivity), hn]
      exact w920902 w572288 hT hE w105730 P)
    (z := 2 * m * ℓ) (fun P hP => by
      rw [hn]; push_cast
      have := w572288.w278835 P hP
      have w271595 : (0 : ℝ) ≤ 2 * m := by positivity
      calc 2 * (m : ℝ) * Real.log P ≤ 2 * m * ℓ := mul_le_mul_of_nonneg_left this w271595)
    hτ (by linarith) (le_trans w578794 sc.w935568) w527030 w681963 hN (le_trans (w883580.Field.v690086.w178017.w913560.w490487 w w907243.w219248) hST) X hX
  rw [hcard]
  refine w883580.Field.v690086.w178017.v090508.mono w hap le_rfl le_rfl ?_
  rw [Real.sq_sqrt (by positivity), hcard]
  calc Real.sqrt _ ≤ Real.sqrt ((((m : ℝ) ^ 2)⁻¹) ^ 2 * ((2 : ℝ) ^ h) ^ 2) := Real.sqrt_le_sqrt (by linarith [hfin])
    _ = ((m : ℝ) ^ 2)⁻¹ * Real.sqrt (((2 : ℝ) ^ h) ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end w883580.Field.v690086

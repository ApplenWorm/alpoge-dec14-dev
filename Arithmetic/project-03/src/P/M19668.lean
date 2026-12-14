module
public import P.M64160
public import P.M24736
public import P.M36504
public import P.M82655

@[expose] public section

noncomputable section
namespace w387988.w898504.w363232
open Finset Real NumberField
open scoped Pointwise Classical

def w772390 (c η : ℝ) : ℝ :=
  1 / (η / 210) + 4 / (η * (η / 210) * Real.log 2) + 2 * Real.log (c + 1) / ((η / 210) * Real.log 2) +
    8 / (η / 210) + (max ((32 / (η / 210)) ^ 2) 1) / Real.log 2

theorem w318771 (c η : ℝ) (hc : 0 < c) (hη : 0 < η) (w387727 : η ≤ 1) :
    0 < w772390 c η ∧ ∀ (d r : ℕ) (m : ℝ), r ≤ d → w772390 c η * (d + 1) * Real.log (2 * d + 2) ≤ m →
      Real.log 2 + r * Real.log (c * m ^ 2 + 1) + (d + 1) * Real.exp (-(η / 4 * m)) * m ≤ η / 70 * m := by
  unfold w772390
  set ε : ℝ := η / 210 with hε
  have hε0 : 0 < ε := by positivity
  have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set T : ℝ := (32 / ε) ^ 2 with w954161
  have hT : ∀ b : ℝ, T ≤ b → ‖Real.log b‖ ≤ ε / 16 * ‖id b‖ := by
    intro b hb
    have h32 : 1 ≤ 32 / ε := by rw [le_div_iff₀ hε0, hε]; linarith
    have w857782 : 1 ≤ T := by rw [w954161]; nlinarith
    have hb1 : 1 ≤ b := w857782.trans hb
    have w055743 : 0 < b := by linarith
    simp only [id, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.log_nonneg hb1), abs_of_nonneg w055743.le]
    have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr w055743
    have w463900 : Real.log b ≤ 2 * Real.sqrt b := by
      have h1 := Real.log_le_sub_one_of_pos hs
      have h2 : Real.log (Real.sqrt b) = Real.log b / 2 := Real.log_sqrt w055743.le
      linarith
    have w941848 : Real.sqrt T = 32 / ε := by rw [w954161]; exact Real.sqrt_sq (by positivity)
    have w718680 : 32 / ε ≤ Real.sqrt b := w941848 ▸ Real.sqrt_le_sqrt hb
    have w827562 : 32 ≤ ε * Real.sqrt b := by rwa [div_le_iff₀' hε0] at w718680
    have w651462 : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt w055743.le
    nlinarith
  set L : ℝ := Real.log (c + 1) with hL
  have w262360 : 0 ≤ L := Real.log_nonneg (by linarith)
  set C₀ : ℝ := 1 / ε + 4 / (η * ε * Real.log 2) + 2 * L / (ε * Real.log 2) + 8 / ε + (max T 1) / Real.log 2
    with hC₀
  have h1 : 1 / ε ≤ C₀ := by
    have : 0 ≤ 4 / (η * ε * Real.log 2) := by positivity
    have : 0 ≤ 2 * L / (ε * Real.log 2) := by positivity
    have : 0 ≤ 8 / ε := by positivity
    have : 0 ≤ (max T 1) / Real.log 2 := div_nonneg (le_max_of_le_right zero_le_one) w667311.le
    linarith
  have h2 : 4 / (η * ε * Real.log 2) ≤ C₀ := by
    have : 0 ≤ 1 / ε := by positivity
    have : 0 ≤ 2 * L / (ε * Real.log 2) := by positivity
    have : 0 ≤ 8 / ε := by positivity
    have : 0 ≤ (max T 1) / Real.log 2 := div_nonneg (le_max_of_le_right zero_le_one) w667311.le
    linarith
  have h3 : 2 * L / (ε * Real.log 2) ≤ C₀ := by
    have : 0 ≤ 1 / ε := by positivity
    have : 0 ≤ 4 / (η * ε * Real.log 2) := by positivity
    have : 0 ≤ 8 / ε := by positivity
    have : 0 ≤ (max T 1) / Real.log 2 := div_nonneg (le_max_of_le_right zero_le_one) w667311.le
    linarith
  have h4 : 8 / ε ≤ C₀ := by
    have : 0 ≤ 1 / ε := by positivity
    have : 0 ≤ 4 / (η * ε * Real.log 2) := by positivity
    have : 0 ≤ 2 * L / (ε * Real.log 2) := by positivity
    have : 0 ≤ (max T 1) / Real.log 2 := div_nonneg (le_max_of_le_right zero_le_one) w667311.le
    linarith
  have h5 : (max T 1) / Real.log 2 ≤ C₀ := by
    have : 0 ≤ 1 / ε := by positivity
    have : 0 ≤ 4 / (η * ε * Real.log 2) := by positivity
    have : 0 ≤ 2 * L / (ε * Real.log 2) := by positivity
    have : 0 ≤ 8 / ε := by positivity
    linarith
  have w819175 : 0 < C₀ := lt_of_lt_of_le (by positivity) h1
  refine ⟨w819175, fun d r m hrd hm => ?_⟩
  have hd : (r : ℝ) ≤ d := by exact_mod_cast hrd
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have w418901 : Real.log (2 * r + 2) ≤ Real.log (2 * d + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have w300296 : Real.log 2 ≤ Real.log (2 * r + 2) := Real.log_le_log (by norm_num) (by linarith)
  have w670618 : C₀ * (r + 1) * Real.log (2 * r + 2) ≤ m := by
    refine le_trans ?_ hm
    have : (r + 1 : ℝ) * Real.log (2 * r + 2) ≤ (d + 1) * Real.log (2 * d + 2) :=
      mul_le_mul (by linarith) w418901 (w667311.le.trans w300296) (by positivity)
    calc C₀ * (r + 1) * Real.log (2 * r + 2) = C₀ * ((r + 1) * Real.log (2 * r + 2)) := by ring
      _ ≤ C₀ * ((d + 1) * Real.log (2 * d + 2)) := mul_le_mul_of_nonneg_left this w819175.le
      _ = C₀ * (d + 1) * Real.log (2 * d + 2) := by ring
  have w846091 : C₀ * (d + 1) * Real.log 2 ≤ m := by
    refine le_trans ?_ hm
    have : Real.log 2 ≤ Real.log (2 * d + 2) :=
      Real.log_le_log (by norm_num) (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
    have : 0 ≤ C₀ * (d + 1) := by positivity
    exact mul_le_mul_of_nonneg_left ‹_› this
  have w579870 : (0 : ℝ) ≤ d := d.cast_nonneg
  have w618577 : C₀ * Real.log 2 ≤ m := by
    refine le_trans ?_ w846091
    have : C₀ * Real.log 2 * 1 ≤ C₀ * Real.log 2 * (d + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hm0 : 0 ≤ m := le_trans (by positivity) w618577
  have ha : Real.log 2 ≤ ε * m := by
    have : 1 / ε * Real.log 2 ≤ m := le_trans (mul_le_mul_of_nonneg_right h1 w667311.le) w618577
    have h' : Real.log 2 = ε * (1 / ε * Real.log 2) := by field_simp
    rw [h']
    exact mul_le_mul_of_nonneg_left this hε0.le
  have hb : (d + 1) * Real.exp (-(η / 4 * m)) * m ≤ ε * m := by
    refine mul_le_mul_of_nonneg_right ?_ hm0
    have hx : (d + 1) / ε ≤ η / 4 * m := by
      have : 4 / (η * ε * Real.log 2) * (d + 1) * Real.log 2 ≤ m :=
        le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) w667311.le) w846091
      have e : 4 / (η * ε * Real.log 2) * (d + 1) * Real.log 2 = 4 / η * ((d + 1) / ε) := by
        field_simp
      rw [e] at this
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ η / 4 by positivity)
      have e2 : η / 4 * (4 / η * ((d + 1) / ε)) = (d + 1) / ε := by field_simp
      linarith
    have w354342 : η / 4 * m < Real.exp (η / 4 * m) := by
      linarith [Real.add_one_le_exp (η / 4 * m)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have : d + 1 ≤ ε * (η / 4 * m) := by
      rw [div_le_iff₀ hε0] at hx; linarith
    calc (d : ℝ) + 1 ≤ ε * (η / 4 * m) := this
      _ ≤ ε * Real.exp (η / 4 * m) := mul_le_mul_of_nonneg_left w354342.le hε0.le
  have hc' : r * Real.log (c * m ^ 2 + 1) ≤ ε * m := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · simp [hr]; positivity
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    set t : ℝ := m / (r + 1) with ht
    have w701365 : (0 : ℝ) < r + 1 := by positivity
    have hmt : m = (r + 1) * t := by rw [ht]; field_simp
    have w846707 : 0 ≤ t := by positivity
    have w496925 : C₀ * Real.log (2 * r + 2) ≤ t := by
      rw [ht, le_div_iff₀ w701365]; linarith
    have w502370 : Real.log (c * m ^ 2 + 1) ≤ L + 2 * Real.log (m + 1) := by
      rw [hL, ← Real.log_rpow (by linarith) 2, ← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      rw [show ((m + 1) ^ (2 : ℝ)) = (m + 1) ^ 2 by norm_cast]
      have : 0 ≤ 2 * c * m + c + m ^ 2 + 2 * m := by positivity
      linarith
    have w496657 : Real.log (m + 1) ≤ Real.log (r + 1) + Real.log (t + 1) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      rw [hmt]
      have : 0 ≤ r * 1 := by positivity
      linarith
    have hlr : Real.log (r + 1) ≤ ε / 8 * t := by
      have e1 : Real.log (r + 1) ≤ Real.log (2 * r + 2) := Real.log_le_log (by positivity) (by linarith)
      have : 8 / ε * Real.log (2 * r + 2) ≤ t :=
        le_trans (mul_le_mul_of_nonneg_right h4 (w667311.le.trans w300296)) w496925
      have e2 : ε / 8 * (8 / ε * Real.log (2 * r + 2)) = Real.log (2 * r + 2) := by field_simp
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ ε / 8 by positivity)
      linarith
    have hlt : Real.log (t + 1) ≤ ε / 8 * t := by
      have htT : max T 1 ≤ t := by
        have : max T 1 / Real.log 2 * Real.log 2 ≤ t :=
          le_trans (mul_le_mul_of_nonneg_right h5 w667311.le)
            (le_trans (mul_le_mul_of_nonneg_left w300296 w819175.le) w496925)
        rwa [div_mul_cancel₀ _ w667311.ne'] at this
      have w857782 : T ≤ t + 1 := by linarith [le_max_left T 1]
      have w038255 : 1 ≤ t := le_trans (le_max_right T 1) htT
      have := hT (t + 1) w857782
      simp only [id, Real.norm_eq_abs] at this
      rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg (by linarith)] at this
      have : ε * 1 ≤ ε * t := mul_le_mul_of_nonneg_left w038255 hε0.le
      linarith
    have w975158 : r * L ≤ ε / 2 * m := by
      have : 2 * L / (ε * Real.log 2) * (r + 1) * Real.log 2 ≤ m := by
        refine le_trans ?_ w670618
        have := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ r + 1 by positivity)
        exact mul_le_mul this w300296 w667311.le (by positivity)
      have e : 2 * L / (ε * Real.log 2) * (r + 1) * Real.log 2 = 2 / ε * (L * (r + 1)) := by
        field_simp
      rw [e] at this
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ ε / 2 by positivity)
      have e2 : ε / 2 * (2 / ε * (L * (r + 1))) = L * (r + 1) := by field_simp
      rw [e2] at this
      linarith
    have hrm : r * (2 * Real.log (m + 1)) ≤ ε / 2 * m := by
      have : 2 * Real.log (m + 1) ≤ ε / 2 * t := by linarith
      calc r * (2 * Real.log (m + 1)) ≤ r * (ε / 2 * t) := mul_le_mul_of_nonneg_left this hr0
        _ ≤ (r + 1) * (ε / 2 * t) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 2 * m := by rw [hmt]; ring
    calc r * Real.log (c * m ^ 2 + 1) ≤ r * (L + 2 * Real.log (m + 1)) :=
          mul_le_mul_of_nonneg_left w502370 hr0
      _ ≤ ε * m := by rw [mul_add]; linarith
  have : η / 70 * m = 3 * (ε * m) := by rw [hε]; ring
  rw [this]
  linarith


open w867425 in
private theorem w405259 (hD : w020182) {K : Type} [Field K] [NumberField K] (θ : ℝ) (hθ : 0 < θ)
    (w425588 : θ < 1 / 4) (A B C : Finset K) (N : ℕ) (hAN : #A ≤ N) (hBN : #B ≤ N) (w226095 : #C ≤ N) (y : K × K) :
    #(((A ×ˢ B ×ˢ C).filter fun ω => w847675 θ A B C ω.1 ω.2.1 ω.2.2 ∧ (ω.1 * ω.2.2, ω.2.1) = y).image
      fun ω => Quotient.mk (v447657 K) ω.2.2) ≤
      (⌊50 * Real.log N ^ 2 / θ ^ 2⌋₊ + 1) ^ Fintype.card (InfinitePlace K) := by
  set s := (A ×ˢ B ×ˢ C).filter fun ω => w847675 θ A B C ω.1 ω.2.1 ω.2.2 ∧ (ω.1 * ω.2.2, ω.2.1) = y
  rcases s.eq_empty_or_nonempty with hs | ⟨w644953, w829183⟩
  · rw [hs]; simp
  obtain ⟨w894303, -, hy₀⟩ := (mem_filter.1 w829183)
  obtain ⟨ha₀, hb₀, hc₀⟩ : w644953.1 ∈ A ∧ w644953.2.1 ∈ B ∧ w644953.2.2 ∈ C := by simpa [mem_product] using w894303
  have hfin := fun w => w767118 hD θ hθ w425588 A B C N hAN hBN w226095 w ha₀ hb₀ hc₀
  let F : K → InfinitePlace K → ℤ := fun c w => ⌊Real.logb 2 (w c)⌋
  have h1 : #(s.image fun ω => Quotient.mk (v447657 K) ω.2.2) ≤ #(s.image fun ω => F ω.2.2) := by
    refine Finset.card_le_card_of_injOn (fun q => F q.out) ?_ ?_
    · intro q hq
      obtain ⟨ω, hω, rfl⟩ := mem_image.1 hq
      exact mem_image.2 ⟨ω, hω, (Quotient.mk_out (s := v447657 K) ω.2.2).symm⟩
    · intro q _ q' _ h
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      exact Quotient.sound h
  have h2 : (s.image fun ω => F ω.2.2) ⊆ Fintype.piFinset fun w => (hfin w).1.toFinset := by
    intro f hf
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hf
    obtain ⟨-, hG, hy⟩ := mem_filter.1 hω
    have e := hy.trans hy₀.symm
    have e1 : ω.1 * ω.2.2 = w644953.1 * w644953.2.2 := congrArg Prod.fst e
    have e2 : ω.2.1 = w644953.2.1 := congrArg Prod.snd e
    rw [Fintype.mem_piFinset]
    intro w
    rw [Set.Finite.mem_toFinset]
    have := hG w
    unfold w580362 at this ⊢
    rwa [e1, e2] at this
  have h3 : ∀ w, (hfin w).1.toFinset.card ≤ ⌊50 * Real.log N ^ 2 / θ ^ 2⌋₊ + 1 := by
    intro w
    rw [← Set.ncard_eq_toFinset_card _ (hfin w).1]
    exact (Nat.le_floor (hfin w).2).trans (Nat.le_succ _)
  calc #(s.image fun ω => Quotient.mk (v447657 K) ω.2.2) ≤ #(s.image fun ω => F ω.2.2) := h1
    _ ≤ #(Fintype.piFinset fun w => (hfin w).1.toFinset) := card_le_card h2
    _ = ∏ w, (hfin w).1.toFinset.card := Fintype.card_piFinset _
    _ ≤ (⌊50 * Real.log N ^ 2 / θ ^ 2⌋₊ + 1) ^ (Finset.univ : Finset (InfinitePlace K)).card :=
      Finset.prod_le_pow_card _ _ _ (fun w _ => h3 w)
    _ = (⌊50 * Real.log N ^ 2 / θ ^ 2⌋₊ + 1) ^ Fintype.card (InfinitePlace K) := by
      rw [Finset.card_univ]

theorem w441962 (s : ℕ) (η : ℝ) (w387727 : η ≤ 1) (w887682 : 1 ≤ η * s) :
    w772390 (50 / (Real.exp (-(60 * Real.log 36 / η)) / 2) ^ 2) η ≤ 10 ^ 8 * (s : ℝ) ^ 2 := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hη : 0 < η := by
    rcases lt_or_ge 0 η with h | h
    · exact h
    · nlinarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / η := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hη]; linarith
  have hus : u ≤ s := by rw [hu, div_le_iff₀ hη]; linarith
  have w667311 := Real.log_two_gt_d9
  have w209183 : 0 < Real.log 2 := by linarith
  have w277629 : Real.log 36 ≤ 35 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 36); linarith
  have w649220 : 0 ≤ Real.log 36 := Real.log_nonneg (by norm_num)
  have w930868 : Real.log 201 ≤ 200 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 201); linarith
  set a := 60 * Real.log 36 / η with ha
  have ha0 : 0 ≤ a := by positivity
  have hau : a ≤ 2100 * u := by
    have e : a = 60 * Real.log 36 * u := by rw [ha, hu]; ring
    rw [e]; nlinarith
  have w210952 : 1 ≤ Real.exp a := Real.one_le_exp ha0
  have e0 : 50 / (Real.exp (-a) / 2) ^ 2 = 200 * Real.exp a ^ 2 := by
    rw [Real.exp_neg]; field_simp; ring
  have hL : Real.log (50 / (Real.exp (-a) / 2) ^ 2 + 1) ≤ 4400 * u := by
    rw [e0]
    have h1 : Real.log (200 * Real.exp a ^ 2 + 1) ≤ Real.log (201 * Real.exp a ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have h2 : Real.log (201 * Real.exp a ^ 2) = Real.log 201 + 2 * a := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp]; push_cast; ring
    linarith
  have w262360 : 0 ≤ Real.log (50 / (Real.exp (-a) / 2) ^ 2 + 1) := Real.log_nonneg (by
    have : 0 ≤ 50 / (Real.exp (-a) / 2) ^ 2 := by positivity
    linarith)
  set L := Real.log (50 / (Real.exp (-a) / 2) ^ 2 + 1) with w842274
  unfold w772390
  rw [← w842274]
  have e1 : 1 / (η / 210) = 210 * u := by rw [hu]; field_simp
  have e2 : 4 / (η * (η / 210) * Real.log 2) = 840 * u ^ 2 / Real.log 2 := by rw [hu]; field_simp; ring
  have w694113 : 2 * L / (η / 210 * Real.log 2) = 420 * u * L / Real.log 2 := by rw [hu]; field_simp; ring
  have w033666 : 8 / (η / 210) = 1680 * u := by rw [hu]; field_simp; ring
  have w574061 : 32 / (η / 210) = 6720 * u := by rw [hu]; field_simp; ring
  rw [e1, e2, w694113, w033666, w574061]
  have hmax : max ((6720 * u) ^ 2) 1 = (6720 * u) ^ 2 := max_eq_left (by nlinarith)
  rw [hmax]
  have hnum : 840 * u ^ 2 + 420 * u * L + (6720 * u) ^ 2 ≤ 47007240 * (s : ℝ) ^ 2 := by
    have h1 : u * L ≤ s * (4400 * s) := mul_le_mul hus (hL.trans (by linarith)) w262360 hs0
    have h2 : u ^ 2 ≤ (s : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hus 2
    nlinarith
  have w157548 : (840 * u ^ 2 + 420 * u * L + (6720 * u) ^ 2) / Real.log 2 ≤ 4700724000 / 69 * (s : ℝ) ^ 2 := by
    calc (840 * u ^ 2 + 420 * u * L + (6720 * u) ^ 2) / Real.log 2 ≤ 47007240 * (s : ℝ) ^ 2 / Real.log 2 :=
          div_le_div_of_nonneg_right hnum w209183.le
      _ ≤ 47007240 * (s : ℝ) ^ 2 / (69 / 100) := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = 4700724000 / 69 * (s : ℝ) ^ 2 := by ring
  have hsum : 210 * u + 840 * u ^ 2 / Real.log 2 + 420 * u * L / Real.log 2 + 1680 * u +
      (6720 * u) ^ 2 / Real.log 2 = 1890 * u + (840 * u ^ 2 + 420 * u * L + (6720 * u) ^ 2) / Real.log 2 := by ring
  rw [hsum]
  have hss : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
  have w344415 : (0 : ℝ) ≤ (s : ℝ) ^ 2 := by positivity
  linarith

open w867425 w311452 in
theorem w008292 : w644832 := by
  intro s η w387727 w887682 K _ _ A B C N hA hB hC w707399 w819175 hAN hBN w226095 w463900 hsum
  have hD : w020182 := w353806
  have hη : 0 < η := by
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    rcases lt_or_ge 0 η with h | h
    · exact h
    · nlinarith
  set θ : ℝ := Real.exp (-(60 * Real.log 36 / η)) / 2 with w606571
  have w965683 : 0 < θ := by positivity
  have w277629 : 0 < Real.log 36 := Real.log_pos (by norm_num)
  have w036753 : θ < 1 / 4 := by
    have : Real.exp (-(60 * Real.log 36 / η)) < 1 / 2 := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
      refine Real.exp_lt_exp.2 (neg_lt_neg ?_)
      have h1 : Real.log 2 < Real.log 36 := Real.log_lt_log (by norm_num) (by norm_num)
      have h2 : Real.log 36 ≤ 60 * Real.log 36 / η := by
        rw [le_div_iff₀ hη]; nlinarith
      linarith
    rw [w606571]; linarith
  have w637558 : Real.log (1 / (2 * θ)) = 60 * Real.log 36 / η := by
    rw [w606571, show 2 * (Real.exp (-(60 * Real.log 36 / η)) / 2) = Real.exp (-(60 * Real.log 36 / η)) by ring,
      one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  obtain ⟨-, hbound⟩ := w318771 (50 / θ ^ 2) η (by positivity) hη w387727
  have w406896 : w772390 (50 / θ ^ 2) η * (Module.finrank ℚ K + 1) * Real.log (2 * Module.finrank ℚ K + 2) ≤
      Real.log N := by
    refine le_trans ?_ w463900
    have hd : (0 : ℝ) ≤ Module.finrank ℚ K + 1 := by positivity
    have hl : 0 ≤ Real.log (2 * Module.finrank ℚ K + 2) := Real.log_nonneg (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (w441962 s η w387727 w887682) hd) hl
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt (hA.card_pos.trans_le hAN)
  have w128625 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hm0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have w003476 : (36 : ℝ) ^ (15 * Real.log N / Real.log (1 / (2 * θ))) ≤ (N : ℝ) ^ (η / 4) := by
    rw [w637558, Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos w128625]
    apply le_of_eq
    congr 1
    field_simp
    ring
  set μ := w403676.v656763 (A ×ˢ B ×ˢ C) with hμ
  have w300820 := w962963 hD η θ hη w965683 w036753 A B C N hA hB hC w819175 hAN hBN w226095 hsum w003476
  set k := ⌊50 * Real.log N ^ 2 / θ ^ 2⌋₊ with hk
  set r := Fintype.card (InfinitePlace K) with hr
  have w264725 : #(μ.supp.image fun ω => Quotient.mk (v447657 K) ω.2.2) ≤ N := by
    refine le_trans ?_ w226095
    refine le_trans (card_le_card ?_) (card_image_le (s := C) (f := Quotient.mk (v447657 K)))
    intro q hq
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hq
    exact mem_image_of_mem _ (mem_product.1 (mem_product.1 hω).2).2
  have w137697 := w373142 μ (w656302 _ (hA.product (hB.product hC)))
    (fun ω => Quotient.mk (v447657 K) ω.2.2) (fun ω => (ω.1 * ω.2.2, ω.2.1))
    (fun ω => w847675 θ A B C ω.1 ω.2.1 ω.2.2) ((k + 1) ^ r) N (Nat.one_le_pow _ _ k.succ_pos)
    (fun y => by convert w405259 hD θ w965683 w036753 A B C N hAN hBN w226095 y; rfl) (by convert w264725)
  have hind := w107774 A B C hA hB hC (fun p => Quotient.mk (v447657 K) p.2)
    (fun p => p.1 * p.2)
  have hrd : r ≤ Module.finrank ℚ K := by
    rw [hr, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      ← InfinitePlace.card_add_two_mul_card_eq_rank]
    omega
  have hfin := hbound (Module.finrank ℚ K) r (Real.log N) hrd w406896
  have w578897 : ((k + 1 : ℕ) : ℝ) ≤ 50 / θ ^ 2 * Real.log N ^ 2 + 1 := by
    push_cast
    have : (k : ℝ) ≤ 50 * Real.log N ^ 2 / θ ^ 2 := Nat.floor_le (by positivity)
    rw [show 50 / θ ^ 2 * Real.log N ^ 2 = 50 * Real.log N ^ 2 / θ ^ 2 by ring]
    linarith
  have w260099 : Real.log (((k + 1) ^ r : ℕ) : ℝ) ≤ r * Real.log (50 / θ ^ 2 * Real.log N ^ 2 + 1) := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) w578897) (Nat.cast_nonneg _)
  have hP : μ.w987722 (fun ω => ¬ w847675 θ A B C ω.1 ω.2.1 ω.2.2) * Real.log N ≤
      (Module.finrank ℚ K + 1) * Real.exp (-(η / 4 * Real.log N)) * Real.log N := by
    refine mul_le_mul_of_nonneg_right (w300820.trans ?_) hm0
    rw [Real.rpow_def_of_pos w128625, show Real.log N * -(η / 4) = -(η / 4 * Real.log N) by ring]
    have : (r : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast hrd
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  calc μ.w974530 (fun ω => Quotient.mk (v447657 K) ω.2.2) (fun ω => ω.1 * ω.2.2)
      = μ.w974530 (fun ω => Quotient.mk (v447657 K) ω.2.2) (fun ω => (ω.1 * ω.2.2, ω.2.1)) := hind.symm
    _ ≤ Real.log 2 + Real.log (((k + 1) ^ r : ℕ) : ℝ) +
        μ.w987722 (fun ω => ¬ w847675 θ A B C ω.1 ω.2.1 ω.2.2) * Real.log N := w137697
    _ ≤ η / 70 * Real.log N := by linarith

end w387988.w898504.w363232

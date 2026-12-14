module

public import P.M03453
public import P.M72140
public import P.M94009
public import P.M08405
public import P.M70341
public import P.M63105
public import P.M94936
public import P.M67785
public import P.M14048
public import P.M00916
public import P.M33401
public import P.M45275
public import P.M22621
public import P.M95025
public import P.M47915
public import P.M61340
public import P.M22007
public import P.M49854
public import P.M51957

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

variable {w : w883580.w178017}

def w181874 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {w914655 : Φ × Fin (r + 1) → w189047} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e w097933 S₁ w480636 z : ℝ} {R₀ : ℕ} {Θ w683295 US zc : ℝ},
    v037641 h η β r k₀ → w648824.w841544 sc →
    ∀ s : v599355.w737879 w sc h η β r Φ q q₁ w914655 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    v477383.w142918 w097933 S₁ w480636 → Real.log q ≤ z → 1 ≤ z →
    w841399 h * w288658 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (w021946 β r + 1) + C * Real.sqrt (w021946 β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * w288658 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (w021946 β r + 1) ≤ S₁ → w288658 β r * (w021946 β r + 1) ^ 2 * D ≤ w097933 / 10 ^ 10 →
    w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc δ δ₁ o e Λ → 2 * U ≤ sc.T ^ (1 / 1000 : ℝ) →
    w648824.w974681 sc (fun x : w386538 Φ β r => (w459410 (β := β) h η w914655 x).w321324 h η)
      (w655082 h q' R₀ (v640107 (β := β) s.y)) lo (U - C * Real.log sc.T - 2 * w021946 β r)
      (δ + C * w648824.v670591 sc 7 + C * η * Real.sqrt (r * Θ) + C * Real.sqrt (w021946 β r + 1) * o + C * w480636)

theorem w744871 : w181874 := by
  obtain ⟨w151872, w042389, hI⟩ := w308052
  obtain ⟨w229224, w073579⟩ := w153456.w001717
  obtain ⟨C1, w458711, w890316⟩ := w153456.w711591
  refine ⟨w151872 + w229224 + 4000, 100 + 10 * |w042389| + 20 * C1, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ w914655 k₀ D R o ν lo U δ δ₁ S Λ e w097933 S₁ w480636 z R₀ Θ w683295 US zc
    hN hT s w985840 w097701 w181890 hqz hz hR₀ w939802 hS₁ hD w907243 hU
  unfold w648824.w974681
  intro Q _ hQq w328297 J
  rcases isEmpty_or_nonempty (w386538 Φ β r) with hE | hNe
  · refine v477383.w879698 (w406946.w724295 _ _) ?_
    rw [Fintype.card_eq_zero, Nat.cast_zero, Real.sqrt_zero, mul_zero]
  obtain ⟨x₀⟩ := hNe
  have env := w907243.env
  have w754179 : (100 : ℝ) ≤ 10 ^ 5000 :=
    le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have w879478 : (100 : ℝ) ≤ sc.T := w754179.trans hT.1
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  clear w754179
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w999021 : 4000 ≤ w151872 + w229224 + 4000 := by omega
  have w951729 := abs_nonneg w042389
  have w153639 : w042389 ≤ 100 + 10 * |w042389| + 20 * C1 := by have := le_abs_self w042389; linarith
  have w589924 : C1 ≤ 100 + 10 * |w042389| + 20 * C1 := by linarith
  have w582607 : (20 : ℝ) ≤ 100 + 10 * |w042389| + 20 * C1 := by linarith
  have hr1 : 1 ≤ r := hN.w879364
  have hrr' : r ≤ w021946 β r := by
    have hβ := hN.w751549
    have hβ' := hN.w496059
    have hle : (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ hβ]
      have h1 : (r : ℝ) * β ≤ r * (1 / 20) := mul_le_mul_of_nonneg_left hβ' (Nat.cast_nonneg r)
      have h2 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      linarith
    have := hle.trans (Nat.le_ceil _)
    unfold w021946
    exact_mod_cast this
  have w650868 : (1 : ℝ) ≤ Θ := by
    have : (1 : ℝ) ≤ w021946 β r := by exact_mod_cast (hr1.trans hrr')
    exact this.trans w907243.w776342
  have w671688 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ w650868 (by omega)).trans env.w412723
  have w123418 : (w288658 β r : ℝ) ≤ 3 * Θ := by
    unfold w288658
    push_cast
    have h1 : (w021946 β r : ℝ) ≤ Θ := w907243.w776342
    have h2 : (r : ℝ) ≤ w021946 β r := by exact_mod_cast hrr'
    linarith
  have w713937 : 3 * Θ ≤ sc.T := by
    rcases le_or_gt Θ 3 with h3 | h3
    · linarith only [h3, w879478]
    · nlinarith only [h3, w671688]
  have w653026 : (1 : ℝ) ≤ w288658 β r := by
    have : 1 ≤ w288658 β r := by unfold w288658; omega
    exact_mod_cast this
  have w138598 : (w021946 β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T := by
    have : (w021946 β r : ℝ) + 2 * r = w288658 β r := by unfold w288658; push_cast; ring
    push_cast
    linarith
  have w112154 : sc.T ^ 2 ≤ h := (pow_le_pow_right₀ w857782 (by omega)).trans env.w935568
  have w767044 : 0 < h := hN.h_pos
  have w702062 : 0 < w841399 h * w288658 β r := by unfold w841399; positivity
  have w659569 : sc.T ^ 2 ≤ w841399 h * w288658 β r := by
    unfold w841399
    nlinarith only [w112154, mul_le_mul_of_nonneg_left w653026 w767044.le, w767044]
  have w553500 : sc.T ≤ w841399 h * w288658 β r := by nlinarith only [w659569, w857782]
  have w032394 : ∀ k, 0 ≤ w648824.v670591 sc k := fun k => by unfold w648824.v670591; positivity
  have hcard : (Fintype.card (w386538 Φ β r) : ℝ) =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((w021946 β r : ℝ) + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)) (Fin (w021946 β r + 1)), Fintype.card_fin]
    push_cast
    ring
  have w886484 : (1 : ℝ) ≤ Fintype.card (w386538 Φ β r) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨x₀⟩
  have hs1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (w386538 Φ β r)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt w886484
  have hsq : Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((w021946 β r : ℝ) + 1) =
      Real.sqrt (Fintype.card (w386538 Φ β r)) := by
    rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _)]
  have w673740 : (Fintype.card (w386538 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    w907243.card_le.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
  have w416294 : 0 ≤ U := by
    have := w907243.w883062
    have : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
    linarith
  have hUT : U ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hUS : U ≤ US := by have := w907243.w211571; linarith
  have w414705 : w683295 ≤ lo := w907243.w241194
  obtain ⟨w790841, -, hxm⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨x₀, Finset.mem_univ _⟩ Q
  have w187120 : ∀ x, Q x ≤ Finset.univ.sup Q := fun x => Finset.le_sup (Finset.mem_univ x)
  have hM1 : 1 ≤ Finset.univ.sup Q := (Nat.one_le_iff_ne_zero.2 (NeZero.ne (Q x₀))).trans (w187120 x₀)
  have w199363 : Real.log (Finset.univ.sup Q : ℕ) ≤ U - 20 * Real.log sc.T - 2 * w021946 β r := by
    rw [hxm]
    have := (w328297 w790841).2
    linarith only [this, mul_nonneg (sub_nonneg.2 w582607) w154330]
  obtain ⟨Q₀, w272274, w640784, w196250, w078687, w655398, w785706, w253992, w926128⟩ :=
    w153456.w188763 w999021 hN w907243 hqz hz hM1 w199363
  have : NeZero Q₀ := ⟨w640784.ne'⟩
  have : NeZero w272274 := ⟨w196250.ne'⟩
  have w216720 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ w857782
  have w842866 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
  have w944487 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have w128111 : ∀ x, (0 : ℝ) < Q x := fun x => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q x))
  have w126296 : ∀ x, (Q x : ℝ) * sc.T ^ 4 ≤ Q₀ := fun x =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast w187120 x) (by positivity)).trans w078687
  have w826017 : ∀ x, (q' : ℝ) * sc.T ^ 4 ≤ Q x := fun x =>
    (mul_le_mul_of_nonneg_left w842866 w944487.le).trans (hQq x)
  have w001924 : ∀ x, (Q x : ℝ) ≤ Q₀ := fun x => by nlinarith only [w126296 x, w128111 x, w216720]
  have w074588 : (q' : ℝ) * sc.T ^ 4 ≤ Q₀ := (w826017 x₀).trans (w001924 x₀)
  have hfac : (1 : ℝ) ≤ 4 ^ w021946 β r * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 := by
    have h4 : (1 : ℝ) ≤ 4 ^ w021946 β r := one_le_pow₀ (by norm_num)
    have hr : (1 : ℝ) ≤ (w021946 β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (w021946 β r) : (0 : ℝ) ≤ _)]
    have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
    have w405886 : (1 : ℝ) ≤ 4 ^ w021946 β r * ((w021946 β r : ℝ) + 1) := one_le_mul_of_one_le_of_one_le h4 hr
    exact one_le_mul_of_one_le_of_one_le w405886 w957931
  have w359129 : (0 : ℝ) < Q₀ := by exact_mod_cast w640784
  have w896698 : (Q₀ : ℝ) ≤ w272274 := by nlinarith only [w785706, hfac, w359129]
  have w938919 : lo ≤ Real.log Q₀ := (w328297 x₀).1.trans (Real.log_le_log (w128111 x₀) (w001924 x₀))
  have w522455 : Real.log Q₀ ≤ Real.log w272274 := Real.log_le_log w359129 w896698
  have w941798 : lo ≤ Real.log w272274 := w938919.trans w522455
  have w937566 : 0 ≤ Real.log Q₀ := Real.log_nonneg (by exact_mod_cast w640784)
  have w173574 : 0 ≤ Real.log w272274 := w937566.trans w522455
  have w728137 : ∀ N : ℕ, Real.log (∏ _x : w386538 Φ β r, (N : ℝ)) =
      Fintype.card (w386538 Φ β r) * Real.log N := by
    intro N
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have w687160 : Real.log (∏ _x : w386538 Φ β r, (w272274 : ℝ)) ≤ sc.T ^ (1 / 2 : ℝ) := by
    rw [w728137]
    calc (Fintype.card (w386538 Φ β r) : ℝ) * Real.log w272274
        ≤ sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul w907243.card_le (w926128.trans hUT) w173574 (by positivity)
      _ = sc.T ^ ((1 / 100000 : ℝ) + 1 / 1000) := (Real.rpow_add w404670 _ _).symm
      _ ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w762544 : Real.log (∏ _x : w386538 Φ β r, (Q₀ : ℝ)) + Real.log (∏ _x : w386538 Φ β r, (w272274 : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [w728137, w728137]
    have h2 : Real.log Q₀ + Real.log w272274 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    calc (Fintype.card (w386538 Φ β r) : ℝ) * Real.log Q₀ + Fintype.card (w386538 Φ β r) * Real.log w272274
        = (Fintype.card (w386538 Φ β r) : ℝ) * (Real.log Q₀ + Real.log w272274) := by ring
      _ ≤ sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul w907243.card_le h2 (by linarith) (by positivity)
      _ = sc.T ^ ((1 / 100000 : ℝ) + 1 / 1000) := (Real.rpow_add w404670 _ _).symm
      _ ≤ sc.T ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w724704 : (3 : ℝ) ^ w021946 β r * ((w021946 β r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4 ≤ q := by
    refine le_trans ?_ w985840
    have w341115 : (3 : ℝ) ^ w021946 β r ≤ 4 ^ w021946 β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hr0 : (0 : ℝ) ≤ (w021946 β r : ℝ) + 1 := by positivity
    calc (3 : ℝ) ^ w021946 β r * ((w021946 β r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4
        ≤ 4 ^ w021946 β r * ((w021946 β r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w341115 hr0) w944487.le) w842866
            (by positivity) (by positivity)
      _ = 4 ^ w021946 β r * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 * q' := by ring
  have w411335 : ∀ α, (w914655 α).v364617 r k₀ (w517947 η) := fun α =>
    w406946.w568043 hr1 (w597998.w872220 hN _) (s.w575426 α) (s.w153901 α)
  let w412579 : ∀ α, w.w514595 sc w272274 ((w914655 α).w321324 h η) := fun α =>
    Classical.choice ((w907243.w746093 (w914655 α) (w411335 α)).1 w272274 (w414705.trans w941798) (w926128.trans hUS))
  let J₀ : ∀ x : w386538 Φ β r, w.w514595 sc Q₀ ((w459410 (β := β) h η w914655 x).w321324 h η) := fun x =>
    Classical.choice ((w907243.w746093 _ (w374184 hN (w411335 x.1) (Nat.lt_succ_iff.mp x.2.isLt))).1 Q₀
      (w414705.trans w938919) ((w522455.trans w926128).trans hUS))
  have w522544 : 0 ≤ δ := w907243.w832733
  have hA := s.abv (fun _ => w272274) (fun _ => w253992) (fun _ => ⟨w941798, w926128⟩) w412579
  have hW := w870916.w239069 (β := β) (mul_nonneg w522544 (Real.sqrt_nonneg _)) hA
  have w309702 := v477383.w196144 hW (w288658 β r : ℝ≥0)
  have hMod := w153456.w040294 (S := sc.T ^ (1 / 2 : ℝ)) hT w412579 w673740 (w926128.trans hUT)
    (by rw [← w728137]; exact w687160)
  have w645995 := v477383.w171939 (w288658 β r : ℝ≥0) hMod
  have w068746 : ∀ i : Fin 3, Le w961946
      (w803705 (β := β) (some (w592841 i)) Q₀ (v640107 (β := β) (w889322.v361912 fun α => (w412579 α).tow223076.tow889322)))
      (w803705 (β := β) (some (w592841 i)) q' (v640107 (β := β) s.y))
      (δ * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((w021946 β r : ℝ) + 1) +
        w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r)) +
        8 * w001460 (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) + w648824.v670591 sc 5) := by
    intro i
    have w573381 : ∀ u : ℤ, some (w592841 i) = some u → |u| ≤ 2 := by
      intro u hu
      rw [Option.some.injEq] at hu
      subst hu
      fin_cases i <;> simp [w592841]
    have hE := v173046.w338911 (Φ := Φ × Fin (r + 1)) (r := w021946 β r) (Q := fun _ => w272274)
      (q := fun _ => q) (Q' := fun _ => Q₀) (q' := fun _ => q') hT (some (w592841 i)) w573381 (2 * r : ℝ≥0)
      w138598 _ _ w309702 w645995 w687160 (fun _ => w074588) (fun _ _ => w724704) w762544 w673740
    have h2 := v477383.w196144 hE ((w288658 β r : ℝ≥0)⁻¹)
    refine v477383.w879698 h2 ?_
    rw [NNReal.coe_inv]
    have hx : (0 : ℝ) < ((w288658 β r : ℝ≥0) : ℝ) := by push_cast; linarith
    have hx1 : (1 : ℝ) ≤ ((w288658 β r : ℝ≥0) : ℝ) := by push_cast; exact w653026
    generalize ((w288658 β r : ℝ≥0) : ℝ) = X at hx hx1 ⊢
    have w822548 : X ≠ 0 := hx.ne'
    rw [mul_add, mul_add, mul_add, inv_mul_cancel_left₀ w822548, inv_mul_cancel_left₀ w822548, mul_assoc X 8,
      inv_mul_cancel_left₀ w822548]
    have : X⁻¹ * w648824.v670591 sc 5 ≤ w648824.v670591 sc 5 := by
      calc X⁻¹ * w648824.v670591 sc 5 ≤ 1 * w648824.v670591 sc 5 :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hx1) (w032394 5)
        _ = w648824.v670591 sc 5 := one_mul _
    linarith
  have w217079 : 0 < Real.toNNReal (w841399 h * w288658 β r) := Real.toNNReal_pos.mpr w702062
  have w592256 : ((Real.toNNReal (w841399 h * w288658 β r) : ℝ≥0) : ℝ) = w841399 h * w288658 β r :=
    Real.coe_toNNReal _ w702062.le
  obtain ⟨R₀', w546219⟩ : ∃ n : ℕ, n = ⌈w841399 h * w288658 β r * sc.G ^ 2⌉₊ + 2 := ⟨_, rfl⟩
  have w736210 : (0 : ℝ) ≤ sc.G ^ 2 := by positivity
  have w289454 : w841399 h * w288658 β r * sc.G ^ 2 + 2 ≤ (R₀' : ℝ) := by
    rw [w546219]
    push_cast
    linarith [Nat.le_ceil (w841399 h * w288658 β r * sc.G ^ 2)]
  have w957961 : (R₀' : ℝ) ≤ sc.G ^ 4 := by
    rw [w546219]
    push_cast
    have hc := Nat.ceil_lt_add_one (mul_nonneg w702062.le w736210)
    have w306346 : 1 ≤ h * sc.T := by nlinarith only [w112154, w857782]
    have hG : (h * sc.T) ^ 2 ≤ sc.G := (pow_le_pow_right₀ w306346 (by omega)).trans env.w919198
    have w417284 : 1 ≤ sc.G := by nlinarith only [hG, w306346]
    have w832663 : w841399 h * w288658 β r ≤ 7 / 5 * (h * sc.T) := by
      unfold w841399
      linarith only [mul_le_mul_of_nonneg_left (w123418.trans w713937) w767044.le]
    have w414016 : sc.T ≤ h * sc.T := by nlinarith only [w112154, w857782]
    have hx : 100 ≤ h * sc.T := le_trans w879478 w414016
    have hx2 : 100 * (h * sc.T) ≤ (h * sc.T) ^ 2 := by nlinarith only [hx]
    have w633919 : sc.G ≤ sc.G ^ 2 := by nlinarith only [w417284]
    have h3 : w841399 h * w288658 β r + 3 ≤ sc.G ^ 2 := by linarith only [w832663, hG, w633919, hx2, hx]
    have h4 := mul_le_mul_of_nonneg_right h3 w736210
    have w688451 : 1 ≤ sc.G ^ 2 := le_trans w417284 w633919
    linarith only [hc, h4, w688451]
  have w116903 : 0 ≤ o := w907243.w690389
  have w924795 : 0 ≤ w480636 := by
    have h1 := w181890.w458423
    have h2 : 0 < 1 / S₁ := one_div_pos.2 (lt_of_lt_of_le (by norm_num) w181890.w890057)
    linarith
  have w860668 : w648824.v670591 sc 6 ≤ w648824.v670591 sc 6 + C1 * (Real.sqrt ((w021946 β r : ℝ) + 1) * o + w480636) := by
    have : 0 ≤ C1 * (Real.sqrt ((w021946 β r : ℝ) + 1) * o + w480636) := by positivity
    linarith
  have w584191 : C1 * (Real.sqrt ((w021946 β r : ℝ) + 1) * o + w480636) ≤
      w648824.v670591 sc 6 + C1 * (Real.sqrt ((w021946 β r : ℝ) + 1) * o + w480636) := by
    linarith [w032394 6]
  have w758234 : w111917 w229224 Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 :=
    w111917.mono (by omega) (w406946.w318528 w907243)
  have w550357 : w111917 w151872 Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 :=
    w111917.mono (by omega) (w406946.w318528 w907243)
  have w213083 := w073579 hN w758234 (w926128.trans hUS) ((w522455.trans w926128).trans hUS) w412579
  have w702592 : ∀ i : Fin 3, w790130
      (w803705 (β := β) (some (w592841 i)) Q₀ (v640107 (β := β) (w889322.v361912 fun α => (w412579 α).tow223076.tow889322)))
      ((R₀' : ℝ) / ((Real.toNNReal (w841399 h * w288658 β r) : ℝ≥0) : ℝ))
      (w648824.v670591 sc 6 + C1 * (Real.sqrt ((w021946 β r : ℝ) + 1) * o + w480636)) := by
    intro i
    refine w406946.w622097 (w963775.w186290 (w213083 i) ?_) w860668
    rw [w592256, le_div_iff₀ w702062]
    linarith
  have w401770 : (0 : ℝ) ≤ w288658 β r := by positivity
  have hr0 : (0 : ℝ) ≤ (w021946 β r : ℝ) + 1 := by positivity
  have w590456 : C1 * w288658 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) *
      (w021946 β r + 1) ≤ S₁ := by
    generalize R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁ = X at hS₁ ⊢
    have hS0 : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) w181890.w890057
    rcases le_or_gt 0 X with hX | hX
    · have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w589924 w401770) hX) hr0
      linarith
    · have hp : 0 ≤ C1 * w288658 β r * (w021946 β r + 1) := by positivity
      have := mul_le_mul_of_nonneg_left hX.le hp
      linarith only [this, hS0]
  have w068575 := w890316 (q' := q') s.y hN w181890 s.rat hqz hz w590456 hD
  have w084819 : ∀ i : Fin 3, w790130 (w803705 (β := β) (some (w592841 i)) q' (v640107 (β := β) s.y))
      ((R₀ : ℝ) / ((Real.toNNReal (w841399 h * w288658 β r) : ℝ≥0) : ℝ))
      (w648824.v670591 sc 6 + C1 * (Real.sqrt ((w021946 β r : ℝ) + 1) * o + w480636)) := by
    intro i
    refine w406946.w622097 (w963775.w186290 (w502244.w325189 (w068575 i)) ?_) w584191
    rw [w592256, le_div_iff₀ w702062]
    have w220781 : 0 ≤ (100 + 10 * |w042389| + 20 * C1) * Real.sqrt ((w021946 β r : ℝ) + 1) * (o + 1) := by positivity
    generalize R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁ = X at hR₀ ⊢
    rcases le_or_gt 0 X with hX | hX
    · have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w589924 hX) hr0
      have h2 := mul_le_mul_of_nonneg_left
        (show C1 * X * (w021946 β r + 1) ≤ (100 + 10 * |w042389| + 20 * C1) * X * (w021946 β r + 1) +
          (100 + 10 * |w042389| + 20 * C1) * Real.sqrt ((w021946 β r : ℝ) + 1) * (o + 1) by linarith) w702062.le
      linarith only [h2, hR₀]
    · have hp : 0 ≤ C1 * (w021946 β r + 1) * (w841399 h * w288658 β r) := by positivity
      have h0 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hX.le hp
      linarith only [this, h0]
  have w459568 := v477383.w322387 w073045 w993558 (by norm_num) w217079 (R := R₀') (R' := R₀)
    (ξ := fun i => w803705 (β := β) (some (w592841 i)) Q₀ (v640107 (β := β) (w889322.v361912 fun α => (w412579 α).tow223076.tow889322)))
    (y := fun i => w803705 (β := β) (some (w592841 i)) q' (v640107 (β := β) s.y)) w068746 w702592 w084819
  have w433828 : sc.T ^ w042389 ≤ (Q₀ : ℝ) := by
    have h1 : sc.T ^ w042389 ≤ sc.T ^ (100 + 10 * |w042389| + 20 * C1) := Real.rpow_le_rpow_of_exponent_le w857782 w153639
    have h2 : (q' : ℝ) ≤ Q x₀ := by nlinarith only [w826017 x₀, w216720, w944487]
    linarith [w001924 x₀]
  have w993545 := hI (Q := w272274) (Q' := Q₀) (R₀ := R₀') hN w550357 s.w575426 s.w153901 s.w695988 s.w596659
    w785706 w433828 (w414705.trans w941798) (w926128.trans hUS) w655398 (by linarith) w289454 w957961 w412579 J₀
  have hL := v477383.w257263 w459568 w993545
  have hκ : w001460 (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) ≤ 2 * w648824.v670591 sc 7 := by
    have h1 := w920300.v173046.w079330.w183099 w857782
    have h2 : sc.T ^ (-(9 / 8) : ℝ) ≤ w648824.v670591 sc 7 := by
      unfold w648824.v670591
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    linarith
  have hu : 100 / ((Real.toNNReal (w841399 h * w288658 β r) : ℝ≥0) : ℝ) ≤ w648824.v670591 sc 7 := by
    rw [w592256]
    refine le_trans ?_ (w406946.w279591 w857782)
    rw [div_le_iff₀ w702062, le_inv_mul_iff₀ w404670]
    nlinarith only [w659569, w879478, w404670]
  have w573381 : (w841399 h * w288658 β r)⁻¹ ≤ w648824.v670591 sc 7 :=
    (inv_anti₀ w404670 w553500).trans (w406946.w279591 w857782)
  have w497691 : 1 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((w021946 β r : ℝ) + 1) := hsq ▸ hs1
  have key := w406946.w871798 (w042389 := w042389) w497691 w522544 (w032394 1) (w406946.w345579 w857782 (by norm_num))
    (w032394 5) (w406946.w345579 w857782 (by norm_num)) (w032394 6) (w406946.w345579 w857782 (by norm_num)) hκ hu
    (inv_nonneg.2 w702062.le) w573381 (mul_nonneg hN.w890138.le (Real.sqrt_nonneg (r * Θ)))
    (Real.sqrt_nonneg ((w021946 β r : ℝ) + 1)) w116903 w924795 w458711.le
  have hL2 := v477383.w879698 hL (le_trans (le_of_eq (by rw [← hsq]; ring)) key)
  rw [hsq] at hL2
  have hfin := w648824.w975252 hT w673740 (w655082 h q' R₀ (v640107 (β := β) s.y)) (Q₀ := fun _ => Q₀) (Q := Q)
    (fun _ => (w522455.trans w926128).trans hUT) J₀ hL2 w826017 w126296 J
  refine v477383.w879698 hfin (le_of_eq ?_)
  ring

end w920300.v468098

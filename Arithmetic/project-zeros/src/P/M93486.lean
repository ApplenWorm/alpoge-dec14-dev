module

public import P.M66266
public import P.M38649
public import P.M87104
public import P.M02481
public import P.M47732
public import P.M00699
public import P.M52460
public import P.M94009
public import P.M49100
public import P.M49566
public import P.M80905
public import P.M70508

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

set_option maxHeartbeats 800000 in
theorem w958159 (hH : w416668) : ∃ w269188 C₀ : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∀ β w050332 : ℝ, 0 < β → 0 < w050332 →
    ∃ (C : ℝ) (c : ℕ), 1 ≤ C ∧
    ∀ {B x w743383 Θ : ℝ} {w : w883580.w178017} {sc : w816080} {h η : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      [Nonempty Φ] {w914655 : Φ × Fin (r + 1) → w189047} {k₀ : ℤ} {eq eq₁ : ℕ} {E D R o ν U δ δ₁ w658058 : ℝ},
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η (Fintype.card (w386538 Φ β r)) → v037641 h η β r k₀ →
    (w021946 β r : ℝ) ≤ w743383 → 1 / β ≤ w743383 → Real.exp (-(k₀ * η)) ≤ w743383 →
    ∀ s : v599355.w737879 w sc h η β r Φ (2 ^ eq) (2 ^ eq₁) w914655 k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
    ∀ ζ : ∀ α : Φ × Fin (r + 1), w551197 w sc (2 ^ eq) ((w914655 α).w321324 h η), (∀ α, w648824.w464626 (ζ α)) →
    w623087 s.y (w889322.v361912 fun α => (ζ α).tow889322) (w658058 * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
    sc.T ^ (1 / 1000 : ℝ) / 8 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 4 → 0 ≤ R → R ≤ Θ →
    0 ≤ o → o ≤ sc.T ^ (-(13 / 20 : ℝ)) → r ≤ sc.n → (eq : ℝ) * Real.log 2 ≤ w743383 →
    0 ≤ δ → δ ≤ 1 / 100 → 0 ≤ δ₁ → δ₁ ≤ 1 / 100 → 0 ≤ w658058 → w658058 ≤ 1 →
    0 ≤ E → E ≤ (sc.n : ℝ) ^ 3 → 0 ≤ D → D ≤ h * Θ →
    D ≤ h * (∑ α, w189047.wt (w914655 α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
      w050332 * h * Fintype.card (Φ × Fin (r + 1)) * (E + sc.n ^ 2) →
    0 ≤ ν → ν ≤ Real.sqrt (w050332 * r * Fintype.card (Φ × Fin (r + 1))) →
    eq₁ ≤ eq → (eq : ℝ) - eq₁ ≤ w050332 * sc.n →
    3 * sc.n * Real.log sc.Y + (w050332 + 20) * sc.n + 4 * w021946 β r ≤ eq * Real.log 2 →
    (w658058 + Real.sqrt η) * sc.n * (eq : ℝ) ^ 2 ≤ (sc.n : ℝ) ^ 2 →
    Nonempty (v568754 w sc h η (fun p : w386538 Φ β r × Fin ⌈Θ ^ 450⌉₊ => w934859 (β := β) h η p.1)
      (fun _ => 2 ^ (eq₁ - 3 * w021946 β r - 9 * sc.n))
      (h * (∑ p : w386538 Φ β r × Fin ⌈Θ ^ 450⌉₊, w189047.wt (w934859 (β := β) h η p.1) η r 0 (w771498.w355499 η)) *
          ((eq₁ - 3 * w021946 β r - 9 * sc.n : ℕ) * Real.log 2) +
        C * h * Fintype.card (w386538 Φ β r × Fin ⌈Θ ^ 450⌉₊) * (E + sc.n ^ 2))
      (Θ ^ 2100) (Θ ^ 300 * (o + sc.T ^ (-(9 / 10 : ℝ))))
      (Real.sqrt (C * sc.n * (δ + δ₁ + Real.sqrt η)))) := by
  obtain ⟨w833587, w075270, C₁, hC₁, w469651⟩ := w662927 hH
  obtain ⟨w956120, w548483, hsplit⟩ := w134137 hH
  obtain ⟨w725936, w960490, C₃, w512983, w551031⟩ := w044656 hH
  obtain ⟨w672361, w091961, C₄, -, w890221⟩ := w253996 hH
  obtain ⟨w071796, w306777, hsup⟩ := w520694 hH
  refine ⟨w833587 + w956120 + w725936 + w672361 + w071796, w075270 + w548483 + w960490 + w091961 + w306777, fun ce hce β w050332 hβ w614353 => ?_⟩
  obtain ⟨c₁, w469651⟩ := w469651 ce (by omega)
  obtain ⟨c₂, hsplit⟩ := hsplit ce (by omega)
  obtain ⟨c₃, w551031⟩ := w551031 ce (by omega)
  obtain ⟨c₄, w890221⟩ := w890221 ce (by omega)
  obtain ⟨w319233, hsup⟩ := hsup ce (by omega)
  have hA : 0 ≤ 60 / β + 1 := by positivity
  have w647960 : 0 ≤ (6 * (60 / β + 1) + 11 + 2 * w050332) + C₁ * ((60 / β + 1) + 2) * (w050332 + 1) + 2 +
      C₃ * (1 + (C₁ + 2)) := by
    have : 0 ≤ C₁ * ((60 / β + 1) + 2) * (w050332 + 1) := by
      have : (0 : ℝ) ≤ C₁ := by linarith
      positivity
    have : 0 ≤ C₃ * (1 + (C₁ + 2)) := by nlinarith
    linarith
  refine ⟨((6 * (60 / β + 1) + 11 + 2 * w050332) + C₁ * ((60 / β + 1) + 2) * (w050332 + 1) + 2 +
      C₃ * (1 + (C₁ + 2))) + 600, c₁ + 6 * c₂ + 18 * c₃ + 700 * c₄ + w319233 + 2000000 + ⌈C₁⌉₊ + ⌈C₃⌉₊,
    by linarith, ?_⟩
  intro B x w743383 Θ w sc h η r Φ _ _ _ w914655 k₀ eq eq₁ E D R o ν U δ δ₁ w658058 hx hS hN w076686 w630171 hX s ζ hζ w752278 w721042 w315701
    w221876 w199998 w116903 ho hrn w192173 w522544 hδ w189869 hδ₁ hε0 w316566 w076856 hE hD0 w398151 hD w221587 hν w221230 hdiff hlo w277446
  set c := c₁ + 6 * c₂ + 18 * c₃ + 700 * c₄ + w319233 + 2000000 + ⌈C₁⌉₊ + ⌈C₃⌉₊ with w839225
  set w473844 := (6 * (60 / β + 1) + 11 + 2 * w050332) + C₁ * ((60 / β + 1) + 2) * (w050332 + 1) + 2 +
      C₃ * (1 + (C₁ + 2)) with w686387
  set N := ⌈Θ ^ 450⌉₊ with w902749
  set θ := (w536569 β r).toNNReal with w606571
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hS.step.ge
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w101576 : w743383 ≤ Θ := hS.w183412
  have w458178 : 0 < η := hS.w890138
  have w387727 : η ≤ 1 / 10000 := hS.step.w536597
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.w098468
  have w143865 : (0 : ℝ) ≤ sc.n := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have w483922 : (r : ℝ) ≤ sc.n := by exact_mod_cast hrn
  have ha0 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have w262360 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w831488 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have w420040 : 1 ≤ h := (one_le_pow₀ w857782).trans hS.w370779.w712866
  have w767044 : 0 ≤ h := by linarith
  have w177481 : 0 ≤ w050332 * sc.n := mul_nonneg w614353.le w143865
  have w357219 : 1 ≤ Real.log (h * sc.T) := w306123.w852859 w420040 hT
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have w621878 : (c : ℝ) ≤ sc.n := by
    calc (c : ℝ) = c * 1 := (mul_one _).symm
      _ ≤ c * Real.log (h * sc.T) := mul_le_mul_of_nonneg_left w357219 hc0
      _ ≤ sc.n := hS.w731378
  have w009678 : (2000000 : ℝ) ≤ c := by exact_mod_cast (show 2000000 ≤ c by omega)
  have w508285 : C₁ ≤ sc.n :=
    ((Nat.le_ceil C₁).trans (by exact_mod_cast (show ⌈C₁⌉₊ ≤ c by omega))).trans w621878
  have w266500 : C₃ ≤ sc.n :=
    ((Nat.le_ceil C₃).trans (by exact_mod_cast (show ⌈C₃⌉₊ ≤ c by omega))).trans w621878
  have w251034 : Θ ^ c ≤ sc.T := hS.step.pow_le
  have w295381 : Θ ^ 9 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    w822067.w103874 w650868 w251034 (by norm_num) (by push_cast; linarith)
  have w404765 : Θ ^ 460 ≤ sc.T ^ (1 / 2000 : ℝ) :=
    w822067.w103874 w650868 w251034 (by norm_num) (by push_cast; linarith)
  have w921389 : Θ ^ 228 ≤ sc.T ^ (3 / 20 : ℝ) :=
    w822067.w103874 w650868 w251034 (by norm_num) (by push_cast; linarith)
  obtain ⟨w291209, w198819⟩ := w822067.w474772 (Θ := Θ) (by linarith)
  have w462571 : ∀ a b : ℕ, a ≤ b → Θ ^ a ≤ Θ ^ b := fun a b hab => pow_le_pow_right₀ w650868 hab
  have w155282 : 2 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) w423507
  have w846707 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w404670.le _
  have w599502 : (Fintype.card (w386538 Φ β r) : ℝ) ≤ Θ := hS.step.names
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have w128625 : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have w494859 := Real.sqrt_nonneg η
  obtain ⟨hsq, w033926⟩ := w306123.w896061 w458178 w387727
  have w865852 : 0 ≤ δ + Real.sqrt η := by linarith
  have w241285 : 0 ≤ 8 * δ₁ + Real.sqrt η := by linarith
  have w656371 : 0 ≤ 2 * (δ + Real.sqrt η) + η := by linarith
  have w720419 : 0 ≤ 2 * (8 * δ₁ + Real.sqrt η) + η := by linarith
  have w179835 : 0 ≤ (sc.T)⁻¹ := inv_nonneg.mpr w404670.le
  have w055743 : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg w404670.le _
  have w485610 : 0 ≤ sc.T ^ (-(13 / 20 : ℝ)) := Real.rpow_nonneg w404670.le _
  have w782478 : w456370 ce c₁ w075270 B x w743383 Θ sc h η (Fintype.card (w386538 Φ β r)) :=
    w456370.mono hx (by omega) (by omega) le_rfl hS
  have w412647 : w456370 ce w319233 w306777 B x w743383 Θ sc h η (Fintype.card (w386538 Φ β r)) :=
    w456370.mono hx (by omega) (by omega) le_rfl hS
  have w614411 : ((2 * Fintype.card (w386538 Φ β r) : ℕ) : ℝ) ≤ Θ ^ 6 := by
    push_cast; linarith [w462571 2 6 (by norm_num)]
  have w776210 : ((2 * Fintype.card (w386538 Φ β r) : ℕ) : ℝ) ≤ Θ ^ 18 := by
    push_cast; linarith [w462571 2 18 (by norm_num)]
  have w556780 : ((Fintype.card (w386538 Φ β r × Fin N) : ℕ) : ℝ) ≤ Θ ^ 700 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast
    calc (Fintype.card (w386538 Φ β r) : ℝ) * N ≤ Θ * Θ ^ 451 := mul_le_mul w599502 w291209 w595136 w423507
      _ = Θ ^ 452 := by ring
      _ ≤ Θ ^ 700 := w462571 _ _ (by norm_num)
  have w035757 : w456370 ce c₂ w548483 B x w743383 (Θ ^ 6) sc h η (2 * Fintype.card (w386538 Φ β r)) :=
    w456370.pow hx (by norm_num) w614411 (w456370.mono (c := c) hx (by omega) (by omega) le_rfl hS)
  have w248016 : w456370 ce c₃ w960490 B x w743383 (Θ ^ 18) sc h η (2 * Fintype.card (w386538 Φ β r)) :=
    w456370.pow hx (by norm_num) w776210 (w456370.mono (c := c) hx (by omega) (by omega) le_rfl hS)
  have w703888 : w456370 ce c₄ w091961 B x w743383 (Θ ^ 700) sc h η (Fintype.card (w386538 Φ β r × Fin N)) :=
    w456370.pow hx (by norm_num) w556780 (w456370.mono (c := c) hx (by omega) (by omega) le_rfl hS)
  obtain ⟨w525757, w883629, w639430, w623420, w141456, w224210, hUt⟩ := w306123.w929607 hΘ w295381 w721042 w315701
  obtain ⟨-, hsupp⟩ := hsup (w := w) (m := r) hx w412647 hN.w721048 hX hrn hUt
  have hX1 : 1 ≤ Real.exp (-(k₀ * η)) := by
    apply Real.one_le_exp
    have : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hN.w721048
    exact neg_nonneg.mpr (mul_nonpos_iff.mpr (Or.inr ⟨this, w458178.le⟩))
  have w179243 : 0 ≤ Real.log (8 * Real.exp (-(k₀ * η))) := Real.log_nonneg (by linarith)
  have w577142 : (sc.n : ℝ) ≤ 3 * sc.n * Real.log sc.Y := by
    have : (0 : ℝ) ≤ r * Real.log (8 * Real.exp (-(k₀ * η))) := mul_nonneg hr0 w179243
    linarith
  have w041391 : (eq₁ : ℝ) ≤ eq := by exact_mod_cast w221230
  have heqL : (eq : ℝ) * Real.log 2 ≤ eq := mul_le_of_le_one_right (Nat.cast_nonneg _) w831488
  have w504513 : 20 * (sc.n : ℝ) ≤ w743383 := by linarith
  have w198201 : 20 * (sc.n : ℝ) ≤ eq := by linarith
  have w408089 : w050332 * sc.n ≤ w743383 := by linarith
  have w083233 : 4 * w021946 β r + 20 * sc.n ≤ eq₁ := by
    have : ((4 * w021946 β r + 20 * sc.n : ℕ) : ℝ) ≤ eq₁ := by push_cast; linarith
    exact_mod_cast this
  have w721107 : ((eq₁ - 3 * w021946 β r - 8 * sc.n : ℕ) : ℝ) = eq₁ - 3 * w021946 β r - 8 * sc.n := by
    have := congrArg (fun m : ℕ => (m : ℝ))
      (show eq₁ - 3 * w021946 β r - 8 * sc.n + 3 * w021946 β r + 8 * sc.n = eq₁ by omega)
    push_cast at this; linarith
  have w367528 : ((eq - 3 * w021946 β r - 2 * sc.n : ℕ) : ℝ) = eq - 3 * w021946 β r - 2 * sc.n := by
    have := congrArg (fun m : ℕ => (m : ℝ))
      (show eq - 3 * w021946 β r - 2 * sc.n + 3 * w021946 β r + 2 * sc.n = eq by omega)
    push_cast at this; linarith
  have w688883 : ((eq₁ - 3 * w021946 β r - 9 * sc.n : ℕ) : ℝ) = eq₁ - 3 * w021946 β r - 9 * sc.n := by
    have := congrArg (fun m : ℕ => (m : ℝ))
      (show eq₁ - 3 * w021946 β r - 9 * sc.n + 3 * w021946 β r + 9 * sc.n = eq₁ by omega)
    push_cast at this; linarith
  have w202296 : 3 * sc.n * Real.log sc.Y ≤ ((eq₁ - 3 * w021946 β r - 8 * sc.n : ℕ) : ℝ) * Real.log 2 := by
    rw [w721107]; exact w306123.v164742 w262360 w831488 w177481 w143865 ha0 hdiff hlo
  have w108725 : r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤
      ((eq₁ - 3 * w021946 β r - 8 * sc.n : ℕ) : ℝ) * Real.log 2 := hsupp.trans w202296
  have hmono : ∀ a b : ℕ, a ≤ b → (a : ℝ) * Real.log 2 ≤ b * Real.log 2 := fun a b hab =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hab) w262360.le
  have w766823 : r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤
      ((eq₁ - 3 * w021946 β r - 4 * sc.n : ℕ) : ℝ) * Real.log 2 := w108725.trans (hmono _ _ (by omega))
  have w608456 : 3 * sc.n * Real.log sc.Y ≤ ((eq - 3 * w021946 β r - 4 * sc.n : ℕ) : ℝ) * Real.log 2 :=
    w202296.trans (hmono _ _ (by omega))
  have w043911 : 3 * sc.n * Real.log sc.Y ≤ ((eq - 3 * w021946 β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2 :=
    w608456.trans (hmono _ _ (by omega))
  have w567478 : ((eq - 3 * w021946 β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2 ≤ w743383 := (hmono _ _ (by omega)).trans w192173
  have w606973 : ((eq - 3 * w021946 β r - 4 * sc.n : ℕ) : ℝ) * Real.log 2 ≤ w743383 := (hmono _ _ (by omega)).trans w192173
  have w186227 : C₁ * w658058 ≤ 1 / 400 := w306123.w617686 hε0 w494859 hn1 w198201 w508285 w277446
  have w460233 : 0 ≤ C₁ * w658058 + Real.sqrt η := add_nonneg (mul_nonneg (by linarith) hε0) w494859
  have hε₁ : C₁ * w658058 + Real.sqrt η ≤ 1 := by linarith
  have w734218 : 0 ≤ C₁ * w658058 + Real.sqrt η + η := by linarith
  have hε₂ : C₁ * w658058 + Real.sqrt η + η ≤ 1 / 2 := by linarith
  have hδ₂ : 2 * (δ + Real.sqrt η) + η ≤ 1 := by linarith
  have w346177 : 2 * (8 * δ₁ + Real.sqrt η) + η ≤ 1 := by linarith
  have ho' : o ≤ sc.T ^ (-(1 / 2 : ℝ)) := ho.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
  obtain ⟨ho₁, ho₂, w455777, w503016⟩ := w306123.w341186 hΘ w857782 w921389 w116903 ho (Real.sqrt_nonneg _) w198819
  obtain ⟨w878128, w666257, hΛ, he₀⟩ := w306123.w427422 hΘ w857782 w404765 w595136 w291209 (Real.sqrt_nonneg _) w198819
  have w385010 : ν ^ 2 ≤ Fintype.card (Φ × Fin (r + 1)) * (w050332 * r) := by
    have h0 : 0 ≤ w050332 * r * Fintype.card (Φ × Fin (r + 1)) :=
      mul_nonneg (mul_nonneg w614353.le hr0) (Nat.cast_nonneg _)
    have := pow_le_pow_left₀ w221587 hν 2
    rw [Real.sq_sqrt h0] at this
    linarith
  have w640605 : w050332 * r ≤ Θ := by
    have := mul_le_mul_of_nonneg_left w483922 w614353.le
    linarith
  obtain ⟨u, w916552⟩ := w469651 (e' := eq - 3 * w021946 β r - 2 * sc.n) (e₂ := eq₁ - 3 * w021946 β r - 4 * sc.n) (w007838 := w050332 * r)
    hx w782478 hN w076686 w630171 hX s w525757 w883629 w221876 w199998 hD0 w398151 w116903 ho' hrn w192173 w522544 (by linarith) w189869 (by linarith) w221587
    w385010 w640605 (by omega) (by omega) (by omega) w766823
  have w513829 := w916552 w043911 ζ hζ w658058 hε0 w316566 w752278
  have w054873 : w771498.w355499 η ≤ w517947 η :=
    Int.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) w458178.le)
  have w034648 : ∀ P : w189047, P.v364617 r 0 (w771498.w355499 η) → P.v364617 r k₀ (w517947 η) := fun P hP =>
    ⟨hP.1, hP.2.1, hP.2.2.1, fun j k hjk =>
      ⟨le_trans hN.w721048 (hP.2.2.2 j k hjk).1, lt_of_lt_of_le (hP.2.2.2 j k hjk).2 w054873⟩⟩
  have w619610 : ∀ x : w386538 Φ β r, (w459410 (β := β) h η w914655 x).v364617 r 0 (w771498.w355499 η) := w904235 hN (w615781 hN s)
  have w230104 : ∀ x : w386538 Φ β r, (w934859 (Φ := Φ) (β := β) (r := r) h η x).v364617 r 0 (w771498.w355499 η) :=
    w437411 hN
  have w753760 : ∀ x : w386538 Φ β r, (w459410 (β := β) h η w914655 x).v364617 r k₀ (w517947 η) := fun x => w034648 _ (w619610 x)
  have w214031 : ∀ x : w386538 Φ β r, (w053920 (Φ := Φ) (β := β) (r := r) h η k₀ x).v364617 r k₀ (w517947 η) := fun x =>
    w920300.v468098.w425524 hN x.1.2 (Nat.lt_succ_iff.mp x.2.isLt)
  have w926061 : ∀ x : w386538 Φ β r, (w934859 (Φ := Φ) (β := β) (r := r) h η x).v364617 r k₀ (w517947 η) := fun x =>
    w920300.v468098.w784141.w090261 hN.h_pos hN.w890138 hN.w751549 hN.w496059 hN.w879364 hN.w721048 x
  have w965683 : 0 ≤ w536569 β r := by linarith [(w265915 hN).1]
  have w191147 : (θ : ℝ) = w536569 β r := by rw [w606571]; exact Real.coe_toNNReal _ w965683
  have w449749 : (sc.T)⁻¹ ≤ (θ : ℝ) := by
    rw [w191147]
    have : (sc.T)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith [(w265915 hN).1]
  have w663229 : (θ : ℝ) ≤ 1 := by rw [w191147]; exact (w265915 hN).2
  have hS0 : 0 ≤ ∑ l, (w398373 β r l : ℝ) := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have w258006 : ∑ l, (w398373 β r l : ℝ) ≤ w021946 β r + 1 := w809944 hN
  have w784408 : C₁ ≤ Θ := by linarith
  have w767815 : (w288658 β r : ℝ) = w021946 β r + 2 * r := by simp [w288658]
  obtain ⟨w831166, w326918⟩ := w306123.w836243 (S := ∑ l, (w398373 β r l : ℝ)) (W := (Fintype.card (w386538 Φ β r) : ℝ))
    (ρ := (w288658 β r : ℝ)) (X := w050332 * r + 1) hΘ hS0 (by linarith) hD0 w398151 (by linarith) w784408 w767044
    (Nat.cast_nonneg _) w599502 (Nat.cast_nonneg _) (by linarith)
    (add_nonneg (mul_nonneg w614353.le hr0) zero_le_one) (by linarith)
  have w731726 : (∑ l, (w398373 β r l : ℝ)) * D + C₁ * h * Fintype.card (w386538 Φ β r) * w288658 β r * (w050332 * r + 1) ≤
      h * Θ ^ 6 := by linarith
  obtain ⟨w415444⟩ := hsplit (K := w459410 (β := β) h η w914655) (P' := w053920 (Φ := Φ) (β := β) (r := r) h η k₀)
    (P := w934859 (Φ := Φ) (β := β) (r := r) h η) (m := r) (e := eq - 3 * w021946 β r - 2 * sc.n)
    (ex := eq - 3 * w021946 β r - 4 * sc.n) (e₂ := eq₁ - 3 * w021946 β r - 4 * sc.n) (e₃ := eq₁ - 3 * w021946 β r - 8 * sc.n)
    (ε := C₁ * w658058 + Real.sqrt η) (U := U - 3 * Θ) (R := Θ ^ 6) θ u.u hx w035757 hN.w721048 hX hrn w753760 w214031 w926061 w449749
    w663229 (w852537 hN s) (w220506 hN) w639430 w623420 (by positivity) le_rfl w831166 w731726
    (add_nonneg (mul_nonneg w423507 w116903) w055743) ho₁ w567478 w865852 (by linarith) w241285 (by linarith) w460233 hε₁ w043911
    (by omega) (by omega) (by omega) (by omega) w108725 w513829 u.rat u.abv u.upper u.mod
  have w921168 : (Θ ^ 6) ^ 3 ≤ Θ ^ 18 := by rw [← pow_mul]
  have w027689 : (∑ l, (w398373 β r l : ℝ)) * D + C₁ * h * Fintype.card (w386538 Φ β r) * w288658 β r * (w050332 * r + 1) + h ≤
      h * Θ ^ 18 := w326918.trans (mul_le_mul_of_nonneg_left (w462571 6 18 (by norm_num)) w767044)
  have w534638 : (Θ ^ 18) ^ 25 ≤ (N : ℝ) := by rw [← pow_mul]; exact Nat.le_ceil _
  have w209487 : (22 : ℝ) ≤ Θ ^ 18 := by linarith [le_self_pow₀ w650868 (show 18 ≠ 0 by norm_num)]
  have w836543 : (sc.T)⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  obtain ⟨v, w695723, w968154, w428903, w539685⟩ := w551031 N hx w248016 w141456 w224210 (by positivity) w921168 (by linarith) w027689
    (add_nonneg (add_nonneg (mul_nonneg w423507 w116903) w055743) w055743) ho₂ hrn w567478 w656371 hδ₂ w720419 w346177 w734218 hε₂ w619610 w230104 (by norm_num) w209487 w179835 w836543
    (by omega) w608456 w534638 w878128 w415444
  set D₃ : ℝ := (N : ℝ) * ((∑ l, (w398373 β r l : ℝ)) * D + C₁ * h * Fintype.card (w386538 Φ β r) * w288658 β r *
      (w050332 * r + 1) + h - h * (∑ α, w189047.wt (w391350 θ (w459410 (β := β) h η w914655) α) η r 0 (w771498.w355499 η)) *
      ((eq - 3 * w021946 β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) +
      C₃ * h * Fintype.card (w386538 Φ β r) * N * ((sc.n : ℝ) ^ 2 + (C₁ * w658058 + Real.sqrt η + η) * sc.n *
        (((eq - 3 * w021946 β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) ^ 2) with w811373
  have hv' : v542217 v ((Θ ^ 18) ^ 13 * Real.sqrt N) (max D₃ 0)
      (Real.sqrt N * (Θ * o + sc.T ^ (-(9 / 10 : ℝ)) + sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ))) :=
    w975957 w695723 le_rfl (le_max_left _ _) le_rfl
  have w186809 : η ≤ 1 / 10 ^ 4 := le_of_le_of_eq w387727 (by norm_num)
  have w179911 : 0 ≤ ∑ x, w189047.wt (w391350 θ (w459410 (β := β) h η w914655) x) η r 0 (w771498.w355499 η) :=
    Finset.sum_nonneg fun x _ => (w574082 w458178 w186809 ((w510600 θ w619610 x).2.1)).1
  have w577254 : 0 ≤ ∑ x, w189047.wt (w934859 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (w771498.w355499 η) :=
    Finset.sum_nonneg fun x _ => (w574082 w458178 w186809 ((w230104 x).2.1)).1
  have w874182 : 0 ≤ ((eq - 3 * w021946 β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) w262360.le
  have w169198 : max D₃ 0 ≤ h * Θ ^ 700 := by
    refine max_le ?_ (mul_nonneg w767044 (by positivity))
    exact w306123.w459646 hΘ w595136 w291209 w326918
      (mul_nonneg (mul_nonneg (mul_nonneg w767044 w179911) (Nat.cast_nonneg _)) w262360.le) (by linarith) (by linarith) w767044
      (Nat.cast_nonneg _) w599502 w143865 (by linarith) w734218 (by linarith) w874182 (by linarith)
  have w791971 : ∀ p : w386538 Φ β r × Fin N, (w934859 (Φ := Φ) (β := β) (r := r) h η p.1).v364617 r 0 (w771498.w355499 η) :=
    fun p => w437411 hN p.1
  haveI : Nonempty (Fin N) := ⟨⟨0, w128625⟩⟩
  obtain ⟨st⟩ := w890221 (P := fun p : w386538 Φ β r × Fin N => w934859 (Φ := Φ) (β := β) (r := r) h η p.1) (m := r)
    (e₃ := eq₁ - 3 * w021946 β r - 8 * sc.n) (e'' := eq₁ - 3 * w021946 β r - 9 * sc.n) v hx w703888 w141456 w224210 (by positivity) w666257
    (le_max_right _ _) w169198 (add_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (add_nonneg (mul_nonneg w423507 w116903) w055743) w055743)) w055743) w455777 hrn w606973 w656371 hδ₂ w720419 w346177 w791971
    hv' w428903 w539685 (by positivity) hΛ (mul_nonneg (by positivity) w179835) he₀ w968154 (by omega) (by omega) (by omega)
  have hM1 : (1 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := by exact_mod_cast Fintype.card_pos
  have w117508 : (Fintype.card (w386538 Φ β r) : ℝ) = Fintype.card (Φ × Fin (r + 1)) * ((w021946 β r : ℝ) + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)), Fintype.card_fin]; push_cast; ring
  have w412966 : ∑ x, w189047.wt (w391350 θ (w459410 (β := β) h η w914655) x) η r 0 (w771498.w355499 η) ≤
      Fintype.card (Φ × Fin (r + 1)) * ((w021946 β r : ℝ) + 1) * r := by
    rw [← w117508]
    calc _ ≤ ∑ _x : w386538 Φ β r, (r : ℝ) :=
          Finset.sum_le_sum fun x _ => (w574082 w458178 w186809 ((w510600 θ w619610 x).2.1)).2
      _ = _ := by simp
  have w669809 : ∑ x, w189047.wt (w934859 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (w771498.w355499 η) ≤
      Fintype.card (Φ × Fin (r + 1)) * ((w021946 β r : ℝ) + 1) * r := by
    rw [← w117508]
    calc _ ≤ ∑ _x : w386538 Φ β r, (r : ℝ) :=
          Finset.sum_le_sum fun x _ => (w574082 w458178 w186809 ((w230104 x).2.1)).2
      _ = _ := by simp
  have w226031 : (∑ l, (w398373 β r l : ℝ)) * (∑ α, w189047.wt (w914655 α) η r 0 ⌈Real.log 1.9 / η⌉) =
      ∑ x : w386538 Φ β r, w189047.wt (w459410 (β := β) h η w914655 x) η r 0 (w771498.w355499 η) := by
    rw [w038347 hN w914655]
    congr 1
    exact Finset.sum_congr rfl fun α _ => (w371674 hN s α).symm
  have w646597 : (w021946 β r : ℝ) ≤ (60 / β + 1) * sc.n := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 60 * (r : ℝ) / β from div_nonneg (by positivity) hβ.le)
    have h2 : 60 * (r : ℝ) / β ≤ 60 / β * sc.n := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) hβ.le
    have h3 : (w021946 β r : ℝ) = (⌈60 * (r : ℝ) / β⌉₊ : ℝ) := rfl
    rw [h3]; linarith
  have w145692 : (C₁ * w658058 + Real.sqrt η + η) * sc.n * (((eq - 3 * w021946 β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) ^ 2 ≤
      (C₁ + 2) * (sc.n : ℝ) ^ 2 := by
    have w253539 : 1 * Real.sqrt η ≤ (C₁ + 1) * Real.sqrt η := mul_le_mul_of_nonneg_right (by linarith) w494859
    have w223984 : C₁ * w658058 + Real.sqrt η + η ≤ (C₁ + 2) * (w658058 + Real.sqrt η) := by linarith
    have y2 : (((eq - 3 * w021946 β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) ^ 2 ≤ (eq : ℝ) ^ 2 :=
      pow_le_pow_left₀ w874182 ((hmono _ _ (by omega)).trans heqL) 2
    calc _ ≤ (C₁ + 2) * (w658058 + Real.sqrt η) * sc.n * (eq : ℝ) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right w223984 w143865) y2 (sq_nonneg _)
            (mul_nonneg (mul_nonneg (by linarith) (by linarith)) w143865)
      _ = (C₁ + 2) * ((w658058 + Real.sqrt η) * sc.n * (eq : ℝ) ^ 2) := by ring
      _ ≤ (C₁ + 2) * (sc.n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left w277446 (by linarith)
  have w202375 := w093079.w833548 (h := h) (N := (N : ℝ)) (M := (Fintype.card (Φ × Fin (r + 1)) : ℝ))
    (n := (sc.n : ℝ)) (r := (r : ℝ)) (r' := (w021946 β r : ℝ)) (ρ := (w288658 β r : ℝ)) (w050332 := w050332) (C₁ := C₁) (C₃ := C₃)
    (E := E) (D := D) (ε := C₁ * w658058 + Real.sqrt η + η) (L := Real.log 2) (A := 60 / β + 1) (K₁ := C₁ + 2)
    (eq := (eq : ℝ)) (eA := ((eq₁ - 3 * w021946 β r - 9 * sc.n : ℕ) : ℝ)) (e' := ((eq - 3 * w021946 β r - 2 * sc.n : ℕ) : ℝ))
    w767044 (by exact_mod_cast w128625) hM1 hn1 hr0 w483922 ha0 hA w646597 w767815 w614353.le (by linarith) (by linarith) w076856 w262360.le
    w831488 hD hS0 w258006 w226031 (w556499 hN s) w179911 w412966 w577254 w669809 (by rw [w367528]; linarith)
    (by rw [w367528]; linarith) (by rw [w688883]; linarith) (by rw [w688883]; linarith) (by linarith) w145692
  have w480981 : D₃ + h ≤ h * ((N : ℝ) * ∑ x, w189047.wt (w934859 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (w771498.w355499 η)) *
      (((eq₁ - 3 * w021946 β r - 9 * sc.n : ℕ) : ℝ) * Real.log 2) +
      w473844 * h * (Fintype.card (Φ × Fin (r + 1)) * ((w021946 β r : ℝ) + 1) * N) * (E + (sc.n : ℝ) ^ 2) := by
    rw [w811373, w117508]; exact w202375
  have w465089 : ∑ p : w386538 Φ β r × Fin N, w189047.wt (w934859 (Φ := Φ) (β := β) (r := r) h η p.1) η r 0 (w771498.w355499 η) =
      (N : ℝ) * ∑ x, w189047.wt (w934859 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (w771498.w355499 η) := by
    rw [Fintype.sum_prod_type]; simp [Finset.mul_sum]
  have w732572 : ((Fintype.card (w386538 Φ β r × Fin N) : ℕ) : ℝ) =
      Fintype.card (Φ × Fin (r + 1)) * ((w021946 β r : ℝ) + 1) * N := by
    rw [Fintype.card_prod (w386538 Φ β r), Fintype.card_fin]; push_cast; rw [w117508]
  refine (v568754.mono ?_ ?_ ?_ ?_ st).elim fun s' _ => ⟨s'⟩
  · rw [w465089, w732572]
    refine w306123.w163333 w767044 ?_ ?_ w076856 hn1 w647960 w480981
    · exact mul_nonneg (mul_nonneg w767044 (mul_nonneg w595136 w577254)) (mul_nonneg (Nat.cast_nonneg _) w262360.le)
    · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 (by linarith))
        (by exact_mod_cast w128625)
  · rw [← pow_mul]
  · exact w503016
  · exact w306123.v591684 w143865 w522544 w189869 w494859 w033926 (by linarith)

end w920300.v468098.w167928

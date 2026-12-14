module
public import P.M03453
public import P.M69283
public import P.M17271
public import P.M94936
public import P.M14048
public import P.M67785
public import P.M61340
public import P.M57540
public import P.M04210
public import P.M12590
public import P.M22007

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w211720

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098
open w357961.w080701.w063112 w920300.w280223

def w836373 : Prop :=
  ∃ c : ℕ, ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C → ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {q q₁ q' q₁' w397086 : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] [NeZero q₁'] [NeZero w397086]
    {w914655 : Φ × Fin (r + 1) → w189047} {k₀ : ℤ} {D R o ν lo U δ δ₁ S Λ e w097933 S₁ w480636 z : ℝ} {R₀ R' : ℕ}
    {Θ w683295 US zc : ℝ},
    v037641 h η β r k₀ → w648824.w841544 sc →
    ∀ s : v599355.w737879 w sc h η β r Φ q q₁ w914655 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    v477383.w142918 w097933 S₁ w480636 → Real.log q ≤ z → 1 ≤ z →
    w841399 h * w288658 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (w021946 β r + 1) + C * Real.sqrt (w021946 β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * w288658 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (w021946 β r + 1) ≤ S₁ → w288658 β r * (w021946 β r + 1) ^ 2 * D ≤ w097933 / 10 ^ 10 →
    w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc δ δ₁ o e Λ →
    (w397086 : ℝ) * sc.T ^ 4 ≤ q' → 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * w397086 ≤ q₁' → (q₁' : ℝ) ≤ q →
    Real.log (∏ _x : w386538 Φ β r, (q : ℝ)) ≤ S →
    Real.log (∏ _x : w386538 Φ β r, (q : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) →
    w841399 h * w288658 β r * sc.G ^ 2 + 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ w858500 : ∀ x : w386538 Φ β r, w551197 w sc q₁' ((w772776 (β := β) h η k₀ x).w321324 h η), (∀ x, w648824.w464626 (w858500 x)) →
    ∀ ε : ℝ, Le w961946 (v640107 (β := β) s.y) (w889322.v361912 fun x => (w858500 x).tow889322) ε →
      Le w961946 (w655082 h q' R₀ (v640107 (β := β) s.y)) (w655082 h w397086 R' (w889322.v361912 fun x => (w858500 x).tow889322))
        (ε + (C₀ * w648824.v670591 sc 8 + C₀ * Real.sqrt (w021946 β r + 1) * o + C₀ * w480636 +
          C₀ * (w021946 β r + 1) * (e + Λ * w883580.w001460 (sc.T ^ (-3 : ℝ)) S)) * Real.sqrt (Fintype.card (w386538 Φ β r)))

set_option maxHeartbeats 800000 in
theorem w933840 : w836373 := by
  obtain ⟨w929975, hA⟩ := w440294
  obtain ⟨w473844, w647960, w686387⟩ := w967668.w950939
  refine ⟨max w929975 2, 20 * w473844 + 200, ?_⟩
  intro C hC w sc h η β r Φ _ _ q q₁ q' q₁' w397086 _ _ _ _ _ w914655 k₀ D R o ν lo U δ δ₁ S Λ e w097933 S₁ w480636 z R₀ R'
    Θ w683295 US zc hN hT s hq w097701 w181890 hz w922698 hR₀ w939802 hS₁ hD w907243 w884245 w434895 w300832 w641307 w112554 w461024 w518390 w858500 w375782
    ε hε
  have env := w907243.env
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  by_cases w646646 : Fintype.card (w386538 Φ β r) = 0
  · have hE : IsEmpty (w386538 Φ β r) := Fintype.card_eq_zero_iff.mp w646646
    rw [w646646, Nat.cast_zero, Real.sqrt_zero, mul_zero, add_zero]
    have hsub : ∀ {m : ℕ} (a b : w502244.Box fun _ : w386538 Φ β r => m), a = b := fun a b =>
      funext fun x => hE.elim x
    refine ⟨fun d => ⟨fun a b _ => hsub a b, fun b => ⟨b, hsub _ _⟩⟩, fun A X w611673 => ?_⟩
    have hA' : (fun o => w961946 (A o) (X o)) = A := funext fun o => hsub _ _
    rw [hA', dist_self]
    let E : (w502244.Box (fun _ : w386538 Φ β r => q') × w502244.Box (fun _ : w386538 Φ β r => w397086)) ≃
        (w502244.Box (fun _ : w386538 Φ β r => q) × w502244.Box (fun _ : w386538 Φ β r => q₁')) :=
      { toFun := fun _ => (fun x => hE.elim x, fun x => hE.elim x)
        invFun := fun _ => (fun x => hE.elim x, fun x => hE.elim x)
        left_inv := fun p => Prod.ext (hsub _ _) (hsub _ _)
        right_inv := fun p => Prod.ext (hsub _ _) (hsub _ _) }
    have hU := w523873 w611673 E
    have h0 := hε.2 (fun o => (E (A o, X o)).1) (fun o => (E (A o, X o)).2) hU
    exact le_trans dist_nonneg h0
  have hM1 : (1 : ℝ) ≤ Fintype.card (w386538 Φ β r) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr w646646
  have w009678 : 2 ≤ max w929975 2 := le_max_right _ _
  have w814361 := hN.w751549
  have w195375 : β ≤ 1 := by linarith [hN.w496059]
  have w758833 : (20 : ℝ) ≤ Θ := by
    have : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ w814361]; linarith [hN.w496059]
    linarith [w907243.w146718]
  have w245485 : Θ ^ 2 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) w009678) env.w412723
  have w963039 : Θ ≤ Θ ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have w660882 : 2 * Θ ≤ Θ ^ 2 := by
    have h1 : 2 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : Θ ^ 2 = Θ * Θ := by ring
    linarith
  have w112154 : sc.T ≤ h := le_trans (le_self_pow₀ w857782 (by omega)) env.w935568
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have w492960 : 2 * (r : ℝ) ≤ w021946 β r := by
    have h1 : 60 * (r : ℝ) / β ≤ (w021946 β r : ℝ) := by unfold w021946; exact Nat.le_ceil _
    have h2 : 60 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ w814361]
      have := mul_le_mul_of_nonneg_left w195375 (by linarith : (0 : ℝ) ≤ 60 * r)
      linarith
    linarith
  have hρ : (w288658 β r : ℝ) = w021946 β r + 2 * r := by simp [w288658]
  have w653026 : (1 : ℝ) ≤ w288658 β r := by rw [hρ]; linarith
  have w313956 : (w021946 β r : ℝ) + 2 * r ≤ sc.T := by linarith [w907243.w776342]
  have w424520 : (0 : ℝ) ≤ (w021946 β r : ℝ) := Nat.cast_nonneg _
  have w659569 : w841399 h = 7 / 5 * h := rfl
  have w671926 : 0 < w841399 h * (w288658 β r : ℝ) := by
    rw [w659569]; have := hN.h_pos; positivity
  have ht := Real.coe_toNNReal (w841399 h * (w288658 β r : ℝ)) w671926.le
  obtain ⟨t, w709570⟩ : ∃ t : ℝ≥0, t = Real.toNNReal (w841399 h * (w288658 β r : ℝ)) := ⟨_, rfl⟩
  rw [← w709570] at ht
  have w421401 : sc.T ≤ (t : ℝ) := by
    rw [ht, w659569]
    have h1 := mul_le_mul_of_nonneg_left w653026 hN.h_pos.le
    have h2 : 0 ≤ h * (w288658 β r : ℝ) := mul_nonneg hN.h_pos.le (by linarith)
    linarith
  have w846707 : (0 : ℝ) < (t : ℝ) := by linarith
  have w842969 : 0 < t := by exact_mod_cast w846707
  have w944487 : (0 : ℝ) < q' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q'))
  have w937782 : (0 : ℝ) < q₁' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁'))
  have w402867 : (q' : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ 4 ^ w021946 β r * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (by linarith)) (one_le_pow₀ w857782)
    have h2 := mul_le_mul_of_nonneg_right h1 w944487.le
    linarith
  have hq3 : 3 ^ w021946 β r * ((w021946 β r : ℝ) + 1) * (w397086 : ℝ) * sc.T ^ 4 ≤ q₁' := by
    have w341115 : (3 : ℝ) ^ w021946 β r ≤ 4 ^ w021946 β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have w842866 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
    have w531548 : (0 : ℝ) ≤ w397086 := Nat.cast_nonneg _
    calc 3 ^ w021946 β r * ((w021946 β r : ℝ) + 1) * (w397086 : ℝ) * sc.T ^ 4
        ≤ 4 ^ w021946 β r * ((w021946 β r : ℝ) + 1) * (w397086 : ℝ) * sc.T ^ 10 := by gcongr
      _ = 4 ^ w021946 β r * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 * w397086 := by ring
      _ ≤ q₁' := w434895
  have w011886 : Real.log (∏ _x : w386538 Φ β r, (q' : ℝ)) ≤ Real.log (∏ _x : w386538 Φ β r, (q : ℝ)) :=
    Real.log_le_log (by simp only [Finset.prod_const]; positivity)
      (by simp only [Finset.prod_const]; exact pow_le_pow_left₀ w944487.le w402867 _)
  have w463900 := w533898 hT w011886 w112554
  have w142431 : Real.log q ≤ sc.T := by linarith [w907243.w687568]
  have w054927 : Real.log q₁' ≤ sc.T := le_trans (Real.log_le_log w937782 w300832) w142431
  have hMod := w787781 (β := β) w907243.w715459 w907243.w270443 s.mod
  have w573381 : ∀ i : Fin 3, ∀ u : ℤ, some (w592841 i) = some u → |u| ≤ 2 := by
    intro i u hu
    cases Option.some.inj hu
    fin_cases i <;> simp [w592841]
  have w039994 : ∀ i : Fin 3, Le w961946 (w803705 (β := β) (some (w592841 i)) q' (v640107 (β := β) s.y))
      (w803705 (β := β) (some (w592841 i)) w397086 (w889322.v361912 fun x => (w858500 x).tow889322))
      (ε + ((w021946 β r : ℝ) + 1) * e + ((w021946 β r : ℝ) + 1) * Λ * w883580.w001460 (sc.T ^ (-3 : ℝ)) S +
        w648824.v670591 sc 5) := fun i =>
    w137991 hT hN.w879364 w313956 _ _ hε hMod w641307 w884245 hq3 w463900 env.w219237 _ (w573381 i)
  have w776100 : w473844 ≤ C := by linarith
  have w116903 := w907243.w690389
  have w807230 : (0 : ℝ) ≤ S₁ := by linarith [w181890.w890057]
  have w283677 := w929059 w647960 w776100 (by linarith) (by linarith) w807230 hS₁
  have hy0 : 0 ≤ C * Real.sqrt ((w021946 β r : ℝ) + 1) * (o + 1) := by
    have : 0 ≤ C := by linarith
    positivity
  have w546219 : w841399 h * (w288658 β r : ℝ) *
      (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) *
        ((w021946 β r : ℝ) + 1) + C * Real.sqrt ((w021946 β r : ℝ) + 1) * (o + 1)) + 2 ≤ R₀ := hR₀
  have w195150 := w642099 w647960 w776100 w671926 (by linarith) hy0 (Nat.cast_nonneg R₀) w546219
  rw [← ht] at w195150
  have w924795 : 0 ≤ w480636 := le_trans (by have := w181890.w890057; positivity) w181890.w458423
  have w980879 : 0 ≤ w473844 * (Real.sqrt ((w021946 β r : ℝ) + 1) * (o + w480636)) := by positivity
  have w879204 : 0 ≤ w648824.v670591 sc 6 := Real.rpow_nonneg w404670.le _
  have w448493 : ∀ i : Fin 3, w790130 (w803705 (β := β) (some (w592841 i)) q' (v640107 (β := β) s.y))
      ((R₀ : ℝ) / (t : ℝ)) (w473844 * (Real.sqrt ((w021946 β r : ℝ) + 1) * (o + w480636)) + w648824.v670591 sc 6) := fun i =>
    w637204 (w686387 hN s.rat w116903 w181890 hz w922698 w283677 hD w195150 i) (le_add_of_nonneg_right w879204)
  have w688451 : sc.G ^ 2 ≤ (R' : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ w846707, ht]
    have h1 : sc.G ^ 2 * (w841399 h * (w288658 β r : ℝ)) = w841399 h * (w288658 β r : ℝ) * sc.G ^ 2 := by ring
    linarith
  have hyR : ∀ i : Fin 3, w790130 (w803705 (β := β) (some (w592841 i)) w397086 (w889322.v361912 fun x => (w858500 x).tow889322))
      ((R' : ℝ) / (t : ℝ)) (w473844 * (Real.sqrt ((w021946 β r : ℝ) + 1) * (o + w480636)) + w648824.v670591 sc 6) := fun i =>
    w637204 (w963775.w186290 (hA hN (w907243.mono (le_max_left _ _)) w054927 w858500 w375782 i) w688451)
      (le_add_of_nonneg_left w980879)
  have w459568 := v477383.w322387 w073045 w993558 (by norm_num) w842969 w039994 w448493 hyR
  have hcard : (Fintype.card (w386538 Φ β r) : ℝ) =
      Fintype.card (Φ × Fin (r + 1)) * ((w021946 β r : ℝ) + 1) := by
    simp [w386538, Fintype.card_prod, Fintype.card_fin]
  have hm1 : 1 ≤ Real.sqrt (Fintype.card (w386538 Φ β r)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM1
  have hΦ : (1 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := by
    have h0 : Fintype.card (Φ × Fin (r + 1)) ≠ 0 := by
      intro h0
      have : (Fintype.card (w386538 Φ β r) : ℝ) = 0 := by rw [hcard, h0]; simp
      exact w646646 (by exact_mod_cast this)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  have w670618 : Real.sqrt ((w021946 β r : ℝ) + 1) ≤ Real.sqrt (Fintype.card (w386538 Φ β r)) := by
    apply Real.sqrt_le_sqrt
    rw [hcard]
    have := mul_le_mul_of_nonneg_right hΦ (by linarith : (0 : ℝ) ≤ (w021946 β r : ℝ) + 1)
    linarith
  have w669172 : ∀ k, k ≤ 8 → w648824.v670591 sc k ≤ w648824.v670591 sc 8 := by
    intro k hk
    unfold w648824.v670591
    apply Real.rpow_le_rpow_of_exponent_le w857782
    have : ((1 : ℝ) / 3) ^ 8 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    linarith
  have w764235 : 1 / (t : ℝ) ≤ w648824.v670591 sc 8 := by
    have h1 := w392250 hT (le_refl (1 : ℝ)) (Real.one_le_rpow w857782 (by norm_num)) w421401
    have h2 : 0 ≤ w883580.w001460 (1 * sc.T ^ (-10 : ℝ)) (sc.T ^ (1 / 2000 : ℝ)) := Real.sqrt_nonneg _
    have h3 : 2 / (t : ℝ) = 2 * (1 / (t : ℝ)) := by ring
    linarith
  have hfin := w475198 (ε := ε) (κ := w883580.w001460 (sc.T ^ (-3 : ℝ)) S) (r₁ := (w021946 β r : ℝ) + 1)
    (sq := Real.sqrt ((w021946 β r : ℝ) + 1)) (m := Real.sqrt (Fintype.card (w386538 Φ β r))) (o := o) (w480636 := w480636)
    (t := (t : ℝ)) w647960 w907243.w270443 w907243.w715459
    (Real.sqrt_nonneg _) (w669172 5 (by norm_num)) (w669172 6 (by norm_num)) w764235
    (Real.rpow_nonneg w404670.le _) (by linarith) (Real.sqrt_nonneg _) w116903 w924795 hm1 w670618
  subst w709570
  unfold w655082
  exact v477383.w879698 w459568 hfin

end w920300.v468098.w211720

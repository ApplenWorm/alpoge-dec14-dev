module

public import P.M48366
public import P.M08298
public import P.M13521
public import P.M59365
public import P.M51996
public import P.M57383
public import P.M91955
public import P.M90428
public import P.M92004

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w357961.w080701.w063112

variable {w : w883580.w178017} {sc : w816080} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

namespace w703644

theorem w476682 {Θ R : Type} [Fintype Θ] [AddGroup Θ] [Fintype R] (h : R → Θ) {Y : w131897 → Θ × R}
    (hY : w369767 Y) : w369767 fun o => (Y o).1 + h (Y o).2 := by
  have hp : w369767 (v908891 (fun o => (Y o).1) (fun o => (Y o).2)) := hY
  have := (Indep.w381272 (w812984 hp) (w250976.1 hp).2.2 fun c => Equiv.addRight (h c)).1
  simpa using this

theorem w742937 {Θ R : Type} [Fintype Θ] [Fintype R] {Y : w131897 → Θ × R} (hY : w369767 Y) :
    w369767 fun o => (Y o).2 :=
  w949131 (E := fun o => (Y o).1) (E' := fun o => (Y o).2) hY

theorem w056492 {Θ R : Type} [Fintype Θ] [Fintype R] {Y : w131897 → Θ × R} (hY : w369767 Y) :
    w369767 fun o => (Y o).1 :=
  w812984 (E := fun o => (Y o).1) (E' := fun o => (Y o).2) hY

end w703644

theorem w520080 {g : ℕ → ℝ → ℝ≥0} (w535100 : ∀ m μ, a m μ ≤ g m μ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : w841544 sc) (w173335 : w.w514595 sc Q a) (w716763 : w.w514595 sc Q g)
    {Q' : ℕ} [NeZero Q'] (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q') (w895695 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ)) (w363115 : w.w514595 sc Q' a) {ζ : w551197 w sc q a}
    (hζ : w464626 ζ) {B : w131897 → ZMod Q} {X : w131897 → ZMod q} (hBX : w369767 fun o => (B o, X o)) :
    dist (ζ.Y X ⊞₂ w716763.Y B) (w173335.Y (fun o => B o + ((X o).val : ZMod Q)) ⊞₂ w716763.Y B) ≤ v670591 sc 1 := by
  classical
  have w795835 : (8 : ℝ) ^ 24 ≤ sc.T :=
    ((pow_le_pow_left₀ (by norm_num) (by norm_num : (8 : ℝ) ≤ 10) 24).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 24 ≤ 5000))).trans hT.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w795835
  have w404670 : 0 < sc.T := by linarith only [w857782]
  obtain ⟨W, w527015, w603770⟩ := w264918 (ZMod Q') hBX.1
  have w896554 : w369767 fun o => (W o, (B o, X o)) := w250976.2 ⟨w527015, hBX, w603770⟩
  have w532672 : ∀ Y : w131897 → ZMod Q' × (ZMod Q × ZMod q), w369767 Y →
      w369767 fun o => (Y o).1 + (((Y o).2.2).val : ZMod Q') + (((Y o).2.1).val : ZMod Q') := by
    intro Y hY
    have h := w703644.w476682 (fun r : ZMod Q × ZMod q => ((r.2.val : ZMod Q') + (r.1.val : ZMod Q'))) hY
    simpa only [add_assoc] using h
  have uH : ∀ Y : w131897 → ZMod Q' × (ZMod Q × ZMod q), w369767 Y →
      w369767 fun o => (Y o).1 + (((Y o).2.2).val : ZMod Q') := fun Y hY =>
    w703644.w476682 (fun r : ZMod Q × ZMod q => (r.2.val : ZMod Q')) hY
  have w450663 : ∀ Y : w131897 → ZMod Q' × (ZMod Q × ZMod q), w369767 Y →
      w369767 fun o => (Y o).2.1 + (((Y o).2.2).val : ZMod Q) := fun Y hY =>
    w703644.w476682 (fun x : ZMod q => (x.val : ZMod Q)) (w703644.w742937 hY)
  have w392862 : ∀ Y : w131897 → ZMod Q' × (ZMod Q × ZMod q), w369767 Y → w369767 fun o => (Y o).2.1 := fun Y hY =>
    w703644.w056492 (w703644.w742937 hY)
  have w304400 : ∀ Y : w131897 → ZMod Q' × (ZMod Q × ZMod q), w369767 Y → w369767 fun o => (Y o).2.2 := fun Y hY =>
    w703644.w742937 (w703644.w742937 hY)
  let w459039 : w889322 w (ZMod Q' × (ZMod Q × ZMod q)) := w363115.tow223076.tow889322.v663963
    (fun y => y.1 + ((y.2.2).val : ZMod Q') + ((y.2.1).val : ZMod Q')) w532672
  let H1 : w889322 w (ZMod Q' × (ZMod Q × ZMod q)) := w363115.tow223076.tow889322.v663963
    (fun y => y.1 + ((y.2.2).val : ZMod Q')) uH
  let w724223 : w889322 w (ZMod Q' × (ZMod Q × ZMod q)) := w173335.tow223076.tow889322.v663963
    (fun y => y.2.1 + ((y.2.2).val : ZMod Q)) w450663
  let w979360 : w889322 w (ZMod Q' × (ZMod Q × ZMod q)) := w716763.tow223076.tow889322.v663963 (fun y => y.2.1) w392862
  let w970999 : w889322 w (ZMod Q' × (ZMod Q × ZMod q)) := ζ.tow889322.v663963 (fun y => y.2.2) w304400
  have w237077 : ∀ (ρ : ℝ≥0) (y : w889322 w (ZMod Q' × (ZMod Q × ZMod q)))
      (Y : w131897 → ZMod Q' × (ZMod Q × ZMod q)),
      w369767 Y → v050344 (fun o => (Y o).2) (y.Y Y) → (v815277 ρ Prod.fst Prod.snd y).Y Y = y.Y Y := by
    intro ρ y Y hY hfix
    have hp : w369767 (v908891 (fun o => (Y o).1) (fun o => (Y o).2)) := hY
    exact w725601 ρ (fun u v h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) y Y hY
      (w250976.1 hp).2.2 (w549490 _) hfix w133885 (y.mean Y hY) (w305512 _).symm
  have w441383 : ∀ Y : w131897 → ZMod Q' × (ZMod Q × ZMod q), w369767 Y → v050344 (fun o => (Y o).2) (w724223.Y Y) :=
    fun Y hY => v050344.mono (w173335.fix _ (w450663 Y hY)) (w733382 _ (fun r : ZMod Q × ZMod q => r.1 + (r.2.val : ZMod Q)))
  have w504502 : ∀ Y : w131897 → ZMod Q' × (ZMod Q × ZMod q), w369767 Y → v050344 (fun o => (Y o).2) (w979360.Y Y) :=
    fun Y hY => v050344.mono (w716763.fix _ (w392862 Y hY)) (w733382 _ (fun r : ZMod Q × ZMod q => r.1))
  have w567102 : ∀ Y : w131897 → ZMod Q' × (ZMod Q × ZMod q), w369767 Y → v050344 (fun o => (Y o).2) (w970999.Y Y) :=
    fun Y hY => v050344.mono (ζ.fix _ (w304400 Y hY)) (w733382 _ (fun r : ZMod Q × ZMod q => r.2))
  have w941848 : (2 : ℝ) ≤ √sc.T := (Real.le_sqrt (by norm_num) w404670.le).2 (by nlinarith only [w795835])
  have w082811 : Real.log Q' ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    nlinarith only [w895695, h1, w941848, Real.mul_self_sqrt w404670.le]
  have w772288 : (q : ℝ) * sc.T ^ 10 ≤ Q' :=
    hQ.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ w857782)) hQ')
  have hA1 : w623087 (w062687 1 Prod.fst w459039) (w062687 1 Prod.fst w724223) (2 / sc.T) := by
    intro Y hY
    have h := w348364.w671852 hQ hQ' w895695 hT w173335 w363115 (W := fun o => (Y o).1)
      (B := fun o => (Y o).2.1) (X := fun o => (Y o).2.2) hY
    show dist (w459039.Y Y ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 fun o => (Y o).1)
      (w724223.Y Y ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 fun o => (Y o).1) ≤ 2 / sc.T
    rw [one_smul]
    exact h
  have hN1 : w623087 (v815277 1 Prod.fst Prod.snd w459039) w724223 (2 / sc.T) := by
    intro Y hY
    have h := w623087.w145985 1 (w623087.w062687 1 Prod.snd hA1) Y hY
    rw [← w237077 1 w724223 Y hY (w441383 Y hY)]
    exact h
  have hN2 : w623087 (v815277 1 Prod.fst Prod.snd w979360) w979360 (2 / sc.T) := by
    intro Y hY
    rw [w237077 1 w979360 Y hY (w504502 Y hY), dist_self]
    positivity
  have w427030 : w623087 (w062687 1 Prod.fst H1) (w062687 1 Prod.fst w970999) (1 / sc.T) := by
    intro Y hY
    have hp : w369767 (v908891 (fun o => (Y o).1) (fun o => (Y o).2)) := hY
    have w894875 : w369767 fun o => ((Y o).1, (Y o).2.2) :=
      w250976.2 ⟨w703644.w056492 hY, w304400 Y hY, Indep.mono (w250976.1 hp).2.2 (w656511 _)
        (w733382 _ (fun r : ZMod Q × ZMod q => r.2))⟩
    have h := ζ.cell Q' w772288 w082811 w363115 (fun o => (Y o).1) (fun o => (Y o).2.2) w894875
    have w800729 : v156606 (fun o => (Y o).1) (w136914 fun o => (Y o).2.2) = fun o => (Y o).1 + (((Y o).2.2).val : ZMod Q') := by
      funext o
      simp [v156606, w136914]
    rw [w800729] at h
    show dist (H1.Y Y ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 fun o => (Y o).1)
      (w970999.Y Y ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 fun o => (Y o).1) ≤ 1 / sc.T
    rw [one_smul]
    exact h
  have w360284 : w623087 (v815277 1 Prod.fst Prod.snd H1) w970999 (2 / sc.T) := by
    intro Y hY
    have h := w623087.w145985 1 (w623087.w062687 1 Prod.snd w427030) Y hY
    rw [← w237077 1 w970999 Y hY (w567102 Y hY)]
    exact h.trans (div_le_div_of_nonneg_right (by norm_num) w404670.le)
  have w880662 : w623087 (add w459039 w979360) (add H1 w979360) (100 / sc.T) := fun Y hY =>
    w348364.w784712 w535100 hQ' hT w363115 w716763 (W := fun o => (Y o).1) (B := fun o => (Y o).2.1)
      (X := fun o => (Y o).2.2) hY
  have hM1 := w348364.w993161 (y₁ := w459039) (y₂ := w979360) (w206125 := w724223) (y₂' := w979360)
    (ε := 2 / sc.T) (s := sc.T ^ (-(3 / 4 : ℝ))) (by positivity) (by positivity) hN1 hN2 w896554
    (w348364.w051667 w535100 hQ w869645 hT w173335 w716763 hQ' w895695 w363115 hζ w896554)
  have hM2 := w348364.w993161 (y₁ := H1) (y₂ := w979360) (w206125 := w970999) (y₂' := w979360)
    (ε := 2 / sc.T) (s := sc.T ^ (-(3 / 4 : ℝ))) (by positivity) (by positivity) w360284 hN2 w896554
    (w348364.w513115 w772288 w895695 hT w716763 w363115 hζ w896554)
  have hS := w623087.v815277 2 Prod.fst Prod.snd w880662 _ w896554
  have w061676 : w225675 (w724223.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) :=
    w348364.w929673 hT w173335 (w450663 _ w896554)
  have w043592 : w225675 (w979360.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) :=
    w348364.w929673 hT w716763 (w392862 _ w896554)
  have w971215 : w225675 (w970999.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) :=
    w348364.w858312 hT w173335 hζ (w304400 _ w896554)
  have hdn : ∀ x y : w.A.M.F, dist x y ^ 2 ≤ 2 * (w225675 x ^ 2 + w225675 y ^ 2) := by
    intro x y
    have h1 := dist_triangle x 0 y
    have h2 : dist (0 : w.A.M.F) y = w225675 y := dist_comm _ _
    have h0 : dist x 0 = w225675 x := rfl
    have hx : 0 ≤ w225675 x := dist_nonneg
    have hy : 0 ≤ w225675 y := dist_nonneg
    have hd : 0 ≤ dist x y := dist_nonneg
    nlinarith [sq_nonneg (w225675 x - w225675 y)]
  set N : ℝ := sc.T ^ (1 / 1000 : ℝ) with w902749
  set u : ℝ := sc.T ^ (-(1 / 24 : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos w404670 _
  have w589757 : ∀ k : ℕ, u ^ k = sc.T ^ (-(1 / 24 : ℝ) * k) := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
  have w886012 : u ^ 24 = sc.T⁻¹ := by rw [w589757]; norm_num; exact Real.rpow_neg_one _
  have w229564 : u ^ 18 = sc.T ^ (-(3 / 4 : ℝ)) := by rw [w589757]; norm_num
  have w927355 : u ^ 8 = v670591 sc 1 := by rw [w589757, v670591, pow_one]; norm_num
  have hN1 : 1 ≤ N := Real.one_le_rpow w857782 (by norm_num)
  have w070485 : N * u ≤ 1 := by
    rw [w902749, hu, ← Real.rpow_add w404670]
    exact Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
  have w369143 : u ≤ 1 / 8 := by
    by_contra h
    push_neg at h
    have h1 := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (24 : ℕ) ≠ 0)
    rw [w886012] at h1
    have h2 : sc.T⁻¹ ≤ ((8 : ℝ) ^ 24)⁻¹ := inv_anti₀ (by positivity) w795835
    have h3 : ((1 : ℝ) / 8) ^ 24 = ((8 : ℝ) ^ 24)⁻¹ := by norm_num
    linarith only [h1, h2, h3]
  have hε : 2 / sc.T = 2 * u ^ 24 := by rw [w886012, div_eq_mul_inv]
  have w150750 : u ^ 5 ≤ 1 / 24 := (pow_le_pow_left₀ hu0.le w369143 5).trans (by norm_num)
  have w231502 : u ^ 30 ≤ 1 / 16 := (pow_le_pow_left₀ hu0.le w369143 30).trans (by norm_num)
  have w965860 : u ^ 16 ≤ 1 / 200 := (pow_le_pow_left₀ hu0.le w369143 16).trans (by norm_num)
  have w889268 : u ^ 18 ≤ N := le_trans (pow_le_one₀ hu0.le (w369143.trans (by norm_num))) hN1
  have key : ∀ d D : ℝ, 0 ≤ d → D ^ 2 ≤ 8 * N →
      d ^ 2 ≤ sc.T ^ (-(3 / 4 : ℝ)) + 4 * (2 / sc.T) * √(D ^ 2 + sc.T ^ (-(3 / 4 : ℝ))) + 4 * (2 / sc.T) ^ 2 →
      d ≤ 2 * u ^ 9 := by
    intro d D hd hD h
    rw [← w229564, hε] at h
    have hsq : √(D ^ 2 + u ^ 18) ≤ 3 * N := by
      calc √(D ^ 2 + u ^ 18) ≤ √((3 * N) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hD, w889268, hN1])
        _ = 3 * N := Real.sqrt_sq (by positivity)
    have e1 : 4 * (2 * u ^ 24) * √(D ^ 2 + u ^ 18) ≤ u ^ 18 := by
      calc 4 * (2 * u ^ 24) * √(D ^ 2 + u ^ 18) ≤ 4 * (2 * u ^ 24) * (3 * N) := by gcongr
        _ = 24 * u ^ 5 * u ^ 18 * (N * u) := by ring
        _ ≤ 24 * (1 / 24) * u ^ 18 * 1 := by gcongr
        _ = u ^ 18 := by ring
    have e2 : 4 * (2 * u ^ 24) ^ 2 ≤ u ^ 18 := by
      calc 4 * (2 * u ^ 24) ^ 2 = 16 * u ^ 30 * u ^ 18 := by ring
        _ ≤ 16 * (1 / 16) * u ^ 18 := by gcongr
        _ = u ^ 18 := by ring
    have h3 : d ^ 2 ≤ (2 * u ^ 9) ^ 2 := by nlinarith only [h, e1, e2, pow_pos hu0 18]
    exact (pow_le_pow_iff_left₀ hd (by positivity) two_ne_zero).1 h3
  have hD1 : dist (w724223.Y fun o => (W o, (B o, X o))) (w979360.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 8 * N := by
    have := hdn (w724223.Y fun o => (W o, (B o, X o))) (w979360.Y fun o => (W o, (B o, X o)))
    linarith only [this, w061676, w043592]
  have w750152 : dist (w970999.Y fun o => (W o, (B o, X o))) (w979360.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 8 * N := by
    have := hdn (w970999.Y fun o => (W o, (B o, X o))) (w979360.Y fun o => (W o, (B o, X o)))
    linarith only [this, w971215, w043592]
  have w456038 := key _ _ dist_nonneg hD1 hM1
  have w475049 := key _ _ dist_nonneg w750152 hM2
  change dist ((add w970999 w979360).Y fun o => (W o, (B o, X o))) ((add w724223 w979360).Y fun o => (W o, (B o, X o))) ≤ v670591 sc 1
  rw [← w927355]
  have hS' : dist ((v815277 2 Prod.fst Prod.snd (add H1 w979360)).Y fun o => (W o, (B o, X o)))
      ((v815277 2 Prod.fst Prod.snd (add w459039 w979360)).Y fun o => (W o, (B o, X o))) ≤ 100 * u ^ 24 := by
    rw [dist_comm, w886012, ← div_eq_mul_inv]
    exact hS
  have w119288 := w475049
  rw [dist_comm] at w119288
  calc _ ≤ _ := dist_triangle4 _ ((v815277 2 Prod.fst Prod.snd (add H1 w979360)).Y fun o => (W o, (B o, X o)))
        ((v815277 2 Prod.fst Prod.snd (add w459039 w979360)).Y fun o => (W o, (B o, X o))) _
    _ ≤ 2 * u ^ 9 + 100 * u ^ 24 + 2 * u ^ 9 := by gcongr
    _ = u ^ 8 * (4 * u + 100 * u ^ 16) := by ring
    _ ≤ u ^ 8 * 1 := by
        gcongr
        nlinarith only [w369143, w965860]
    _ = u ^ 8 := by ring

end w920300.w648824

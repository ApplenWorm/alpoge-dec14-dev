module
public import P.M82388
public import P.M12591
public import P.M19182
public import P.M01095
public import P.M46797
public import P.M39734
public import P.M27479
public import P.M42796

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w003011.w738663
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086

namespace w698673

theorem w126114 {d w809109 G e : ℝ} (hd : 1 ≤ d) (w382075 : d ≤ G) (hc1 : 1 ≤ w809109) (w344235 : w809109 ≤ G) (hG : 100 ≤ G)
    (he : 0 < e) (he1 : e ≤ 1) :
    d * (8 * (d * (G + 2)) * d ^ 3 * (d * G + w809109 * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e))) /
      e ^ 3 ≤ (G / e) ^ 20 := by
  have w736210 : 0 < G := by linarith
  have w579870 : 0 < d := by linarith
  have hS0 : 0 < d * (G + 2) := by positivity
  have hS : d * (G + 2) ≤ 2 * G ^ 2 := by nlinarith
  have hx0 : 0 < 2 * (d * (G + 2)) / e := by positivity
  have hx1 : 1 ≤ 2 * (d * (G + 2)) / e := by
    rw [le_div_iff₀ he]; nlinarith
  have w823810 : 0 ≤ Real.log (2 * (d * (G + 2)) / e) := Real.log_nonneg hx1
  have w463900 : Real.log (2 * (d * (G + 2)) / e) ≤ 4 * G ^ 2 / e := by
    have h1 := Real.log_le_sub_one_of_pos hx0
    have h2 : 2 * (d * (G + 2)) / e ≤ 4 * G ^ 2 / e := by
      apply div_le_div_of_nonneg_right _ he.le; linarith
    linarith
  have w633919 : G * G ≤ G ^ 6 := by
    calc G * G = G ^ 2 := by ring
      _ ≤ G ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w816346 : G ^ 6 ≤ G ^ 6 / e := le_div_self (by positivity) he he1
  have hI0 : 0 ≤ d * G + w809109 * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e) := by
    have : 0 ≤ w809109 * d * (d * (G + 2)) := by positivity
    have := mul_nonneg this w823810
    nlinarith
  have hI : d * G + w809109 * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e) ≤ 9 * G ^ 6 / e := by
    have h1 : w809109 * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e) ≤
        G * G * (2 * G ^ 2) * (4 * G ^ 2 / e) := by
      apply mul_le_mul _ w463900 w823810 (by positivity)
      apply mul_le_mul _ hS hS0.le (by positivity)
      exact mul_le_mul w344235 w382075 w579870.le (by linarith)
    have h2 : G * G * (2 * G ^ 2) * (4 * G ^ 2 / e) = 8 * (G ^ 6 / e) := by ring
    have h3 : d * G ≤ G * G := mul_le_mul_of_nonneg_right w382075 w736210.le
    have h4 : 9 * G ^ 6 / e = 9 * (G ^ 6 / e) := by ring
    rw [h4]; linarith
  have hA : d * (8 * (d * (G + 2)) * d ^ 3 *
      (d * G + w809109 * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e))) ≤
      G * (8 * (2 * G ^ 2) * G ^ 3 * (9 * G ^ 6 / e)) := by
    apply mul_le_mul w382075 _ (by positivity) w736210.le
    apply mul_le_mul _ hI hI0 (by positivity)
    apply mul_le_mul _ (pow_le_pow_left₀ w579870.le w382075 3) (by positivity) (by positivity)
    linarith
  have hB : G * (8 * (2 * G ^ 2) * G ^ 3 * (9 * G ^ 6 / e)) / e ^ 3 = 144 * G ^ 12 / e ^ 4 := by
    field_simp; ring
  have w550075 : (144 : ℝ) ≤ G ^ 8 := by
    calc (144 : ℝ) ≤ 100 ^ 8 := by norm_num
      _ ≤ G ^ 8 := pow_le_pow_left₀ (by norm_num) hG 8
  have hC : 144 * G ^ 12 ≤ G ^ 20 := by
    calc 144 * G ^ 12 ≤ G ^ 8 * G ^ 12 := mul_le_mul_of_nonneg_right w550075 (by positivity)
      _ = G ^ 20 := by ring
  have w904120 : e ^ 20 ≤ e ^ 4 := pow_le_pow_of_le_one he.le he1 (by norm_num)
  calc _ ≤ G * (8 * (2 * G ^ 2) * G ^ 3 * (9 * G ^ 6 / e)) / e ^ 3 :=
        div_le_div_of_nonneg_right hA (by positivity)
    _ = 144 * G ^ 12 / e ^ 4 := hB
    _ ≤ G ^ 20 / e ^ 4 := div_le_div_of_nonneg_right hC (by positivity)
    _ ≤ G ^ 20 / e ^ 20 := div_le_div_of_nonneg_left (by positivity) (by positivity) w904120
    _ = (G / e) ^ 20 := (div_pow G e 20).symm

theorem w797619 (n : ℕ) : w849085 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem w356519 (w579066 : w883580.w178017) (P : Nat.Primes) (n : ℕ) {E : w131897 → ZMod ((P : ℕ) ^ n)}
    (hE : w369767 E) : w579066.v439092 P n 0 E = 0 := by
  unfold w883580.w178017.v439092
  split_ifs with h7
  · have h := w883580.Cone.w524991 (w579066.sys P h7) (w797619 n) 0 hE
    rw [zero_smul] at h
    rw [h, Core.w460046]
    exact w903466.zero_smul' _
  · rfl

theorem w375732 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type} (s : Finset σ) :
    w381257 s (fun _ => (0 : X)) = 0 := by
  unfold w381257
  induction s.toList with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, ih, w360789]

theorem w404798 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type} (u : σ → X) :
    w381257 (∅ : Finset σ) u = 0 := by
  unfold w381257
  simp

end w698673

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

open Classical in
theorem w736650 {sc : w816080} {ν : Type} {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (w381627 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ w381627, a i = 0)
    (J : ∀ i : w381627, w.w514595 sc i.1.2 (w340002 i.1.1) (a i.1)) (hc : w.w809109 ≤ sc.T) (γ : ν)
    {X : w131897 → w778835 w.D (w340002 γ)} (hX : w369767 X) :
    ∃ P ∈ sc.ω.S, ∃ E : (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 (fun o τ' => E τ' o) ∧
      |w225675 (w.w897876 w381627 J γ X) - w225675 (w381257 (Finset.univ.filter fun τ' => (γ, τ') ∈ w381627)
        fun τ' => w.v886128.v439092 P sc.n (a (γ, τ')) (E τ'))| ≤
        100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
  have he0 := sc.w126749
  have w879478 := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w596486 : 0 ≤ 100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T :=
    mul_nonneg (mul_nonneg (by positivity) he0.le) w404670.le
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
    (by rw [sc.ω.w654244]; norm_num)
  by_cases w713276 : ∃ τ₀, (γ, τ₀) ∈ w381627
  swap
  · push_neg at w713276
    obtain ⟨w465394, -, -, w076856, -⟩ := w945056 ((L ≃ₐ[ℚ] L) → ZMod ((P₀ : ℕ) ^ sc.n)) ∅
    refine ⟨P₀, hP₀, fun τ' o => w465394 o τ', w076856, ?_⟩
    have h1 : w.w897876 w381627 J γ X = 0 := by
      unfold w178017.w897876
      rw [show (fun τ' => if h : (γ, τ') ∈ w381627 then (J ⟨(γ, τ'), h⟩).Y X else 0) = fun _ => 0 from
        funext fun τ' => dif_neg (w713276 τ')]
      exact w698673.w375732 _
    have h2 : (Finset.univ.filter fun τ' => (γ, τ') ∈ w381627) = ∅ := by
      ext τ'; simp [w713276 τ']
    rw [h1, h2, w698673.w404798]
    simpa [w225675] using w596486
  obtain ⟨τ₀, h₀⟩ := w713276
  have hω : w.w231743 sc.ω := (J ⟨(γ, τ₀), h₀⟩).w131364
  have w281617 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, w.v462080]; exact IsGalois.card_aut_eq_finrank ℚ L
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have w251178 : sc.e * sc.T ≤ 1 := by
    have := sc.w174030; rw [le_div_iff₀ w404670] at this; linarith
  have he1 : sc.e ≤ 1 / 100 := by nlinarith
  have w232560 := sc.w935568
  have w077736 : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ w404670]; nlinarith
    have h2 : 0 ≤ sc.e / sc.T := by positivity
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.w840497
      _ ≤ sc.e / sc.T := pow_le_of_le_one h2 (by linarith) (by norm_num)
      _ ≤ 1 / 100 := h1
  have w594193 : (2 : ℝ) ≤ sc.Y := by
    have h := (sc.w694196 P₀ hP₀).2
    have h2 : (2 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast P₀.2.two_le
    linarith
  have w515559 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith)
  have w441161 := (J ⟨(γ, τ₀), h₀⟩).hat
  have w142431 := (J ⟨(γ, τ₀), h₀⟩).w221366
  have w190203 : (0 : ℝ) ≤ (w340002 γ : ℝ) := Nat.cast_nonneg _
  have w720522 : (8 : ℝ) ≤ (w340002 γ : ℝ) := by
    have : 10 ≤ 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by nlinarith
    nlinarith
  have w203211 : 2 ≤ Real.log (w340002 γ : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h := Real.exp_one_lt_d9
    have h' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hde : (Fintype.card w.D : ℝ) * sc.e ≤ 1 / 2 := by
    have : (Fintype.card w.D : ℝ) * 2 ≤ sc.T := by nlinarith
    nlinarith
  let x : (L ≃ₐ[ℚ] L) → w.W.M.F := fun τ' => if h : (γ, τ') ∈ w381627 then (J ⟨(γ, τ'), h⟩).Y X else 0
  have w159769 : w.w897876 w381627 J γ X = w381257 Finset.univ x := rfl
  have w736210 : (0 : ℝ) ≤ sc.G := by linarith
  have hx0 : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (x i).v463997 = 0 := by
    intro i _
    by_cases h : (γ, i) ∈ w381627
    · simp only [x, dif_pos h]; exact w178017.w223076.v463997 w (J ⟨(γ, i), h⟩).tow223076 hX
    · simp only [x, dif_neg h]; exact w560912.w745794
  have hxA : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), w.v090508 (x i) sc.G sc.G sc.e := by
    intro i _
    by_cases h : (γ, i) ∈ w381627
    · simp only [x, dif_pos h]; exact (J ⟨(γ, i), h⟩).approx X hX
    · simp only [x, dif_neg h]
      exact ⟨0, w553956.mono w553956.v665726 w736210 w736210, by simp; exact he0.le⟩
  have hΛ := w698673.w126114 w110546 (hdc.trans (hc.trans w232560)) (w110546.trans hdc) (hc.trans w232560)
    (w879478.trans w232560) he0 (by linarith)
  obtain ⟨-, hcomm⟩ := w.w250156 Finset.univ (N := Fintype.card w.D)
    (by rw [Finset.card_univ, w281617]) w.v304463 x (fun _ => 1) sc.ω hω hx0 hxA (fun _ _ => le_rfl)
    (by linarith) w736210 he0 (by linarith) he0 rfl (hΛ.trans sc.w659948)
  have hn : ∀ τ' ∈ (Finset.univ.filter fun τ' => (γ, τ') ∈ w381627), sc.ω.w953472 sc.e fun P =>
      ∀ h : (γ, τ') ∈ w381627, ∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n),
        w.w625872 P sc.n sc.τ E (fun o => w136914 (w.v072991 τ') (X o)) →
          dist (w.v040221 P ((J ⟨(γ, τ'), h⟩).Y X)) (w.v886128.v439092 P sc.n (a (γ, τ')) E) ≤ sc.e := by
    intro τ' hτ'
    have h := (Finset.mem_filter.1 hτ').2
    exact v052466.w953472.mono _ ((J ⟨(γ, τ'), h⟩).names X hX) le_rfl fun P _ hP _ E hE => hP E hE
  have w599502 := sc.ω.w600634 _ (fun _ => sc.e) _ hn
  have w264725 := v052466.w953472.v873474 _ w599502 hcomm
  have w318921 : ((Finset.univ.filter fun τ' => (γ, τ') ∈ w381627).card : ℝ) ≤ Fintype.card w.D := by
    rw [← w281617]; exact_mod_cast Finset.card_filter_le _ _
  have w531659 : ∑ w259468 ∈ (Finset.univ.filter fun τ' => (γ, τ') ∈ w381627), sc.e + sc.e < 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right w318921 he0.le
    linarith
  obtain ⟨P, w572634, w773064, hPc⟩ := v052466.w953472.exists _ w264725 w531659
  simp only [one_smul] at hPc
  have w476896 : P ∈ w.w467740 := hω (Finset.mem_coe.2 w572634)
  have w768970 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.w694196 P w572634).2
  have w525324 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) w768970 _
  have w166180 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ (w340002 γ : ℝ) / 10 := by nlinarith
  have hPQ : (P : ℕ) ^ sc.n ≤ w340002 γ := by
    have : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ (w340002 γ : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have w480655 : (0 : ℝ) < (w340002 γ : ℝ) := by linarith
  have w032394 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (w340002 γ : ℝ) ≤ sc.τ := by
    rw [div_le_iff₀ w480655]; push_cast
    have h1 : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
      mul_le_mul_of_nonneg_left w525324 (by linarith)
    nlinarith
  obtain ⟨w730869, w515585⟩ := w.w715382 w476896 sc.n (q := fun _ : Unit => w340002 γ) (w340002 γ) hPQ (fun _ => le_rfl)
    (fun _ => X) (w808030.w988446 hX)
  let E : (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n) := fun τ' => w730869 ((), τ')
  have hbij : Function.Bijective fun (g : Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ sc.n)) (τ' : L ≃ₐ[ℚ] L) =>
      g ((), τ') :=
    ⟨fun g₁ g₂ hg => funext fun i => congrFun hg i.2, fun g => ⟨fun i => g i.2, rfl⟩⟩
  have w904687 : w369767 (fun o τ' => E τ' o) := by
    have h1 := w515585.1
    exact w685983.w439253 (by convert h1) hbij
  have w430404 : ∀ τ', w369767 (E τ') := by
    intro τ'
    have h1 := w515585.1
    exact (w834876.1 (by convert h1)).1 ((), τ')
  have w652451 : ∀ τ', w.w625872 P sc.n sc.τ (E τ') (fun o => w136914 (w.v072991 τ') (X o)) := by
    intro τ'
    refine ⟨w430404 τ', ?_⟩
    have h := w515585.2 () τ'
    simp only [← w.w453859] at h
    exact h.trans w032394
  have w220495 : ∀ τ', dist (w.v040221 P (x τ')) (w.v886128.v439092 P sc.n (a (γ, τ')) (E τ')) ≤ sc.e := by
    intro τ'
    by_cases h : (γ, τ') ∈ w381627
    · simp only [x, dif_pos h]
      exact w773064 τ' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩) h (E τ') (w652451 τ')
    · simp only [x, dif_neg h, w.w156057, ha0 _ h]
      rw [w698673.w356519 w.v886128 P sc.n (w430404 τ')]
      exact (le_of_eq (dist_self _)).trans he0.le
  have hsum : dist (w381257 Finset.univ fun τ' => w.v040221 P (x τ'))
      (w381257 Finset.univ fun τ' => w.v886128.v439092 P sc.n (a (γ, τ')) (E τ')) ≤ Fintype.card w.D * sc.e := by
    refine (w121177 _ _ _).trans ?_
    calc _ ≤ ∑ w259468 : L ≃ₐ[ℚ] L, sc.e := Finset.sum_le_sum fun τ' _ => w220495 τ'
      _ = Fintype.card w.D * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w281617]
  have hst : ∀ α, w849085 sc.n (a (γ, α)) := by
    intro α
    by_cases h : (γ, α) ∈ w381627
    · exact (J ⟨(γ, α), h⟩).w321324
    · rw [ha0 _ h]; exact w698673.w797619 sc.n
  have w307406 : ∀ α, (∀ i ∈ (Finset.univ.filter fun τ' => (γ, τ') ∈ w381627), id i ≠ α) → a (γ, α) = 0 := by
    intro α hα
    by_contra hne'
    refine hα α (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) rfl
    by_contra hl
    exact hne' (ha0 _ hl)
  have hcone : (w381257 (Finset.univ.filter fun τ' => (γ, τ') ∈ w381627)
      fun τ' => w.v886128.v439092 P sc.n (a (γ, τ')) (E τ')) =
      w381257 Finset.univ fun τ' => w.v886128.v439092 P sc.n (a (γ, τ')) (E τ') :=
    w.v886128.w951617 P sc.n (fun τ' => a (γ, τ')) hst E w904687 _ id (fun i _ j _ h => h) w307406
  refine ⟨P, w572634, E, w904687, ?_⟩
  rw [hcone, w159769, ← (w.w986725 w476896 (w381257 Finset.univ x)).2]
  refine (v645675.w324380 _ _).trans ?_
  refine (dist_triangle _ (w381257 Finset.univ fun τ' => w.v040221 P (x τ')) _).trans ?_
  have hfin : 20 * (Fintype.card w.D : ℝ) * sc.e + sc.e + Fintype.card w.D * sc.e ≤
      100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
    rw [w281617]
    have h1 : 0 ≤ (Fintype.card w.D : ℝ) * sc.e := by positivity
    nlinarith
  exact (add_le_add hPc hsum).trans hfin

theorem w022634 [DecidableEq (L ≃ₐ[ℚ] L)] {sc : w816080} {ν : Type} {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (w381627 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ w381627, a i = 0)
    (J : ∀ i : w381627, w.w514595 sc i.1.2 (w340002 i.1.1) (a i.1)) (hc : w.w809109 ≤ sc.T) (γ : ν)
    {X : w131897 → w778835 w.D (w340002 γ)} (hX : w369767 X) :
    ∃ P ∈ sc.ω.S, ∃ s : Finset (L ≃ₐ[ℚ] L), (∀ τ', τ' ∈ s ↔ (γ, τ') ∈ w381627) ∧
      ∃ E : (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 (fun o τ' => E τ' o) ∧
      |w225675 (w.w897876 w381627 J γ X) - w225675 (w381257 s fun τ' => w.v886128.v439092 P sc.n (a (γ, τ')) (E τ'))| ≤
        100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
  obtain ⟨P, hP, E, hE, hb⟩ := w736650 w w381627 ha0 J hc γ hX
  refine ⟨P, hP, _, ?_, E, by convert hE, hb⟩
  intro τ'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end w883580.Field.v690086.w003011.w738663

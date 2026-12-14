module
public import P.M52190
import P.M45505
import P.M24752
import P.M02033
import P.M59124
import P.M12812
import P.M01786
import P.M38826
import P.M15707
import P.M17583
import P.M15800
import P.M89966
import P.M60849
import P.M10489
import P.M82334
import P.M18643
public import P.M32198

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w357961.w903466

theorem w761567 (hH : w416668) (hR : w327258) :
    ∃ c : ℕ, ∀ (w : w178017) (sc sc₁ : w816080) (g : w566519),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → w111917 c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (L : ℕ) (w785716 : v298554 g L) (iA w563421 : ℕ), g.K ≤ 2 * L → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      L ≤ iA → iA ≤ w563421 → w563421 ≤ g.K → (∀ i, iA ≤ i → i < w563421 → w785716.w785716 i = 1) → (∀ i, w563421 ≤ i → w785716.w785716 i = 0) →
      w785716.n ≤ sc.n →
    ∀ (n' b k : ℕ) (z : ℝ), w785716.n ≤ n' → n' + b ≤ k → sc.T ^ c ≤ (q₀ : ℝ) ^ b →
      sc.Y * (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ n' → k * Real.log q₀ ≤ z → z ≤ sc.T →
    ∀ (w255117 w875734 : ℕ) [NeZero w255117] [NeZero w875734], w255117 = (q₀ : ℕ) ^ (n' + b) → w875734 = (q₀ : ℕ) ^ k →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ w875734 →
    ∀ (w412579 : w.w514595 sc₁ w255117 (g.w771401 iA w563421)) (JB : w.w514595 sc w875734 (w785716.w114037 iA)),
    ∃ S : (w131897 → ZMod w875734) → w.A.M.F, Eqv S ∧
      (∀ X, w369767 X → (S X).v463997 = 0) ∧
      (∀ X, w369767 X → w225675 (S X) ≤ 2 * Real.sqrt (2 * sc.T)) ∧
      (∀ X, w369767 X → ∀ (Δ : Type) [Fintype Δ] (Z : w131897 → Δ) (κ : Δ → ℤ), Indep X Z → Loc Z →
        H Z ≤ sc.T ^ 10 → (∀ d, |(κ d : ℝ)| ≤ sc.T) →
        dist (S (v156606 X (κ ∘ Z)) ⊞₂ w851296 w.A.tow058570 Z) (S X ⊞₂ w851296 w.A.tow058570 Z) ≤ (sc.T ^ 20)⁻¹) ∧
      (∀ X, w369767 X → ∀ (Δ : Type) (Z : w131897 → Δ), Loc Z → H Z ≤ sc.T ^ 10 →
        -(sc.T ^ 20)⁻¹ ≤ w530770 (S X) (w851296 w.A.tow058570 Z)) ∧
      (∀ X, w369767 X → w530770 (S X) (w851296 w.A.tow058570 (fun ω => (X ω).val / (q₀ : ℕ) ^ n')) ≤ (sc.T ^ 20)⁻¹) ∧
      ∀ X, w369767 X →
        dist ((w412579.Y (fun ω => ((X ω).val : ZMod w255117)) ⊞₂
              (⌈sc.T ^ 3⌉₊ : ℝ≥0) • w851296 w.A.tow058570 (fun ω => (X ω).val / (q₀ : ℕ) ^ n')) ⊞₂
            (JB.Y X ⊞₂ (⌈sc.T ^ 3⌉₊ : ℝ≥0) • w851296 w.A.tow058570 (fun ω => (X ω).val / (q₀ : ℕ) ^ n')))
          (S X ⊞₂ (2 * ⌈sc.T ^ 3⌉₊ : ℝ≥0) • w851296 w.A.tow058570 (fun ω => (X ω).val / (q₀ : ℕ) ^ n')) ≤
          (sc.T ^ 3)⁻¹ := by
  obtain ⟨cH, w702812⟩ := w334618 hH
  obtain ⟨cF, hcF⟩ := v169393 hH hR
  obtain ⟨m, w358442⟩ : ∃ m : ℕ, m = 20 * cF + 60 := ⟨_, rfl⟩
  obtain ⟨c, w839225⟩ : ∃ c : ℕ, c = 1000 * (m + 1) * (cH + 1) * (cF + 1) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro w sc sc₁ g w709795 w563930 w952356 w310858 w142746 w596979 w443357 w750563 w080981 q₀ hq₀ L w785716 iA w563421 hK w218792 w467514 w050955 htA w911764 w703557
    w492879 n' b k z hn' hk hb w231921 w881811 w650175 w255117 w875734 _ _ w004919 w713750 w046396 w412579 JB
  obtain ⟨w879478, w857782, w404670, w814361, hce, hc1, w462188, w009657, w171211, w951089, w195375, hX1, w018205, w162731, w313674, w710346, w772611, w726002,
    w302801, w331395, he0, w232560, hm1, w154262, w118301, w610325, hTm, hee, w157757, w236921, w180309, w722820, w517172, w720189, w533376, w169950, w998529,
    w527008, w515559, w976234, w828013, w619423, w371824, hTY, w903276, w140591, w856389, w357378, w193382, w629962, w231626, w238147, w353897, w911018,
    w391168, w673009, w402105, w797696, w332920, w442258, w935266, w010422, w684889, w155335, w782974, w383551, w021397, w787238, w496135,
    w164678, w506224, hτ', w827815⟩ :=
    w320612 cH cF m c w358442 w839225 sc g w080981 q₀ hq₀ L w785716 iA w563421 hK w218792 w467514 w050955 htA w911764 w703557 w492879 n' b k
      z hn' hk hb w231921 w881811 w650175 w255117 w875734 w004919 w713750 w046396
  set T := sc.T with w954161
  set w766643 : ℝ := (T ^ m)⁻¹ with w845982
  set w132257 : ℝ := max sc.G ((g.β * T ^ m) ^ cH) with w941003
  have w611030 := w080981
  obtain ⟨⟨he, w607208⟩, w040200, w491383, w874779, w209457, w600442, w895748, w223238, w594193⟩ := w611030
  let w480093 : w816080 :=
    { ω := sc.ω, n := 1, T := T, e := w766643, τ := g.β⁻¹, G := w132257, lo := sc.lo, Y := sc.Y, w694196 := sc.w694196,
      w098468 := le_rfl, w746105 := by simpa using w302801, w487912 := sc.w487912, w935568 := w157757, w126749 := w610325,
      w174030 := by rw [one_div]; exact inv_anti₀ w404670 hTm, w282656 := inv_pos.mpr w814361, w840497 := w673009,
      w659948 := by rw [w845982, div_inv_eq_mul]; exact w391168 }
  have w946004 : Nonempty (w.w514595 w480093 w875734 (g.w771401 iA w563421)) :=
    w702812 w w480093 g (T ^ m) hTm le_rfl
      ⟨w040200.trans hTm, w491383.trans hTm, w402105, w629962.trans (w797696.trans w209457), w629962.trans (w797696.trans w600442),
        w895748, w332920 (inv_anti₀ (by positivity)
          (by rw [← pow_mul]; exact w313674 w951089)), w594193⟩
      (le_max_right _ _) (inv_anti₀ (by positivity) w402105) le_rfl _ w875734
      w442258 w935266 w010422
      (by
        show sc.Y ^ 1 * (g.β * T ^ m) ^ cH ≤ w875734
        rw [pow_one]
        exact (mul_le_mul_of_nonneg_left (w629962.trans (w710346 le_rfl)) (by positivity)).trans
          (w976234 w951089))
      w527008
  obtain ⟨w309455⟩ := w946004
  obtain ⟨w401382, w903068⟩ := w178017.w514595.v746314 w w412579 (sc' := w480093) w563930.symm w709795.symm w443357.symm w750563.symm w952356.le
    (w310858.le.trans hee) (w596979.le.trans (le_max_left _ _)) (w607208.trans w142746.symm.le)
    (by
      show 10 * sc.Y ^ 1 ≤ g.β⁻¹ * w255117
      rw [pow_one, ← div_eq_inv_mul, le_div_iff₀ w814361]
      linarith only [w021397])
  set V : (w131897 → ZMod w875734) → w131897 → ℕ := fun X ω => (X ω).val / (q₀ : ℕ) ^ n' with hV
  set r : ℝ≥0 := (⌈T ^ 3⌉₊ : ℝ≥0) with hr
  have hr1 : 1 ≤ r := by
    have h : 0 < ⌈T ^ 3⌉₊ := Nat.ceil_pos.mpr (by positivity)
    simp only [hr]
    exact_mod_cast h
  have w168253 : ∀ X : w131897 → ZMod w875734, w369767 X →
      dist (w412579.Y (fun ω => ((X ω).val : ZMod w255117)) ⊞₂ r • w851296 w.A.tow058570 (V X))
        (w309455.Y X ⊞₂ r • w851296 w.A.tow058570 (V X)) ≤ 50 * w766643 := by
    intro X hX
    have h := w178017.w514595.w061711 w (sc := w480093) (q := w875734) (qc := w255117) (Ω := (q₀ : ℕ) ^ n')
      (u := (q₀ : ℕ) ^ b) (v' := (q₀ : ℕ) ^ (k - (n' + b)))
      (by rw [w713750, w004919, ← pow_add]; congr 1; omega) (by rw [w004919, pow_add]) rfl w309455 w401382 hX
      (c := fun ω => ((X ω).val : ZMod w255117)) (fun ω => by rw [ZMod.val_natCast])
      (by
        show 10 * sc.Y ≤ g.β⁻¹ * (((q₀ : ℕ) ^ n' : ℕ) : ℝ)
        push_cast
        rw [← div_eq_inv_mul, le_div_iff₀ w814361]
        linarith only [w782974]) hr1
    rw [w903068] at h
    exact h
  obtain ⟨w537258, w531690⟩ := w178017.w223076.v310850 w w442258 w309455.tow223076
    (n := sc.n) sc.w098468
  obtain ⟨w037167, w392141⟩ := w178017.w223076.mono w JB.tow223076 (R' := w132257) (B' := w132257) (e' := w766643) (τ' := g.β⁻¹)
    (ε' := w766643) (le_max_left _ _) (le_max_left _ _) hee w607208 hee
  set e' : ℝ := 120 * w766643 with w681963
  set G' : ℝ := 10 ^ 6 * T ^ 20 * w132257 with hG'
  let sc' : w816080 :=
    { ω := sc.ω, n := sc.n, T := T ^ 20, e := e', τ := g.β⁻¹, G := G', lo := sc.lo, Y := sc.Y,
      w694196 := sc.w694196, w098468 := sc.w098468, w746105 := sc.w746105.trans w787238, w487912 := w879478.trans w787238,
      w935568 := w496135, w126749 := by positivity, w174030 := w506224, w282656 := inv_pos.mpr w814361, w840497 := hτ',
      w659948 := w827815 }
  set a : Fin 2 → ℕ → ℝ → ℝ≥0 := ![g.w771401 iA w563421, w785716.w114037 iA] with ha
  let J : ∀ i : Fin 2, w.w223076 sc'.ω w875734 sc'.n (a i) w132257 w132257 w766643 sc'.τ w766643 :=
    Fin.cases (motive := fun i => w.w223076 sc'.ω w875734 sc'.n (a i) w132257 w132257 w766643 sc'.τ w766643)
      w537258
      (Fin.cases (motive := fun i => w.w223076 sc'.ω w875734 sc'.n (a i.succ) w132257 w132257 w766643 sc'.τ w766643)
        w037167 finZeroElim)
  have w957864 : (fun m μ => ∑ i : Fin 2, (fun _ => (1 : ℝ≥0)) i * a i m μ) = (w785716.trunc w785716.n).w321324 := by
    rw [v298554.w242036, ← w613132 w785716 hK w467514 w050955 htA w911764 w703557]
    funext m μ
    simp [a, Fin.sum_univ_two]
  obtain ⟨S', hS'⟩ := w178017.w010814 w (sc := sc') Finset.univ (N := 2) (by simp) (by norm_num) a (fun _ => 1) J
    w610325.le
    (by
      intro i _
      fin_cases i
      · exact ⟨w442258.1, w442258.2.1, w442258.2.2.1, fun m hm => w442258.2.2.2 m (sc.w098468.trans hm)⟩
      · exact JB.w321324)
    (by
      intro i _
      fin_cases i
      · exact w309455.supp
      · exact JB.supp)
    (fun _ _ => le_rfl)
    (fun m μ => (congrFun (congrFun w957864 m) μ).le.trans (v088177.w269961 _ m μ))
    w610325
    (by
      show ((2 : ℕ) : ℝ) * w766643 + e' / 2 ≤ e'
      rw [w681963]; push_cast; linarith only [w610325])
    (by
      show 60 * ((2 : ℕ) : ℝ) * w766643 ≤ e'
      rw [w681963]; push_cast; linarith only [w610325])
    w236921
    (by
      show Real.log (w132257 / w766643) ≤ T ^ 20
      rw [w845982, div_inv_eq_mul]
      have h1 : (w132257 * T ^ m) ^ 20 ≤ sc.Y ^ 2 := w391168.trans sc.w470370
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow] at h2
      push_cast at h2
      linarith only [h2, w302801, w787238, w404670])
    (by
      show ((2 : ℕ) : ℝ) ≤ Real.exp (T ^ 20)
      have := Real.add_one_le_exp (T ^ 20)
      push_cast
      linarith only [this, w879478, w787238])
    (by
      show 10 ^ 5 * ((2 : ℕ) : ℝ) ^ 2 * T ^ 20 * w132257 ≤ G'
      rw [hG']
      push_cast
      calc 10 ^ 5 * (2 : ℝ) ^ 2 * T ^ 20 * w132257 = 4 * 10 ^ 5 * (T ^ 20 * w132257) := by ring
        _ ≤ 10 ^ 6 * (T ^ 20 * w132257) := mul_le_mul_of_nonneg_right (by norm_num) (by     positivity)
        _ = 10 ^ 6 * T ^ 20 * w132257 := by ring)
    (by
      show 10 * sc.Y ^ sc.n ≤ g.β⁻¹ * w875734
      rw [← div_eq_inv_mul, le_div_iff₀ w814361]
      have h1 : (g.β * T) ^ c ≤ (g.β * T) ^ (c * (sc.n + 1)) :=
        w710346 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      calc 10 * sc.Y ^ sc.n * g.β = sc.Y ^ sc.n * (10 * g.β) := by ring
        _ ≤ sc.Y ^ sc.n * (g.β * T) ^ (c * (sc.n + 1)) :=
            mul_le_mul_of_nonneg_left (w684889.trans h1) (by positivity)
        _ ≤ w875734 := w046396)
    (w169950.trans w787238)
  obtain ⟨S'', hS''⟩ := w178017.w514595.v101106 w w957864 S'
  have w246507 : ∀ X, S'.Y X = w309455.Y X ⊞₂ JB.Y X := by
    intro X
    rw [hS', w799527]
    simp only [one_smul]
    congr 1
    · show w537258.Y X = w309455.Y X
      rw [w531690]
    · show w037167.Y X = JB.Y X
      rw [w392141]
  have w455506 : ∀ X : w131897 → ZMod w875734, w369767 X → Loc (V X) :=
    fun X hX => Loc.comp' hX.1 (fun x : ZMod w875734 => x.val / (q₀ : ℕ) ^ n')
  have w760078 : ∀ X : w131897 → ZMod w875734, w369767 X → H (V X) ≤ T := fun X hX => (w609959 hX _).trans w169950
  have w481448 : g.β * T ^ 20 ≤ (g.β * T) ^ 20 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ w195375 (by norm_num)) (by positivity)
  have w568431 : 20 * cF ≤ c := w009657 (by omega)
  have w979616 : (T ^ 20) ^ cF ≤ T ^ c := by rw [← pow_mul]; exact w313674 w568431
  have w969869 : (g.β * T ^ 20) ^ cF ≤ (g.β * T) ^ c := by
    calc (g.β * T ^ 20) ^ cF ≤ ((g.β * T) ^ 20) ^ cF := pow_le_pow_left₀ (by positivity) w481448 cF
      _ = (g.β * T) ^ (20 * cF) := (pow_mul _ _ _).symm
      _ ≤ (g.β * T) ^ c := w710346 w568431
  have w920821 : w111917 cF sc' g := by
    refine ⟨⟨?_, le_rfl⟩, w040200.trans w787238, w491383.trans w787238, w979616.trans w874779, w969869.trans w209457, w969869.trans w600442,
      w895748, w332920 (inv_anti₀ (by positivity) w979616), w594193⟩
    show 120 * w766643 ≤ ((T ^ 20) ^ cF)⁻¹
    have h1 : T ^ (20 * cF + 60) ≤ T ^ m := w313674 w118301
    have h2 : (120 : ℝ) ≤ T ^ 60 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w879478 60)
    have h3 : 120 * T ^ (20 * cF) ≤ T ^ m := by
      calc 120 * T ^ (20 * cF) ≤ T ^ 60 * T ^ (20 * cF) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = T ^ (20 * cF + 60) := by ring
        _ ≤ T ^ m := h1
    rw [w845982, ← pow_mul, inv_eq_one_div, inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h3]
  have w346592 : ∀ X : w131897 → ZMod w875734, w369767 X → w530770 (S'.Y X) (w851296 w.A.tow058570 (V X)) ≤ (T ^ 20)⁻¹ := by
    intro X hX
    have key : ∀ (q : ℕ) [NeZero q], q = (q₀ : ℕ) ^ k → ∀ (J : w.w514595 sc' q (w785716.trunc w785716.n).w321324)
        (X : w131897 → ZMod q), w369767 X →
        w530770 (J.Y X) (w851296 w.A.tow058570 fun ω => (X ω).val / (q₀ : ℕ) ^ n') ≤ 1 / sc'.T := by
      intro q _ hq J X hX
      subst hq
      refine hcF w sc' g w920821 q₀ (hq₀.trans w787238) L w785716 w492879 ?_ k n' hn' (by omega) ?_ ?_ J X hX
      · refine w218792.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have : 1 / T ^ 20 ≤ 1 / T := one_div_le_one_div_of_le w404670 w787238
        show 1 - 1 / T ≤ 1 - 1 / T ^ 20
        linarith only [this]
      · show sc.Y ^ sc.n * (g.β * T ^ 20) ^ (cF * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k
        have h1 : (g.β * T ^ 20) ^ (cF * (sc.n + 1)) ≤ (g.β * T) ^ (c * (sc.n + 1)) := by
          rw [pow_mul, pow_mul]
          exact pow_le_pow_left₀ (by positivity) w969869 _
        calc sc.Y ^ sc.n * (g.β * T ^ 20) ^ (cF * (sc.n + 1)) ≤ sc.Y ^ sc.n * (g.β * T) ^ (c * (sc.n + 1)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ w875734 := w046396
          _ = ((q₀ : ℕ) : ℝ) ^ k := by rw [w720189]
      · show ((q₀ : ℕ) : ℝ) ^ k ≤ Real.exp (T ^ 20)
        rw [← w720189]
        exact w527008.trans (Real.exp_le_exp.mpr w787238)
    have h := key w875734 w713750 S'' X hX
    rw [hS''] at h
    simpa [one_div] using h
  refine ⟨S'.Y, S'.eqv, fun X hX => S'.mean X hX, ?_, ?_, ?_, w346592, ?_⟩
  ·
    intro X hX
    have h := w178017.w514595.w099495 w S' hX
    have w156420 : w081091 sc'.n (fun m μ => ∑ i ∈ Finset.univ, (fun _ => (1 : ℝ≥0)) i * a i m μ)
        (fun m μ => ∑ i ∈ Finset.univ, (fun _ => (1 : ℝ≥0)) i * a i m μ) ≤ T := by
      rw [w957864]
      exact (w796912 (v088177.w744601 _) (v088177.w269961 _) S''.w321324.1).trans w140591
    have w032394 : 100 * sc'.e * sc'.T ≤ 1 := by
      show 100 * e' * T ^ 20 ≤ 1
      rw [w681963, show 100 * (120 * w766643) * T ^ 20 = 12000 * w766643 * T ^ 20 by ring]
      exact w371824 (by omega) (by norm_num) (by norm_num) w610325.le le_rfl
    have h2 : w225675 (S'.Y X) ^ 2 ≤ 8 * T := by
      have := (abs_le.mp h).2
      linarith only [this, w156420, w032394, w857782]
    have h3 : Real.sqrt (8 * T) = 2 * Real.sqrt (2 * T) := by
      rw [show (8 : ℝ) * T = 2 ^ 2 * (2 * T) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [← h3, ← Real.sqrt_sq (w603083 (S'.Y X))]
    exact Real.sqrt_le_sqrt h2
  ·
    intro X hX Δ _ Z κ hXZ w512847 w523757 hκ
    have hq4 : 4 * T * g.β ≤ w875734 := by
      have h1 : (g.β * T) ^ 2 ≤ (g.β * T) ^ c := w710346 (by omega)
      have h2 : sc.Y * (g.β * T) ^ c ≤ w875734 := w976234 le_rfl
      have h3 : (g.β * T) ^ c ≤ sc.Y * (g.β * T) ^ c := le_mul_of_one_le_left (by positivity) w722820
      have h4 : 4 * T * g.β ≤ (g.β * T) ^ 2 := by
        rw [sq]; nlinarith only [hX1, w018205, w879478, w814361, w162731]
      linarith only [h1, h2, h3, h4]
    have h := w178017.w514595.w511651 w S' hX w512847 hXZ
      (w523757.trans ((w313674 (show 10 ≤ 20 by norm_num)).trans w496135)) κ (fun d => by
        refine (hκ d).trans ?_
        show T ≤ g.β⁻¹ * w875734 / 4
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), ← div_eq_inv_mul, le_div_iff₀ w814361]
        linarith only [hq4])
    refine h.trans ?_
    show 50 * e' ≤ (T ^ 20)⁻¹
    rw [inv_eq_one_div, le_div_iff₀ (by positivity), w681963,
      show 50 * (120 * w766643) * T ^ 20 = 6000 * w766643 * T ^ 20 by ring]
    exact w371824 (by omega) (by norm_num) (by norm_num) w610325.le le_rfl
  ·
    intro X hX Δ Z w512847 w523757
    have h := w178017.w514595.w817524 w S' hX w512847 (w523757.trans (w313674 (show 10 ≤ 20 by norm_num)))
    refine le_trans ?_ h
    apply neg_le_neg
    show 100 * e' * T ^ 20 ≤ (T ^ 20)⁻¹
    rw [inv_eq_one_div, le_div_iff₀ (by positivity), w681963,
      show 100 * (120 * w766643) * T ^ 20 * T ^ 20 = 12000 * w766643 * T ^ 40 by ring]
    exact w371824 (by omega) (by norm_num) (by norm_num) w610325.le le_rfl
  ·
    intro X hX
    have hA2 : w225675 (w309455.Y X) ^ 2 ≤ T + 1 := by
      have h := (abs_le.mp (w178017.w514595.w099495 w w309455 hX)).2
      have hg : w081091 w480093.n (g.w771401 iA w563421) (g.w771401 iA w563421) ≤ T := by
        refine (w796912 w935266 w010422 w442258.1).trans ?_
        show ((1 : ℕ) : ℝ) * (g.K * g.η) ≤ T
        rw [Nat.cast_one, one_mul]; exact w856389
      have w032394 : 100 * w480093.e * w480093.T ≤ 1 := by
        show 100 * w766643 * T ≤ 1
        have := w371824 (j := 1) (C := 100) (by omega) (by norm_num) (by norm_num) w610325.le le_rfl
        simpa using this
      linarith only [h, hg, w032394]
    have w347809 : w225675 (JB.Y X) ^ 2 ≤ T + 1 := by
      have h := (abs_le.mp (w178017.w514595.w099495 w JB hX)).2
      have w508582 : g.w616240 (w785716.w114037 iA) := by
        rw [← w785716.w469412 (w050955.trans htA)]; exact v088177.w744601 _
      have w896707 : ∀ m μ, w785716.w114037 iA m μ ≤ 1 := by
        rw [← w785716.w469412 (w050955.trans htA)]; exact v088177.w269961 _
      have hg : w081091 sc.n (w785716.w114037 iA) (w785716.w114037 iA) ≤ T :=
        (w796912 w508582 w896707 JB.w321324.1).trans w140591
      have w032394 : 100 * sc.e * sc.T ≤ 1 := by
        have := w371824 (j := 1) (C := 100) (by omega) (by norm_num) (by norm_num) he0.le he
        simpa using this
      linarith only [h, hg, w032394]
    have hΔ : w530770 (w309455.Y X ⊞₂ JB.Y X) (w851296 w.A.tow058570 (V X)) - w530770 (w309455.Y X) (w851296 w.A.tow058570 (V X)) -
        w530770 (JB.Y X) (w851296 w.A.tow058570 (V X)) ≤ 3 * (T ^ 20)⁻¹ := by
      have h1 : w530770 (w309455.Y X ⊞₂ JB.Y X) (w851296 w.A.tow058570 (V X)) ≤ (T ^ 20)⁻¹ := by
        rw [← w246507 X]; exact w346592 X hX
      have h2 := w178017.w514595.w817524 w w309455 hX (w455506 X hX) (w760078 X hX)
      have h3 := w178017.w514595.w817524 w JB hX (w455506 X hX) (w760078 X hX)
      have h2' : 100 * w480093.e * w480093.T ≤ (T ^ 20)⁻¹ := by
        show 100 * w766643 * T ≤ (T ^ 20)⁻¹
        rw [inv_eq_one_div, le_div_iff₀ (by positivity),
          show 100 * w766643 * T * T ^ 20 = 100 * w766643 * T ^ 21 by ring]
        exact w371824 (by omega) (by norm_num) (by norm_num) w610325.le le_rfl
      have w977972 : 100 * sc.e * sc.T ≤ (T ^ 20)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ (by positivity),
          show 100 * sc.e * T * T ^ 20 = 100 * sc.e * T ^ 21 by ring]
        exact w371824 (w009657 (by omega)) (by norm_num) (by norm_num) he0.le he
      linarith only [h1, h2, h3, h2', w977972]
    have hM := w259062 (w309455.Y X) (JB.Y X) (w851296 w.A.tow058570 (V X)) w879478 hA2 w347809 hΔ
    have hC := w168253 X hX
    rw [w246507 X]
    have hsplit : dist ((w412579.Y (fun ω => ((X ω).val : ZMod w255117)) ⊞₂ r • w851296 w.A.tow058570 (V X)) ⊞₂
          (JB.Y X ⊞₂ r • w851296 w.A.tow058570 (V X)))
        ((w309455.Y X ⊞₂ r • w851296 w.A.tow058570 (V X)) ⊞₂ (JB.Y X ⊞₂ r • w851296 w.A.tow058570 (V X))) ≤ 50 * w766643 := by
      refine (w933315 _ _ _ _).trans ?_
      rw [dist_self, add_zero]; exact hC
    have w502008 : 50 * w766643 ≤ (T ^ 3)⁻¹ / 2 := by
      rw [inv_eq_one_div, div_div, le_div_iff₀ (by positivity),
        show 50 * w766643 * (T ^ 3 * 2) = 100 * w766643 * T ^ 3 by ring]
      exact w371824 (by omega) (by norm_num) (by norm_num) w610325.le le_rfl
    calc _ ≤ _ := dist_triangle _ ((w309455.Y X ⊞₂ r • w851296 w.A.tow058570 (V X)) ⊞₂
            (JB.Y X ⊞₂ r • w851296 w.A.tow058570 (V X))) _
      _ ≤ 50 * w766643 + (T ^ 3)⁻¹ / 2 := add_le_add hsplit hM
      _ ≤ (T ^ 3)⁻¹ := by linarith only [w502008]

end w883580

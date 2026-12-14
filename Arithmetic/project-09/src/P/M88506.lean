import P.M61363
import P.M51402
import P.M59145
import P.M81315

noncomputable section

open Metric Set Filter Topology

namespace w439130.w772194
open w504107

variable {n : ℕ}

private theorem w584610 (ξ : v506607 n) : 0 ≤ w142498 ξ := Finset.sum_nonneg fun _ _ => by positivity

private theorem w381234 (ξ : v506607 n) : 1 + ‖ξ‖ ≤ 2 + w142498 ξ := by
  have h0 := w584610 ξ
  have h : ‖ξ‖ ≤ 1 + w142498 ξ := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
    have h1 : ‖ξ i‖ ^ 2 ≤ w142498 ξ :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
    nlinarith [norm_nonneg (ξ i)]
  linarith

private theorem w282109 (ξ : v506607 n) : 2 ≤ 2 + w142498 ξ := by
  linarith [w584610 ξ]

private theorem w483371 {C C' x u : ℝ} {D D' : ℕ} (hC : 0 ≤ C) (w491196 : C ≤ C') (hx : 1 ≤ x)
    (hxu : x ≤ u) (hD : D ≤ D') : C * x ^ D ≤ C' * u ^ D' :=
  mul_le_mul w491196 ((pow_le_pow_left₀ (by linarith) hxu D).trans (pow_le_pow_right₀ (by linarith) hD))
    (by positivity) (hC.trans w491196)

private theorem w435152 (c : MvPolynomial (Fin n) ℂ) (q : v506607 n × ℂ) :
    w021680 (Polynomial.C c) q = MvPolynomial.eval q.1 c := Polynomial.eval₂_C _ _

private theorem w183057 (x y : v506607 n) (s t : ℂ) : ‖(x, s) - (y, t)‖ = max ‖x - y‖ ‖s - t‖ := by
  rw [Prod.mk_sub_mk, Prod.norm_def]

private theorem w569472 {ι : Type} [Fintype ι] (Q : ι → Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (w145145 : ℝ) (w806956 : ℕ), 1 ≤ w145145 ∧ ∀ i (p₀ q q' : v506607 n × ℂ), ‖q - p₀‖ ≤ 1 → ‖q' - p₀‖ ≤ 1 →
      ‖w021680 (Q i) p₀‖ ≤ w145145 * (1 + ‖p₀‖) ^ w806956 ∧
      ‖w021680 (Q i) q - w021680 (Q i) q'‖ ≤ w145145 * (1 + ‖p₀‖) ^ w806956 * ‖q - q'‖ := by
  choose C D hC w700477 using fun i => w835833 (Q i)
  choose C' D' hC' hloc using fun i => (w835833 (Q i)).w391324
  have hsum : 0 ≤ ∑ i, (C i + C' i) := Finset.sum_nonneg fun i _ => add_nonneg (hC i) (hC' i)
  refine ⟨∑ i, (C i + C' i) + 1, ∑ i, (D i + D' i), by linarith, fun i p₀ q q' hq hq' => ⟨?_, ?_⟩⟩
  · have w690237 : C i ≤ ∑ j, (C j + C' j) + 1 := by
      have := Finset.single_le_sum (f := fun j => C j + C' j) (fun j _ => add_nonneg (hC j) (hC' j))
        (Finset.mem_univ i)
      linarith [hC' i]
    have w793388 : D i ≤ ∑ j, (D j + D' j) := by
      have := Finset.single_le_sum (f := fun j => D j + D' j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact ((w700477 i p₀ p₀).1).trans
      (w483371 (hC i) w690237 (by linarith [norm_nonneg p₀]) le_rfl w793388)
  · have w690237 : C' i ≤ ∑ j, (C j + C' j) + 1 := by
      have := Finset.single_le_sum (f := fun j => C j + C' j) (fun j _ => add_nonneg (hC j) (hC' j))
        (Finset.mem_univ i)
      linarith [hC i]
    have w793388 : D' i ≤ ∑ j, (D j + D' j) := by
      have := Finset.single_le_sum (f := fun j => D j + D' j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact (hloc i p₀ q q' hq hq').trans (mul_le_mul_of_nonneg_right
      (w483371 (hC' i) w690237 (by linarith [norm_nonneg p₀]) le_rfl w793388) (norm_nonneg _))

private theorem w127987 (Z : v748001 n) : ∃ (C : ℝ) (D : ℕ), ∀ p ∈ Z.w715738,
    ‖MvPolynomial.eval p.1 Z.w739387‖ ≤ C * (2 + w142498 p.1) ^ D ∧ ‖p.2‖ ≤ C * (2 + w142498 p.1) ^ D := by
  obtain ⟨C₁, D₁, hC₁, h₁⟩ := w597262 Z.w739387
  obtain ⟨C₂, D₂, hC₂, h₂⟩ := w603721 Z.eqn Z.monic
  refine ⟨C₁ + C₂, D₁ + D₂, fun p hp => ⟨?_, ?_⟩⟩
  · exact (h₁ p.1 p.1).1.trans (w483371 hC₁ (by linarith) (by linarith [norm_nonneg p.1])
      (w381234 p.1) (by omega))
  · exact (h₂ p.1 p.2 hp.1).trans (w483371 hC₂ (by linarith) (by linarith [norm_nonneg p.1])
      (w381234 p.1) (by omega))

private theorem w445644 (σ σ' D₀ D₁ : ℂ) (h₀ : D₀ ≠ 0) (h₁ : D₁ ≠ 0) :
    ‖σ' / D₁ - σ / D₀‖ ≤ ‖σ' - σ‖ / ‖D₁‖ + ‖σ‖ * ‖D₀ - D₁‖ / (‖D₀‖ * ‖D₁‖) := by
  have : σ' / D₁ - σ / D₀ = (σ' - σ) / D₁ + σ * (D₀ - D₁) / (D₀ * D₁) := by field_simp; ring
  rw [this]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_div, norm_div, norm_mul, norm_mul]

private theorem w438856 {M r τ ε δ δ' a b c : ℝ} (e : ℕ) (hM : 1 ≤ M) (hr : 0 ≤ r) (hε : 0 < ε)
    (w316566 : ε ≤ 1) (hδ : δ = ε * M) (w472162 : δ / 2 ≤ δ') (hτ : τ * ε ≤ 2 * M * r)
    (w036682 : 2 ^ (e + 4) * M ^ 2 * r ≤ ε ^ (2 * e + 2))
    (ha0 : 0 ≤ a) (ha : a ≤ M * (r + τ)) (hb : b ≤ M) (hc0 : 0 ≤ c) (hc : c ≤ M * r) :
    a / δ' ^ e + b * c / (δ ^ e * δ' ^ e) ≤ 1 / 2 := by
  set P := M ^ 2 * r * 2 ^ e with hP
  have hP0 : 0 ≤ P := by positivity
  have w277633 : 16 * P ≤ ε ^ (2 * e + 2) := by
    have : (2 : ℝ) ^ (e + 4) * M ^ 2 * r = 16 * P := by rw [hP, pow_add]; norm_num; ring
    linarith
  have hq : 0 < ε / 2 := by positivity
  have w247811 : ε ≤ ε * M := by nlinarith
  have w236893 : ε / 2 ≤ δ' := by rw [hδ] at w472162; linarith
  have w512609 : ε ≤ δ := by rw [hδ]; exact w247811
  have hE : 0 < ε ^ (2 * e + 2) := by positivity
  have w194551 : ε ^ (2 * e + 2) ≤ ε ^ (e + 1) := pow_le_pow_of_le_one hε.le w316566 (by omega)
  have hpow2 : ε ^ (2 * e + 2) ≤ ε ^ (2 * e) := pow_le_pow_of_le_one hε.le w316566 (by omega)
  have w700838 : a * ε ≤ 3 * M ^ 2 * r := by
    have h1 : a * ε ≤ M * r * ε + M * (τ * ε) := by nlinarith
    have h2 : M * r * ε ≤ M * r := mul_le_of_le_one_right (by positivity) w316566
    have h3 : M * (τ * ε) ≤ M * (2 * M * r) := mul_le_mul_of_nonneg_left hτ (by linarith)
    have h4 : M * r ≤ M ^ 2 * r := by nlinarith
    nlinarith
  have t1 : a / δ' ^ e ≤ 3 * P / ε ^ (2 * e + 2) := by
    have h1 : a / δ' ^ e ≤ a / (ε / 2) ^ e :=
      div_le_div_of_nonneg_left ha0 (by positivity) (pow_le_pow_left₀ hq.le w236893 e)
    have h2 : a / (ε / 2) ^ e = a * ε * 2 ^ e / ε ^ (e + 1) := by
      rw [div_pow, pow_succ]; field_simp
    rw [h2] at h1
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) hE]
    calc a * ε * 2 ^ e * ε ^ (2 * e + 2) ≤ 3 * M ^ 2 * r * 2 ^ e * ε ^ (e + 1) := by
          have := mul_le_mul_of_nonneg_right w700838 (by positivity : (0 : ℝ) ≤ 2 ^ e)
          exact mul_le_mul this w194551 hE.le (by positivity)
      _ = 3 * P * ε ^ (e + 1) := by rw [hP]; ring
  have t2 : b * c / (δ ^ e * δ' ^ e) ≤ P / ε ^ (2 * e + 2) := by
    have hden : ε ^ (2 * e) / 2 ^ e ≤ δ ^ e * δ' ^ e := by
      have : ε ^ (2 * e) / 2 ^ e = ε ^ e * (ε / 2) ^ e := by rw [div_pow, two_mul, pow_add]; ring
      rw [this]
      exact mul_le_mul (pow_le_pow_left₀ hε.le w512609 e) (pow_le_pow_left₀ hq.le w236893 e) (by positivity)
        (pow_nonneg (hε.le.trans w512609) e)
    have hbc : b * c ≤ M ^ 2 * r := by
      have : b * c ≤ M * c := mul_le_mul_of_nonneg_right hb hc0
      nlinarith
    have h1 : b * c / (δ ^ e * δ' ^ e) ≤ M ^ 2 * r / (ε ^ (2 * e) / 2 ^ e) :=
      div_le_div₀ (by positivity) hbc (by positivity) hden
    have h2 : M ^ 2 * r / (ε ^ (2 * e) / 2 ^ e) = P / ε ^ (2 * e) := by
      rw [hP]; field_simp
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_left hP0 hE hpow2)
  have : 3 * P / ε ^ (2 * e + 2) + P / ε ^ (2 * e + 2) ≤ 1 / 2 := by
    rw [← add_div, div_le_iff₀ hE]; linarith
  linarith

private theorem w982830 (Z : v748001 n) : Z.w715738.Nonempty := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : v506607 n, MvPolynomial.eval ξ Z.w739387 ≠ 0 := by
    by_contra h
    push Not at h
    exact Z.w176771 (MvPolynomial.funext fun ξ => by simpa using h ξ)
  have hmonic : (Z.eqn.map (MvPolynomial.eval ξ)).Monic := Z.monic.map _
  have w795580 : (Z.eqn.map (MvPolynomial.eval ξ)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, Z.monic.natDegree_map]
    exact_mod_cast Z.degree_pos.ne'
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root _ w795580
  refine ⟨(ξ, s), ?_, hξ⟩
  simpa [w021680, Polynomial.eval_map] using hs


private theorem w544629 (Z : v748001 n) (N e : ℕ) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ))
    {w545084 : v506607 n} {s₀ : ℂ} (hp : (w545084, s₀) ∈ Z.w715738) {r M ε : ℝ} (hr : 0 < r) (hM1 : 1 ≤ M)
    (hε0 : 0 < ε) (w316566 : ε ≤ 1) (w456419 : ‖MvPolynomial.eval w545084 Z.w739387‖ = ε * M)
    (w883822 : ε ≤ ‖w021680 Z.eqn.derivative (w545084, s₀)‖)
    (w036682 : 2 ^ (e + 4) * M ^ 2 * r ≤ ε ^ (2 * e + 2))
    (w528889 : ∀ q q' : v506607 n × ℂ, ‖q - (w545084, s₀)‖ ≤ 1 → ‖q' - (w545084, s₀)‖ ≤ 1 →
      ‖w021680 Z.eqn q - w021680 Z.eqn q'‖ ≤ M * ‖q - q'‖)
    (w189167 : ∀ q q' : v506607 n × ℂ, ‖q - (w545084, s₀)‖ ≤ 1 → ‖q' - (w545084, s₀)‖ ≤ 1 →
      ‖w021680 Z.eqn.derivative q - w021680 Z.eqn.derivative q'‖ ≤ M * ‖q - q'‖)
    (w603897 : ∀ q q' : v506607 n × ℂ, ‖q - (w545084, s₀)‖ ≤ 1 → ‖q' - (w545084, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.w739387 - MvPolynomial.eval q'.1 Z.w739387‖ ≤ M * ‖q - q'‖)
    (w231722 : ∀ q q' : v506607 n × ℂ, ‖q - (w545084, s₀)‖ ≤ 1 → ‖q' - (w545084, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.w739387 ^ e - MvPolynomial.eval q'.1 Z.w739387 ^ e‖ ≤ M * ‖q - q'‖)
    (w826752 : ∀ i, ∀ q q' : v506607 n × ℂ, ‖q - (w545084, s₀)‖ ≤ 1 → ‖q' - (w545084, s₀)‖ ≤ 1 →
      ‖w021680 (S i) q - w021680 (S i) q'‖ ≤ M * ‖q - q'‖)
    (w332101 : ∀ i, ‖w021680 (S i) (w545084, s₀)‖ ≤ M) :
    ∃ t : v506607 n → ℂ, ∃ ρ > 0, (Z.w166675 (ball w545084 r) t ∧ t w545084 = s₀ ∧
        ∀ ξ ∈ ball w545084 r, ‖MvPolynomial.eval w545084 Z.w739387‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.w739387‖ ∧
          ‖Z.v455516 S e (ξ, t ξ) - Z.v455516 S e (w545084, s₀)‖ ≤ 1 / 2) ∧
        ∀ ξ ∈ ball w545084 r, ∀ s : ℂ, ‖s - s₀‖ ≤ ρ → w021680 Z.eqn (ξ, s) = 0 → s = t ξ := by
  have hp1 : w021680 Z.eqn (w545084, s₀) = 0 := hp.1
  have w646646 : 0 < M := by linarith
  have w547274 : ‖(w545084, s₀) - (w545084, s₀)‖ ≤ 1 := by simp
  set δ := ‖MvPolynomial.eval w545084 Z.w739387‖ with w276276
  have w522544 : 0 < δ := norm_pos_iff.mpr hp.2
  set lam := w021680 Z.eqn.derivative (w545084, s₀) with w977992
  have w740422 : lam ≠ 0 := by
    intro h; rw [h, norm_zero] at w883822; linarith
  have w306891 : 16 * (M ^ 2 * r) ≤ ε ^ 2 := by
    have w032940 : (16 : ℝ) ≤ 2 ^ (e + 4) := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (e + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : ε ^ (2 * e + 2) ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le w316566 (by omega)
    nlinarith [mul_le_mul_of_nonneg_right w032940 (mul_pos (pow_pos w646646 2) hr).le]
  have w243958 : ε ^ 2 ≤ ε := by nlinarith
  have w105468 : 4 * (M * r) ≤ 16 * (M ^ 2 * r) := by
    have h1 : M * r * 1 ≤ M * r * M := mul_le_mul_of_nonneg_left hM1 (mul_pos w646646 hr).le
    have h2 : 0 ≤ M ^ 2 * r := (mul_pos (pow_pos w646646 2) hr).le
    nlinarith
  have w995752 : 2 * M * r ≤ ε := by nlinarith
  set ρ := ε / (4 * M) with w287924
  have w401770 : 0 < ρ := div_pos hε0 (by linarith)
  have w667763 : r ≤ ρ := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have w653026 : ρ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have w527056 : M * ρ ≤ ‖lam‖ / 2 := by
    have : M * ρ = ε / 4 := by rw [w287924]; field_simp
    linarith
  have w197245 : ∀ x ∈ ball w545084 r, ∀ s ∈ closedBall s₀ ρ,
      ‖w021680 Z.eqn.derivative (x, s) - lam‖ ≤ ‖lam‖ / 2 := by
    intro x hx s hs
    rw [mem_ball_iff_norm] at hx; rw [mem_closedBall_iff_norm] at hs
    have hd : ‖(x, s) - (w545084, s₀)‖ ≤ ρ := by rw [w183057]; exact max_le (by linarith) hs
    calc _ ≤ M * ‖(x, s) - (w545084, s₀)‖ := w189167 _ _ (hd.trans w653026) w547274
      _ ≤ M * ρ := mul_le_mul_of_nonneg_left hd w646646.le
      _ ≤ _ := w527056
  have w286148 : ∀ x y : v506607 n, ∀ s : ℂ, ‖(x, s) - (y, s)‖ = ‖x - y‖ := by
    intro x y s; rw [w183057, sub_self, norm_zero]; exact max_eq_left (norm_nonneg _)
  have w644548 : ∀ x ∈ ball w545084 r, ‖w021680 Z.eqn (x, s₀)‖ ≤ M * r := by
    intro x hx
    rw [mem_ball_iff_norm] at hx
    have := w528889 (x, s₀) (w545084, s₀) (by rw [w286148]; linarith) w547274
    rw [hp1, sub_zero, w286148] at this
    exact this.trans (mul_le_mul_of_nonneg_left hx.le w646646.le)
  have hstart : ∀ x ∈ ball w545084 r, 2 * ‖w021680 Z.eqn (x, s₀)‖ < ‖lam‖ * ρ := by
    intro x hx
    have h1 := mul_le_mul_of_nonneg_right (w644548 x hx) (by linarith : (0 : ℝ) ≤ 8 * M)
    rw [w287924, mul_div_assoc', lt_div_iff₀ (by linarith)]
    have h3 : 8 * M * (M * r) ≤ ε ^ 2 / 2 := by
      have : 8 * M * (M * r) = (16 * (M ^ 2 * r)) / 2 := by ring
      rw [this]; linarith
    have h4 : ε ^ 2 ≤ ‖lam‖ * ε := by rw [sq]; exact mul_le_mul_of_nonneg_right w883822 hε0.le
    have h5 : 0 < ε ^ 2 := pow_pos hε0 2
    have w911673 : 2 * ‖w021680 Z.eqn (x, s₀)‖ * (4 * M) = ‖w021680 Z.eqn (x, s₀)‖ * (8 * M) := by ring
    have h7 : M * r * (8 * M) = 8 * M * (M * r) := by ring
    linarith
  have hlip : ∀ x ∈ ball w545084 r, ∀ y ∈ ball w545084 r, ∀ s ∈ closedBall s₀ ρ,
      ‖w021680 Z.eqn (x, s) - w021680 Z.eqn (y, s)‖ ≤ M * ‖x - y‖ := by
    intro x hx y hy s hs
    rw [mem_ball_iff_norm] at hx hy; rw [mem_closedBall_iff_norm] at hs
    have h1 : ‖(x, s) - (w545084, s₀)‖ ≤ 1 := by rw [w183057]; exact max_le (by linarith) (by linarith)
    have h2 : ‖(y, s) - (w545084, s₀)‖ ≤ 1 := by rw [w183057]; exact max_le (by linarith) (by linarith)
    have := w528889 _ _ h1 h2
    rwa [w286148] at this
  obtain ⟨t, htd, ht⟩ := w168665.v263823 (F := fun q : v506607 n × ℂ => w021680 Z.eqn q)
    (F' := fun q => w021680 Z.eqn.derivative q) (w088022 Z.eqn)
    (fun x s => w199273 Z.eqn x s) w740422 w197245 hstart hlip
  have w846707 : t w545084 = s₀ := ((ht w545084 (mem_ball_self hr)).2.2 s₀ (mem_closedBall_self w401770.le) hp1).symm
  have w247915 : ∀ ξ ∈ ball w545084 r, δ ≤ 2 * ‖MvPolynomial.eval ξ Z.w739387‖ := by
    intro ξ hξ
    rw [mem_ball_iff_norm] at hξ
    have h : ‖MvPolynomial.eval ξ Z.w739387 - MvPolynomial.eval w545084 Z.w739387‖ ≤ M * ‖(ξ, s₀) - (w545084, s₀)‖ :=
      w603897 (ξ, s₀) (w545084, s₀) (by rw [w286148]; linarith) w547274
    rw [w286148] at h
    have h2 := norm_sub_norm_le (MvPolynomial.eval w545084 Z.w739387) (MvPolynomial.eval ξ Z.w739387)
    rw [norm_sub_rev] at h2
    have h3 : M * ‖ξ - w545084‖ ≤ M * r := mul_le_mul_of_nonneg_left hξ.le w646646.le
    have h4 : M * r ≤ δ / 2 := by
      have : ε ≤ ε * M := le_mul_of_one_le_right hε0.le hM1
      rw [w456419]; linarith
    linarith
  have w291618 : Z.w166675 (ball w545084 r) t := by
    refine ⟨isOpen_ball, htd, fun ξ hξ => ⟨(ht ξ hξ).1, ?_⟩⟩
    have := w247915 ξ hξ
    intro h0; rw [h0, norm_zero, mul_zero] at this; linarith
  refine ⟨t, ρ, w401770, ⟨w291618, w846707, fun ξ hξ => ⟨w247915 ξ hξ, ?_⟩⟩,
    fun ξ hξ s hs hs0 => (ht ξ hξ).2.2 s (mem_closedBall_iff_norm.2 hs) hs0⟩
  have w474137 := mem_ball_iff_norm.1 hξ
  have w802162 := (ht ξ hξ).2.1
  have hτ : ‖t ξ - s₀‖ * ε ≤ 2 * M * r := by
    have h1 := w644548 ξ hξ
    have : ‖t ξ - s₀‖ * ε ≤ ‖t ξ - s₀‖ * ‖lam‖ := mul_le_mul_of_nonneg_left w883822 (norm_nonneg _)
    linarith
  have hτ1 : ‖t ξ - s₀‖ ≤ 1 := by
    have : ‖t ξ - s₀‖ * ε ≤ 1 * ε := by linarith
    exact le_of_mul_le_mul_right this hε0
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  simp only [Pi.sub_apply, v748001.v455516]
  have w341762 : MvPolynomial.eval w545084 Z.w739387 ^ e ≠ 0 := pow_ne_zero _ hp.2
  have w731726 : MvPolynomial.eval ξ Z.w739387 ^ e ≠ 0 := pow_ne_zero _ (w291618.2.2 ξ hξ).2
  refine (w445644 _ _ _ _ w341762 w731726).trans ?_
  rw [norm_pow, norm_pow]
  have hd : ‖(ξ, t ξ) - (w545084, s₀)‖ ≤ r + ‖t ξ - s₀‖ := by
    rw [w183057]; exact max_le (by linarith [norm_nonneg (t ξ - s₀)]) (by linarith)
  have w752278 : ‖(ξ, t ξ) - (w545084, s₀)‖ ≤ 1 := by
    rw [w183057]; exact max_le (by linarith) hτ1
  have ha := (w826752 i (ξ, t ξ) (w545084, s₀) w752278 w547274).trans (mul_le_mul_of_nonneg_left hd w646646.le)
  have hc : ‖MvPolynomial.eval w545084 Z.w739387 ^ e - MvPolynomial.eval ξ Z.w739387 ^ e‖ ≤ M * r := by
    have h : ‖MvPolynomial.eval w545084 Z.w739387 ^ e - MvPolynomial.eval ξ Z.w739387 ^ e‖ ≤
        M * ‖(w545084, s₀) - (ξ, s₀)‖ := w231722 (w545084, s₀) (ξ, s₀) w547274 (by rw [w286148]; linarith)
    rw [w286148, norm_sub_rev w545084 ξ] at h
    exact h.trans (mul_le_mul_of_nonneg_left w474137.le w646646.le)
  exact w438856 e hM1 hr.le hε0 w316566 w456419 (by linarith [w247915 ξ hξ]) hτ w036682 (norm_nonneg _) ha (w332101 i)
    (norm_nonneg _) hc


private theorem w245740 (Z : v748001 n) (N e : ℕ) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (C : ℝ) (D K : ℕ), 0 < C ∧ 1 ≤ K ∧ ∀ p ∈ Z.w715738, ∀ r : ℝ, 0 < r →
      r ≤ ‖MvPolynomial.eval p.1 Z.w739387‖ ^ K / (C * (2 + w142498 p.1) ^ D) →
      ∃ t : v506607 n → ℂ, ∃ ρ > 0, (Z.w166675 (ball p.1 r) t ∧ t p.1 = p.2 ∧
        ∀ ξ ∈ ball p.1 r, ‖MvPolynomial.eval p.1 Z.w739387‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.w739387‖ ∧
          ‖Z.v455516 S e (ξ, t ξ) - Z.v455516 S e p‖ ≤ 1 / 2) ∧
        ∀ ξ ∈ ball p.1 r, ∀ s : ℂ, ‖s - p.2‖ ≤ ρ → w021680 Z.eqn (ξ, s) = 0 → s = t ξ := by
  obtain ⟨A, B, hAB⟩ := Z.w096180
  obtain ⟨w145145, w806956, w906346, w700477⟩ := w569472
    (Sum.elim S ![Z.eqn, Z.eqn.derivative, Polynomial.C Z.w739387, Polynomial.C (Z.w739387 ^ e), B])
  obtain ⟨w230289, w927134, w050874, w432456⟩ := w603721 Z.eqn Z.monic
  have w557209 : 0 < w145145 := by linarith
  refine ⟨2 ^ (e + 4) * (w145145 * (2 + w230289) ^ w806956) ^ (2 * e + 4), (w927134 + 1) * w806956 * (2 * e + 4), 2 * e + 2,
    mul_pos (by positivity) (pow_pos (mul_pos w557209 (pow_pos (by linarith) _)) _), by omega, ?_⟩
  rintro ⟨w545084, s₀⟩ hp r hr w858070
  dsimp only at w858070 ⊢
  have hp1 : w021680 Z.eqn (w545084, s₀) = 0 := hp.1
  have hu : 2 ≤ 2 + w142498 w545084 := w282109 w545084
  set u := 2 + w142498 w545084 with w428303
  set W := 1 + ‖(w545084, s₀)‖ with w347598
  have w537358 : 1 ≤ W := by linarith [norm_nonneg (w545084, s₀)]
  have w527015 : W ≤ (2 + w230289) * u ^ (w927134 + 1) := by
    have h1 : ‖(w545084, s₀)‖ ≤ ‖w545084‖ + ‖s₀‖ := by
      rw [Prod.norm_def]; exact max_le (by linarith [norm_nonneg s₀]) (by linarith [norm_nonneg w545084])
    have h2 : 1 + ‖w545084‖ ≤ u := w381234 w545084
    have h3 : ‖s₀‖ ≤ w230289 * u ^ w927134 :=
      (w432456 w545084 s₀ hp1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 w927134) w050874)
    have h4 : u ≤ u ^ (w927134 + 1) := by
      calc u = u ^ 1 := (pow_one u).symm
        _ ≤ u ^ (w927134 + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have h5 : w230289 * u ^ w927134 ≤ w230289 * u ^ (w927134 + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) w050874
    have w911673 : 0 ≤ u ^ (w927134 + 1) := by positivity
    nlinarith
  set M := w145145 * W ^ w806956 with w727508
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le w906346 (one_le_pow₀ w537358)
  have w646646 : 0 < M := by linarith
  have w344452 : 2 ^ (e + 4) * M ^ (2 * e + 4) ≤
      2 ^ (e + 4) * (w145145 * (2 + w230289) ^ w806956) ^ (2 * e + 4) * u ^ ((w927134 + 1) * w806956 * (2 * e + 4)) := by
    have : M ≤ w145145 * (2 + w230289) ^ w806956 * u ^ ((w927134 + 1) * w806956) := by
      rw [w727508, mul_assoc, pow_mul, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) w527015 w806956) w557209.le
    rw [mul_assoc, pow_mul _ ((w927134 + 1) * w806956), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w646646.le this _) (by positivity)
  set δ := ‖MvPolynomial.eval w545084 Z.w739387‖ with w276276
  have w522544 : 0 < δ := norm_pos_iff.mpr hp.2
  have w547274 : ‖(w545084, s₀) - (w545084, s₀)‖ ≤ 1 := by simp
  have w528889 : ∀ q q' : v506607 n × ℂ, ‖q - (w545084, s₀)‖ ≤ 1 → ‖q' - (w545084, s₀)‖ ≤ 1 →
      ‖w021680 Z.eqn q - w021680 Z.eqn q'‖ ≤ M * ‖q - q'‖ :=
    fun q q' hq hq' => (w700477 (Sum.inr 0) (w545084, s₀) q q' hq hq').2
  have w189167 : ∀ q q' : v506607 n × ℂ, ‖q - (w545084, s₀)‖ ≤ 1 → ‖q' - (w545084, s₀)‖ ≤ 1 →
      ‖w021680 Z.eqn.derivative q - w021680 Z.eqn.derivative q'‖ ≤ M * ‖q - q'‖ :=
    fun q q' hq hq' => (w700477 (Sum.inr 1) (w545084, s₀) q q' hq hq').2
  have w603897 : ∀ q q' : v506607 n × ℂ, ‖q - (w545084, s₀)‖ ≤ 1 → ‖q' - (w545084, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.w739387 - MvPolynomial.eval q'.1 Z.w739387‖ ≤ M * ‖q - q'‖ := by
    intro q q' hq hq'
    have h : ‖w021680 (Polynomial.C Z.w739387) q - w021680 (Polynomial.C Z.w739387) q'‖ ≤ M * ‖q - q'‖ :=
      (w700477 (Sum.inr 2) (w545084, s₀) q q' hq hq').2
    rwa [w435152, w435152] at h
  have w231722 : ∀ q q' : v506607 n × ℂ, ‖q - (w545084, s₀)‖ ≤ 1 → ‖q' - (w545084, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.w739387 ^ e - MvPolynomial.eval q'.1 Z.w739387 ^ e‖ ≤ M * ‖q - q'‖ := by
    intro q q' hq hq'
    have h : ‖w021680 (Polynomial.C (Z.w739387 ^ e)) q - w021680 (Polynomial.C (Z.w739387 ^ e)) q'‖ ≤
        M * ‖q - q'‖ := (w700477 (Sum.inr 3) (w545084, s₀) q q' hq hq').2
    rwa [w435152, w435152, map_pow, map_pow] at h
  have w826752 : ∀ i, ∀ q q' : v506607 n × ℂ, ‖q - (w545084, s₀)‖ ≤ 1 → ‖q' - (w545084, s₀)‖ ≤ 1 →
      ‖w021680 (S i) q - w021680 (S i) q'‖ ≤ M * ‖q - q'‖ :=
    fun i q q' hq hq' => (w700477 (Sum.inl i) (w545084, s₀) q q' hq hq').2
  have w889255 : ‖w021680 B (w545084, s₀)‖ ≤ M := (w700477 (Sum.inr 4) (w545084, s₀) _ _ w547274 w547274).1
  have w332101 : ∀ i, ‖w021680 (S i) (w545084, s₀)‖ ≤ M := fun i => (w700477 (Sum.inl i) (w545084, s₀) _ _ w547274 w547274).1
  have w304762 : δ ≤ M := by
    have h : ‖w021680 (Polynomial.C Z.w739387) (w545084, s₀)‖ ≤ M := (w700477 (Sum.inr 2) (w545084, s₀) _ _ w547274 w547274).1
    rwa [w435152] at h
  set lam := w021680 Z.eqn.derivative (w545084, s₀) with w977992
  have w358853 : MvPolynomial.eval w545084 Z.w739387 = w021680 B (w545084, s₀) * lam := by
    have h := congrArg (fun Q => w021680 Q (w545084, s₀)) hAB
    simp only [w021680, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h hp1
    rw [hp1, mul_zero, zero_add] at h
    exact h.symm
  have w605702 : δ ≤ M * ‖lam‖ := by
    rw [w276276, w358853, norm_mul]; exact mul_le_mul_of_nonneg_right w889255 (norm_nonneg _)
  have w740422 : lam ≠ 0 := by
    intro h; rw [h, norm_zero, mul_zero] at w605702; linarith
  set ε := δ / M with w657258
  have hε0 : 0 < ε := div_pos w522544 w646646
  have w316566 : ε ≤ 1 := (div_le_one w646646).2 w304762
  have w883822 : ε ≤ ‖lam‖ := (div_le_iff₀ w646646).2 (by linarith [w605702])
  have w456419 : δ = ε * M := by rw [w657258]; field_simp
  have w036682 : 2 ^ (e + 4) * M ^ 2 * r ≤ ε ^ (2 * e + 2) := by
    have w792005 : 0 < 2 ^ (e + 4) * (w145145 * (2 + w230289) ^ w806956) ^ (2 * e + 4) * u ^ ((w927134 + 1) * w806956 * (2 * e + 4)) :=
      mul_pos (mul_pos (by positivity) (pow_pos (mul_pos w557209 (pow_pos (by linarith) _)) _))
        (pow_pos (by linarith) _)
    have h1 : r * (2 ^ (e + 4) * M ^ (2 * e + 4)) ≤ δ ^ (2 * e + 2) :=
      (mul_le_mul_of_nonneg_left w344452 hr.le).trans ((le_div_iff₀ w792005).1 w858070)
    rw [w456419, mul_pow ε M (2 * e + 2)] at h1
    have hMp : 0 < M ^ (2 * e + 2) := pow_pos w646646 _
    have : 2 ^ (e + 4) * M ^ 2 * r * M ^ (2 * e + 2) ≤ ε ^ (2 * e + 2) * M ^ (2 * e + 2) := by
      calc _ = r * (2 ^ (e + 4) * M ^ (2 * e + 4)) := by ring
        _ ≤ _ := h1
    exact le_of_mul_le_mul_right this hMp
  exact w544629 Z N e S hp hr hM1 hε0 w316566 w456419 w883822 w036682 w528889 w189167 w603897 w231722 w826752 w332101

theorem w383983 : w823593 := by
  intro n N e Z S
  obtain ⟨C, D, K, hC, hK, hloc⟩ := w245740 Z N e S
  obtain ⟨C₀, D₀, w846333⟩ := w127987 Z
  refine ⟨w982830 Z, ?_, ?_⟩
  · intro p hp U t ht hpU htp
    have hδ : 0 < ‖MvPolynomial.eval p.1 Z.w739387‖ := norm_pos_iff.mpr hp.2
    have hu := w282109 p.1
    have hr : 0 < ‖MvPolynomial.eval p.1 Z.w739387‖ ^ K / (C * (2 + w142498 p.1) ^ D) := by
      have : 0 < 2 + w142498 p.1 := by linarith
      positivity
    obtain ⟨t', ρ, hρ, -, huniq⟩ := hloc p hp _ hr le_rfl
    have hcont : ContinuousAt t p.1 := (ht.2.1.differentiableAt (ht.1.mem_nhds hpU)).continuousAt
    have h1 : ∀ᶠ q : v506607 n × ℂ in 𝓝 p, q.1 ∈ ball p.1 (‖MvPolynomial.eval p.1 Z.w739387‖ ^ K /
          (C * (2 + w142498 p.1) ^ D)) ∧ ‖q.2 - p.2‖ ≤ ρ ∧ q.1 ∈ U ∧
        ‖t q.1 - p.2‖ ≤ ρ := by
      have hA : ∀ᶠ q : v506607 n × ℂ in 𝓝 p, q.1 ∈ ball p.1 (‖MvPolynomial.eval p.1 Z.w739387‖ ^ K /
          (C * (2 + w142498 p.1) ^ D)) :=
        continuous_fst.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
      have hB : ∀ᶠ q : v506607 n × ℂ in 𝓝 p, q.2 ∈ closedBall p.2 ρ :=
        continuous_snd.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hρ)
      have hC' : ∀ᶠ q : v506607 n × ℂ in 𝓝 p, q.1 ∈ U :=
        continuous_fst.continuousAt.preimage_mem_nhds (ht.1.mem_nhds hpU)
      have hD : ∀ᶠ q : v506607 n × ℂ in 𝓝 p, t q.1 ∈ closedBall p.2 ρ := by
        have : ContinuousAt (fun q : v506607 n × ℂ => t q.1) p := hcont.comp continuous_fst.continuousAt
        exact this.preimage_mem_nhds (by rw [htp]; exact closedBall_mem_nhds _ hρ)
      filter_upwards [hA, hB, hC', hD] with q hA hB hC' hD
      exact ⟨hA, mem_closedBall_iff_norm.mp hB, hC', mem_closedBall_iff_norm.mp hD⟩
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with q ⟨w094685, w423175, hq3, hq4⟩ hq
    rw [huniq q.1 w094685 q.2 w423175 hq.1, huniq q.1 w094685 (t q.1) hq4 (ht.2.2 q.1 hq3).1]
  · filter_upwards [w876983.w281254 C₀ C D₀ D K hK hC] with a ha p hp
    have hδ : 0 < ‖MvPolynomial.eval p.1 Z.w739387‖ := norm_pos_iff.mpr hp.2
    have hu := w282109 p.1
    obtain ⟨h1, h2, h3⟩ := ha _ _ hu hδ (w846333 p hp).1
    refine ⟨h2, (w846333 p hp).2.trans h1, ?_⟩
    have w328243 : 0 < Z.w938749 a p.1 := by
      have : 0 < 2 + w142498 p.1 := by linarith
      unfold v748001.w938749; positivity
    obtain ⟨t, ρ, hρ, w031074, -⟩ := hloc p hp (Z.w938749 a p.1) w328243 h3
    exact ⟨t, w031074⟩

end w439130.w772194

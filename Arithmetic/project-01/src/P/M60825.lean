import P.M80857

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w819200

theorem w506890 {g : ℕ} {c c' : ℝ} {τ : w300491 g} (h : v354052 c τ) (hc : c' ≤ c) (hc' : 0 ≤ c') :
    v354052 c' τ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hy : ∀ i, 0 ≤ (τ i i).im := fun i => hc'.trans (hc.trans (h2 i))
  refine ⟨h1, fun i => hc.trans (h2 i), fun i j => ?_, fun m => ?_, h5⟩
  · exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h3 i j)
  · have : 0 ≤ ∑ i, (τ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hy i) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right hc this).trans (h4 m)

theorem w614586 {g : ℕ} {c : ℝ} {τ : w300491 g} (h : v354052 c τ) (hc : 0 < c) (a b : Fin g) :
    |(τ a b).im| ≤ w893002 τ / c := by
  obtain ⟨-, h2, h3, -, -⟩ := h
  have k : (τ a a).im ≤ w893002 τ :=
    Finset.single_le_sum (f := fun i => (τ i i).im) (fun i _ => hc.le.trans (h2 i)) (Finset.mem_univ a)
  rw [le_div_iff₀ hc, mul_comm]
  exact (h3 a b).trans k

theorem w247702 {g : ℕ} (S : Matrix (Fin g) (Fin g) ℝ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ a b, |S a b| ≤ B)
    (i j : Fin g ⊕ Fin g) : |v509967 S i j| ≤ B := by
  rcases i with a | a <;> rcases j with b | b <;> simp [v509967, hB, h]

end w819200

open w819200 in
theorem w591265 (w573056 : v972529) (w224482 : w005260) (w657061 : v011509) : w878357 := by
  intro g M 𝒯 hlv
  obtain ⟨w646646, -, c, c', η, w911698, w601026, -, w418967, -, hbase⟩ := hlv
  have hc0 : 0 < c := w911698.trans_le w601026
  obtain ⟨C, δ, hδ, w554030⟩ := hbase.decay
  obtain ⟨c'', w892807, hS⟩ := w224482 g c hc0
  set N : ℕ := 4 ^ g with hN
  set K0 : ℝ := Real.log (C / δ ^ N) with hK0
  set K1 : ℝ := (1 + |K0|) / δ with hK1
  have w822689 : 0 < K1 := by positivity
  refine ⟨c, K1 + 1 / c'' + K1 / c, hc0, fun τ hτ T hT Y hY hineq => ?_⟩
  obtain ⟨γ, hγ⟩ := w418967 τ hτ
  set σ := v089970 γ.1 τ with hσ
  have hσ' : v354052 c' σ := w506890 hγ w601026 w911698.le
  obtain ⟨⟨i₀, hi₀⟩, w155199, w958299⟩ := w554030 σ hσ'
  obtain ⟨π, ζ, hζ, w651083, hmono⟩ := hbase.mono γ
  obtain ⟨s, -, w868546⟩ := hmono τ hτ
  have w825379 : ∀ i, w814753 M σ (π i) = s * ζ i * w814753 M τ i := w868546
  have hζ1 : ∀ i, ‖ζ i‖ = 1 := fun i =>
    norm_eq_one_of_pow_eq_one (hζ i) (by positivity)
  have hn : ‖w814753 M σ‖ ≤ ‖s‖ * ‖w814753 M τ‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have e : w814753 M σ j = s * ζ (π.symm j) * w814753 M τ (π.symm j) := by
      rw [← w868546, Equiv.apply_symm_apply]
    rw [e, norm_mul, norm_mul, hζ1, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (w814753 M τ) _) (norm_nonneg _)
  have w613870 : ‖w344779 M (T.map π.toEmbedding) σ‖ = ‖s‖ ^ N * ‖w344779 M T τ‖ := by
    simp only [w344779, Finset.prod_map, Equiv.toEmbedding_apply]
    rw [norm_prod, norm_prod]
    simp only [w825379, norm_mul, hζ1, mul_one]
    rw [Finset.prod_mul_distrib, Finset.prod_const, hbase.card T hT]
  have hd := w958299 _ (w651083 T hT)
  have w057238 : δ ≤ ‖w814753 M σ‖ := hi₀.trans (norm_le_pi_norm (w814753 M σ) i₀)
  have hC : 0 < C := hδ.trans_le (hi₀.trans (w155199 i₀))
  set t := w893002 σ with ht
  have w082701 : (∑ i, (σ i i).im) = t := rfl
  rw [w082701] at hd
  have e1 : Real.exp (-Y) * δ ^ N ≤ C * Real.exp (-(δ * t)) := by
    have w456038 : δ ^ N ≤ (‖s‖ * ‖w814753 M τ‖) ^ N := pow_le_pow_left₀ hδ.le (w057238.trans hn) N
    have w475049 : Real.exp (-Y) * (‖s‖ * ‖w814753 M τ‖) ^ N ≤ ‖w344779 M (T.map π.toEmbedding) σ‖ := by
      rw [w613870]
      have k := mul_le_mul_of_nonneg_left hineq (pow_nonneg (norm_nonneg s) N)
      calc Real.exp (-Y) * (‖s‖ * ‖w814753 M τ‖) ^ N = ‖s‖ ^ N * (Real.exp (-Y) * ‖w814753 M τ‖ ^ N) := by ring
        _ ≤ ‖s‖ ^ N * ‖w344779 M T τ‖ := k
    calc Real.exp (-Y) * δ ^ N ≤ Real.exp (-Y) * (‖s‖ * ‖w814753 M τ‖) ^ N :=
          mul_le_mul_of_nonneg_left w456038 (Real.exp_pos _).le
      _ ≤ _ := w475049
      _ ≤ _ := hd
  have e2 : Real.exp (δ * t - Y) * δ ^ N ≤ C := by
    have k := mul_le_mul_of_nonneg_right e1 (Real.exp_pos (δ * t)).le
    have x1 : Real.exp (δ * t - Y) = Real.exp (-Y) * Real.exp (δ * t) := by
      rw [← Real.exp_add]; ring_nf
    have w838305 : C * Real.exp (-(δ * t)) * Real.exp (δ * t) = C := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [x1]
    calc Real.exp (-Y) * Real.exp (δ * t) * δ ^ N = Real.exp (-Y) * δ ^ N * Real.exp (δ * t) := by ring
      _ ≤ C * Real.exp (-(δ * t)) * Real.exp (δ * t) := k
      _ = C := w838305
  have w694113 : Real.exp (δ * t - Y) ≤ C / δ ^ N := by
    rw [le_div_iff₀ (by positivity)]
    exact e2
  have w033666 : δ * t - Y ≤ K0 := by
    have := Real.log_le_log (Real.exp_pos _) w694113
    rwa [Real.log_exp] at this
  have htY : t ≤ K1 * (1 + Y) := by
    rw [hK1, div_mul_eq_mul_div, le_div_iff₀ hδ]
    have := le_abs_self K0
    nlinarith [abs_nonneg K0]
  refine ⟨γ, hγ, ?_, fun i j => ?_⟩
  · have : 0 ≤ (1 / c'' + K1 / c) * (1 + Y) := by positivity
    nlinarith
  · obtain ⟨-, hS2⟩ := hS σ hγ
    have w456038 : |(w040329 σ + v509967 (σ.map im)) i j| ≤ 1 / c'' := by
      rw [le_div_iff₀ w892807, mul_comm]
      exact hS2 i j
    have w475049 : |v509967 (σ.map im) i j| ≤ t / c :=
      w247702 _ (div_nonneg (Finset.sum_nonneg fun k _ => hc0.le.trans (hγ.2.1 k)) hc0.le)
        (fun a b => by rw [Matrix.map_apply]; exact w614586 hγ hc0 a b) i j
    have w303567 : |w040329 σ i j| ≤ |(w040329 σ + v509967 (σ.map im)) i j| + |v509967 (σ.map im) i j| := by
      have := abs_sub (w040329 σ i j + v509967 (σ.map im) i j) (v509967 (σ.map im) i j)
      simp only [Matrix.add_apply] at this ⊢
      simpa using this
    have w824431 : t / c ≤ K1 / c * (1 + Y) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc0]
      exact htY
    have w353047 : 1 / c'' ≤ 1 / c'' * (1 + Y) := le_mul_of_one_le_right (by positivity) (by linarith)
    have w629055 : 0 ≤ K1 * (1 + Y) := by positivity
    nlinarith

end w810138

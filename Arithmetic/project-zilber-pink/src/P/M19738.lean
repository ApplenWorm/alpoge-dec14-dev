import P.M42829
import P.M60624
import P.M80572
import P.M98444
import P.M57869
import P.M97268

set_option autoImplicit false
noncomputable section
namespace w837530.v821721
open Matrix Complex MvPolynomial w581521 w175273 w175273.w129794 w175273.S w892357
open w228282 (co w833695 v708981)
open w581521.w964983 (v376252)
variable {n g r : ℕ} {D : w194980 n} {μ₀ : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} {e : v200799 D μ₀ r B 𝔲} {W : Set (B.P r)}

theorem w341602 (a : w481439) (w : W ⊆ B.X r) (M : ℕ) (k) : w964983 W fun z => co M z.1 k := fun _ _ Φ v h m =>
  (((a.b.hB1 g r).1 _ (w m.self_of_nhds).1).2.2.1 _).comp (f := fun v i j => (Φ v).1 i j)
    (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.1 h (.inl (i, j)))
theorem w422249 (y : w037870) (w : W ⊆ B.X r) {f} (hf : B.D.w750543 f) : w964983 W fun z => f z.2 := fun _ _ Φ v h m =>
  let ⟨_, p, q⟩ := ((y.w257646 B.D).2.1 f hf).2.1
  ((p _ ⟨_, (w m.self_of_nhds).2, rfl⟩).comp (f := fun v => B.D.co B.D.y₀ (Φ v).2)
    (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 h (.inr i))).congr (m.mono fun _ m => (q _ (w m).2).symm)
def w942729 (T : w810138.w300491 (g + r)) : ℝ := ∑ p : Fin r × Fin r, |(w833695 T p.1 p.2).im|
theorem w979350 (a : w481439) (w109143 : w781405) (fx : w935359) (im : w710694) (h₀ : μ₀ ∈ w715738 D) {q σ} (N : w761908 e q σ) {b δ k : ℕ} (sr : w413510 e b) {Γ}
    {s : Finset (w295602 n ℚ)} {f : w295602 n ℚ → w196953 D μ₀ → ℂ} (hf : ∀ χ ∈ s, w384056 δ χ ∧ w232148 D μ₀ Γ k χ (f χ)) : ∃ C c : ℝ, ∀ μ ∈ v202846 D μ₀, ∃ F,
      w012146 D μ₀ μ F ∧ ‖∑ χ ∈ s, f χ F‖ ≤ C * Real.exp (w942729 (e.σ μ).1) ^ (8 * b * δ * b) ∧
        ‖w743629 σ (of F)‖ ^ 2 * (w492105 (e.σ μ).1 * v376252 B.D (e.σ μ).2 ^ q) = c := by
  have m₀ : μ₀ ∈ v202846 D μ₀ := mem_connectedComponentIn h₀
  obtain ⟨_, _, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨F, f1⟩ : ∃ F, w012146 D μ₀ μ₀ F := let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ m₀).2; ⟨_, l⟩
  choose! C hC using fun χ m => (hf χ m).2.bdd _ _ f1
  refine ⟨(∑ χ ∈ s, C χ) * Real.exp (w942729 (e.σ μ₀).1) ^ (8 * b * δ * b), ‖w743629 σ (of F)‖ ^ 2 * (w492105 (e.σ μ₀).1 * v376252 B.D (e.σ μ₀).2 ^ q),
    fun μ m => ?_⟩
  obtain ⟨A, t, a1, a2, a3, -, w531508⟩ := (hi μ m).2
  obtain ⟨w560602, w531508⟩ := w531508 F f1
  have c := (G D ℂ 2).smul_mem I (v801397 a2)
  have sh := w205455.shift e a.G.f.w079153 a.l.w057649 a.l.w751528 w109143 h₀ w560602.1 c
  rw [add_mulVec, one_mulVec, w581521.L.w605519, w738394.v310244 e a.l.w751528 w560602.1 a.l.w057649 a.G.f.w079153 c, neg_neg, ← a3] at sh
  obtain ⟨s1, s2, -, w624511⟩ := sh
  refine ⟨_, w531508, ?_, ?_⟩
  swap
  · erw [N.idx _ _ w560602 _ (neg_mem c), w492105, s1, s2]
    exact N.nm _ _ f1 _ (v449048 a1) _ w560602.1 (by erw [mulVec_mulVec, mul_eq_one_comm.1 (w205455.w171211 a1).2, one_mulVec])
  have p : ∀ T : w810138.w300491 (g + r), 0 ≤ w942729 T := fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have p' : ∀ (T : w810138.w300491 (g + r)) i j, |(w833695 T i j).im| ≤ w942729 T := fun T i j =>
    Finset.single_le_sum (f := fun p : Fin r × Fin r => |(w833695 T p.1 p.2).im|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))
  have tb := sr.2.2.2 t a2 _ (add_nonneg (p (e.σ μ₀).1) (p (e.σ μ).1)) fun i j => by
    have k : ∀ i j, |w205455.w582664 (w205455.w723876 e ℝ t) i j| ≤ w942729 (e.σ μ₀).1 + w942729 (e.σ μ).1 := fun i j => by
      have u := congrArg Complex.im (congrFun₂ w624511 i j)
      have v := congrFun₂ (w205455.w963695 e a.G.f.w079153 a.l.w057649 a.l.w751528 a1 m₀) i j
      rw [map_smul, show w205455.w723876 e ℂ (v337716 t) = _ from (w205455.w917594 e ofRealHom.toAddMonoidHom t).symm] at u
      rw [show w205455.w582664 (w205455.w723876 e ℝ t) i j = (w833695 (e.σ μ).1 i j).im - (w833695 (e.σ μ₀).1 i j).im by
        rw [u, ← show _ = (w833695 (e.σ μ₀).1 i j).im from v]; simp [w205455.w582664, v708981]]
      exact (abs_sub _ _).trans ((add_le_add (p' _ i j) (p' _ i j)).trans_eq (add_comm _ _))
    rw [show ∑ l, _ = w205455.w723876 e ℝ t i j by simp [w205455.w723876, Fintype.linearCombination_apply, Matrix.sum_apply, w246276],
      w205455.v201174.1 ((w205455.w836295 e t).symm.trans ((congrArg _ a2).trans (map_smul _ _ _)))]
    have := add_nonneg (p (e.σ μ₀).1) (p (e.σ μ).1)
    obtain ⟨i | i | i, rfl⟩ := (w228282.w694113 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (w228282.w694113 g r).surjective j <;>
      simp [w228282.v602622, w228282.w683382, k, this]
  rw [mul_assoc, ← mul_pow, ← Real.exp_add, ← Real.exp_nat_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ u => ?_)
  erw [(hf χ u).2.index _ (neg_mem c) _ _ w560602, norm_mul, mul_comm]
  refine mul_le_mul (hC χ u _ (v449048 a1)) ((norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)) (norm_nonneg _)
    ((norm_nonneg _).trans (hC χ u _ a1))
  have S0 := add_nonneg (p (e.σ μ₀).1) (p (e.σ μ).1)
  generalize w942729 (e.σ μ₀).1 + w942729 (e.σ μ).1 = S at tb S0
  rw [norm_mul, show ((8 * b * δ * b : ℕ) : ℝ) * S = 8 * (b * (δ * (b * S))) by push_cast; ring]
  have z : ∀ i, ‖w175273.v508012 ℂ χ i * (-(I • v337716 t)) i‖ ≤ δ * (b * S) := fun i => by
    rw [norm_mul]
    refine mul_le_mul ?_ (by simpa [v337716] using tb i) (norm_nonneg _) δ.cast_nonneg
    rw [w175273.v508012, norm_ratCast]
    exact_mod_cast w399838.B.w062816 ((hf χ u).1 i)
  refine mul_le_mul (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_le_four]) ((norm_sum_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => z i).trans ?_)) (norm_nonneg _) (by norm_num)
  rw [nsmul_eq_mul, Finset.card_fin]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 sr.1) (by positivity)

theorem w426179 (a : w481439) (y : w037870) (w109143 : w781405) (fx : w935359) (im : w710694) (w962180 : w876214) : w848704 := by
  intro n D μ₀ h₀ g r B 𝔲 e M κ _ t Λ Γ a₁ a₂ j b 𝒥 w774495 l1 w079641 w166225 sr fs sc lw sp δ F ⟨k, kl, s, f, w085608, f2⟩ μ₁ m₁ w042989
  obtain ⟨q, σ, N⟩ := w962180 n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨f, hf, f2⟩ : ∃ f : w295602 n ℚ → w196953 D μ₀ → ℂ, (∀ χ ∈ s, w384056 δ χ ∧ w232148 D μ₀ Γ k χ (f χ)) ∧
      ∀ μ F', w012146 D μ₀ μ F' → (F μ = 0 ↔ ∑ χ ∈ s, f χ F' = 0) :=
    ⟨f, fun χ m => let ⟨u, v, _⟩ := w085608 χ m; ⟨u, v.1, v.2, v.3, v.4, v.5⟩, f2⟩
  obtain ⟨l, _, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨C₀, c₀, fb⟩ := w979350 a w109143 fx im h₀ N sr hf
  choose! F₁ f1 w207706 w816711 using fb
  have X : ∀ μ ∈ v202846 D μ₀, e.σ μ ∈ B.X r := fun μ m => ((e.pt μ _).1 ⟨m, rfl⟩).1
  obtain ⟨ψ, p⟩ : ∃ ψ : B.P r → ℂ, ∀ μ F, w012146 D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * w743629 σ (of F) ^ k := by
    refine ⟨fun z => (∑ χ ∈ s, f χ (F₁ (l (w228282.w779923 z.1, v337716 z.2)))) ^ q * w743629 σ (of (F₁ (l (w228282.w779923 z.1, v337716 z.2)))) ^ k, fun μ F h => ?_⟩
    obtain ⟨u, u0, u1⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ h.1).1 _ _ h (f1 μ h.1)
    simp only [← (hi μ h.1).1]
    rw [← Finset.sum_congr rfl fun χ m => (hf χ m).2.wt μ F h u u0, ← Finset.sum_mul, u1, N.wt, show F₁ μ = (of F * u :) from u1]
    ring
  obtain ⟨k₁, w456038, h, h1, h2, C₁, h3⟩ := fs.w609506 _ (X _ m₁).1
  obtain ⟨⟨C₂, w247127⟩, C₃, w187560⟩ := And.intro fs.low sc.low
  obtain ⟨a2, w271445, w513829, ht⟩ := sc.w499379
  have a1 := fs.law.1
  have n0 : ∀ z ∈ B.X r, co M z.1 ≠ 0 ∧ t z.2 ≠ 0 ∧ 𝒥 z.2 ≠ 0 := fun z m => ⟨fun o => (w247127 _ m.1).not_gt (by simp [o]),
    fun o => (w187560 _ m.2).not_gt (by simp [o, a2.ne']), fun o => (w187560 _ m.2).not_gt (by simp [o])⟩
  have n1 : ∀ z ∈ B.X r, w228768 (co M) t z ≠ 0 := fun z m => norm_pos_iff.1
    ((mul_pos (norm_pos_iff.2 (n0 z m).1) (norm_pos_iff.2 (n0 z m).2.1)).trans_le (w567960 _ _))
  obtain ⟨c, c0⟩ := Function.ne_iff.1 (n1 _ (X _ m₁))
  replace c0 := mul_ne_zero_iff.1 c0
  have w : e.σ '' v202846 D μ₀ ⊆ B.X r := Set.image_subset_iff.2 X
  obtain ⟨N₀, w314287⟩ : ∃ N, N = 8 * b * δ * b * (q * (a₁ * j)) := ⟨_, rfl⟩
  obtain ⟨d₁, d1⟩ : ∃ N, N = 2 * (k * a₁ * j) + k₁ * (r * r * N₀) := ⟨_, rfl⟩
  obtain ⟨d₂, d2⟩ : ∃ N, N = a₂ * (q * (k * a₁)) := ⟨_, rfl⟩
  refine ⟨d₁ + d₂ + 1, fun z => ψ z ^ (a₁ * j) / 𝒥 z.2 ^ (q * (k * a₁)) *
    (eval (co M z.1) h ^ (r * r * N₀) * (co M z.1 c.1 ^ (d₂ + 1) * t z.2 c.2 ^ (d₁ + 1))), Nat.succ_pos _, ?_, fun ι _ Φ v u m => ?_,
    ⟨?_, C₀ ^ (q * (a₁ * j)) * C₁ ^ (r * r * N₀) * √((c₀ * C₂) ^ (k * a₁ * j) * C₃ ^ (q * (k * a₁))), ?_⟩, ?_, fun μ m o => ?_⟩
  · have w747348 : ∀ {x i}, x ≤ b → w299695.Le i (δ + b) x := fun h => .v570375 (h.trans le_add_self)
    have w583709 : ∀ {x i}, x ≤ δ → w299695.Le i (δ + b) x := fun h => .v570375 (h.trans le_self_add)
    have w462446 : ∀ {i}, w299695.Le (i + 1) (δ + b) q := ((w747348 sr.2.1).add .v952775).v558824 N.le.2
    rw [d1, d2, w314287]
    exact w299695.w938564 (w774495.mono le_add_self) (.add (.add (.add (.mul .v952775 (.mul (.mul (w583709 kl) (w747348 l1)) (w747348 w166225))) (.mul (w747348 w456038) (.mul
      (.mul (w747348 sr.2.1) (w747348 sr.2.1)) (.mul (.mul (.mul (.mul .v952775 (w747348 le_rfl)) (w583709 le_rfl)) (w747348 le_rfl)) (.mul w462446 (.mul (w747348 l1) (w747348 w166225)))))))
        (.mul (w747348 w079641) (.mul w462446 (.mul (w583709 kl) (w747348 l1))))) .v952775)
  · exact (((w300760 fx h₀ (fun χ m => (hf χ m).2) p u m).pow _).div ((w422249 y w w513829 ι Φ v u m).pow _)
      (pow_ne_zero _ (n0 _ (w m.self_of_nhds)).2.2)).mul (((w228282.w468798.P.w239122 (analyticAt_pi_iff.2 fun k => w341602 a w M k ι Φ v u m) h).pow _).mul
        (((w341602 a w M _ ι Φ v u m).pow _).mul ((w422249 y w (ht _) ι Φ v u m).pow _)))
  · rintro _ ⟨μ, m, rfl⟩ _ ⟨μ', m', rfl⟩ s₀ o
    obtain ⟨γ, u, rfl⟩ := sp μ m μ' m' ⟨s₀, fun z => n1 _ (X _ m') (by rw [o, z, zero_smul]), o⟩
    obtain ⟨u0, β, u1, δ, w780697, w991243, u4⟩ := lw γ u
    obtain ⟨v1, v2⟩ := N.law _ _ (f1 _ m') γ β δ (fs.law.2 β u1).1 (sc.law δ w780697).1 w991243 u4 μ m rfl
    obtain ⟨s₁, e1, e2⟩ := (fs.law.2 β u1).2 _ (X μ m).1
    obtain ⟨s₂, w694113, w033666⟩ := (sc.law δ w780697).2 _ (X μ m).2
    have w847787 := (n0 _ (X _ m')).2.2
    simp only [p _ _ (f1 _ m'), p _ _ ((w399734 u0 m).2 (f1 _ m'))]
    rw [Finset.sum_congr rfl fun χ m => (hf χ m).2.inv γ u _ _ (f1 _ m'), ← v2]
    rw [v1] at o w847787 ⊢
    obtain rfl : s₀ = s₁ * s₂ := smul_left_injective ℂ (n1 _ (X μ m)) (o.symm.trans (funext fun i => by
      simp only [w228768, v481252, e1, w694113, Pi.smul_apply, smul_eq_mul]; ring))
    simp only [v481252, e1, w694113, w479638 h1, Pi.smul_apply, smul_eq_mul] at w847787 ⊢
    rw [← mul_assoc (_ ^ (d₁ + d₂ + 1)), ← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ w847787) (pow_ne_zero _ (n0 _ (X μ m)).2.2)]
    have : ∀ A S d J x x' H U V : ℂ, s₁ ^ (2 * a₁) = d ^ a₁ → s₂ ^ a₂ * x' = J ^ j * x →
        (A ^ q * (S * d * J ^ q) ^ k) ^ (a₁ * j) * ((s₁ ^ k₁ * H) ^ (r * r * N₀) * ((s₁ * U) ^ (d₂ + 1) * (s₂ * V) ^ (d₁ + 1))) * x ^ (q * (k * a₁)) =
        (s₁ * s₂) ^ (d₁ + d₂ + 1) * (A ^ q * S ^ k) ^ (a₁ * j) * (H ^ (r * r * N₀) * (U ^ (d₂ + 1) * V ^ (d₁ + 1))) * x' ^ (q * (k * a₁)) :=
      fun A S d J x x' H U V e2 w033666 => calc
        _ = (A ^ q * S ^ k) ^ (a₁ * j) * ((s₁ ^ k₁ * H) ^ (r * r * N₀) * ((s₁ * U) ^ (d₂ + 1) * (s₂ * V) ^ (d₁ + 1))) *
          ((d ^ a₁) ^ (k * j) * (J ^ j * x) ^ (q * (k * a₁))) := by ring
        _ = _ := by rw [← e2, ← w033666, d1, d2]; ring
    exact this _ _ _ _ _ _ _ _ _ e2 w033666
  · rintro _ ⟨μ, m, rfl⟩
    have x := X μ m
    have w747348 := v952775 (x := k * a₁) (norm_nonneg _) (norm_nonneg _) (norm_ne_zero_iff.2 (n0 _ x).2.2) (w816711 μ m) (w247127 _ x.1) (w187560 _ x.2)
    have w583709 := pow_le_pow_left₀ (norm_nonneg _) (w207706 μ m) (q * (a₁ * j))
    have w462446 := Finset.prod_le_prod₀ (s := .univ) (fun (p : Fin r × Fin r) _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) fun p _ => h3 _ x.1 p.1 p.2
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← w942729, Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at w462446
    have w810668 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (co M (e.σ μ).1) c.1) (d₂ + 1))
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (t (e.σ μ).2) c.2) (d₁ + 1)) (by positivity) (by positivity)
    have w623347 := pow_le_pow_left₀ (by positivity) (w567960 (co M (e.σ μ).1) (t (e.σ μ).2)) (d₁ + d₂ + 1)
    have p0 : 0 ≤ C₀ := le_of_mul_le_mul_right ((zero_mul _).trans_le ((norm_nonneg _).trans (w207706 μ m))) (pow_pos (Real.exp_pos _) _)
    have w160042 := norm_pos_iff.2 (n0 _ x).1
    rw [mul_pow, ← pow_mul (Real.exp _), ← w314287] at w583709
    simp only [p _ _ (f1 μ m), norm_mul, norm_div, norm_pow]
    generalize w942729 (e.σ μ).1 = S, eval (co M (e.σ μ).1) h = H, w743629 σ (of (F₁ μ)) = V, ∑ χ ∈ s, f χ (F₁ μ) = φ at w747348 w583709 w462446 ⊢
    replace w462446 := pow_le_pow_left₀ (by positivity) w462446 N₀
    have p1 : 0 ≤ C₁ ^ (r * r * N₀) := le_of_mul_le_mul_right ((zero_mul _).trans_le (le_of_le_of_eq (le_trans (by positivity) w462446)
      (by rw [← pow_mul, mul_pow]))) (pow_pos (pow_pos w160042 k₁) (r * r * N₀))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left w623347 (by positivity))
    refine le_of_eq_of_le ?_ ((mul_le_mul (mul_le_mul ((mul_le_mul_of_nonneg_right w583709 (pow_nonneg (norm_nonneg H) (r * r * N₀))).trans
      (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left w462446 (pow_nonneg p0 (q * (a₁ * j)))))) w747348 (by positivity) ?_) w810668 (by positivity) ?_).trans_eq ?_)
    · ring
    · ring
    · rw [← pow_mul, mul_pow]; positivity
    · rw [← pow_mul, mul_pow C₁]; positivity
    · rw [d1, d2]; ring
  · simp [p _ _ (f1 _ m₁), ← f2 _ _ (f1 _ m₁), w042989, N.ne _ _ (f1 _ m₁), (n0 _ (X _ m₁)).2.2, h2, c0.1, c0.2]
  · simp [p _ _ (f1 _ m), (f2 _ _ (f1 _ m)).1 o, N.le.1.ne', a1.ne', w271445.ne']
end w837530.v821721

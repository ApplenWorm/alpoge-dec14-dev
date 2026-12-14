module
public import P.M53687
public import P.M81307
public import P.M99286
public import P.M41152
public import P.M93276
public import P.M72254

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w504676

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400 w920300.v307400.w567058

variable {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ]

theorem w385933 (e : w561867 Pl w776805 σ) (f : σ → ℝ) :
    ∑ α, f α = ∑ π, ∑ i : Fin 2, f (w109165 e π i) + ∑ i, f (e (Sum.inr i)) := by
  rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

theorem w303437 (e : w561867 Pl w776805 σ) (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) :
    w249205 n st = ∑ π, w249205 n (fun i => st (w109165 e π i)) + ∑ i, w081091 n (st (e (Sum.inr i))) (st (e (Sum.inr i))) := by
  unfold w249205
  exact w385933 e _

theorem w932058 (e : w561867 Pl w776805 σ) (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) :
    w216725 e n st = ∑ π, w216725 w581582 n (fun i => st (w109165 e π i)) := by
  unfold w216725
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [Fintype.sum_unique]
  rfl

theorem w197233 {x h P K ε : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hK : 1 ≤ K) (hε : 0 ≤ ε) (w316566 : ε ≤ 21)
    (hxh : x ≤ h + ε) (hP : h ^ 2 ≤ P) (h3 : h ^ 2 ≤ 3 * K) : x ^ 2 ≤ P + 30 * K * ε := by
  have h1 : h ≤ 4 * K := by nlinarith
  have h2 : x ^ 2 ≤ (h + ε) ^ 2 := pow_le_pow_left₀ hx hxh 2
  nlinarith

theorem w352442 {x w160042 S δ u M K T c : ℝ} (hT : 100 ≤ T) (w522544 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (w646646 : 0 ≤ M) (w432643 : M ≤ M ^ 2) (w463283 : M ≤ T) (hK1 : 1 ≤ K) (w315479 : M * K ≤ 2 * T ^ 2)
    (hc : 100000 ≤ c) (hx0 : 0 ≤ x) (w671926 : 0 ≤ w160042) (hx : x ≤ √w160042 + δ + 60 * M * u)
    (hA : w160042 ≤ S + 30 * M * K * (δ + 20 * u) + M * δ) (hS : S ≤ 2 * M * K) :
    x ^ 2 ≤ S + T ^ 10 * δ + c * (M ^ 2 * K + 1) * u := by
  have hK0 : 0 ≤ K := by linarith
  have hP0 : 0 ≤ M * K := mul_nonneg w646646 hK0
  have w518712 : M ≤ M ^ 2 * K := le_trans w432643 (le_mul_of_one_le_right (sq_nonneg M) hK1)
  have hPK : M * K ≤ M ^ 2 * K := mul_le_mul_of_nonneg_right w432643 hK0
  have w432594 : M ≤ M * K := le_mul_of_one_le_right w646646 hK1
  have w513286 : M * K * u ≤ M * K := mul_le_of_le_one_right hP0 hu1
  have w390344 : M * δ ≤ M := mul_le_of_le_one_right w646646 hδ1
  have w849476 : M * K * δ ≤ M * K := mul_le_of_le_one_right hP0 hδ1
  have hA' : w160042 ≤ S + 30 * (M * K * δ) + 600 * (M * K * u) + M * δ := by
    have : 30 * M * K * (δ + 20 * u) = 30 * (M * K * δ) + 600 * (M * K * u) := by ring
    linarith
  have hA1 : w160042 ≤ 700 * (M * K) := by linarith
  have hsq : √w160042 ≤ 700 * (M * K) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hs0 : 0 ≤ √w160042 := Real.sqrt_nonneg _
  have hx2 : x ^ 2 ≤ (√w160042 + (δ + 60 * M * u)) ^ 2 := pow_le_pow_left₀ hx0 (by linarith) 2
  have w354342 : (√w160042 + (δ + 60 * M * u)) ^ 2 =
      w160042 + 2 * (δ * √w160042) + 120 * (M * u * √w160042) + (δ + 60 * M * u) ^ 2 := by
    rw [add_sq, Real.sq_sqrt w671926]; ring
  have hc1 : δ * √w160042 ≤ 700 * (M * K * δ) + δ := by
    have := mul_le_mul_of_nonneg_left hsq w522544
    linarith [show δ * (700 * (M * K) + 1) = 700 * (M * K * δ) + δ by ring]
  have w503082 : 0 ≤ M * u := mul_nonneg w646646 hu0
  have w009678 : M * u * √w160042 ≤ 700 * (M ^ 2 * K * u) + M * u := by
    have := mul_le_mul_of_nonneg_left hsq w503082
    linarith [show M * u * (700 * (M * K) + 1) = 700 * (M ^ 2 * K * u) + M * u by ring]
  have w320979 : M * u ≤ M ^ 2 * K * u := mul_le_mul_of_nonneg_right w518712 hu0
  have w121004 : M * K * u ≤ M ^ 2 * K * u := mul_le_mul_of_nonneg_right hPK hu0
  have hE : (δ + 60 * M * u) ^ 2 ≤ δ + 120 * (M * δ) + 3600 * (M ^ 2 * K * u) := by
    have h1 : δ ^ 2 ≤ δ := by nlinarith
    have h2 : δ * (M * u) ≤ M * δ := by
      have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right w646646 hu1) w522544
      linarith [show δ * M = M * δ by ring]
    have h3 : M ^ 2 * u ^ 2 ≤ M ^ 2 * K * u := by
      have hu2 : u ^ 2 ≤ u := by nlinarith
      have := mul_le_mul_of_nonneg_left hu2 (sq_nonneg M)
      have h4 : M ^ 2 * u ≤ M ^ 2 * K * u :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg M) hK1) hu0
      linarith
    have : (δ + 60 * M * u) ^ 2 = δ ^ 2 + 120 * (δ * (M * u)) + 3600 * (M ^ 2 * u ^ 2) := by ring
    linarith
  have w957931 : 4000 * T ^ 2 ≤ T ^ 10 := by
    have : T ^ 10 = T ^ 2 * T ^ 8 := by ring
    have w376869 : (4000 : ℝ) ≤ T ^ 8 := by
      calc (4000 : ℝ) ≤ 100 ^ 8 := by norm_num
        _ ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
    rw [this]; nlinarith [sq_nonneg T]
  have w206912 : M ≤ T ^ 2 := by nlinarith
  have w618596 : 1430 * (M * K * δ) + 121 * (M * δ) + 3 * δ ≤ T ^ 10 * δ := by
    have h1 : 1430 * (M * K) + 121 * M + 3 ≤ T ^ 10 := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 w522544
    linarith [show (1430 * (M * K) + 121 * M + 3) * δ = 1430 * (M * K * δ) + 121 * (M * δ) + 3 * δ by ring]
  have w547309 : 0 ≤ M ^ 2 * K * u := by positivity
  have hcu : 100000 * (M ^ 2 * K * u) ≤ c * (M ^ 2 * K + 1) * u := by
    have h1 : c * (M ^ 2 * K + 1) * u = c * (M ^ 2 * K * u) + c * u := by ring
    have h2 := mul_le_mul_of_nonneg_right hc w547309
    have h3 : 0 ≤ c * u := mul_nonneg (by linarith) hu0
    linarith
  linarith

theorem w813500 {m hi t : ℝ} (hm : 0 ≤ m) (hhi : 0 < hi) (h4 : 4 * hi ≤ t) :
    2 * m * hi ^ 2 * Real.log 2 / t ^ 2 ≤ m := by
  have ht : 0 < t := by linarith
  have hl : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have w308160 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have w306891 : 16 * hi ^ 2 ≤ t ^ 2 := by nlinarith
  nlinarith [mul_nonneg hm (sq_nonneg hi), mul_nonneg (mul_nonneg hm (sq_nonneg hi)) w308160.le]

theorem w779989 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (X : w131897 → Box Q) (hX : w369767 X) (α : σ) :
    w369767 fun o => X o α := by
  let φ : Box Q →+ ZMod (Q α) := Pi.evalAddMonoidHom (fun β => ZMod (Q β)) α
  have hφ : Function.Surjective φ := fun y => ⟨Pi.single α y, by simp [φ]⟩
  exact v477383.w723595 (w276165 φ hφ) X hX

theorem w707325 (e : w561867 Pl w776805 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (X : w131897 → Box Q) (hX : w369767 X)
    (π : Pl) : w369767 fun o (i : Fin 2) => X o (w109165 e π i) := by
  let φ : Box Q →+ ∀ i : Fin 2, ZMod (Q (w109165 e π i)) :=
    { toFun := fun x i => x (w109165 e π i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact v477383.w723595 (w276165 φ (w177099 e π)) X hX

end w920300.w504676

namespace w920300.v307400.w816737

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400
open w920300.v307400.w567058 w920300.w504676

theorem w492734 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, v477383.w318935 ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) →
      w225675 ((v477383.w482450 hν (s, 1) σ' R fun v => w479061 e (fun α => (J α).tow223076.tow889322) (ν v)).Y
              (fun o => w961946 (B' o) (Z o))) ^ 2 ≤
        w249205 sc.n st - 2 * w216725 e sc.n st / (k * σ') +
          2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 + (sc.T ^ c₁)⁻¹ +
          c * ((Fintype.card σ : ℝ) ^ 2 * (m + 1) + 1) / σ' ∧
      w225675 ((v477383.w482450 hν (s, 1) σ' R fun v => w479061 e (fun α => (J α).tow223076.tow889322) (ν v)).Y
              (fun o => w961946 (B' o) (Z o))) ^ 2 ≤ w249205 sc.n st + Fintype.card Pl * m + (sc.T ^ c₁)⁻¹ +
              c * ((Fintype.card σ : ℝ) ^ 2 * (m + 1) + 1) / σ' := by
  obtain ⟨w929975, hA⟩ := w464474 hS (c₁ + 10)
  obtain ⟨w010438, hB⟩ := w418227 hS (c₁ + 10)
  obtain ⟨w591178, hC⟩ := w952485 (c₁ + 10)
  refine ⟨max (max w929975 w010438) (max w591178 100000), ?_⟩
  intro c hc w sc g hR hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hs hhi hlh J k ν hν w809222 w602379 w198784
    σ' w900041 w733617 w293437 hΛ R hR1 w043364 s hs' w944985 B' Z w182151
  have w970366 : w929975 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have w536415 : w010438 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have w772902 : w591178 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc0 : 100000 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  set X : w131897 → Box Q := fun o => w961946 (B' o) (Z o) with w660390
  have hX : w369767 X := v477383.w723595 w876560 (v908891 B' Z) w182151
  have hT : 100 ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have hσ1 : (1 : ℝ) ≤ σ' := by exact_mod_cast w900041
  have w206306 : 1 ≤ lo := le_trans hσ1 w733617
  have w094699 : 0 < hi := by linarith
  have w532320 : (3 : ℝ) ≤ k := by exact_mod_cast w809222
  have w976300 : (0 : ℝ) < k * σ' := by positivity
  obtain ⟨w234552, w870743, w075526, w119461⟩ := w303534 (by omega : 1 ≤ c) hCS hs w206306 hhi
  have w186581 : ∀ π, w249205 sc.n (fun i => st (w109165 e π i)) ≤ 2 * m ∧
      0 ≤ w216725 w581582 sc.n (fun i => st (w109165 e π i)) := fun π => by
    obtain ⟨h1, h2, -, -⟩ := w303534 (by omega : 1 ≤ c) (w314683 e hCS π)
      (fun i j μ h => hs _ j μ h) w206306 hhi
    refine ⟨?_, h2⟩
    simpa using h1
  set δ : ℝ := (sc.T ^ (c₁ + 10))⁻¹ with w285423
  have w522544 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
  have hu0 : (0 : ℝ) ≤ 1 / (σ' : ℝ) := by positivity
  have hu1 : 1 / (σ' : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hσ1
  have w235963 : 2 * (m : ℝ) * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ m := w813500 (by positivity) w094699 w293437
  have w952928 : ∀ π, w225675 ((v477383.w482450 hν (s, 1) σ' R fun v =>
        w479061 w581582 (fun i => (J (w109165 e π i)).tow223076.tow889322) (ν v)).Y (fun o i => X o (w109165 e π i))) ^ 2 ≤
      (w249205 sc.n (fun i => st (w109165 e π i)) - 2 * w216725 w581582 sc.n (fun i => st (w109165 e π i)) / (k * σ') +
        2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) + 30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ))) := fun π => by
    obtain ⟨h, h0, hP, hx⟩ := hA c w970366 w sc g hR hG w581582 (fun i => st (w109165 e π i)) m l L q₀ (fun i => N (w109165 e π i))
      (fun i => Q (w109165 e π i)) H (w314683 e hCS π) lo hi (fun i j μ h => hs _ j μ h) hhi hlh
      (fun i => J (w109165 e π i)) ν hν w809222 w602379 w198784 σ' w900041 w733617 w293437 hΛ R hR1 w043364 s hs' w944985 _ (w707325 e X hX π)
    obtain ⟨hp1, hp2⟩ := w186581 π
    have w157548 : 0 ≤ 2 * w216725 w581582 sc.n (fun i => st (w109165 e π i)) / (k * σ') := by positivity
    refine w197233 (w903466.w603083 _) h0 (by linarith) (by positivity) ?_ ?_ hP ?_
    · have : 20 * (1 / (σ' : ℝ)) ≤ 20 := by linarith
      linarith
    · have : (20 : ℝ) / σ' = 20 * (1 / σ') := by ring
      linarith
    · linarith
  have hyi : ∀ i, w225675 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2 ≤
      w081091 sc.n (st (e (Sum.inr i))) (st (e (Sum.inr i))) + δ := fun i =>
    hC c w772902 w sc g hR (J _) _ (w779989 X hX _)
  have hsplit := hB c w536415 w sc g hR hG e st m l L q₀ N Q H hCS lo hi hs hhi hlh J ν hν w809222 w602379 w198784 σ' w900041 w733617
    w293437 hΛ R hR1 w043364 s hs' w944985 X hX
  have w794859 : (Fintype.card w776805 : ℝ) ≤ Fintype.card σ := by
    have hinj : Function.Injective fun i : w776805 => e (Sum.inr i) := fun a b h => by
      simpa using e.injective h
    exact_mod_cast Fintype.card_le_of_injective _ hinj
  set M : ℝ := (Fintype.card σ : ℝ) with w588167
  have w646646 : 0 ≤ M := by positivity
  have hK1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hε0 : 0 ≤ δ + 20 * (1 / (σ' : ℝ)) := by positivity
  have w073227 := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => w952928 π
  have w815184 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hyi i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at w073227 w815184
  have w478351 : (∑ π, (w249205 sc.n (fun i => st (w109165 e π i)) -
        2 * w216725 w581582 sc.n (fun i => st (w109165 e π i)) / (k * σ') +
        2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2)) +
      ∑ i, w081091 sc.n (st (e (Sum.inr i))) (st (e (Sum.inr i))) =
      w249205 sc.n st - 2 * w216725 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 := by
    rw [w303437 e, w932058 e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  have w463283 : M ≤ sc.T := by
    have h1 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
        _ = sc.T := Real.rpow_one _
    exact le_trans hCS.card_le h1
  have w315479 : M * ((m : ℝ) + 1) ≤ 2 * sc.T ^ 2 := by
    rcases isEmpty_or_nonempty σ with w789497 | ⟨⟨α⟩⟩
    · have : M = 0 := by rw [w588167, Fintype.card_eq_zero]; simp
      rw [this, zero_mul]; positivity
    · have h1 := w119461 α
      have h2 := hCS.w328857 α
      have hl : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h3 : (m : ℝ) * 0.69 ≤ m * Real.log 2 := mul_le_mul_of_nonneg_left hl.le hm0
      have w459353 : (m : ℝ) + 1 ≤ 2 * sc.T := by linarith
      calc M * ((m : ℝ) + 1) ≤ sc.T * (2 * sc.T) := mul_le_mul w463283 w459353 (by positivity) (by positivity)
        _ = 2 * sc.T ^ 2 := by ring
  have w432643 : M ≤ M ^ 2 := by
    have := Nat.le_self_pow (two_ne_zero) (Fintype.card σ)
    rw [w588167]; exact_mod_cast this
  have w989790 : (0 : ℝ) ≤ Fintype.card Pl := by positivity
  have w938418 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ M * m := by
    have h1 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 =
        (Fintype.card Pl : ℝ) * (2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) := by ring
    rw [h1]
    calc (Fintype.card Pl : ℝ) * (2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) ≤ (Fintype.card Pl : ℝ) * m :=
          mul_le_mul_of_nonneg_left w235963 w989790
      _ ≤ M * m := mul_le_mul_of_nonneg_right w075526 (by positivity)
  have w934499 : 0 ≤ 2 * w216725 e sc.n st / (k * σ') := by positivity
  have hS2 : w249205 sc.n st - 2 * w216725 e sc.n st / (k * σ') +
      2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ 2 * M * ((m : ℝ) + 1) := by
    nlinarith
  have w914168 : (∑ π, w225675 ((v477383.w482450 hν (s, 1) σ' R fun v =>
        w479061 w581582 (fun i => (J (w109165 e π i)).tow223076.tow889322) (ν v)).Y (fun o i => X o (w109165 e π i))) ^ 2 +
      ∑ i, w225675 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) ≤
      (w249205 sc.n st - 2 * w216725 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) +
        30 * M * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ))) + M * δ := by
    have h1 : (Fintype.card Pl : ℝ) * (30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ)))) ≤
        M * (30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ)))) :=
      mul_le_mul_of_nonneg_right w075526 (by positivity)
    have h2 : (Fintype.card w776805 : ℝ) * δ ≤ M * δ := mul_le_mul_of_nonneg_right w794859 w522544
    have h3 : M * (30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ)))) =
        30 * M * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ))) := by ring
    linarith
  have w671926 : (0 : ℝ) ≤ ∑ π, w225675 ((v477383.w482450 hν (s, 1) σ' R fun v =>
        w479061 w581582 (fun i => (J (w109165 e π i)).tow223076.tow889322) (ν v)).Y (fun o i => X o (w109165 e π i))) ^ 2 +
      ∑ i, w225675 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2 := by positivity
  have hx' : w225675 ((v477383.w482450 hν (s, 1) σ' R fun v => w479061 e (fun α => (J α).tow223076.tow889322) (ν v)).Y X) ≤
      √(∑ π, w225675 ((v477383.w482450 hν (s, 1) σ' R fun v =>
        w479061 w581582 (fun i => (J (w109165 e π i)).tow223076.tow889322) (ν v)).Y (fun o i => X o (w109165 e π i))) ^ 2 +
      ∑ i, w225675 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) + δ + 60 * M * (1 / (σ' : ℝ)) := by
    have : 60 * M * (1 / (σ' : ℝ)) = 60 * (Fintype.card σ : ℝ) / σ' := by rw [w588167]; ring
    rw [this]; exact hsplit
  have key := w352442 hT w522544 hδ1 hu0 hu1 w646646 w432643 w463283 hK1 w315479 (c := (c : ℝ)) (by exact_mod_cast hc0)
    (w903466.w603083 _) w671926 hx' w914168 hS2
  have w668389 : sc.T ^ 10 * δ = (sc.T ^ c₁)⁻¹ := by
    rw [w285423, pow_add]
    have : sc.T ^ 10 ≠ 0 := by positivity
    field_simp
  have hcu : (c : ℝ) * (M ^ 2 * ((m : ℝ) + 1) + 1) * (1 / (σ' : ℝ)) =
      c * ((Fintype.card σ : ℝ) ^ 2 * (m + 1) + 1) / σ' := by rw [w588167]; ring
  rw [w668389, hcu] at key
  refine ⟨key, ?_⟩
  have h3 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ Fintype.card Pl * m := by
    have h1 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 =
        (Fintype.card Pl : ℝ) * (2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) := by ring
    rw [h1]; exact mul_le_mul_of_nonneg_left w235963 w989790
  linarith


end w920300.v307400.w816737

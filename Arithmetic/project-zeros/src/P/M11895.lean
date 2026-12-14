module
public import P.M82874
public import P.M87870
public import P.M43283
public import P.M28500
public import P.M08298

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w567058

open w883580 w357961 w357961.w080701 w903466 w920300.w502244
open w920300.w902274 w883580.Cone

private theorem w901780 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : w849085 m a) (hmn : m ≤ n) : w849085 n a :=
  ⟨h.1, h.2.1, h.2.2.1, fun j hj => h.2.2.2 j (hmn.trans hj)⟩

theorem w869541 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (e : w561867 Unit Empty σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, v477383.w318935 ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) →
      sc.ω.w953472 (1 / 4) fun P =>
        ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 (fun ω α => E α ω) →
          (∀ α, v780494 (fun ω => E α ω ≠ w398963 _ (w136914 fun o => w961946 (B' o) (Z o) α) ω) ≤ sc.τ) →
          w530770 (w.A.w420401 P ((v477383.w482450 hν (s, 1) σ' R fun v => w479061 e (fun α => (J α).tow223076.tow889322) (ν v)).Y
          (fun o => w961946 (B' o) (Z o)))) (w851296 (w.A.res P) B') ≤
            w530770 (w381257 Finset.univ fun α => w.v439092 P sc.n (w314290 g m l L) (E α)) (w851296 (w.A.res P) B') +
              ((sc.T ^ c₁)⁻¹ + 40 / σ') * √(∑ α, Real.log (Q α)) := by
  obtain ⟨cS, hS0⟩ := w920300.v307400.v841068 c₁
  refine ⟨max cS 1, fun c hc w sc g w907243 hG σ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hsupp hhi w475534 J k ν hν hk w602379
    w198784 σ' hσ w733617 w293437 hΛ R hR1 w043364 s hs w944985 B' Z w182151 => ?_⟩
  have w234599 : cS ≤ c := le_of_max_le_left hc
  have hc1 : 1 ≤ c := le_of_max_le_right hc
  have hB : w369767 (fun o => w961946 (B' o) (Z o)) :=
    w920300.v477383.w723595 w920300.v307400.w876560 _ w182151
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have hβ : 1 ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := w907243.2.2.2.1
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    linarith
  have w328243 : H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) := by
    have h1 := hCS.w833329 ()
    have w152520 : 0 ≤ H := by linarith [hCS.w587268]
    have h2 : sc.T ^ c ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ (by linarith) (by nlinarith) c
    have h3 : H * sc.T ^ c * Q (e.lo ()) ≤ H * (g.β * sc.T) ^ c * 1 * Q (e.lo ()) := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 w152520) (Nat.cast_nonneg _)
    exact h3.trans h1
  have w800729 := hS0 c w234599 e J hν hk w602379 hCS.w587268 w198784 hCS.w821431 w328243 σ' hσ hΛ R hR1 w043364 s hs w944985 w907243.1.1 _ hB
  have w926297 := w286360 c hc1 sc g w907243 ν hν w602379 hCS.w587268 hCS.w821431 w198784 s hs w944985
  refine v052466.w953472.mono _ (v052466.w953472.v873474 _ w800729 w926297) (by norm_num) fun P _ hP E w904687 w455779 => ?_
  obtain ⟨hP1, h7, hinj, hsne⟩ := hP
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have w644620 : w098394 sc.τ E (fun α => w136914 fun o => w961946 (B' o) (Z o) α) := ⟨w904687, w455779⟩
  have w645393 : Function.Injective fun v => ((ν v : ℤ) : w637941 P) := by
    intro a b h
    apply hinj
    apply (algebraMap (ZMod (P : ℕ)) (w637941 P)).injective
    simpa using h
  have hsK : ∀ v, (((s - ν v : ℤ)) : w637941 P) ≠ 0 := by
    intro v h
    apply hsne v
    apply (algebraMap (ZMod (P : ℕ)) (w637941 P)).injective
    rw [Int.cast_sub, sub_eq_zero] at h
    simpa using h
  have w304839 : ∀ α, w849085 sc.n (st α) := fun α => w901780 (hCS.w321324 α) hCS.depth
  obtain ⟨w925635, w325361⟩ := w776098 w P h7 e w304839 hCS.w284285 ν σ' s w904687
  have hd := hP1 E w644620 w645393 hsK _ w925635
  rw [w325361] at hd
  have w820612 : Loc B' := (w369767.v206528 w182151).1
  set X := w.A.w420401 P ((v477383.w482450 hν (s, 1) σ' R fun v => w479061 e (fun α => (J α).tow223076.tow889322) (ν v)).Y
    (fun o => w961946 (B' o) (Z o))) with hX
  set y := w061016 w P h7 sc.n e st σ' E with hy
  set Y := (((k : ℝ≥0) * σ')⁻¹ • (w.core P).v133105 (v812354 (P : ℕ) (w357961.w080701.w502244.v259673 P ν) y
    (w357961.w080701.w502244.v272779 P s))) with w850221
  have w797454 : w530770 X (w851296 (w.A.res P) B') ≤ w530770 Y (w851296 (w.A.res P) B') + dist X Y * w225675 (w851296 (w.A.res P) B') := by
    have h4 := w366186 (w851296 (w.A.res P) B') X Y
    rw [w044525 (w851296 (w.A.res P) B') X, w044525 (w851296 (w.A.res P) B') Y] at h4
    have h5 := (abs_le.1 h4).2
    nlinarith [w603083 (w851296 (w.A.res P) B'), dist_nonneg (x := X) (y := Y)]
  have w193362 : w530770 Y (w851296 (w.A.res P) B') = w530770 (((k : ℝ≥0) * σ')⁻¹ • v812354 (P : ℕ) (w357961.w080701.w502244.v259673 P ν) y
      (w357961.w080701.w502244.v272779 P s)) (w851296 (w.core P).W' B') := by
    rw [w850221, ← (w.core P).w460046, ← (w.core P).w740514 w820612, ((w.core P).w870966 _ _).1]
  have w420682 : MeasurableSet (⋃ i ∈ Finset.Ico l (l + L), g.w158275 i) :=
    Finset.measurableSet_biUnion _ fun i _ => measurableSet_Ioc
  have w054873 : w849085 sc.n (w314290 g m l L) := w003311 hCS.depth w420682
  have hle : ∀ α j μ, st α j μ ≤ w314290 g m l L j μ := by
    intro α j μ
    by_cases h0 : st α j μ = 0
    · rw [h0]; exact zero_le
    have hjm : j < m := by
      by_contra hj
      exact h0 (by rw [(hCS.w321324 α).2.2.2 j (not_lt.1 hj)]; rfl)
    obtain ⟨i, hi, hμ⟩ := hCS.supp α j μ h0
    have hmem : μ ∈ ⋃ i ∈ Finset.Ico l (l + L), g.w158275 i := Set.mem_biUnion hi hμ
    have hind : (⋃ i ∈ Finset.Ico l (l + L), g.w158275 i).indicator (1 : ℝ → ℝ≥0) μ = 1 :=
      Set.indicator_of_mem hmem _
    simp only [w314290, v108763, hjm, ↓reduceIte, hind]
    exact hCS.le_one α j μ
  have hfr := w692343 (w.sys P h7) w.w012600 e w304839 hCS.w284285 w054873 hle hsupp ν hk hinj σ' hσ w733617 w293437 s
    (E := fun ω α => E α ω) w904687 w820612
  have w266278 : (w.core P).v133105 (v896483 (w.sys P h7) sc.n (fun _ => w314290 g m l L) fun ω α => E α ω) =
      w381257 Finset.univ fun α => w.v439092 P sc.n (w314290 g m l L) (E α) := by
    rw [v896483, w883580.w544622]
    simp [w178017.v439092, h7]
  have w046396 : w530770 Y (w851296 (w.A.res P) B') ≤ w530770 (w381257 Finset.univ fun α => w.v439092 P sc.n (w314290 g m l L) (E α))
      (w851296 (w.A.res P) B') := by
    rw [w193362, ← w266278, ← (w.core P).w740514 w820612, ((w.core P).w870966 _ _).1]
    exact hfr
  have w254702 : w225675 (w851296 (w.A.res P) B') ≤ √(∑ α, Real.log (Q α)) := by
    have h2 : w225675 (w851296 (w.A.res P) B') ^ 2 = ∑ α, Real.log (Q α) := by
      rw [w761826 w820612, (w369767.v206528 w182151).H, Fintype.card_pi, Nat.cast_prod,
        Real.log_prod (fun α _ => by rw [ZMod.card]; exact_mod_cast NeZero.ne (Q α))]
      simp [ZMod.card]
    rw [← h2, Real.sqrt_sq (w603083 _)]
  have w732630 : (0 : ℝ) < σ' := by
    have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ
    linarith
  have hdn : dist X Y * w225675 (w851296 (w.A.res P) B') ≤
      ((sc.T ^ c₁)⁻¹ + 40 / σ') * √(∑ α, Real.log (Q α)) := by
    have w739633 : (sc.T ^ c₁)⁻¹ + 20 / (σ' : ℝ) ≤ (sc.T ^ c₁)⁻¹ + 40 / σ' := by
      gcongr
      norm_num
    calc dist X Y * w225675 (w851296 (w.A.res P) B') ≤ ((sc.T ^ c₁)⁻¹ + 20 / (σ' : ℝ)) * √(∑ α, Real.log (Q α)) :=
          mul_le_mul hd w254702 (w603083 _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right w739633 (Real.sqrt_nonneg _)
  linarith

end w920300.v307400.w567058

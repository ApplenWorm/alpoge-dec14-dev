module
public import P.M26065
public import P.M86618
public import P.M52190
public import P.M44134
public import P.M71626
public import P.M72692
public import P.M23012
public import P.M19046
public import P.M38105
public import P.M59365
public import P.M07908

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w134787
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527

theorem w289052 {w : w883580.w178017} {sc : w816080} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (h : a = b)
    (J : w.w514595 sc q a) : (cast (congrArg (fun c => w.w514595 sc q c) h) J).tow223076.tow889322 = J.tow223076.tow889322 := by
  subst h
  rfl

theorem w798713 (hTS : v193216.w103517) (w158879 : w883580.w416668) (w491845 : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c₀ sc g →
    w386538 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → w648824.w841544 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.w158275 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.w514595 sc q (w501028 g f)) (J' : ∀ l : Fin (r + 1), w.w514595 sc q' (w200977 g f r l)),
      v477383.w623087 (w002081 r 0 J q' ϖ R)
        (w889322.smul (10 * r : ℝ≥0) (w889322.v361912 fun α : Unit × Fin (r + 1) => (J' α.2).tow223076.tow889322))
        (Θ ^ (-(A : ℝ)))) :
    ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c₀ sc g →
    w386538 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → w648824.w841544 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ (U : Finset ℕ) (n' : ℕ), r ≤ n' → n' ≤ sc.n →
      (∀ i ∈ U, i < g.K ∧ g.w158275 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (∃ e' : ℕ, q' = 2 ^ e') → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.w514595 sc q (w501028 g fun i => if i ∈ U then n' else 0))
      (J' : ∀ l : Fin (r + 1), w.w514595 sc q' (w176730 g U r l)),
      v477383.w623087 (v477383.w145985 (5 * r : ℝ≥0) (w002081 r 0 J q' ϖ R))
        (w889322.smul (r : ℝ≥0) (w889322.v361912 fun α : Unit × Fin (r + 1) => (J' α.2).tow223076.tow889322))
        (Θ ^ (-(A : ℝ))) := by
  obtain ⟨w239153, hF⟩ := w491845
  obtain ⟨w232580, hR⟩ := w377994.w352433 w158879
  refine ⟨max (max w239153 w232580) 2, ?_⟩
  intro ce hce A
  obtain ⟨C₁, c₁, h1⟩ := hF ce (by omega) (A + 1)
  obtain ⟨w229224, w797648⟩ := hR ce (by omega)
  obtain ⟨cF, w922695⟩ := w502244.w763012.w244194 w158879 ce
  obtain ⟨w879939, hE⟩ := w377994.w112557 A
  refine ⟨max C₁ 1, max (max (max c₁ w229224) (max cF w879939)) 11, ?_⟩
  intro w sc g w080981 w193087 hG w889606 w528228 he Θ r hr1 hrn w156941 hΘ w671688 w981415 w630171 hη ϖ i₀ hi₀ hK hϖ U n' w753805 w458513 hU
    R hR1 w043364 q q' _ _ w423175 w985840 w463900 hq' J J'
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith [sc.w487912]
  have w417284 : (1 : ℝ) ≤ sc.G := w857782.trans sc.w935568
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w874779 : sc.T ≤ g.β := le_trans (le_self_pow₀ w857782 (by omega)) w193087.2.2.1
  have w813904 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hY : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg (by linarith [w377994.w722368 sc]) _
  have w773192 : ∀ k, k ≤ max (max (max c₁ w229224) (max cF w879939)) 11 →
      (g.β * sc.T) ^ k ≤ (g.β * sc.T) ^ max (max (max c₁ w229224) (max cF w879939)) 11 :=
    fun k hk => pow_le_pow_right₀ w813904 hk
  have w050874 : (1 : ℝ) ≤ ((max C₁ 1 : ℕ) : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast le_max_right C₁ 1)
  have w715305 : ∀ k, k ≤ max (max (max c₁ w229224) (max cF w879939)) 11 → sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤ q' := by
    intro k hk
    have w860464 : sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤
        sc.Y ^ sc.n * (g.β * sc.T) ^ max (max (max c₁ w229224) (max cF w879939)) 11 :=
      mul_le_mul_of_nonneg_left (w773192 k hk) hY
    have h2' := le_mul_of_one_le_left
      (mul_nonneg hY (pow_nonneg (by linarith : (0 : ℝ) ≤ g.β * sc.T) (max (max (max c₁ w229224) (max cF w879939)) 11))) w050874
    rw [mul_assoc] at hq'
    linarith
  have w142431 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have w910656 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have w515841 : Real.log q' ≤ sc.T := by linarith
  have w589838 : (q' : ℝ) * sc.T ^ 10 ≤ q := by
    have h3 : (1 : ℝ) ≤ 3 ^ r * (r + 1) := by
      have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := r)
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith
    have w944487 : (0 : ℝ) ≤ q' * sc.T ^ 10 := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg w404670.le _)
    calc (q' : ℝ) * sc.T ^ 10 = (q' * sc.T ^ 10) * 1 := by ring
      _ ≤ (q' * sc.T ^ 10) * (3 ^ r * (r + 1)) := mul_le_mul_of_nonneg_left h3 w944487
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := w985840
  have hf_le : ∀ i, (fun i => if i ∈ U then n' else 0) i ≤ sc.n := by
    intro i
    dsimp only
    split_ifs <;> omega
  have w304817 : ∀ i, (fun i => if i ∈ U then n' else 0) i ≠ 0 →
      i < g.K ∧ g.w158275 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) := by
    intro i hi
    dsimp only at hi
    by_cases h : i ∈ U
    · exact hU i h
    · simp [h] at hi
  have hst : ∀ l : ℕ, w849085 sc.n (w200977 g (fun i => if i ∈ U then n' else 0) r l) :=
    fun l => w377994.w650086 (w377994.w760038 g U n' r l) w458513
  have hle : ∀ l : ℕ, ∀ j μ, w200977 g (fun i => if i ∈ U then n' else 0) r l j μ ≤ 1 :=
    fun l => w377994.w701129 g _ hr1 l
  have hon : ∀ l : ℕ, g.w616240 (w200977 g (fun i => if i ∈ U then n' else 0) r l) :=
    fun l => w377994.w202793 g _ r l
  have w665466 : g.β⁻¹ ≤ sc.τ := w080981.1.2
  have w631577 : w386538 cF sc g sc.T := w377994.w451129 (by omega) w193087
  have w927910 : (g.β * sc.T) ^ cF ≤ sc.G := (w773192 cF (by omega)).trans hG
  have w196975 : ∀ l : Fin (r + 1), w.w514595 sc q' (w200977 g (fun i => if i ∈ U then n' else 0) r l) := fun l =>
    (w922695 w sc g w631577 w927910 he w665466 _ q' (hst l) (hon l) (hle l) (w715305 cF (by omega)) w515841).some
  have w868865 : ∀ l : Fin (r + 1),
      w.w514595 sc q' (fun j μ => w200977 g (fun i => if i ∈ U then n' else 0) r l j μ - 1 / 2) := fun l =>
    (w922695 w sc g w631577 w927910 he w665466 _ q' (w377994.w008136 _ (hst l)) (w377994.w703934 _ (hon l))
      (fun j μ => tsub_le_self.trans (hle l j μ)) (w715305 cF (by omega)) w515841).some
  have hi₀' : ⌈(C₁ : ℝ) * Real.log Θ / g.η⌉₊ ≤ i₀ := by
    refine le_trans (Nat.ceil_mono ?_) hi₀
    have hl : 0 ≤ Real.log Θ := Real.log_nonneg w650868
    have hC : (C₁ : ℝ) ≤ ((max C₁ 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left C₁ 1
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hl) g.w890138.le
  have w445750 : (C₁ : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c₁ ≤ q' := by
    have hC : (C₁ : ℝ) ^ r ≤ ((max C₁ 1 : ℕ) : ℝ) ^ r :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le_max_left C₁ 1) r
    have hb : 0 ≤ (g.β * sc.T) ^ c₁ := pow_nonneg (by linarith) _
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hC hY) (w773192 c₁ (by omega)) hb
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hY)).trans hq'
  have hA := h1 w sc g (w377994.w323783 (by omega) w080981) (w377994.w451129 (by omega) w193087)
    ((w773192 c₁ (by omega)).trans hG) w889606 ((pow_le_pow_right₀ w417284 (by omega)).trans w528228) he Θ r hr1 hrn w156941 hΘ
    ((pow_le_pow_right₀ w650868 (by omega)).trans w671688) w981415 w630171 hη ϖ i₀ hi₀' hK hϖ
    (fun i => if i ∈ U then n' else 0) hf_le w304817 R hR1 w043364 q q' w985840 w463900 w445750 J w196975
  have w403888 := v477383.w623087.w145985 (5 * r : ℝ≥0) hA
  have hB := w377994.w753995 (w := w) (10 * r : ℝ≥0) (1 / 2)
    (w889322.v361912 fun α : Unit × Fin (r + 1) => (w196975 α.2).tow223076.tow889322)
  rw [show (10 * r : ℝ≥0) * (1 / 2) = 5 * r by apply NNReal.eq; push_cast; ring] at hB
  have w758234 : w111917 w232580 sc g := w377994.w323783 (by omega) w080981
  have w447218 : w386538 w229224 sc g sc.T := w377994.w451129 (by omega) w193087
  have w967377 : (g.β * sc.T) ^ w229224 ≤ sc.G := (w773192 w229224 (by omega)).trans hG
  have w908846 : ∀ l : Fin (r + 1),
      v477383.w623087 (v477383.w145985 (1 / 2) (w196975 l).tow223076.tow889322) (w868865 l).tow223076.tow889322 (w648824.v670591 sc 4) := fun l =>
    w797648 w sc g w758234 w447218 w967377 w889606 he _ n' w458513 (w377994.w760038 g U n' r l) (hle l) (hon l) i₀ _
      (w377994.w777423 g hK) (w377994.w773369 g sc.w487912) (w377994.w168436 g U n' r l i₀ ϖ hϖ hU)
      q q' w423175 w589838 w463900 (w715305 w229224 (by omega)) (w196975 l) (w868865 l)
  have w801486 : 0 ≤ w648824.v670591 sc 4 := Real.rpow_nonneg w404670.le _
  have hC := w640104.w937819 (θ := 1 / 2) w801486 (fun α : Unit × Fin (r + 1) => w196975 α.2)
    (fun α => w868865 α.2) (fun α => w908846 α.2)
  have hC' := v477383.w623087.smul (10 * r : ℝ≥0) hC
  have w159613 : ∀ l : Fin (r + 1), w176730 g U r l =
      (10 : ℝ≥0) • (fun j μ => w200977 g (fun i => if i ∈ U then n' else 0) r l j μ - 1 / 2) := by
    intro l
    rw [w377994.w998023 g U hr1 w753805 l, smul_smul]
    norm_num
  have hD := w640104.w249509 (10 : ℝ≥0) (fun α : Unit × Fin (r + 1) => w868865 α.2)
    (fun α => cast (congrArg (fun b => w.w514595 sc q' b) (w159613 α.2)) (J' α.2))
  have hD' := v477383.w623087.smul (r : ℝ≥0) hD
  have w786974 : (w889322.v361912 fun α : Unit × Fin (r + 1) =>
      (cast (congrArg (fun b => w.w514595 sc q' b) (w159613 α.2)) (J' α.2)).tow223076.tow889322) =
      w889322.v361912 fun α : Unit × Fin (r + 1) => (J' α.2).tow223076.tow889322 := by
    congr 1
    funext α
    exact w289052 (w159613 α.2) (J' α.2)
  intro X hX
  have e1 := w403888 X hX
  have e2 := hB X hX
  have w694113 := hC' X hX
  have w033666 := hD' X hX
  rw [w786974] at w033666
  have hd : (w889322.smul (10 * r : ℝ≥0) (w889322.v361912 fun α : Unit × Fin (r + 1) => (w868865 α.2).tow223076.tow889322)).Y X =
      (w889322.smul (r : ℝ≥0) (w889322.smul 10 (w889322.v361912 fun α : Unit × Fin (r + 1) => (w868865 α.2).tow223076.tow889322))).Y X := by
    show (10 * r : ℝ≥0) • _ = (r : ℝ≥0) • (10 : ℝ≥0) • _
    rw [smul_smul, mul_comm]
  rw [← hd] at w033666
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) = ((r + 1 : ℕ) : ℝ) := by simp
  rw [hcard] at w694113 w033666
  have w745764 := hE sc ce (by omega) he Θ r w156941 hΘ ((pow_le_pow_right₀ w650868 (by omega)).trans w671688)
  have w631905 := dist_triangle4 ((v477383.w145985 (5 * r : ℝ≥0) (w002081 r 0 J q' ϖ R)).Y X)
    ((v477383.w145985 (5 * r : ℝ≥0) (w889322.smul (10 * r : ℝ≥0)
      (w889322.v361912 fun α : Unit × Fin (r + 1) => (w196975 α.2).tow223076.tow889322))).Y X)
    ((w889322.smul (10 * r : ℝ≥0) (v477383.w145985 (1 / 2)
      (w889322.v361912 fun α : Unit × Fin (r + 1) => (w196975 α.2).tow223076.tow889322))).Y X)
    ((w889322.smul (10 * r : ℝ≥0) (w889322.v361912 fun α : Unit × Fin (r + 1) => (w868865 α.2).tow223076.tow889322)).Y X)
  have w170654 := dist_triangle ((v477383.w145985 (5 * r : ℝ≥0) (w002081 r 0 J q' ϖ R)).Y X)
    ((w889322.smul (10 * r : ℝ≥0) (w889322.v361912 fun α : Unit × Fin (r + 1) => (w868865 α.2).tow223076.tow889322)).Y X)
    ((w889322.smul (r : ℝ≥0) (w889322.v361912 fun α : Unit × Fin (r + 1) => (J' α.2).tow223076.tow889322)).Y X)
  linarith

end w920300.v359527.w134787

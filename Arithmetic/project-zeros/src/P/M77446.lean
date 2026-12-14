module
public import P.M82874
public import P.M07751
public import P.M70164
public import P.M17259
public import P.M23301
public import P.M44202
public import P.M03106
public import P.M30268
public import P.M28500

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w567058

open w883580 w357961 w357961.w080701 w903466 w920300.w502244

private theorem w373553 {g : w566519} (hβ : 0 ≤ g.β) {i j : ℕ} (hij : i < j) {μ : ℝ}
    (hi : μ ∈ g.w158275 i) (hj : μ ∈ g.w158275 j) : False := by
  unfold w566519.w158275 at hi hj
  obtain ⟨hi1, w264240⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  rcases le_or_gt 0 g.η with hη | hη
  · have h1 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((j : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hij' hη)
    have h2 := mul_le_mul_of_nonneg_left h1 hβ
    linarith
  · have h1 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((i : ℝ) * g.η) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hβ
    linarith

private theorem w458670 {g : w566519} (hβ : 0 ≤ g.β) {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.w158275 i)
    (hj : μ ∈ g.w158275 j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (w373553 hβ h hi hj).elim
  · exact h
  · exact (w373553 hβ h hj hi).elim

private theorem w057499 {g : w566519} (hβ : 0 ≤ g.β) {l L i : ℕ} {μ : ℝ} (hμ : μ ∈ g.w158275 i) :
    μ ∈ (⋃ k ∈ Finset.Ico l (l + L), g.w158275 k) ↔ i ∈ Finset.Ico l (l + L) := by
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨k, hk, hk'⟩
    rwa [w458670 hβ hμ hk']
  · intro h
    exact ⟨i, h, hμ⟩

private theorem w884174 {g : w566519} (hβ : 0 ≤ g.β) {m l L : ℕ} (hK : l + L ≤ g.K) :
    g.w616240 (w314290 g m l L) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · unfold w314290 w883580.v108763
    split_ifs
    · by_cases h : i ∈ Finset.Ico l (l + L)
      · rw [Set.indicator_of_mem ((w057499 hβ hμ).2 h), Set.indicator_of_mem ((w057499 hβ hμ').2 h)]
        simp only [Pi.one_apply]
      · rw [Set.indicator_of_notMem (fun h' => h ((w057499 hβ hμ).1 h')),
          Set.indicator_of_notMem (fun h' => h ((w057499 hβ hμ').1 h'))]
    · rfl
  · unfold w314290 w883580.v108763
    split_ifs
    · apply Set.indicator_of_notMem
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro k hk hk'
      exact hμ k (by have := (Finset.mem_Ico.1 hk).2; omega) hk'
    · rfl

private theorem w080277 {g : w566519} {m l L : ℕ} :
    ∀ j μ, w314290 g m l L j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.w158275 i := by
  intro j μ h
  unfold w314290 w883580.v108763 at h
  split_ifs at h
  · by_contra hc
    apply h
    apply Set.indicator_of_notMem
    simp only [Set.mem_iUnion, exists_prop]
    exact hc
  · exact absurd rfl h

private theorem w752592 (g : w566519) (l L : ℕ) :
    MeasurableSet (⋃ i ∈ Finset.Ico l (l + L), g.w158275 i) :=
  Finset.measurableSet_biUnion _ fun i _ => by unfold w566519.w158275; exact measurableSet_Ioc

private theorem w042717 {c k j : ℕ} {sc : w816080} {g : w566519} (hW : w386538 c sc g sc.T) (hk : 1 ≤ k)
    (hkj : k * j ≤ c) : w386538 j sc g (sc.T ^ k) := by
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans hW.2.2.1
  have w414016 : sc.T ≤ sc.T ^ k := le_self_pow₀ w857782 (by omega)
  have w462571 : (sc.T ^ k) ^ j ≤ sc.T ^ c := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ w857782 hkj
  have hb : (g.β * sc.T ^ k) ^ j ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ k ≤ (g.β * sc.T) ^ k := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ w195375 (by omega)
    calc (g.β * sc.T ^ k) ^ j ≤ ((g.β * sc.T) ^ k) ^ j := by
          gcongr
      _ = (g.β * sc.T) ^ (k * j) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le w195375 w857782) hkj
  obtain ⟨h1, h2, h3, h4, h5, w911673, h7, w376869⟩ := hW
  refine ⟨h1.trans w414016, h2.trans w414016, w462571.trans h3, hb.trans h4, hb.trans h5, w911673, fun P hP => ?_, w376869⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ k) ^ j)⁻¹ := inv_anti₀ (by positivity) w462571
  gcongr

private theorem w523207 {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {B' : w131897 → Box Q} (hB : w369767 B') :
    w851296 w.A.tow058570 B' = w381257 Finset.univ fun α => w851296 w.A.tow058570 fun o => B' o α := by
  obtain ⟨hU, hI⟩ := (w834876 (E := fun α o => B' o α)).1 hB
  have h := w582714 w.A.tow058570 ⟨(2 : ℚ), by norm_num, by norm_num⟩ hI (fun α => (hU α).1)
    (e := id) Function.injective_id
  refine h.trans ?_
  unfold w883580.w392675
  refine w660159 fun α _ => ?_
  simp [Finset.sum_apply, Pi.single_apply]

theorem w212482 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)],
      q₀.Prime → (q₀ : ℝ) ≤ sc.T → l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) → m ≤ sc.n →
      (∀ α, (q₀ : ℝ) ^ m * sc.T ^ c ≤ N α) → (∀ α, (N α : ℝ) * sc.T ^ c ≤ Q α) →
      (∀ α, Real.log (Q α) ≤ sc.T / 100) → (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Q α) →
      (Fintype.card σ : ℝ) ≤ 2 →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) →
    ∀ (x : w.A.M.F) (δ : ℝ), 0 ≤ δ →
      sc.ω.w953472 (1 / 4) (fun P =>
        ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 (fun ω α => E α ω) →
          (∀ α, v780494 (fun ω => E α ω ≠ w398963 _ (w136914 fun o => w961946 (B' o) (Z o) α) ω) ≤ sc.τ) →
          w530770 (w.A.w420401 P x) (w851296 (w.A.res P) B') ≤
            w530770 (w381257 Finset.univ fun α => w.v439092 P sc.n (w314290 g m l L) (E α)) (w851296 (w.A.res P) B') + δ) →
      w530770 x (w851296 w.A.tow058570 B') ≤ (sc.T ^ c₁)⁻¹ + δ := by
  obtain ⟨cf, w346592⟩ := w920300.v476208.w868051 hS (c₁ + 1)
  obtain ⟨cF, w365556⟩ := w251056 hS
  refine ⟨(c₁ + 10 + cf) * (cF + 1) + 10, ?_⟩
  intro c hc w sc g hR hG σ _ _ m l L q₀ N Q _ _ hq₀ w474728 hK w354342 hm w854262 w314142 w119461 w941570 hcard B' Z hU x δ hδ hP
  have hc1 : c₁ + 10 + cf ≤ c := by nlinarith
  have w009678 : (c₁ + 10 + cf) * cF ≤ c := by nlinarith
  have hc3 : 10 ≤ c := by omega
  have hcf : cf ≤ c := by omega
  have hT := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have hR' := hR
  obtain ⟨⟨he, w665466⟩, hW⟩ := hR'
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans hW.2.2.1
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
    (by rw [sc.ω.w654244]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.w694196 P₀ hP₀).2
  have w515559 : 0 ≤ sc.Y ^ sc.n := pow_nonneg hY _
  have w307765 : ∀ α, (0 : ℝ) < Q α := fun α => by
    have := NeZero.ne (Q α)
    positivity
  have hpc : (0 : ℝ) < sc.T ^ (c₁ + 10 + cf) := by positivity
  have hee' : sc.e ≤ (sc.T ^ (c₁ + 10 + cf))⁻¹ :=
    he.trans (inv_anti₀ hpc (pow_le_pow_right₀ w857782 hc1))
  have w022898 : 0 < (sc.T ^ (c₁ + 10 + cf))⁻¹ := inv_pos.2 hpc
  have w687124 : (sc.T ^ (c₁ + 10 + cf))⁻¹ ≤ 1 / sc.T := by
    rw [one_div]
    exact inv_anti₀ w404670 (le_self_pow₀ w857782 (by omega))
  have w020018 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one w404670]
      have := sc.w174030
      have : 1 / sc.T ≤ 1 := by rw [div_le_one w404670]; exact w857782
      linarith
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.w126749.le w404670.le
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.w840497
      _ ≤ sc.e / sc.T := pow_le_of_le_one h0 h1 (by norm_num)
      _ ≤ sc.e := div_le_self sc.w126749.le w857782
  have w239805 : sc.τ ≤ ((sc.e / sc.T) ^ 4) := sc.w840497
  have hτ' : sc.τ ≤ ((sc.T ^ (c₁ + 10 + cf))⁻¹ / sc.T) ^ 4 :=
    w239805.trans (pow_le_pow_left₀ (div_nonneg sc.w126749.le w404670.le)
      (div_le_div_of_nonneg_right hee' w404670.le) 4)
  have w736210 : 0 ≤ sc.G := by linarith [sc.w935568]
  have w827815 : (sc.G / (sc.T ^ (c₁ + 10 + cf))⁻¹) ^ 20 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_left₀ (div_nonneg w736210 w022898.le)
      (div_le_div_of_nonneg_left w736210 sc.w126749 hee') 20) sc.w659948
  let sc' : w816080 := ⟨sc.ω, sc.n, sc.T, (sc.T ^ (c₁ + 10 + cf))⁻¹, sc.τ, sc.G, sc.lo, sc.Y, sc.w694196,
    sc.w098468, sc.w746105, sc.w487912, sc.w935568, w022898, w687124, sc.w282656, hτ', w827815⟩
  have w108647 : (g.β * sc.T ^ (c₁ + 10 + cf)) ^ cF ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ (c₁ + 10 + cf) ≤ (g.β * sc.T) ^ (c₁ + 10 + cf) := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ w195375 (by omega)
    calc (g.β * sc.T ^ (c₁ + 10 + cf)) ^ cF ≤ ((g.β * sc.T) ^ (c₁ + 10 + cf)) ^ cF := by
          gcongr
      _ = (g.β * sc.T) ^ ((c₁ + 10 + cf) * cF) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ w320978 w009678
  have w532384 : w849085 sc.n (w314290 g m l L) := w003311 hm (w752592 g l L)
  have hon : g.w616240 (w314290 g m l L) := w884174 (by linarith) hK
  have w399561 : ∀ j μ, w314290 g m l L j μ ≤ 1 := fun j μ => w700128 _ _ _ _
  have w513829 : ∀ α, Nonempty (w.w514595 sc' (Q α) (w314290 g m l L)) := fun α => by
    refine w365556 w sc' g (sc.T ^ (c₁ + 10 + cf)) (le_self_pow₀ w857782 (by omega)) le_rfl
      (w042717 hW (by omega) w009678) (w108647.trans hG) ?_ w665466 _ (Q α) w532384 hon w399561 ?_ ?_
    · have h1 : sc.e ≤ ((sc.T ^ (c₁ + 10 + cf)) ^ cF)⁻¹ := by
        refine he.trans (inv_anti₀ (by positivity) ?_)
        rw [← pow_mul]
        exact pow_le_pow_right₀ w857782 w009678
      exact w020018.trans h1
    · exact (mul_le_mul_of_nonneg_left w108647 w515559).trans (w941570 α)
    · rw [← Real.exp_log (w307765 α)]
      exact Real.exp_le_exp.2 (by linarith [w119461 α])
  let J : ∀ α, w.w514595 sc' (Q α) (w314290 g m l L) := fun α => (w513829 α).some
  have hUp : w369767 fun ω α => (B' ω α, Z ω α) :=
    hU.comp (w546029 (Equiv.arrowProdEquivProdArrow σ (fun α => ZMod (Q α)) (fun α => ZMod (N α))).symm)
  obtain ⟨w639430, w418712⟩ := (w834876 (E := fun α ω => (B' ω α, Z ω α))).1 hUp
  have w818229 : ∀ α, w369767 (v908891 (fun o => B' o α) (fun o => Z o α)) := w639430
  have w145841 : ∀ α, w369767 fun o => B' o α := fun α => (w250976.1 (w818229 α)).1
  have w815779 : ∀ α, w369767 fun o => w961946 (B' o) (Z o) α := fun α => by
    obtain ⟨h1, -, h3⟩ := w250976.1 (w818229 α)
    exact (Indep.w381272 h1 h3 fun d => Equiv.addRight ((d.val : ZMod (Q α)))).1
  have w990265 : ∀ α, w704569 (fun o => w961946 (B' o) (Z o) α) (fun ω => (B' ω α, Z ω α)) := fun α ω ω' h => by
    have h1 : B' ω α = B' ω' α := congrArg Prod.fst h
    have h2 : Z ω α = Z ω' α := congrArg Prod.snd h
    simp only [w961946, h1, h2]
  have w236637 : w369767 fun ω α => w961946 (B' ω) (Z ω) α := w384228 hUp w990265 w815779
  have w820612 : Loc B' := (w250976.1 hU).1.1
  have w760078 : H B' ≤ sc.T := by
    have hc0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    calc H B' ≤ Real.log (Fintype.card (Box Q)) := w883580.w340130 w820612
      _ = ∑ α, Real.log (Q α) := by
          rw [Fintype.card_pi]
          push_cast
          simp only [ZMod.card]
          exact Real.log_prod fun α _ => (w307765 α).ne'
      _ ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => w119461 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ 2 * (sc.T / 100) := by gcongr
      _ ≤ sc.T := by linarith
  have hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc'.Y ^ sc'.n / Q α) ≤ sc'.τ / 4 := fun α => by
    show (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ sc.τ / 4
    have hD : (0 : ℝ) < (g.β * sc.T) ^ c := by positivity
    have hD1 : 100 * g.β ≤ (g.β * sc.T) ^ c := by
      calc 100 * g.β ≤ g.β * sc.T := by nlinarith
        _ = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ w320978 (by omega)
    have h1 : 10 * sc.Y ^ sc.n / Q α ≤ 10 / (g.β * sc.T) ^ c := by
      rw [div_le_div_iff₀ (w307765 α) hD]
      nlinarith [w941570 α]
    have h2 : 10 / (g.β * sc.T) ^ c ≤ g.β⁻¹ / 10 := by
      have w055743 : (0 : ℝ) < g.β := by linarith
      calc 10 / (g.β * sc.T) ^ c ≤ 10 / (100 * g.β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hD1
        _ = g.β⁻¹ / 10 := by field_simp; norm_num
    have hc0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    calc (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ Fintype.card σ * (10 / (g.β * sc.T) ^ c) :=
          mul_le_mul_of_nonneg_left h1 hc0
      _ ≤ 2 * (10 / (g.β * sc.T) ^ c) := by gcongr
      _ ≤ 2 * (g.β⁻¹ / 10) := by gcongr
      _ ≤ sc.τ / 4 := by
          have : 0 ≤ g.β⁻¹ := inv_nonneg.2 (by linarith)
          linarith
  have w298972 : 10 * (Fintype.card σ : ℝ) ≤ sc'.T := by
    show 10 * (Fintype.card σ : ℝ) ≤ sc.T
    linarith
  have key := w920300.v476208.w188667 w (sc := sc') (q := Q) (s := fun _ => w314290 g m l L) J
    (B := fun α ω => w961946 (B' ω) (Z ω) α) w236637 hq w298972 w820612 w760078 x zero_le_one hδ
    (by simp only [one_mul]; exact hP)
  have hfα : ∀ α, w530770 ((J α).Y fun o => w961946 (B' o) (Z o) α) (w851296 w.A.tow058570 fun o => B' o α) ≤
      (sc.T ^ (c₁ + 1))⁻¹ := fun α => by
    have heq : (fun o => w961946 (B' o) (Z o) α) = v156606 (fun o => B' o α) (w136914 fun o => Z o α) := by
      funext o
      simp [w961946, v156606, w136914]
    rw [heq]
    have w106278 : w111917 cf sc' g :=
      ⟨⟨inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega)), w665466⟩, w386538.w635123 hW w857782 hcf⟩
    refine w346592 w sc' g w106278 ((pow_le_pow_right₀ w320978 hcf).trans hG) q₀ hq₀ w474728 l L hK w354342 _ m hm
        (w003311 le_rfl (w752592 g l L)) w399561 hon w080277 (N α) ?_ (Q α) ?_ ?_ (J α) _ _
        (w818229 α)
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 hcf) (by positivity)) (w854262 α)
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by omega)) (Nat.cast_nonneg _))
        (w314142 α)
    · linarith [w119461 α]
  have w100873 : w369767 B' := (w250976.1 hU).1
  have w363308 : w530770 (w.v377735 J fun α ω => w961946 (B' ω) (Z ω) α) (w851296 w.A.tow058570 B') ≤
      Fintype.card σ * (sc.T ^ (c₁ + 1))⁻¹ := by
    have hx : ∀ α, ((J α).Y fun o => w961946 (B' o) (Z o) α).v463997 = 0 ∧
        v050344 (fun ω => (B' ω α, Z ω α)) ((J α).Y fun o => w961946 (B' o) (Z o) α) := fun α =>
      ⟨(J α).tow223076.mean _ (w815779 α), ((J α).tow223076.fix _ (w815779 α)).mono (w990265 α)⟩
    have hy : ∀ α, (w851296 w.A.tow058570 fun o => B' o α).v463997 = 0 ∧
        v050344 (fun ω => (B' ω α, Z ω α)) (w851296 w.A.tow058570 fun o => B' o α) := fun α =>
      ⟨w883580.w538099 _ (w145841 α).1, (w866599 (w145841 α).1).mono fun ω ω' h => congrArg Prod.fst h⟩
    have hreg := (w883580.w154686 w418712 hx hy).2.2
    show w530770 (w381257 Finset.univ fun α => (J α).Y fun o => w961946 (B' o) (Z o) α) (w851296 w.A.tow058570 B') ≤ _
    rw [w523207 (w := w) w100873, hreg]
    calc ∑ α, w530770 ((J α).Y fun o => w961946 (B' o) (Z o) α) (w851296 w.A.tow058570 fun o => B' o α)
        ≤ ∑ _α : σ, (sc.T ^ (c₁ + 1))⁻¹ := Finset.sum_le_sum fun α _ => hfα α
      _ = _ := by simp
  have hu : 0 < (sc.T ^ c₁)⁻¹ := by positivity
  have hA : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ / 100 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT) hu.le
  have hB : (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T ≤ (sc.T ^ c₁)⁻¹ / 10000 := by
    have h1 : (sc.T ^ (c₁ + 10 + cf))⁻¹ ≤ (sc.T ^ (c₁ + 3))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega))
    have h2 : (sc.T ^ (c₁ + 3))⁻¹ * sc.T = (sc.T ^ c₁)⁻¹ / sc.T ^ 2 := by
      field_simp
      ring
    have h3 : (sc.T ^ c₁)⁻¹ / sc.T ^ 2 ≤ (sc.T ^ c₁)⁻¹ / 10000 :=
      div_le_div_of_nonneg_left hu.le (by norm_num) (by nlinarith)
    calc (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T ≤ (sc.T ^ (c₁ + 3))⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_right h1 w404670.le
      _ = _ := h2
      _ ≤ _ := h3
  have hc0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have w626642 : 1 * w530770 (w.v377735 J fun α ω => w961946 (B' ω) (Z ω) α) (w851296 w.A.tow058570 B') ≤
      2 * ((sc.T ^ c₁)⁻¹ / 100) := by
    rw [one_mul]
    refine w363308.trans ?_
    have h0 : (0 : ℝ) ≤ (sc.T ^ (c₁ + 1))⁻¹ := by positivity
    calc (Fintype.card σ : ℝ) * (sc.T ^ (c₁ + 1))⁻¹ ≤ 2 * (sc.T ^ (c₁ + 1))⁻¹ := by gcongr
      _ ≤ 2 * ((sc.T ^ c₁)⁻¹ / 100) := by gcongr
  have w032394 : 1000 * 1 * sc'.e * sc'.T * Fintype.card σ ≤ 1000 * ((sc.T ^ c₁)⁻¹ / 10000) * 2 := by
    show 1000 * 1 * (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T * Fintype.card σ ≤ _
    have h0 : 0 ≤ (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T := by positivity
    calc 1000 * 1 * (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T * Fintype.card σ =
          1000 * ((sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T) * Fintype.card σ := by ring
      _ ≤ 1000 * ((sc.T ^ c₁)⁻¹ / 10000) * 2 := by gcongr
  refine key.trans ((add_le_add (add_le_add w626642 (le_refl δ)) w032394).trans ?_)
  linarith

end w920300.v307400.w567058

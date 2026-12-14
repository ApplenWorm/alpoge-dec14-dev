module
public import P.M60849
public import P.M10947
public import P.M84872
public import P.M05768
public import P.M85908
public import P.M72183
public import P.M02033
public import P.M63565
public import P.M25402
public import P.M07095
public import P.M98827
public import P.M78018

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w357961.w903466

theorem w564037 (hH : w416668) (hC : w354439) (hR : w327258) :
    ∃ c : ℕ, ∀ (w : w178017) (sc sc₁ : w816080) (g : w566519),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → w111917 c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (L : ℕ) (w785716 : σ → v298554 g L) (iA w563421 : σ → ℕ), g.K ≤ 2 * L →
      Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      (∀ α, L ≤ iA α ∧ iA α ≤ w563421 α ∧ w563421 α ≤ g.K) →
      (∀ α i, iA α ≤ i → i < w563421 α → (w785716 α).w785716 i = 1) → (∀ α i, w563421 α ≤ i → (w785716 α).w785716 i = 0) →
      (∀ α, (w785716 α).n ≤ sc.n) →
    ∀ (n' : σ → ℕ) (b k : ℕ) (z : ℝ), (∀ α, (w785716 α).n ≤ n' α) → (∀ α, n' α + b ≤ k) →
      (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ b → (∀ α, sc.Y * (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ n' α) →
      k * Real.log q₀ ≤ z → z ≤ sc.T →
    ∀ (w255117 : σ → ℕ) [∀ α, NeZero (w255117 α)] (w875734 : ℕ) [NeZero w875734],
      (∀ α, w255117 α = (q₀ : ℕ) ^ (n' α + b)) → w875734 = (q₀ : ℕ) ^ k →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ w875734 →
    ∀ (w412579 : ∀ α, w.w514595 sc₁ (w255117 α) (g.w771401 (iA α) (w563421 α)))
      (JB : ∀ α, w.w514595 sc w875734 ((w785716 α).w114037 (iA α))) (R w231127 w183586 ε : ℝ),
      w.w839363 w412579 R w231127 ε → w.w839363 JB R w183586 ε → 1 ≤ R → R ^ c ≤ g.β → w231127 ≤ sc.G → w183586 ≤ sc.G →
      0 ≤ ε → ε ≤ 1 →
    ∀ (Ps : Finset Nat.Primes), (∀ P ∈ Ps, (P : ℝ) ≤ sc.T) →
    ∀ (s : σ → Nat.Primes → ℝ) (w282358 : Nat.Primes → ℝ),
      (∀ α P, s α P = 0 ∨ g.β / sc.T ≤ s α P ∧ s α P ≤ g.β * sc.T) → (∀ α P, s α P ≤ w282358 P) →
      (∀ P, 0 ≤ w282358 P) →
      ∑ P ∈ Ps, Real.log P * ∑ α,
          ((g.w368565 (iA α) (w563421 α)).w464261 (g.β * Real.exp (w563421 α * g.η)) (s α P) P +
            ((w785716 α).w924992 (iA α)).w464261 (g.β * Real.exp (iA α * g.η)) (s α P) P - s α P * Real.log P) ≤
        w231127 + w183586 + Fintype.card σ * ∑ P ∈ Ps, Real.log P *
          (g.β / sc.T + 300 * ε * w282358 P * Real.sqrt z + w282358 P / sc.T) + Fintype.card σ * g.β := by
  obtain ⟨w591178, w422018⟩ := hC
  obtain ⟨cN, hName⟩ := w761567 hH hR
  obtain ⟨w151872, w004937⟩ := w375095 (w591178 + 1) (by omega)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, c₀ = 200 * (w591178 + 3) * (w591178 + 3) := ⟨_, rfl⟩
  obtain ⟨c, w471781, w589096, w093832, w566083⟩ : ∃ c : ℕ, c₀ ≤ c ∧ 20 * w591178 + 20 ≤ c ∧ w151872 ≤ c ∧ cN ≤ c :=
    ⟨c₀ + w151872 + cN + 20 * w591178 + 20, by omega, by omega, by omega, by omega⟩
  refine ⟨c, ?_⟩
  intro w sc sc₁ g h1 hω hT he hτ hG hlo hY w106278 q₀ hq₀ σ _ _ hσ L w785716 iA w563421 hK w218792 w050955 w911764 w703557 w492879
    n' b k z hn' hk hb w669754 w881811 w650175 w255117 _ w875734 _ w004919 w713750 w700487 w412579 JB R w231127 w183586 ε w239323 w982678 hR1 w508006 hDA w634891 hε0 w316566
    Ps hPs s w282358 hs w193930 w273951
  rcases isEmpty_or_nonempty σ with w789497 | w355918
  ·
    have w671926 := w839363.v479103 w w239323
    have hB0 := w839363.v479103 w w982678
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, Fintype.card_eq_zero,
      Nat.cast_zero, zero_mul, add_zero]
    linarith
  have w906234 : w151872 ≤ c := by nlinarith
  have w133564 : cN ≤ c := by nlinarith
  obtain ⟨sc', w168895, w783856, w021905, h'Y, h'T, w677539, w606483, w383933, h'e, w665425, w676009, w399243, w610817⟩ :=
    w004937 sc g (w111917.mono w906234 w106278)
  obtain ⟨w080718, w255384, w509714, w557625, w198144, w920348, w064924, w321519, w891400, w141739, w286421, w586467, w007917, w248291⟩ :=
    w004937 sc₁ g (w111917.mono w906234 (w111917.w235050 w106278 hω hT he hτ hlo hY))
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith only [sc.w487912]
  have w783926 : (1 : ℝ) ≤ sc'.T := by rw [h'T]; exact one_le_pow₀ w857782
  have w753114 : (1 : ℝ) ≤ w080718.T := by rw [w920348, hT]; exact one_le_pow₀ w857782
  have hTT' : sc.T ≤ sc'.T := by rw [h'T]; exact le_self_pow₀ w857782 (by norm_num)
  have w297671 : sc₁.T ≤ w080718.T := by rw [w920348, hT]; exact le_self_pow₀ w857782 (by norm_num)
  have hee' : sc.e ≤ sc'.e := le_trans (le_mul_of_one_le_left sc.w126749.le (one_le_pow₀ w783926)) w665425
  have w469530 : sc₁.e ≤ w080718.e := le_trans (le_mul_of_one_le_left sc₁.w126749.le (one_le_pow₀ w753114)) w286421
  have hGG' : sc.G ≤ sc'.G :=
    le_trans (le_mul_of_one_le_left (by linarith only [sc.w487912, sc.w935568]) (one_le_pow₀ w783926)) w676009
  have w858571 : sc₁.G ≤ w080718.G :=
    le_trans (le_mul_of_one_le_left (by linarith only [sc₁.w487912, sc₁.w935568]) (one_le_pow₀ w753114)) w586467
  have w195375 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ w857782) w106278.2.2.2.1
  have w813904 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w597482 : (0 : ℝ) ≤ sc.Y := by linarith only [sc.w581903]
  have w009678 : 2 ≤ c * (sc.n + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hc1 : 1 ≤ c := by omega
  have w103511 : ∀ x : ℝ, 0 ≤ x → 10 * x ≤ g.β⁻¹ * (x * (g.β * sc.T) ^ 2) := by
    intro x hx
    have w055743 : 0 < g.β := g.w751549
    have : g.β⁻¹ * (x * (g.β * sc.T) ^ 2) = x * (g.β * sc.T ^ 2) := by field_simp
    rw [this]
    have w561615 : (10000 : ℝ) ≤ sc.T ^ 2 := by nlinarith only [sc.w487912]
    have w944431 : (10 : ℝ) ≤ g.β * sc.T ^ 2 := by nlinarith only [w195375, w561615]
    nlinarith only [hx, w944431, mul_le_mul_of_nonneg_left w944431 hx]
  have w908358 : 10 * sc'.Y ^ sc'.n ≤ sc'.τ * w875734 := by
    rw [h'Y, w783856]
    calc 10 * sc.Y ^ sc.n ≤ g.β⁻¹ * (sc.Y ^ sc.n * (g.β * sc.T) ^ 2) := w103511 _ (pow_nonneg w597482 _)
      _ ≤ g.β⁻¹ * w875734 := by
          gcongr
          exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w813904 w009678) (pow_nonneg w597482 _)) w700487
      _ ≤ sc'.τ * w875734 := by gcongr
  have w702616 : ∀ α, (w255117 α : ℝ) = (q₀ : ℝ) ^ n' α * (q₀ : ℝ) ^ b := fun α => by
    rw [w004919 α]; push_cast; ring
  have w021397 : ∀ α, sc.Y * (g.β * sc.T) ^ 2 ≤ w255117 α := fun α => by
    rw [w702616 α]
    have h1 : g.β * sc.T ≤ (g.β * sc.T) ^ (c) := le_self_pow₀ w813904 (by omega)
    have h2 := le_trans h1 hb
    have h3 := w669754 α
    calc sc.Y * (g.β * sc.T) ^ 2 = (sc.Y * (g.β * sc.T)) * (g.β * sc.T) := by ring
      _ ≤ (sc.Y * (g.β * sc.T) ^ (c)) * (q₀ : ℝ) ^ b := by
          gcongr
      _ ≤ (q₀ : ℝ) ^ n' α * (q₀ : ℝ) ^ b := by gcongr
  have w556763 : ∀ α, 10 * w080718.Y ^ w080718.n ≤ w080718.τ * w255117 α := fun α => by
    rw [w198144, w509714, h1, hY, pow_one]
    calc 10 * sc.Y ≤ g.β⁻¹ * (sc.Y * (g.β * sc.T) ^ 2) := w103511 _ w597482
      _ ≤ g.β⁻¹ * w255117 α := by gcongr; exact w021397 α
      _ ≤ w080718.τ * w255117 α := by gcongr
  have hA' : ∀ α, ∃ J' : w.w514595 w080718 (w255117 α) (g.w771401 (iA α) (w563421 α)), J'.Y = (w412579 α).Y := fun α =>
    w178017.w514595.v746314 w (w412579 α) w255384 w509714 w557625 w198144 w297671 w469530 w858571 w064924 (w556763 α)
  choose w309455 w946004 using hA'
  have hB' : ∀ α, ∃ J' : w.w514595 sc' w875734 ((w785716 α).w114037 (iA α)), J'.Y = (JB α).Y := fun α =>
    w178017.w514595.v746314 w (JB α) w168895 w783856 w021905 h'Y hTT' hee' hGG' w677539 w908358
  choose w170529 w129541 using hB'
  have hSA : ∀ α, ∃ J' : w.w514595 w080718 (w255117 α) (g.w368565 (iA α) (w563421 α)).w321324, J'.Y = (w412579 α).Y := fun α => by
    obtain ⟨J', hJ'⟩ := w178017.w514595.w763895 w (w309455 α) (g.w858808 (w050955 α).2.2).symm
    exact ⟨J', hJ'.trans (w946004 α)⟩
  choose w824892 w436411 using hSA
  have hSB : ∀ α, ∃ J' : w.w514595 sc' w875734 ((w785716 α).w924992 (iA α)).w321324, J'.Y = (JB α).Y := fun α => by
    obtain ⟨J', hJ'⟩ := w178017.w514595.w763895 w (w170529 α)
      ((w785716 α).w469412 (le_trans (w050955 α).2.1 (w050955 α).2.2)).symm
    exact ⟨J', hJ'.trans (w129541 α)⟩
  choose w343306 w080586 using hSB
  set N : ℕ := ⌈sc'.T ^ w591178⌉₊ with hN
  obtain ⟨E, -, -, hE, -⟩ := w945056 (σ × Fin N → ZMod w875734) ∅
  set w859874 : σ × Fin N → w131897 → ZMod w875734 := fun k ω => E ω k with hLc
  have w517135 : w369767 fun ω k => w859874 k ω := hE
  set Ω : σ → ℕ := fun α => (q₀ : ℕ) ^ n' α with w976298
  haveI w057364 : ∀ α, NeZero (w875734 / w255117 α) := fun α => ⟨(Nat.div_pos (by rw [w004919 α, w713750]; exact Nat.pow_le_pow_right q₀.2.pos (hk α))
    (NeZero.pos _)).ne'⟩
  set ν : v746865.v001272 w.A := w584145 Ps (fun P => w381257 Finset.univ fun k : σ × Fin N =>
      (s k.1 P).toNNReal • w851296 w.A.tow058570
        (fun ω => (((w859874 k ω).val : ZMod (P : ℕ)), (w859874 k ω).val / Ω k.1, (0 : Fin 1)))) with hν
  have w735590 : (0 : ℝ) < sc.T := by linarith only [sc.w487912]
  have w772902 : 20 * w591178 + 1 ≤ c := by omega
  have w848251 : 20 * w591178 ≤ c * (sc.n + 1) :=
    le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  have w237152 : sc'.T ^ w591178 ≤ (g.β * sc.T) ^ (c) := by
    rw [h'T, ← pow_mul]
    exact le_trans (pow_le_pow_left₀ w735590.le (le_mul_of_one_le_left w735590.le w195375) _)
      (pow_le_pow_right₀ w813904 (by omega))
  have w722820 : (1 : ℝ) ≤ sc.Y := by linarith only [sc.w581903]
  have w533376 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have hσ' : (Fintype.card σ : ℝ) ≤ sc'.T := le_trans hσ hTT'
  have hfB : ∀ α i, ((w785716 α).w924992 (iA α)).f i ≤ sc'.n := by
    intro α i
    rw [w783856]
    simp only [v298554.w924992, v298554.w721853]
    split_ifs
    · exact le_trans (Nat.sub_le _ _) (le_trans ((w785716 α).anti (Nat.zero_le i)) (w492879 α))
    · exact Nat.zero_le _
  have w506134 : ∀ α, ((w785716 α).w924992 (iA α)).w098372 (g.β * Real.exp (iA α * g.η)) := by
    intro α i _ _ hf
    simp only [v298554.w924992] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * g.η ≤ (iA α : ℝ) * g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) g.w890138.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) g.w751549.le
    · exact absurd rfl hf
  have w514413 : ∀ _ : σ, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ w591178 ≤ w875734 := by
    intro _
    rw [h'Y, w783856, h'T]
    have hb20 : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ w195375 (by norm_num)) (by positivity)
    have : (g.β * sc.T ^ 20) ^ w591178 ≤ (g.β * sc.T) ^ (c * (sc.n + 1)) :=
      le_trans (pow_le_pow_left₀ (mul_pos g.w751549 (by positivity)).le hb20 w591178)
        (by rw [← pow_mul]; exact pow_le_pow_right₀ w813904 w848251)
    exact le_trans (mul_le_mul_of_nonneg_left this (pow_nonneg w597482 _)) w700487
  have w169950 : ∀ _ : σ, Real.log w875734 ≤ z := by
    intro _; rw [w713750]; push_cast; rw [Real.log_pow]; exact w881811
  have w333658 : 0 ≤ z := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg w533376)) w881811
  have w118144 : z ≤ sc'.T := le_trans w650175 hTT'
  have w889387 : R ≤ sc'.G :=
    calc R ≤ R ^ (c) := le_self_pow₀ hR1 (by omega)
      _ ≤ g.β := w508006
      _ ≤ g.β * sc'.T := le_mul_of_one_le_right g.w751549.le w783926
      _ ≤ (g.β * sc'.T) ^ (w591178 + 1) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le w195375 w783926) (by omega)
      _ ≤ sc'.G := w399243
  have w509154 : w183586 ≤ sc'.G := le_trans w634891 hGG'
  have w225238 : ∀ α, 1 ≤ Ω α := fun α => Nat.one_le_pow _ _ q₀.2.pos
  have w761847 : ∀ α, (Ω α : ℝ) = (q₀ : ℝ) ^ n' α := fun α => by simp [w976298]
  have w903043 : ∀ α, sc'.T ^ w591178 ≤ Ω α := fun α => by
    rw [w761847 α]
    exact le_trans w237152 (le_trans (le_mul_of_one_le_left (by positivity) w722820) (w669754 α))
  have w490497 : ∀ α, (Ω α : ℝ) * sc'.T ^ w591178 ≤ w875734 := fun α => by
    rw [w761847 α, w713750]; push_cast
    calc (q₀ : ℝ) ^ n' α * sc'.T ^ w591178 ≤ (q₀ : ℝ) ^ n' α * (q₀ : ℝ) ^ b :=
          mul_le_mul_of_nonneg_left (le_trans w237152 hb) (by positivity)
      _ = (q₀ : ℝ) ^ (n' α + b) := by rw [pow_add]
      _ ≤ (q₀ : ℝ) ^ k := pow_le_pow_right₀ w533376 (hk α)
  have w570596 : ∀ P ∈ Ps, (P : ℝ) ≤ sc'.T := fun P hP => le_trans (hPs P hP) hTT'
  have hs' : ∀ α P, s α P = 0 ∨ g.β / sc'.T ≤ s α P ∧ s α P ≤ g.β * sc'.T := by
    intro α P
    rcases hs α P with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨le_trans (div_le_div_of_nonneg_left g.w751549.le w735590 hTT') h1,
        le_trans h2 (mul_le_mul_of_nonneg_left hTT' g.w751549.le)⟩
  have w690640 : sc'.T ^ w591178 ≤ N := Nat.le_ceil _
  have w205049 : (N : ℝ) ≤ g.β := by
    have h1 : (N : ℝ) < sc'.T ^ w591178 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ sc'.T ^ w591178 := one_le_pow₀ w783926
    have h3 : sc'.T ^ w591178 * sc.T ≤ sc.T ^ (c) := by
      rw [h'T, ← pow_mul, ← pow_succ]; exact pow_le_pow_right₀ w857782 (by omega)
    have h4 : 2 * sc'.T ^ w591178 ≤ sc'.T ^ w591178 * sc.T := by nlinarith only [h2, sc.w487912]
    linarith only [h1, h2, h3, h4, w106278.2.2.2.1]
  have w502370 : ∀ _ : σ, Real.log ((1 : ℕ) : ℝ) ≤ z := fun _ => by simp [w333658]
  have w109544 : w369767 fun ω (k : σ × Fin N) => (w859874 k ω, (0 : Fin 1)) := by
    have := w357961.w080701.w063112.w523873 w517135 (Equiv.piCongrRight fun _ : σ × Fin N => (Equiv.prodUnique (ZMod w875734) (Fin 1)).symm)
    exact this
  have w002173 : w080718.T = sc'.T := by rw [w920348, h'T, hT]
  have hfA : ∀ α i, (g.w368565 (iA α) (w563421 α)).f i ≤ w080718.n := by
    intro α i; rw [w509714, h1]; simp only [w566519.w368565]; split_ifs <;> omega
  have w458028 : ∀ α, (g.w368565 (iA α) (w563421 α)).w098372 (g.β * Real.exp (w563421 α * g.η)) := by
    intro α i _ _ hf
    simp only [w566519.w368565] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * g.η ≤ (w563421 α : ℝ) * g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi.2) g.w890138.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) g.w751549.le
    · exact absurd rfl hf
  have w259194 : ∀ α, w080718.Y ^ w080718.n * (g.β * w080718.T) ^ w591178 ≤ w255117 α := by
    intro α
    rw [w198144, w509714, h1, hY, pow_one, w002173, w702616 α]
    have hb20 : (g.β * sc'.T) ^ w591178 ≤ (g.β * sc.T) ^ (c) := by
      rw [h'T]
      have : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ w195375 (by norm_num)) (by positivity)
      exact le_trans (pow_le_pow_left₀ (mul_pos g.w751549 (by positivity)).le this w591178)
        (by rw [← pow_mul]; exact pow_le_pow_right₀ w813904 (by omega))
    have w166180 : sc.Y ≤ (q₀ : ℝ) ^ n' α :=
      le_trans (le_mul_of_one_le_right w597482 (one_le_pow₀ w813904)) (w669754 α)
    exact mul_le_mul w166180 (le_trans hb20 hb) (by positivity) (by positivity)
  have w806684 : ∀ α, Real.log (w255117 α) ≤ z := by
    intro α
    rw [w004919 α]; push_cast; rw [Real.log_pow]
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk α) (Real.log_nonneg w533376)) w881811
  have w315361 : R ≤ w080718.G :=
    calc R ≤ R ^ (c) := le_self_pow₀ hR1 (by omega)
      _ ≤ g.β := w508006
      _ ≤ g.β * w080718.T := le_mul_of_one_le_right g.w751549.le w753114
      _ ≤ (g.β * w080718.T) ^ (w591178 + 1) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le w195375 w753114) (by omega)
      _ ≤ w080718.G := w007917
  have w852958 : w231127 ≤ w080718.G := le_trans (hG ▸ hDA) w858571
  have w162129 : ∀ α, (Ω α : ℝ) * w080718.T ^ w591178 ≤ w255117 α := fun α => by
    rw [w761847 α, w702616 α, w002173]
    exact mul_le_mul_of_nonneg_left (le_trans w237152 hb) (by positivity)
  have hdvd : ∀ α, w255117 α ∣ w875734 := fun α => by rw [w004919 α, w713750]; exact pow_dvd_pow _ (hk α)
  have hmul : ∀ α, w255117 α * (w875734 / w255117 α) = w875734 := fun α => Nat.mul_div_cancel' (hdvd α)
  have w165435 : ∀ α, Real.log ((w875734 / w255117 α : ℕ) : ℝ) ≤ z := fun α => by
    have h0 : (0 : ℝ) < ((w875734 / w255117 α : ℕ) : ℝ) := by exact_mod_cast NeZero.pos _
    refine le_trans (Real.log_le_log h0 (by exact_mod_cast Nat.div_le_self _ _)) (w169950 α)
  have w767853 : w369767 fun ω (k : σ × Fin N) => (w327977 (w255117 k.1) (w859874 k) ω, w437602 (w255117 k.1) (w875734 / w255117 k.1) (w859874 k) ω) :=
    w789421 (fun k => w255117 k.1) (fun k => w875734 / w255117 k.1) (fun k => hmul k.1) w859874 w517135
  have w132099 : ∀ α, Ω α ∣ w255117 α := fun α => by rw [w004919 α]; exact pow_dvd_pow _ (Nat.le_add_right _ _)
  obtain ⟨w201393, w360053, w191712, w320682⟩ := w422018 w sc' g (w111917.mono (by omega) w610817) σ hσ'
    (fun α => (w785716 α).w924992 (iA α)) hfB (fun α => g.β * Real.exp (iA α * g.η)) w506134
    (fun _ => w875734) z w514413 w169950 w118144 w343306 R w183586 ε (w839363.w991359 w w080586 w982678) hR1 w889387
    w509154 hε0 w316566 Ω w225238 w903043 (fun α => w490497 α) Ps w570596 s w282358 hs' w193930 w273951 N
    w690640 w205049 (fun _ => 1) w502370 w859874 (fun _ _ => (0 : Fin 1)) w109544 ν rfl
    (fun P hP => w768452 _ hP)
  obtain ⟨w989778, w622465, w450458, w826460⟩ := w422018 w w080718 g (w111917.mono (by omega) w248291) σ (w002173 ▸ hσ')
    (fun α => g.w368565 (iA α) (w563421 α)) hfA (fun α => g.β * Real.exp (w563421 α * g.η)) w458028
    w255117 z w259194 w806684 (w002173 ▸ w118144) w824892 R w231127 ε (w839363.w991359 w w436411 w239323) hR1 w315361
    w852958 hε0 w316566 Ω w225238 (w002173 ▸ w903043) w162129 Ps (w002173 ▸ w570596) s w282358 (w002173 ▸ hs') w193930 w273951 N
    (w002173 ▸ w690640) w205049 (fun α => w875734 / w255117 α) w165435
    (fun k => w327977 (w255117 k.1) (w859874 k)) (fun k => w437602 (w255117 k.1) (w875734 / w255117 k.1) (w859874 k)) w767853 ν rfl
    (fun P hP => by
      rw [w768452 _ hP]
      congr 2
      funext w219224
      congr 1
      exact (w733677 _ _ (hmul w219224.1) (w132099 w219224.1) (Nat.pos_of_ne_zero (by have := w225238 w219224.1; omega)) (w859874 w219224)).symm)
  have w634823 : (g.β * sc.T) ^ cN ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ w813904 w566083
  have w936300 : ∀ b' : ℕ, (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ b' → sc.T ^ cN ≤ (q₀ : ℝ) ^ b' := fun b' h =>
    le_trans (pow_le_pow_left₀ w735590.le (le_mul_of_one_le_left w735590.le w195375) cN) (le_trans w634823 h)
  replace w936300 := w936300 b hb
  have w625517 : ∀ α, sc.Y * (g.β * sc.T) ^ cN ≤ (q₀ : ℝ) ^ n' α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left w634823 w597482) (w669754 α)
  have w041160 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cN * (sc.n + 1)) ≤ w875734 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w813904 (Nat.mul_le_mul_right _ w566083)) (pow_nonneg w597482 _))
      w700487
  have w194011 := fun α => hName w sc sc₁ g h1 hω hT he hτ hG hlo hY (w111917.mono w133564 w106278) q₀ hq₀ L (w785716 α) (iA α)
    (w563421 α) hK w218792 (w050955 α).1 (w050955 α).2.1 (w050955 α).2.2 (w911764 α) (w703557 α) (w492879 α) (n' α) b k z (hn' α) (hk α)
    w936300 (w625517 α) w881811 w650175 (w255117 α) w875734 (w004919 α) w713750 w041160 (w412579 α) (JB α)
  choose S hS using w194011
  set r : ℝ≥0 := (⌈sc.T ^ 3⌉₊ : ℝ≥0) with hr
  set w760416 : w.A.M.F := w851296 w.A.tow058570 (fun ω (k : σ × Fin N) => (w859874 k ω).val / Ω k.1) with w737560
  set yh : w.A.M.F := w381257 Finset.univ (fun k : σ × Fin N => S k.1 (w859874 k)) ⊞₂ (2 * r) • w760416 with hyh
  have w309768 : dist ((w.v377735 (fun k : σ × Fin N => w824892 k.1) (fun k => w327977 (w255117 k.1) (w859874 k)) ⊞₂ r • w760416) ⊞₂
      (w.v377735 (fun k : σ × Fin N => w343306 k.1) w859874 ⊞₂ r • w760416)) yh ≤
      (sc.T ^ 3)⁻¹ * Real.sqrt (Fintype.card σ * N) := by
    have key := w718519 w w255117 hdvd Ω (fun α => (w412579 α).Y) (fun α => (JB α).Y) S
      (fun α X hX => ⟨(w412579 α).fix X hX, (w412579 α).mean X hX⟩) (fun α X hX => ⟨(JB α).fix X hX, (JB α).mean X hX⟩)
      (fun α X hX => ⟨(hS α).1.v062926 hX, (hS α).2.1 X hX⟩) r (ρ := (sc.T ^ 3)⁻¹)
      (fun α X hX => (hS α).2.2.2.2.2.2 X hX) w859874 w517135
    simp only [w178017.v377735, w436411, w080586]
    exact key
  rw [w002173] at w622465 w450458 w826460
  set δ : ℝ := (sc'.T)⁻¹ with hδ
  set R₁ : ℝ := ((N : ℝ) * R * sc'.T) ^ (w591178 + 2) with hR₁
  set B₁ : ℝ := r * (2000 * (Real.sqrt (Fintype.card σ * N * z) + 2)) with hB₁
  have w975858 : (1 : ℝ) ≤ N * R * sc'.T :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ w783926) w690640) hR1) w783926
  have w520562 : ((N : ℝ) * R * sc'.T) ^ w591178 ≤ R₁ := pow_le_pow_right₀ w975858 (by omega)
  have w775914 : 1 ≤ R₁ := one_le_pow₀ w975858
  have w082940 : 0 < δ := inv_pos.mpr (by linarith)
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ w783926
  have w820612 : Loc (fun ω (k : σ × Fin N) => (w859874 k ω).val / Ω k.1) :=
    w517135.1.comp (fun v (k : σ × Fin N) => (v k).val / Ω k.1)
  have w091737 : w760416.v463997 = 0 := (w.A.tow058570.w292090 (w437213 w820612)).1
  have w120671 : (r • w760416).v463997 = 0 := by rw [w560912.w064075, w091737, mul_zero]
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ w783926) w690640
  have hK1 : (1 : ℝ) ≤ Fintype.card σ * N :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos) hN1
  have w040200 : (Fintype.card σ : ℝ) * N ≤ sc.T * N := mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg _)
  have w760078 := w883580.w175431.w050158 w859874 w517135 Ω (w169950 w355918.some)
  have hrR : (r : ℝ) = (⌈sc.T ^ 3⌉₊ : ℝ) := by rw [hr, NNReal.coe_natCast]
  have hr1 : (1 : ℝ) ≤ r := by
    rw [hrR]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (pow_pos w735590 3)).ne'
  have w367731 : (r : ℝ) ≤ 2 * sc.T ^ 3 := by
    rw [hrR]
    linarith only [Nat.ceil_lt_add_one (pow_pos w735590 3).le, one_le_pow₀ (n := 3) w857782]
  have hΦ : w.v090508 (r • w760416) R₁ B₁ δ :=
    w883580.w175431.w954044 w w820612 r w760078 hK1 w040200 w333658 w650175 sc.w487912 hN1 hR1 h'T hδ hr1 w367731 (by omega)
  have w862522 : ∀ k : σ × Fin N, w369767 (w859874 k) := fun k => (w834876.mp w517135).1 k
  have w450680 : yh.v463997 = 0 :=
    w883580.w175431.w931186 _ _ _ (fun k => (hS k.1).2.1 (w859874 k) (w862522 k)) w091737
  have h0 := w878233 w ν (w622465.mono w520562 le_rfl) (w360053.mono w520562 le_rfl) w775914 w826460 w320682
    w450458 w191712 w120671 hΦ w309768 w450680 w082940 hδ1
  have hs0 : ∀ α P, 0 ≤ s α P := fun α P => by
    rcases hs α P with h | ⟨h1, -⟩
    · exact h.ge
    · exact le_trans (div_nonneg g.w751549.le w735590.le) h1
  have w581057 : 41 ≤ c := by
    have h3 : 3 ≤ w591178 + 3 := by omega
    have : 1800 ≤ c₀ := by
      rw [hc₀]
      calc 1800 = 200 * 3 * 3 := by norm_num
        _ ≤ 200 * (w591178 + 3) * (w591178 + 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 200 h3) h3
    omega
  have w461050 : ∀ α, sc.T ^ 41 ≤ (Ω α : ℝ) := fun α => by
    rw [w761847 α]
    calc sc.T ^ 41 ≤ (g.β * sc.T) ^ 41 := pow_le_pow_left₀ w735590.le (le_mul_of_one_le_left w735590.le w195375) 41
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ w813904 w581057
      _ ≤ sc.Y * (g.β * sc.T) ^ c := le_mul_of_one_le_left (by positivity) w722820
      _ ≤ _ := w669754 α
  obtain ⟨hprime, hsize⟩ := w175431.w976901 w Ω (fun α => dvd_trans (w132099 α) (hdvd α)) w225238
    sc.w487912 w461050 Ps hPs (w169950 w355918.some) w650175 w859874 w517135 S (fun α => (hS α).1) (fun α => (hS α).2.1)
    (fun α => (hS α).2.2.1) (fun α => (hS α).2.2.2.1) (fun α => (hS α).2.2.2.2.1)
    (fun α => (hS α).2.2.2.2.2.1) s w282358 hs0 w193930 w273951
  have w331990 : w225675 yh.w219048 ≤ 10 * sc.T ^ 4 * (Fintype.card σ * N) :=
    w883580.w175431.w217780 (fun k : σ × Fin N => S k.1 (w859874 k)) w760416 r (fun k => (hS k.1).2.2.1 (w859874 k) (w862522 k))
      (by rw [w737560, w761826 w820612]; exact w760078) (by simp [Fintype.card_prod]) hK1 w333658 w650175 sc.w487912 w367731 w450680
  haveI := w355918
  exact w175431.w552561 sc.w487912 h'T w690640 (Nat.ceil_lt_add_one (by positivity)).le hR1 w508006 w106278.2.2.2.1
    (hc₀ ▸ w471781) w195375 (w610878 hc1 w106278) rfl w002173 hσ w333658 w650175 hε0 hr1 w367731 hPs w273951 h0 hprime
    w331990 (w175431.w441557 sc.w487912) (w175431.w778984 w857782 hPs) hsize

end w883580

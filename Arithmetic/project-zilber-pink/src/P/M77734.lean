module
public import P.M71675
public import P.M19182
public import P.M30483
public import P.M29208
public import P.M60849
public import P.M02033
public import P.M68529
public import P.M17813
public import P.M73080
public import P.M61013
public import P.M91848
public import P.M34779
public import P.M13953

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field


theorem w432170.w492459 {s₀ : w816080} {g : w566519} {c₁ : ℕ} (hc₁ : 100 ≤ c₁) (hr : w111917 c₁ s₀ g) :
    Real.log (g.β * s₀.G) ≤ s₀.T := by
  have hT : (100 : ℝ) ≤ s₀.T := s₀.w487912
  have w736210 : 0 < s₀.G := by linarith [s₀.w935568]
  have w814361 : 0 < g.β := g.w751549
  have hΛ : (g.β * s₀.T) ^ c₁ ≤ s₀.Y ^ 2 := hr.2.2.2.2.2.1.trans s₀.w470370
  have w597482 : 0 < s₀.Y := by linarith [s₀.w581903]
  have h1 := Real.log_le_log (pow_pos (mul_pos w814361 (by linarith)) c₁) hΛ
  rw [Real.log_pow, Real.log_pow, Real.log_mul w814361.ne' (by linarith)] at h1
  push_cast at h1
  have w154330 : 0 ≤ Real.log s₀.T := Real.log_nonneg (by linarith)
  have hY := s₀.w041072
  have hc : (100 : ℝ) ≤ c₁ := by exact_mod_cast hc₁
  have w415612 := s₀.w094514
  rw [Real.log_div w736210.ne' s₀.w126749.ne'] at w415612
  have he1 : s₀.e ≤ 1 := le_trans s₀.w174030 (by rw [div_le_one (by linarith)]; linarith)
  have he : Real.log s₀.e ≤ 0 := Real.log_nonpos s₀.w126749.le he1
  rw [Real.log_mul w814361.ne' w736210.ne']
  have w251034 : 0 ≤ (c₁ : ℝ) * Real.log s₀.T := mul_nonneg (by positivity) w154330
  have w331395 : 100 * Real.log g.β ≤ 2 * s₀.T := by
    rcases le_or_gt 0 (Real.log g.β) with hb | hb
    · nlinarith [mul_le_mul_of_nonneg_right hc hb]
    · linarith
  linarith

theorem w564037 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : w416668 L)
    (hC : w354439 L) (hR : w327258 L) (w307653 : w782170 L) :
    ∃ c : ℕ, ∀ (w : w178017 L) (sc sc₁ : w816080) (g : w566519),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → w.w451918 c sc g → sc.T⁻¹ ≤ g.η →
    ∀ (σ : L ≃ₐ[ℚ] L) (q₀ : Nat.Primes) (p₀ : v921748 L), p₀.1.P = q₀ → (q₀ : ℕ) ∈ w844987 L →
      (q₀ : ℝ) ≤ sc.T →
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (Fintype.card κ : ℝ) ≤ sc.T →
    ∀ (Lp : ℕ) (w785716 : κ → v298554 g Lp) (iA w563421 : κ → ℕ), g.K ≤ 2 * Lp →
      Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      (∀ α, Lp ≤ iA α ∧ iA α ≤ w563421 α ∧ w563421 α ≤ g.K) →
      (∀ α i, iA α ≤ i → i < w563421 α → (w785716 α).w785716 i = 1) → (∀ α i, w563421 α ≤ i → (w785716 α).w785716 i = 0) →
      (∀ α, (w785716 α).n ≤ sc.n) →
    let d : ℝ := Fintype.card w.D
    let hi : κ → ℝ := fun α => g.β * Real.exp (iA α * g.η)
    let top : κ → ℝ := fun α => g.β * Real.exp (w563421 α * g.η)
    ∀ (Qs : Finset Nat.Primes),
      (∀ Q ∈ Qs, w767388 L Q ∧ Q ≠ q₀ ∧ (Q : ℝ) ≤ sc.T ∧ ∀ α, 3 * top α ≤ Q * hi α) →
    let N₀ : ℕ := ∏ Q ∈ Qs, (Q : ℕ)
    ∀ (u v' : κ → ℕ) (v₁ : ℕ) (w255117 : κ → ℕ) [∀ α, NeZero (w255117 α)] (w875734 : ℕ) [NeZero w875734] (z : ℝ),
      (∀ α, w255117 α = w.m0 * N₀ * u α * v₁) → (∀ α, w875734 = w255117 α * v' α) →
      (∀ α, sc.T ^ c * (q₀ : ℝ) ^ ((((w785716 α).n : ℝ) + 1) / d) ≤ u α) → sc.T ^ c ≤ (v₁ : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ N₀ →
      d * Real.log w875734 ≤ z → z ≤ sc.T →
    ∀ (w412579 : ∀ α, w.w514595 sc₁ 1 (w255117 α) (g.w771401 (iA α) (w563421 α)))
      (JB : ∀ α, w.w514595 sc σ w875734 ((w785716 α).w114037 (iA α))) (R w231127 w183586 ε : ℝ),
      w.w839363 w412579 R w231127 ε → w.w839363 JB R w183586 ε → 1 ≤ R → R ^ c ≤ g.β → w231127 ≤ sc.G → w183586 ≤ sc.G →
      0 ≤ ε → ε ≤ 1 →
    ∀ (Ps : Finset (v921748 L)),
      (∀ p ∈ Ps, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧ w.w809109 < (p.1.P : ℕ) ∧
        ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ sc.T ∧ (∀ α, 16 * top α ≤ (p.1.P : ℕ) * hi α) ∧
        p.1.P ∉ Qs) →
    ∀ (s : κ → v921748 L → ℝ) (w282358 : v921748 L → ℝ),
      (∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T) → (∀ α p, s α p ≤ w282358 p) →
      (∀ p, 0 ≤ w282358 p) →
    ∀ a₂ : ℝ, g.β / sc.T ≤ a₂ → a₂ ≤ g.β * sc.T → (∀ α, top α ≤ a₂) →
      ∑ p ∈ Ps, w.w866283 p * ∑ α,
          ((g.w368565 (iA α) (w563421 α)).w464261 (top α) (s α p) p.1.P +
            ((w785716 α).w924992 (iA α)).w464261 (hi α) (s α p) p.1.P - s α p * Real.log (p.1.P : ℕ)) ≤
        w231127 + w183586 - (1 - g.η) * Real.log N₀ * ∑ α, (top α - hi α) +
          ∑ p ∈ Ps, w.w866283 p * ∑ α, (3 * g.β / sc.T + 10 ^ 4 * w.w809109 ^ 2 * ε * w282358 p * Real.sqrt z +
            3 * g.η * s α p + c * sc.n * Real.log (g.β * sc.T) * hi α / (p.1.P : ℕ)) +
          Fintype.card κ * (10 ^ 4 * w.w809109 ^ 2 * ε * a₂ * Real.sqrt z * Real.log N₀ + a₂ + 10 * g.β) := by
  classical
  obtain ⟨w591178, w422018⟩ := w656129.w838481 hC
  obtain ⟨cG, w815512⟩ := w656129.w789546 hH hR w307653
  obtain ⟨c₁, w614127, w537861, hc₁⟩ : ∃ c₁ : ℕ, w591178 ≤ c₁ ∧ cG ≤ c₁ ∧ 100 ≤ c₁ :=
    ⟨w591178 + cG + 100, by omega, by omega, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 20 * c₁ + 2 := ⟨_, rfl⟩
  obtain ⟨c', hI'⟩ := w067703 L c₁ 20 (by omega) (by norm_num)
  obtain ⟨c'', w948653⟩ := w067703 L c₁ k (by omega) (by omega)
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 1000 * (w591178 + 2) * (k + 2) * (c₁ + 2) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = k * c₁ := ⟨_, rfl⟩
  refine ⟨c' + c'' + A + B + 20 * c₁ + 2, ?_⟩
  intro w sc sc₁ g h1 hω hT he hτ hG hlo hY w106278 hη σ q₀ p₀ hp₀ w200744 hq₀ κ _ _ hκ Lp w785716 iA w563421 hK w218792 w050955
    w911764 w703557 w492879 d hi top Qs hQs N₀ u v' v₁ w255117 _ w875734 _ z w004919 w713750 hu hv₁ hN₀ hz w650175 w412579 JB R w231127 w183586 ε w239323 w982678
    hR1 w508006 hDA w634891 hε0 w316566 Ps hPs s w282358 hs w193930 w273951 a₂ ha₂ w592079 htop
  have w970366 : 1000 * (w591178 + 2) * (k + 2) * (c₁ + 2) ≤ c' + c'' + A + B + 20 * c₁ + 2 := by rw [← hA]; omega
  have w536415 : k * c₁ + 1 ≤ c' + c'' + A + B + 20 * c₁ + 2 := by rw [← hB]; omega
  obtain ⟨sc', w012825⟩ := hI' w sc g (w178017.w451918.mono w (by omega) w106278)
  obtain ⟨w454187, w726506⟩ := w948653 w sc g (w178017.w451918.mono w (by omega) w106278)
  have w313712 : ∀ s₀ : w816080, Real.log s₀.Y ≤ s₀.T := fun s₀ => by
    have h0 := s₀.w746105
    have hn : (1 : ℝ) ≤ s₀.n := by exact_mod_cast s₀.w098468
    have w597482 : 0 ≤ Real.log s₀.Y := Real.log_nonneg (by linarith [s₀.w581903])
    have h2 := mul_le_mul_of_nonneg_right hn w597482
    linarith
  let w080718 : w816080 := { sc' with n := 1, w098468 := le_rfl, w746105 := by simpa using w313712 sc' }
  let w976441 : w816080 := { w454187 with n := 1, w098468 := le_rfl, w746105 := by simpa using w313712 w454187 }
  have w783926 : (1 : ℝ) ≤ sc'.T := by linarith [sc'.w487912]
  have hN1 : (1 : ℝ) ≤ sc'.T ^ c₁ := one_le_pow₀ w783926
  let D : w656129 w (c' + c'' + A + B + 20 * c₁ + 2) c₁ k κ w255117 w875734 :=
    { sc := sc, sc₁ := sc₁, g := g, n₁ := h1, ω₁ := hω, T₁ := hT, e₁ := he, τ₁ := hτ, G₁ := hG, lo₁ := hlo,
      Y₁ := hY, w654594 := w106278, w835297 := hη, σ := σ, q₀ := q₀, p₀ := p₀, w238391 := hp₀, w116731 := w200744,
      w993878 := hq₀, card_le := hκ, Lp := Lp, w785716 := w785716, iA := iA, w563421 := w563421, w755441 := hK, w614845 := w218792,
      tiles := w050955, w148122 := w911764, w467817 := w703557, w111066 := w492879, Qs := Qs, w552826 := hQs, u := u, v' := v',
      v₁ := v₁, z := z, w387922 := w004919, w228705 := w713750, w990192 := hu, w534654 := hv₁, w890196 := hN₀, w664846 := hz,
      w687568 := w650175, w412579 := w412579, JB := JB, R := R, w231127 := w231127, w183586 := w183586, ε := ε, w751102 := w239323, w926647 := w982678,
      w374580 := hR1, w386130 := w508006, w734692 := hDA, w533884 := w634891, w130531 := hε0, w421817 := w316566, Ps := Ps,
      w890233 := hPs, s := s, w282358 := w282358, w196681 := hs, w042251 := w193930, w509979 := w273951, a₂ := a₂,
      w232772 := ha₂, w628292 := w592079, w066515 := htop, sc' := sc', w080718 := w080718, w454187 := w454187, w976441 := w976441,
      inner' := w012825, w717015 := w726506, n₁' := rfl, ω₁' := rfl, T₁' := rfl, e₁' := rfl, τ₁' := rfl,
      w315772 := rfl, w200092 := rfl, Y₁' := rfl, w278255 := rfl, w117372 := rfl, w486616 := rfl, w934592 := rfl, w726398 := rfl,
      w818268 := rfl, w082122 := rfl, w011399 := rfl, N := ⌈sc'.T ^ c₁⌉₊,
      w161285 := Nat.ceil_pos.mpr (by linarith), w265841 := Nat.le_ceil _,
      w880545 := (Nat.ceil_lt_add_one (by linarith)).le }
  obtain ⟨E, -, -, hE, -⟩ := w357961.w080701.w945056 (κ × Fin D.N → w778835 w.D w875734) ∅
  let X : κ × Fin D.N → w131897 → w778835 w.D w875734 := fun i o => E o i
  have hX : w369767 fun o i => X i o := hE
  obtain ⟨w989778, w201393, hyA, w143579, w767853, w310462, w600512, w109544⟩ := w422018 D w614127 (by omega) X hX
  obtain ⟨ŷ, w421579, w223361, _, Z, w512847, w117957, w269742, w376922, w636585, hS1, hS2, w578794, w873088, hcap, hip, w254702⟩ :=
    w815512 D w537861 (by omega) w536415 X hX
  obtain ⟨B₁, B₂, w851138, hB₁, w200415, hB₂, hΦ₁, hΦ₂, w205586⟩ := w432170.w435568 D hc₁ (by omega) hX
  have w126421 : (1 : ℝ) ≤ D.w454187.T := by linarith [D.w454187.w487912]
  have w336675 : 1 ≤ w.w809109 := by
    obtain ⟨-, -, m₀, -, -, hm0, w171211, -⟩ := w106278.2.2.1
    have : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm0
    linarith
  have w136050 : (1 : ℝ) ≤ D.sc'.T := w783926
  have w271105 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.w161285
  set R₁ : ℝ := (D.N * D.R * D.sc'.T) ^ w591178 with hR₁
  have w775914 : 1 ≤ R₁ :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w271105 D.w374580) w136050)
  set w452652 : ℝ := max R₁ (D.w454187.T ^ (c₁ + 110)) with hRs
  set w053045 : ℝ := max (max (D.N * D.w231127 + R₁) (D.N * D.w183586 + R₁)) (D.g.β * D.w454187.T ^ c₁) with w025595
  have w404789 : 0 ≤ D.w231127 := w839363.v479103 w D.w751102
  have w125846 : 0 ≤ D.w183586 := w839363.v479103 w D.w926647
  have w875345 : 1 ≤ w452652 := le_max_of_le_left w775914
  have w313674 : ∀ j : ℕ, 0 ≤ D.w454187.T ^ j := fun j => pow_nonneg (by linarith) j
  have w814361 : 0 ≤ D.g.β := D.g.w751549.le
  have w984859 : w452652 ≤ R₁ + D.w454187.T ^ (c₁ + 110) :=
    max_le (le_add_of_nonneg_right (w313674 _)) (le_add_of_nonneg_left (by linarith))
  have w491672 : 0 ≤ w053045 := le_max_of_le_right (mul_nonneg w814361 (w313674 _))
  have w436106 : w053045 ≤ D.N * D.sc.G + R₁ + D.g.β * D.w454187.T ^ c₁ := by
    have hA' := mul_le_mul_of_nonneg_left D.w734692 (Nat.cast_nonneg D.N)
    have hB' := mul_le_mul_of_nonneg_left D.w533884 (Nat.cast_nonneg D.N)
    have w813904 := mul_nonneg w814361 (w313674 c₁)
    have w736210 : 0 ≤ (D.N : ℝ) * D.sc.G := mul_nonneg (Nat.cast_nonneg _) (by linarith [D.sc.w487912, D.sc.w935568])
    refine max_le (max_le ?_ ?_) ?_ <;> linarith
  have w284335 : ∀ {x : w.W.M.F} {R₀ B₀ e R₂ B₃ : ℝ}, w.v090508 x R₀ B₀ e → R₀ ≤ R₂ → B₀ ≤ B₃ →
      w.v090508 x R₂ B₃ e := fun ⟨y, hy, hd⟩ hR hB => ⟨y, hy.mono hR hB, hd⟩
  have hδ : (0 : ℝ) < (D.w454187.T ^ 20)⁻¹ := inv_pos.mpr (pow_pos (by linarith) _)
  have hδ1 : (D.w454187.T ^ 20)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w126421)
  have hρ : (0 : ℝ) < (⌈D.w454187.T ^ 10⌉₊ : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (pow_pos (by linarith) _))
  have w823810 : 0 ≤ Real.log (100 * w452652 / (D.w454187.T ^ 20)⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ w126421)
  have w773299 : D.w454187.T ^ (c₁ + 110) ≤ 22 * w452652 + 56 := by
    have := le_max_right R₁ (D.w454187.T ^ (c₁ + 110)); linarith
  have w146453 : D.w454187.T ^ cG ≤ D.w454187.T ^ (c₁ + 110) := pow_le_pow_right₀ w126421 (by omega)
  have w609979 : ∃ S₁ : w.W.M.F, w.IsRat S₁ (22 * w452652 + 56)
      (2 * w053045 + 2 * B₁ + 100 * w.w809109 * w452652 * Real.log (100 * w452652 / (D.w454187.T ^ 20)⁻¹)) ∧
      w748083 S₁ ∧ dist S₁ w421579 ≤ (D.w454187.T ^ 20)⁻¹ := by
    obtain ⟨S₁, hS₁, w317364⟩ := w873088
    refine ⟨S₁, hS₁.mono (by linarith) ?_, Ext.w152852.w590214 hS₁.fin, w317364⟩
    have h1 : D.g.β * D.w454187.T ^ cG ≤ w053045 :=
      le_max_of_le_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w126421 w537861) w814361)
    have h2 : 0 ≤ 100 * (w.w809109 : ℝ) * w452652 * Real.log (100 * w452652 / (D.w454187.T ^ 20)⁻¹) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) w823810
    linarith
  have hFa : ∃ f : w.W.M.F, w.IsRat f (22 * w452652 + 56) B₂ ∧ w748083 f ∧
      dist f ((⌈D.w454187.T ^ 10⌉₊ : ℝ).toNNReal • D.w335949 X) ≤ (D.w454187.T ^ 20)⁻¹ := by
    obtain ⟨f, hf, w641150⟩ := w205586
    exact ⟨f, hf.mono w773299 le_rfl, Ext.w152852.w590214 hf.fin, w641150⟩
  have w787750 : w.w664959 (D.ν X) w989778 ≤ D.N * (D.w231127 - ∑ p ∈ D.Ps ∪ D.P₂, w.w866283 p * ∑ α,
      ((D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (D.g.β * Real.exp (D.w563421 α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) -
        (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z))) +
      (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ w591178 := by simpa only [sub_sub] using w767853
  have w191172 : w.w664959 (D.ν X) w201393 ≤ D.N * (D.w183586 - ∑ p ∈ D.Ps ∪ D.P₂, w.w866283 p * ∑ α,
      (((D.w785716 α).w924992 (D.iA α)).w464261 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) -
        (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z))) +
      (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ w591178 := by simpa only [sub_sub] using w109544
  have w226871 : 0 ≤ 4 * (w.w809109 : ℝ) * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N) :=
    mul_nonneg (mul_nonneg (by positivity) (add_nonneg D.w130531 (one_div_nonneg.mpr (by linarith))))
      (Real.sqrt_nonneg _)
  have w160990 : 0 ≤ (D.w454187.T ^ 5)⁻¹ * Real.sqrt (Fintype.card κ * D.N) :=
    mul_nonneg (inv_nonneg.mpr (w313674 5)) (Real.sqrt_nonneg _)
  have w365566 := D.w727739 hX (hyA.mono (le_max_left _ _) (le_max_of_le_left (le_max_left _ _)))
    (w310462.mono (le_max_left _ _) (le_max_of_le_left (le_max_right _ _))) w787750 w191172 w143579 w600512
    (w284335 hΦ₁ (le_max_right _ _) le_rfl) (w284335 hΦ₂ (le_max_right _ _) le_rfl) w512847 ⟨w117957, w269742, w376922⟩ w636585
    ⟨hS1, hS2, w578794⟩ w609979 hFa hcap hip w254702 w875345 w491672 w851138 w200415 hδ hδ1 hδ hδ1 hρ w226871 w160990
  have hG' : Real.log (D.g.β * D.sc'.G) ≤ D.sc'.T := w432170.w492459 hc₁ w012825.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact D.w392269 (w731930 := w.w606687 (D.ν X)) w614127 (by omega) w970366 rfl rfl (Nat.le_ceil _) w851138 hB₁ w200415 hB₂
    w160990 le_rfl (w883580.Field.v690086.w874321 _) (D.w466112 hX) hG' (fun p hp α => D.w145845 hp α)
    D.w226859 D.w810595 hc₁ w875345 w984859 w491672 w436106 w365566

end w883580.Field.v690086

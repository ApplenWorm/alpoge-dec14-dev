module
public import P.M25680
public import P.M76719
public import P.M42796

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {w255117 : κ → ℕ} [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734]

namespace w493651

theorem w927384 (hH : w416668 L) (a : ℕ) :
    ∃ cF : ℕ, ∀ (w : w178017 L) (β : L ≃ₐ[ℚ] L) (s : w816080) (g : w566519), w.w819806 cF s g s.T →
      (g.β * s.T) ^ cF ≤ s.G → s.e = (s.T ^ a)⁻¹ → s.τ ≤ (s.T ^ (4 * a + 4))⁻¹ → g.β⁻¹ ≤ s.τ →
      ∀ (b : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], w849085 s.n b → g.w616240 b → (∀ m μ, b m μ ≤ 1) →
        s.Y ^ s.n * (g.β * s.T) ^ cF ≤ q → (Fintype.card w.D : ℝ) * Real.log q ≤ s.T →
        Nonempty (w.w514595 s β q b) := by
  obtain ⟨cH, hS⟩ := hH a
  refine ⟨cH + 40, ?_⟩
  intro w β s g hW hG he hτ w665466 b q _ hb w408410 hle w046396 hq
  have w879478 : 100 ≤ s.T := s.w487912
  have w857782 : 1 ≤ s.T := by linarith
  have w404670 : 0 < s.T := by linarith
  obtain ⟨⟨-, w491383, w971392, hlo, -, -, -, -⟩, w875379, w916902⟩ := id hW
  have w195375 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < s.T) (by omega)).trans_le w971392
  have w814361 : 0 < g.β := by linarith
  have w813904 : 1 < g.β * s.T := by nlinarith
  have w300150 : 0 < g.β * s.T := by linarith
  have w816214 : (g.β * s.T) ^ cH ≤ (g.β * s.T) ^ (cH + 40) := pow_le_pow_right₀ w813904.le (by omega)
  have w485854 : s.T ^ cH ≤ s.T ^ (cH + 40) := pow_le_pow_right₀ w857782 (by omega)
  have w231552 : s.T ^ (cH + 40) ≤ (g.β * s.T) ^ (cH + 40) :=
    pow_le_pow_left₀ w404670.le (le_mul_of_one_le_left w404670.le w195375.le) _
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by
    have h : 0 < Fintype.card w.D := by
      rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
    exact_mod_cast h
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w949725.w242273
  have hc1 : 1 ≤ w.w809109 := w110546.trans hdc
  have w958299 : (Fintype.card w.D : ℝ) ≤ s.T := hdc.trans ((le_self_pow₀ hc1 (by norm_num)).trans w916902)
  have w190203 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have w563214 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have w142431 : Real.log q ≤ s.T := le_trans (le_mul_of_one_le_left w563214 w110546) hq
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := s.ω.S) (f := s.ω.w) (by rw [s.ω.w654244]; norm_num)
  have hY : 0 ≤ s.Y := le_trans (by positivity) (s.w694196 P hP).2
  have hW' : w.w819806 cH s g s.T := w178017.w819806.w635123 w hW w857782 (by omega)
  have w171581 : s.Y ^ s.n * (g.β * s.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left w816214 (pow_nonneg hY _)).trans w046396
  have hq' : (q : ℝ) ≤ Real.exp s.T := (Real.log_le_iff_le_exp w190203).1 w142431
  obtain ⟨J⟩ := hS w β s g hW' b q hb w408410 hle w171581 hq'
  have hR : s.T ^ cH ≤ s.G := w485854.trans (w231552.trans hG)
  have hB : g.β * s.T ^ cH ≤ s.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ w195375.le (by omega)) w485854 (by positivity) (by positivity)
  have w681963 : (s.T ^ a)⁻¹ ≤ s.e := he.ge
  obtain ⟨J', -⟩ := w178017.w223076.mono w J hR hB w681963 hτ w681963
  have w123472 : w.w231743 s.ω := w178017.w183439.w131364 w w875379
  have hsupp : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < s.lo := by
    intro m μ hμ
    obtain ⟨i, hi, w494011⟩ : ∃ i < g.K, μ ∈ g.w158275 i := by
      by_contra w713276
      push Not at w713276
      exact hμ (w408410.2 m μ w713276)
    obtain ⟨w353163, w592289⟩ := w494011
    have hη := g.w890138
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := w592289
      _ ≤ g.β * s.T := by gcongr; exact e2.trans w491383
      _ < (g.β * s.T) ^ (cH + 40) := lt_self_pow₀ w813904 (by omega)
      _ ≤ s.lo := hlo
  have w441161 : 10 * (Fintype.card w.D : ℝ) * s.Y ^ s.n ≤ s.τ * q := by
    have h2 : (g.β * s.T) ^ 2 ≤ (g.β * s.T) ^ (cH + 40) := pow_le_pow_right₀ w813904.le (by omega)
    have w967713 : 10 ≤ g.β * s.T := by nlinarith
    have w754179 : 10 * (Fintype.card w.D : ℝ) * g.β ≤ (g.β * s.T) ^ (cH + 40) := by
      refine le_trans ?_ h2
      calc 10 * (Fintype.card w.D : ℝ) * g.β ≤ 10 * s.T * g.β :=
            mul_le_mul_of_nonneg_right (by linarith) w814361.le
        _ = 10 * (g.β * s.T) := by ring
        _ ≤ (g.β * s.T) * (g.β * s.T) := mul_le_mul_of_nonneg_right w967713 w300150.le
        _ = (g.β * s.T) ^ 2 := by ring
    calc 10 * (Fintype.card w.D : ℝ) * s.Y ^ s.n
        = g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * g.β) * s.Y ^ s.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * s.T) ^ (cH + 40) * s.Y ^ s.n := by gcongr
      _ = g.β⁻¹ * (s.Y ^ s.n * (g.β * s.T) ^ (cH + 40)) := by ring
      _ ≤ s.τ * q := mul_le_mul w665466 w046396 (by positivity) s.w282656.le
  exact ⟨{ tow223076 := J', w131364 := w123472, w321324 := hb, le_one := hle, supp := hsupp, «hat» := w441161,
            w221366 := hq }⟩

end w493651

namespace w600696

open Classical in
theorem w140537 (hH : w416668 L) (a : ℕ) :
    ∃ w175595 : ℕ, ∀ {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {w255117 : κ → ℕ}
      [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734] (D : w656129 w c c₁ k κ w255117 w875734), w175595 ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s s₁ : w816080, w796301 D a s → w440013 s s₁ →
    ∃ (w412579 : ∀ α, w.w514595 s₁ 1 (w255117 α) (D.g.w771401 (D.iA α) (D.w563421 α)))
      (JB : ∀ α, w.w514595 s D.σ w875734 ((D.w785716 α).w114037 (D.iA α)))
      (w170529 : ∀ α, w.w514595 s D.σ (w255117 α) ((D.w785716 α).w114037 (D.iA α)))
      (_ : ∀ α, w.w464112 s (D.M α) (fun τ' => (w148808 D.σ (D.g.w368565 (D.iA α) (D.w563421 α)) ((D.w785716 α).w924992 (D.iA α)) τ').w321324)),
      (∀ α, (w412579 α).Y = (D.w412579 α).Y) ∧ ∀ α, (JB α).Y = (D.JB α).Y := by
  obtain ⟨cF, hF⟩ := w493651.w927384 hH a
  refine ⟨cF + 4 * a + 4, ?_⟩
  intro w c c₁ k κ _ _ w255117 _ w875734 _ D w277847 hk hc s s₁ w815512 w313416
  obtain ⟨hω, hn, hlo, hY, hT, hτ, hG, he, -⟩ := w815512
  obtain ⟨hn₁, hω₁, hT₁, he₁, hτ₁, hG₁, w020212, w019538⟩ := w313416
  obtain ⟨w127481, w683664, ilo, iY, w769206, w490919, w907319, w583842, w140793, w922438, w379795, w518472, w775099⟩ := D.w717015
  have hc1 : 1 ≤ c := le_trans (Nat.le_add_left 1 _) hc
  have hcF : cF ≤ c₁ := by omega
  have ha4 : 4 * a + 4 ≤ c₁ := by omega
  have w943180 : a ≤ c₁ := by omega
  have w532320 : k ≠ 0 := by omega
  have w143865 : D.sc.n ≠ 0 := by have := D.sc.w098468; omega
  have w879478 : (100 : ℝ) ≤ D.sc.T := D.sc.w487912
  have w404670 : 0 < D.sc.T := by linarith
  obtain ⟨⟨-, -, -, w971392, w971163, -, -, -, -⟩, -, -, w628739⟩ := D.w654594
  have w195375 : 1 < D.g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < D.sc.T) (by omega)).trans_le w971392
  have w814361 : 0 < D.g.β := by linarith
  have w404728 : D.g.β ≠ 0 := w814361.ne'
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by
    have h : 0 < Fintype.card w.D := by
      rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
    exact_mod_cast h
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w949725.w242273
  have w958299 : (Fintype.card w.D : ℝ) ≤ D.sc.T :=
    hdc.trans ((le_self_pow₀ (w110546.trans hdc) (by norm_num)).trans w628739)
  have w813904 : 1 ≤ D.g.β * D.sc.T := by nlinarith
  have w300150 : 0 < D.g.β * D.sc.T := by linarith
  have w967713 : 10 ≤ D.g.β * D.sc.T := by nlinarith
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := D.sc.ω.S) (f := D.sc.ω.w)
    (by rw [D.sc.ω.w654244]; norm_num)
  have w722820 : 1 ≤ D.sc.Y :=
    ((one_le_pow₀ w813904).trans w971163).trans ((D.sc.w694196 P hP).1.trans (D.sc.w694196 P hP).2)
  have w414347 : 0 ≤ D.sc.Y ^ D.sc.n := pow_nonneg (by linarith) _
  have w126421 : 1 ≤ D.w454187.T := by linarith [D.w454187.w487912]
  have w796124 : 0 < D.w454187.T := by linarith
  have w315016 : D.sc.T ≤ D.w454187.T := by rw [w769206]; exact le_self_pow₀ (by linarith) w532320
  have w704522 : 1 ≤ D.g.β * D.w454187.T := one_le_mul_of_one_le_of_one_le w195375.le w126421
  have w064481 : D.sc.e ≤ (D.w454187.T ^ a)⁻¹ := by
    have h1 : 1 ≤ D.w454187.T ^ c₁ := one_le_pow₀ w126421
    calc D.sc.e ≤ D.w454187.T ^ c₁ * D.sc.e := le_mul_of_one_le_left D.sc.w126749.le h1
      _ ≤ D.w454187.e := w922438
      _ = (D.w454187.T ^ c₁)⁻¹ := w140793
      _ ≤ (D.w454187.T ^ a)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ w126421 w943180)
  have w366077 : D.sc.G ≤ D.w454187.G := by
    have h1 : 1 ≤ D.w454187.T ^ c₁ := one_le_pow₀ w126421
    have w736210 : 0 ≤ D.sc.G := by linarith [D.sc.w935568]
    exact (le_mul_of_one_le_left w736210 h1).trans w379795
  have w243120 : ∀ α, D.N₀ ≤ D.M α ∧ D.M α ≤ w255117 α ∧ w255117 α ≤ w875734 := by
    intro α
    have w004919 := NeZero.ne (w255117 α)
    have w713750 := NeZero.ne w875734
    have hu : 0 < D.u α := Nat.pos_of_ne_zero fun h => w004919 (by rw [D.w387922 α, h]; simp)
    have hm0 : 0 < w.m0 := Nat.pos_of_ne_zero fun h => w004919 (by rw [D.w387922 α, h]; simp)
    have hv₁ : 0 < D.v₁ := Nat.pos_of_ne_zero fun h => w004919 (by rw [D.w387922 α, h]; simp)
    have hv' : 0 < D.v' α := Nat.pos_of_ne_zero fun h => w713750 (by rw [D.w228705 α, h]; simp)
    refine ⟨Nat.le_mul_of_pos_right _ hu, ?_, ?_⟩
    · calc D.M α ≤ w.m0 * D.M α := Nat.le_mul_of_pos_left _ hm0
        _ ≤ w.m0 * D.M α * D.v₁ := Nat.le_mul_of_pos_right _ hv₁
        _ = w255117 α := by rw [D.w387922 α]; simp only [w656129.M, w656129.N₀]; ring
    · rw [D.w228705 α]; exact Nat.le_mul_of_pos_right _ hv'
  have w837082 : (Fintype.card w.D : ℝ) * Real.log w875734 ≤ D.w454187.T := D.w664846.trans (D.w687568.trans w315016)
  have w354342 : k * cF ≤ c * (D.sc.n + 2) :=
    (Nat.mul_le_mul_left k hcF).trans
      ((le_trans (Nat.le_succ _) hc).trans (Nat.le_mul_of_pos_right c (by omega)))
  have w347995 : 2 ≤ c * (D.sc.n + 2) :=
    le_trans (by omega : 2 ≤ 1 * (D.sc.n + 2)) (Nat.mul_le_mul_right _ hc1)
  have w916578 : D.g.β * D.w454187.T ≤ (D.g.β * D.sc.T) ^ k := by
    rw [w769206, mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ w195375.le w532320) (pow_nonneg w404670.le _)
  have w678708 : (D.g.β * D.w454187.T) ^ cF ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) := by
    calc (D.g.β * D.w454187.T) ^ cF ≤ ((D.g.β * D.sc.T) ^ k) ^ cF :=
          pow_le_pow_left₀ (by linarith) w916578 _
      _ = (D.g.β * D.sc.T) ^ (k * cF) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ w813904 w354342
  have w754179 : 10 * (Fintype.card w.D : ℝ) * D.g.β ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) := by
    calc 10 * (Fintype.card w.D : ℝ) * D.g.β ≤ 10 * D.sc.T * D.g.β :=
          mul_le_mul_of_nonneg_right (by linarith) w814361.le
      _ = 10 * (D.g.β * D.sc.T) := by ring
      _ ≤ (D.g.β * D.sc.T) * (D.g.β * D.sc.T) := mul_le_mul_of_nonneg_right w967713 w300150.le
      _ = (D.g.β * D.sc.T) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_right₀ w813904 w347995
  have hN₀ : D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) ≤ (D.N₀ : ℝ) := D.w890196
  have w619423 : ∀ q : ℕ, D.N₀ ≤ q → q ≤ w875734 →
      D.sc.Y ^ D.sc.n * (D.g.β * D.w454187.T) ^ cF ≤ q ∧
      10 * (Fintype.card w.D : ℝ) * D.sc.Y ^ D.sc.n ≤ D.w454187.τ * q ∧
      (Fintype.card w.D : ℝ) * Real.log q ≤ D.w454187.T := by
    intro q h1 h2
    have w094685 : D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) ≤ (q : ℝ) :=
      hN₀.trans (by exact_mod_cast h1)
    have hpos : (1 : ℝ) ≤ D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ w722820) (one_le_pow₀ w813904)
    have w190203 : (0 : ℝ) < q := by linarith
    refine ⟨(mul_le_mul_of_nonneg_left w678708 w414347).trans w094685, ?_, ?_⟩
    · calc 10 * (Fintype.card w.D : ℝ) * D.sc.Y ^ D.sc.n
          = D.g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * D.g.β) * D.sc.Y ^ D.sc.n := by field_simp
        _ ≤ D.g.β⁻¹ * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) * D.sc.Y ^ D.sc.n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w754179 (inv_nonneg.2 w814361.le)) w414347
        _ = D.g.β⁻¹ * (D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2))) := by ring
        _ ≤ D.w454187.τ * q := mul_le_mul w907319 w094685 (by linarith) D.w454187.w282656.le
    · have w713750 : (q : ℝ) ≤ w875734 := by exact_mod_cast h2
      exact (mul_le_mul_of_nonneg_left        (Real.log_le_log w190203 w713750) (by linarith)).trans w837082
  have w459093 := fun α : κ => w619423 (w255117 α) ((w243120 α).1.trans (w243120 α).2.1) (w243120 α).2.2
  have w156343 := fun α : κ => w619423 (D.M α) (w243120 α).1 ((w243120 α).2.1.trans (w243120 α).2.2)
  have w194619 := fun α : κ => w619423 w875734 ((w243120 α).1.trans ((w243120 α).2.1.trans (w243120 α).2.2)) le_rfl
  have w817069 : ∀ α, ∃ J' : w.w514595 s₁ 1 (w255117 α) (D.g.w771401 (D.iA α) (D.w563421 α)), J'.Y = (D.w412579 α).Y := by
    intro α
    refine w178017.w514595.v746314 w (D.w412579 α) (by rw [hω₁, hω, w127481, D.ω₁]) (by rw [hn₁, D.n₁])
      (by rw [w020212, hlo, ilo, D.lo₁]) (by rw [w019538, hY, iY, D.Y₁]) (by rw [D.T₁, hT₁, hT]; exact w315016)
      (by rw [D.e₁, he₁, he]; exact w064481) (by rw [D.G₁, hG₁, hG]; exact w366077)
      (by rw [hτ₁, hτ, D.τ₁]; exact w490919) ?_
    rw [w019538, hY, iY, hn₁, hτ₁, hτ, pow_one]
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ w722820 w143865) (by positivity)).trans (w459093 α).2.1
  have hJB : ∀ α, ∃ J' : w.w514595 s D.σ w875734 ((D.w785716 α).w114037 (D.iA α)), J'.Y = (D.JB α).Y := by
    intro α
    refine w178017.w514595.v746314 w (D.JB α) (by rw [hω, w127481]) (by rw [hn, w683664]) (by rw [hlo, ilo])
      (by rw [hY, iY]) (by rw [hT]; exact w315016) (by rw [he]; exact w064481) (by rw [hG]; exact w366077)
      (by rw [hτ]; exact w490919) ?_
    rw [hY, iY, hn, w683664, hτ]
    exact (w194619 α).2.1
  choose w412579 w817069 using w817069
  choose JB hJB using hJB
  have hWs : w.w819806 cF s D.g s.T := by
    obtain ⟨-, w189880⟩ := w775099
    have h := w178017.w819806.w635123 w w189880 w126421 hcF
    simpa only [w178017.w819806, w386538, hω, hlo, hY, hT] using h
  have w391614 : (D.g.β * s.T) ^ cF ≤ s.G := by
    rw [hT, hG]; exact (pow_le_pow_right₀ w704522 hcF).trans w518472
  have w162504 : s.e = (s.T ^ a)⁻¹ := by rw [hT]; exact he
  have w925897 : s.τ ≤ (s.T ^ (4 * a + 4))⁻¹ := by
    rw [hτ, hT]; exact w583842.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w126421 ha4))
  have w381643 : D.g.β⁻¹ ≤ s.τ := by rw [hτ]; exact w907319
  have w838541 : ∀ α, D.iA α ≤ D.g.K := fun α => (D.tiles α).2.1.trans (D.tiles α).2.2
  have w129541 : ∀ α, Nonempty (w.w514595 s D.σ (w255117 α) ((D.w785716 α).w114037 (D.iA α))) := by
    intro α
    refine hF w D.σ s D.g hWs w391614 w162504 w925897 w381643 _ (w255117 α) (by rw [hn, w683664]; exact (D.JB α).w321324) ?_
      (D.JB α).le_one (by rw [hY, iY, hn, w683664, hT]; exact (w459093 α).1) (by rw [hT]; exact (w459093 α).2.2)
    rw [← w883580.v298554.w469412 (D.w785716 α) (w838541 α)]
    exact w883580.v088177.w744601 _
  have w001524 : ∀ α τ', Nonempty (w.w514595 s τ' (D.M α)
      ((w148808 D.σ (D.g.w368565 (D.iA α) (D.w563421 α)) ((D.w785716 α).w924992 (D.iA α)) τ').w321324)) := by
    intro α τ'
    have w633877 : ∀ i, (D.w785716 α).w721853 i ≤ D.sc.n := fun i =>
      (Nat.sub_le _ _).trans (((D.w785716 α).anti (Nat.zero_le i)).trans (D.w111066 α))
    have hf : ∀ i, (w148808 D.σ (D.g.w368565 (D.iA α) (D.w563421 α)) ((D.w785716 α).w924992 (D.iA α)) τ').f i ≤
        s.n := by
      intro i
      rw [hn, w683664]
      have := w633877 i
      simp only [w148808, w566519.w368565, v298554.w924992]
      split_ifs <;> omega
    refine hF w τ' s D.g hWs w391614 w162504 w925897 w381643 _ (D.M α) (w883580.v088177.w984150 _ hf)
      (w883580.v088177.w744601 _) (w883580.v088177.w269961 _)
      (by rw [hY, iY, hn, w683664, hT]; exact (w156343 α).1) (by rw [hT]; exact (w156343 α).2.2)
  exact ⟨w412579, JB, fun α => (w129541 α).some, fun α τ' => (w001524 α τ').some, w817069, hJB⟩

end w600696
end w883580.Field.v690086

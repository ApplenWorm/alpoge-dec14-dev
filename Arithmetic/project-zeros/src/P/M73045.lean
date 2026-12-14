module

public import P.M83083
public import P.M59382
public import P.M89842
public import P.M42036
public import P.M38995

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w168529.w965165 {E : w541013 L} (F : E.w168529) (hc : 2 ≤ E.w229224) :
    w225675 F.B ^ 2 ≤ 2 * Fintype.card E.w.D * E.sc.T := by
  have w604799 := F.w988617
  have hU := F.X.w536483 0 (Nat.zero_le _)
  have h3 := w063112.w812984 (w063112.w949131 hU)
  have hX : w369767 (F.X.X 0) := (w834876.1 h3).1 ⟨0, by omega⟩
  exact v476373.w353427 E.ℛ (by omega) hc
    ⟨w604799.1, w604799.2.1, E.g, E.w654594, E.w989337, w604799.2.2.2.1⟩ w604799.2.2.2.2 hX

theorem w462089 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      F.γ - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.v885041 F.u) := by
  intro k
  obtain ⟨c₁, w424931⟩ := w346616.w646452 hH
  obtain ⟨c₂, w169087⟩ := w346616.w210281 hH (k + 1)
  refine ⟨0, max (max c₁ c₂) (2 * k + 8), ?_⟩
  intro E hE F _
  have w400209 : E.v364617 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have w238992 : E.v364617 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have w303042 : E.v364617 (2 * k + 8) := hE.mono (le_max_right _ _)
  have w610489 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : 0 < E.Z := by linarith
  have w658307 : E.Z ^ (2 * k + 8) ≤ E.sc.T := w303042.2.1
  have w404670 : 0 < E.sc.T := lt_of_lt_of_le (by positivity) w658307
  have hβ : 0 < E.g.β := E.g.w751549
  have hchain : ∀ n : ℕ, n ≤ F.r → dist (E.S.v885041 (E.A • w346616.w392675 F n)) (E.S.v885041 (E.A • w346616.w392675 F 0)) ≤
      n * (E.g.β / E.sc.T) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      calc dist (E.S.v885041 (E.A • w346616.w392675 F (n + 1))) (E.S.v885041 (E.A • w346616.w392675 F 0))
          ≤ dist (E.S.v885041 (E.A • w346616.w392675 F (n + 1))) (E.S.v885041 (E.A • w346616.w392675 F n)) +
            dist (E.S.v885041 (E.A • w346616.w392675 F n)) (E.S.v885041 (E.A • w346616.w392675 F 0)) := dist_triangle _ _ _
        _ ≤ E.g.β / E.sc.T + n * (E.g.β / E.sc.T) := add_le_add (w424931 E w400209 F n (by omega)) (ih (by omega))
        _ = ((n + 1 : ℕ) : ℝ) * (E.g.β / E.sc.T) := by push_cast; ring
  have hd := hchain F.r le_rfl
  rw [w346616.w575187]
  have hvol : ∀ y, E.S.w907786 (E.S.v885041 y) = 0 := fun y => (E.S.v485645.w453492 y y).2.1
  have hlip : |E.S.b F.B (E.S.v885041 (E.A • w346616.w392675 F F.r)) - E.S.b F.B (E.S.v885041 (E.A • w346616.w392675 F 0))| ≤
      2 * w225675 F.B * dist (E.S.v885041 (E.A • w346616.w392675 F F.r)) (E.S.v885041 (E.A • w346616.w392675 F 0)) :=
    E.S.v485645.w388680 F.B (hvol (E.A • w346616.w392675 F F.r)) (hvol (E.A • w346616.w392675 F 0))
  have hg := w169087 E w238992 F
  set b := w225675 F.B with w749989
  set rr : ℝ := (F.r : ℝ) with w516262
  set d : ℝ := (Fintype.card E.w.D : ℝ) with w760176
  have w055743 : 0 ≤ b := w603083 _
  have hb2 : b ^ 2 ≤ 2 * d * E.sc.T := F.w965165 (le_trans (by omega) w303042.1)
  have hr0 : 0 ≤ rr := Nat.cast_nonneg _
  have w449104 : rr ≤ E.Z := le_trans (Nat.cast_le.2 F.r_le) F.w713121
  have w522437 : d ≤ E.Z := by
    have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
      one_add_mul_le_pow (by norm_num) _
    have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.w982104
    have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) hP _
    have h3 := E.pow_le
    norm_num at h1
    linarith
  have e1 : b ^ 2 * rr ^ 2 ≤ 2 * E.sc.T * E.Z ^ 3 := by
    have w367731 : rr ^ 2 ≤ E.Z ^ 2 := pow_le_pow_left₀ hr0 w449104 2
    calc b ^ 2 * rr ^ 2 ≤ (2 * d * E.sc.T) * E.Z ^ 2 := mul_le_mul hb2 w367731 (sq_nonneg _) (by positivity)
      _ ≤ (2 * E.Z * E.sc.T) * E.Z ^ 2 := by gcongr
      _ = 2 * E.sc.T * E.Z ^ 3 := by ring
  have e2 : 32 * E.Z ^ (2 * k + 3) ≤ E.sc.T := by
    have h5 : (32 : ℝ) ≤ E.Z ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) w610489 5
      norm_num at this ⊢
      linarith
    calc 32 * E.Z ^ (2 * k + 3) ≤ E.Z ^ 5 * E.Z ^ (2 * k + 3) := by gcongr
      _ = E.Z ^ (2 * k + 8) := by ring
      _ ≤ E.sc.T := w658307
  have w694113 : (4 * b * rr * E.Z ^ k) ^ 2 ≤ E.sc.T ^ 2 := by
    calc (4 * b * rr * E.Z ^ k) ^ 2 = 16 * (b ^ 2 * rr ^ 2) * E.Z ^ (2 * k) := by ring
      _ ≤ 16 * (2 * E.sc.T * E.Z ^ 3) * E.Z ^ (2 * k) := by gcongr
      _ = E.sc.T * (32 * E.Z ^ (2 * k + 3)) := by ring
      _ ≤ E.sc.T * E.sc.T := by gcongr
      _ = E.sc.T ^ 2 := by ring
  have w036682 : 4 * b * rr * E.Z ^ k ≤ E.sc.T := by
    have h0 : 0 ≤ 4 * b * rr * E.Z ^ k := by positivity
    nlinarith
  have w361900 : 0 < E.Z ^ k := pow_pos w019127 k
  have h1 : 2 * b * (rr * (E.g.β / E.sc.T)) ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    rw [show 2 * b * (rr * (E.g.β / E.sc.T)) = E.g.β * (2 * b * rr) / E.sc.T by ring, div_le_iff₀ w404670]
    calc E.g.β * (2 * b * rr) = E.g.β * (E.Z ^ k)⁻¹ * (2 * b * rr * E.Z ^ k) := by field_simp
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ * (E.sc.T / 2) := by gcongr; linarith
      _ = E.g.β * (E.Z ^ k)⁻¹ / 2 * E.sc.T := by ring
  have h2 : E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    rw [pow_succ, mul_inv]
    have w222497 : E.Z⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ w019127 (by norm_num)]; linarith
    calc E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹) ≤ E.g.β * ((E.Z ^ k)⁻¹ * (1 / 2)) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ / 2 := by ring
  have hl := (abs_le.1 hlip).1
  have w700477 : 2 * b * dist (E.S.v885041 (E.A • w346616.w392675 F F.r)) (E.S.v885041 (E.A • w346616.w392675 F 0)) ≤
      2 * b * (rr * (E.g.β / E.sc.T)) := by gcongr
  have hg' : F.γ - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.S.b F.B (E.S.v885041 (E.A • w346616.w392675 F 0)) := hg
  linarith

end w920300.w541013

end

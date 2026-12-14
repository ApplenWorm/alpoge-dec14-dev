module

public import P.M86898
public import P.M20626
public import P.M83818
public import P.M61526
public import P.M17171
public import P.M16493
public import P.M19182
public import P.M68529

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w346616
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open w205903 in
theorem w646452 (hH : v690086.w416668 L) : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ (F : E.w168529) (k : ℕ),
    k < F.r → dist (E.S.v885041 (E.A • w392675 F (k + 1))) (E.S.v885041 (E.A • w392675 F k)) ≤ E.g.β / E.sc.T := by
  classical
  obtain ⟨c₀, hc₀⟩ := w920300.v705012.w884403 hH
  refine ⟨c₀ + 10, ?_⟩
  intro E hE F k hk
  obtain ⟨hcR, hZc, -⟩ := hE
  have hr := F.r_eq
  have w370123 : k < F.S.r := by omega
  have hm1 : 1 ≤ F.m' := F.w562341.trans F.w206267
  have hn : (w920300.w816080.depth E.sc F.m').n = F.m' := w920300.w816080.w495889 hm1 F.w881334
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have w879478 : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have w461379 : E.Z ^ 10 ≤ E.sc.T := (pow_le_pow_right₀ w081952 (by omega : 10 ≤ c₀ + 10)).trans hZc
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ w081952 (by norm_num : (10 : ℕ) ≠ 0)).trans w461379
  have w643445 := E.w654594.2.1
  have w874779 : E.sc.T ^ E.w229224 ≤ E.g.β := w643445.2.2.1
  have hlo : (E.g.β * E.sc.T) ^ E.w229224 ≤ E.sc.lo := w643445.2.2.2.1
  have w195375 : (1 : ℝ) ≤ E.g.β := (one_le_pow₀ (by linarith)).trans w874779
  have w813904 : (1 : ℝ) ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le w195375 (by linarith)
  have w607208 : E.g.β⁻¹ ≤ E.sc.τ := E.w654594.1.1.2
  have w346437 : (E.g.β * E.sc.T) ^ 10 ≤ E.sc.lo := (pow_le_pow_right₀ w813904 (by omega)).trans hlo
  have w971163 : (E.g.β * E.sc.T) ^ c₀ ≤ E.sc.lo := (pow_le_pow_right₀ w813904 (by omega)).trans hlo
  have w384177 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo := (pow_le_pow_right₀ w813904 (by omega)).trans hlo
  have w206306 : (1 : ℝ) ≤ E.sc.lo := (one_le_pow₀ w813904).trans w346437
  have w053036 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    simp only [w541013.Υ, Nat.cast_pow]; exact E.w512968
  have w983297 : E.sc.lo ≤ (E.Υ : ℝ) := (le_self_pow₀ w206306 (by norm_num)).trans w053036
  have w392077 : E.sc.T ^ c₀ ≤ (E.Υ : ℝ) :=
    ((pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) w195375) c₀).trans w971163).trans w983297
  have w597482 : 0 ≤ E.sc.Y := by
    obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      have h1 := E.sc.ω.w654244
      rw [h0, Finset.sum_empty] at h1
      exact zero_ne_one h1
    have h2 := (E.sc.w694196 P hP).2
    have h3 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := w037822 E
  have w460004 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.w982104
  have w144009 : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
    have hm : (E.m₁ : ℝ) ≤ E.w646443 := by exact_mod_cast E.w940696
    have h1 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.g.K * E.g.η := by
      rw [← E.w484530, E.w749008]; push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) E.g.w890138.le
    calc ((E.p.1.P : ℕ) : ℝ) = Real.exp (Real.log ((E.p.1.P : ℕ) : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (E.g.K * E.g.η) := Real.exp_le_exp.2 h1
      _ ≤ E.Z := E.w419725
  have w790002 : ((E.p.1.P : ℕ) : ℝ) ≤ E.sc.T := w144009.trans hZT
  have hSP : F.S.P = E.P := F.w451127
  have w624311 : (F.S.N k : ℝ) = (E.P : ℝ) * E.Υ * F.S.N (k + 1) := by
    rw [F.S.w747782 k w370123, hSP, F.w167659]; push_cast [w541013.Υ]; ring
  have w449104 : (F.S.r : ℝ) ≤ E.Z := by rw [hr]; exact (Nat.cast_le.2 F.r_le).trans F.w713121
  have w349016 : (Fintype.card (Option (Spec k F.S.r ⊕ Unit)) : ℝ) ≤ 2 * E.Z := by
    have h1 : Fintype.card (Option (Spec k F.S.r ⊕ Unit)) = F.S.r + 1 := by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
    rw [h1]; push_cast; linarith
  have w934531 : E.Z ^ 3 ≤ E.Z ^ 10 := pow_le_pow_right₀ w081952 (by norm_num)
  have w453521 : 2 * E.Z ^ 2 ≤ E.Z ^ 3 := by
    have e : E.Z ^ 3 = E.Z * E.Z ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have w745839 : E.Z ≤ E.Z ^ 2 := le_self_pow₀ w081952 (by norm_num)
  have w990578 : (Fintype.card (Option (Spec k F.S.r ⊕ Unit)) : ℝ) ≤ E.sc.T := by
    linarith [w349016, w453521, w934531, w461379, w745839]
  have hcard : (Fintype.card E.w.D : ℝ) * Fintype.card (Option (Spec k F.S.r ⊕ Unit)) ≤ E.sc.T := by
    calc _ ≤ E.Z * (2 * E.Z) := mul_le_mul hd w349016 (Nat.cast_nonneg _) (by linarith)
      _ = 2 * E.Z ^ 2 := by ring
      _ ≤ E.sc.T := (w453521.trans w934531).trans w461379
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos E.g.w751549 (by linarith)).le
  have w570746 : ∀ (q : ℕ) [NeZero q],
      (Fintype.card (w778835 E.w.D q) : ℝ) = Real.exp ((Fintype.card E.w.D : ℝ) * Real.log q) := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    simp [w778835, Fintype.card_pi, ZMod.card]
  have w331110 : ∀ (q : ℕ) [NeZero q], (Fintype.card (w778835 E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [w570746, ← Real.log_pow, Real.exp_log (pow_pos hq _)]
  have w595072 : (Fintype.card (w778835 E.w.D (F.S.N (k + 1))) : ℝ) ≤ Real.exp E.sc.T := by
    rw [w570746]; exact Real.exp_le_exp.2 (F.adm (k + 1) (by omega)).2
  have w882551 : (Fintype.card (w772727 F k) : ℝ) ≤ Real.exp E.sc.T := w019358 F hk w461379
  have w776178 : ∀ γ : Spec k F.S.r ⊕ Unit, E.sc.Y ^ (w920300.w816080.depth E.sc F.m').n * (E.g.β * E.sc.T) ^ c₀ ≤
      (w340002 F k γ : ℝ) ∧ (Fintype.card E.w.D : ℝ) * Real.log (w340002 F k γ) ≤ E.sc.T := by
    intro γ
    have ha := F.adm _ (w606565 F hk (some γ))
    rw [hn]
    exact ⟨(mul_le_mul_of_nonneg_left w971163 (pow_nonneg w597482 _)).trans ha.1, ha.2⟩
  have w091544 : (w340002 F k (.inr ()) : ℝ) * E.sc.T ^ c₀ ≤ F.S.N k ∧
      (Fintype.card E.w.D : ℝ) * Real.log (F.S.N k) ≤ E.sc.T := by
    refine ⟨?_, (F.adm k hk.le).2⟩
    show (F.S.N (k + 1) : ℝ) * E.sc.T ^ c₀ ≤ F.S.N k
    rw [w624311]
    have w595136 : (0 : ℝ) ≤ F.S.N (k + 1) := Nat.cast_nonneg _
    have w680182 : E.sc.T ^ c₀ ≤ (E.P : ℝ) * E.Υ := w392077.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    calc (F.S.N (k + 1) : ℝ) * E.sc.T ^ c₀ ≤ F.S.N (k + 1) * ((E.P : ℝ) * E.Υ) := mul_le_mul_of_nonneg_left w680182 w595136
      _ = (E.P : ℝ) * E.Υ * F.S.N (k + 1) := by ring
  have w336675 : 1 ≤ E.w.w809109 := by linarith [E.w.w949725.hundred]
  have w977374 : E.w.w809109 ^ 3 ≤ E.Z := (pow_le_pow_right₀ w336675 (by norm_num)).trans E.w490487
  have h4 : 4 * (Fintype.card E.w.D : ℝ) * E.w.w809109 ^ 3 * (F.S.P : ℝ) * F.S.N (k + 1) ≤ E.sc.τ * F.S.N k := by
    have w562145 : 4 * (Fintype.card E.w.D : ℝ) * E.w.w809109 ^ 3 ≤ E.sc.τ * E.Υ := by
      have h1 : (Fintype.card E.w.D : ℝ) * E.w.w809109 ^ 3 ≤ E.Z * E.Z :=
        mul_le_mul hd w977374 (by positivity) (by linarith)
      have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 10 ≤ E.sc.τ * E.Υ :=
        mul_le_mul w607208 (w346437.trans w983297) (by positivity) (by linarith [E.sc.w282656])
      have h3 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 10 = E.g.β ^ 9 * E.sc.T ^ 10 := by
        have : E.g.β ≠ 0 := by linarith
        field_simp
      have h5 : E.sc.T ^ 10 ≤ E.g.β ^ 9 * E.sc.T ^ 10 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ w195375)
      have w911673 : 4 * (E.Z * E.Z) ≤ E.sc.T ^ 10 := by
        have e0 : E.Z * E.Z ≤ E.sc.T * E.sc.T := mul_le_mul hZT hZT (by linarith) (by linarith)
        have e1 : 4 * (E.Z * E.Z) ≤ E.sc.T * E.sc.T * E.sc.T := by
          calc 4 * (E.Z * E.Z) ≤ 4 * (E.sc.T * E.sc.T) := by linarith
            _ ≤ E.sc.T * (E.sc.T * E.sc.T) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = E.sc.T * E.sc.T * E.sc.T := by ring
        have e2 : E.sc.T * E.sc.T * E.sc.T = E.sc.T ^ 3 := by ring
        rw [e2] at e1
        exact e1.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
      rw [h3] at h2
      linarith [h1, w911673, h5, h2]
    rw [w624311, show (F.S.P : ℝ) = (E.P : ℝ) by rw [hSP]]
    have hPN : (0 : ℝ) ≤ (E.P : ℝ) * F.S.N (k + 1) := by positivity
    calc 4 * (Fintype.card E.w.D : ℝ) * E.w.w809109 ^ 3 * (E.P : ℝ) * F.S.N (k + 1) =
          (4 * (Fintype.card E.w.D : ℝ) * E.w.w809109 ^ 3) * ((E.P : ℝ) * F.S.N (k + 1)) := by ring
      _ ≤ (E.sc.τ * E.Υ) * ((E.P : ℝ) * F.S.N (k + 1)) := mul_le_mul_of_nonneg_right w562145 hPN
      _ = E.sc.τ * ((E.P : ℝ) * E.Υ * F.S.N (k + 1)) := by ring
  have w075152 := w044136 F hk
  have w123109 : w369767 (F.X.X k) := w063112.w812984 w075152
  have w578897 : k + 1 ≤ F.S.r := by omega
  have w078753 : w369767 (F.X.X' k) :=
    (w834876.1 (w063112.w812984 (F.X.w536483 (k + 1) w578897))).1 ⟨k, by omega⟩
  have hNames := w996089 F hk
  have w378539 : ∀ γ, w369767 (w434347 F k γ) := fun γ => (w834876.1 hNames).1 γ
  have w245841 : ∀ α, w369767 (w491099 F k (v585129 k F.S.r α)) := by
    rintro (_ | γ)
    · show w369767 (w491099 F k k); rw [w748587]; exact w123109
    · exact w378539 γ
  have w655168 : ∀ α, w369767 (w491099 F (k + 1) (v585129 k F.S.r α)) := by
    rintro (_ | γ)
    · show w369767 (w491099 F (k + 1) k); rw [w188970]; exact w078753
    · rw [w849676]; exact w378539 γ
  have w577631 : ∀ j, w920300.w733139 E.w E.sc E.w229224 E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.w881334, E.g, E.w654594, E.w989337, w608962 F j⟩
  have w592256 : ∀ w219224, (w219224 = k ∨ w219224 = k + 1) → (∀ α, w369767 (w491099 F w219224 (v585129 k F.S.r α))) →
      E.w.w937997 (w920300.w816080.depth E.sc F.m') (v512875 F k) (fun α => E.w.w623945 1 (w491099 F w219224 (v585129 k F.S.r α))) (w392675 F w219224) := by
    intro w219224 w058584 hU
    have h := E.ℛ.w973593 F.m' (fun α : Option (Spec k F.S.r ⊕ Unit) => F.e (v585129 k F.S.r α))
      (fun α => F.S.N (v585129 k F.S.r α)) (fun α => w491099 F w219224 (v585129 k F.S.r α)) (fun _ => 1) w990578
      (fun α => w577631 _) (fun α => F.adm _ (w606565 F hk α)) hU (fun _ => le_rfl)
    simp only [one_smul] at h
    rw [w675895 F hk w058584]
    exact h
  have hx1 := w592256 (k + 1) (Or.inr rfl) w655168
  have hx0 := w592256 k (Or.inl rfl) w245841
  have hV1 : (fun α : Option (Spec k F.S.r ⊕ Unit) => E.w.w623945 1 (w491099 F (k + 1) (v585129 k F.S.r α))) =
      fun α => α.elim (E.w.w623945 1 (F.X.X' k)) fun γ => E.w.w623945 1 (w434347 F k γ) := by
    funext α
    rcases α with _ | γ
    · show E.w.w623945 1 (w491099 F (k + 1) k) = E.w.w623945 1 (F.X.X' k)
      rw [w188970]
    · show E.w.w623945 1 (w491099 F (k + 1) (v585129 k F.S.r (some γ))) = E.w.w623945 1 (w434347 F k γ)
      rw [w849676]; rfl
  have hV0 : (fun α : Option (Spec k F.S.r ⊕ Unit) => E.w.w623945 1 (w491099 F k (v585129 k F.S.r α))) =
      fun α => α.elim (E.w.w623945 1 (F.X.X k)) fun γ => E.w.w623945 1 (w434347 F k γ) := by
    funext α
    rcases α with _ | γ
    · show E.w.w623945 1 (w491099 F k k) = E.w.w623945 1 (F.X.X k)
      rw [w748587]
    · rfl
  rw [hV1] at hx1
  rw [hV0] at hx0
  have w290250 : ∀ P ∈ (w920300.w816080.depth E.sc F.m').ω.S, ∃ w730869 : (Spec k F.S.r ⊕ Unit) × (L ≃ₐ[ℚ] L) → w131897 →
      ZMod ((P : ℕ) ^ (w920300.w816080.depth E.sc F.m').n),
      E.w.w356504 P (w920300.w816080.depth E.sc F.m').n ((w920300.w816080.depth E.sc F.m').τ / 4) w730869 (fun γ => E.w.w623945 1 (w434347 F k γ)) := by
    intro P hP
    have hPs : P ∈ E.w.w467740 := E.w654594.2.2.1.2.1 (Finset.mem_coe.mpr hP)
    set w413114 : ℝ := E.g.β * E.sc.T with w332491
    have hB : 100 ≤ w413114 := by
      rw [w332491]
      exact le_trans (by linarith : (100 : ℝ) ≤ 1 * E.sc.T) (mul_le_mul_of_nonneg_right w195375 (by linarith))
    have w347809 : (10000 : ℝ) ≤ w413114 ^ 2 := by
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ w413114 * w413114 := mul_le_mul hB hB (by norm_num) (by linarith)
        _ = w413114 ^ 2 := by ring
    set M : ℕ := ⌊w413114 ^ 2⌋₊ with w357003
    have hM1 : w413114 ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hM2 : (M : ℝ) ≤ w413114 ^ 2 := Nat.floor_le (sq_nonneg _)
    have w931902 : (0 : ℝ) < M := by linarith
    have w304493 : 0 < M := by exact_mod_cast w931902
    have w768970 : ((P : ℕ) : ℝ) ≤ E.sc.Y := (E.sc.w694196 P hP).2
    have w773064 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ (w920300.w816080.depth E.sc F.m').n := pow_pos (by exact_mod_cast P.2.pos) _
    obtain ⟨w730869, w515585⟩ := E.w.w715382 hPs (w920300.w816080.depth E.sc F.m').n (q := w340002 F k)
      ((P : ℕ) ^ (w920300.w816080.depth E.sc F.m').n * M) (Nat.le_mul_of_pos_right _ w304493)
      (fun γ => by
        have h₁ := (F.adm _ (w606565 F hk (some γ))).1
        have h₂ : ((P : ℕ) : ℝ) ^ (w920300.w816080.depth E.sc F.m').n * M ≤ E.sc.Y ^ F.m' * E.sc.lo := by
          rw [hn]
          exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) w768970 _) (hM2.trans w384177) w931902.le
            (pow_nonneg w597482 _)
        have h₃ : ((((P : ℕ) ^ (w920300.w816080.depth E.sc F.m').n * M : ℕ)) : ℝ) ≤ (w340002 F k γ : ℝ) := by
          push_cast; exact h₂.trans h₁
        exact_mod_cast h₃)
      (w434347 F k) hNames
    refine ⟨w730869, w515585.1, fun α τ' => (w515585.2 α τ').trans ?_⟩
    push_cast
    rw [mul_comm (Fintype.card E.w.D : ℝ), mul_div_mul_left _ _ w773064.ne',
      div_le_div_iff₀ w931902 (by norm_num)]
    have w814361 : 0 < E.g.β := by linarith
    have w036682 : (Fintype.card E.w.D : ℝ) * 4 ≤ E.g.β⁻¹ * (w413114 ^ 2 / 2) := by
      have : E.g.β⁻¹ * (w413114 ^ 2 / 2) = E.g.β * E.sc.T ^ 2 / 2 := by
        rw [w332491]; field_simp
      rw [this]
      have w456038 : (Fintype.card E.w.D : ℝ) * 4 ≤ 4 * E.sc.T := by linarith [hd, hZT]
      have w475049 : 8 * E.sc.T ≤ E.sc.T * E.sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have w303567 : E.sc.T * E.sc.T ≤ E.g.β * E.sc.T ^ 2 := by
        rw [← sq]; exact le_mul_of_one_le_left (sq_nonneg _) w195375
      linarith
    calc (Fintype.card E.w.D : ℝ) * 4 ≤ E.g.β⁻¹ * (w413114 ^ 2 / 2) := w036682
      _ ≤ E.sc.τ * M := mul_le_mul w607208 (by linarith) (by positivity) (by linarith [inv_pos.mpr w814361])
  let w696289 : w883580.Field.v690086.w646399 E.w (w920300.w816080.depth E.sc F.m') E.g c₀ (Spec k F.S.r) Unit (w772727 F k)
      (w778835 E.w.D (F.S.N (k + 1))) (F.S.N k) (w340002 F k) :=
    { j := ()
      τ := F.τ
      card := hcard
      a := v512875 F k
      w321324 := fun t => by rw [hn]; exact (w608962 F _ t.2).1
      w877958 := fun t => (w608962 F _ t.2).2.1
      le_one := fun t => (w608962 F _ t.2).2.2
      w056814 := E.g.β * E.Z
      w163821 := le_mul_of_one_le_right (by linarith) w081952
      w288613 := mul_le_mul_of_nonneg_left (hZT.trans (le_self_pow₀ (by linarith) (by norm_num))) (by linarith)
      int := fun m μ => w660679 F k m μ
      w938749 := fun m μ h => by
        have := w351192 F k m μ (by linarith) h
        rw [hA] at this
        exact ⟨this.1, this.2.1⟩
      eq := fun τ' h => w586314 F k h
      X := F.X.X k
      T₀ := T₀ F k
      T₁ := F.X.X (k + 1)
      w630560 := w882551
      w590745 := w595072
      w405995 := w075152
      U := w434347 F k
      w154405 := w378539
      w459856 := fun a => by
        rcases a with i | i
        · rw [w810351]
          intro ω ω' h
          exact congrFun (congrArg Prod.fst h) i
        · rw [w480525]
          intro ω ω' h
          exact congrFun (congrArg Prod.snd h) i
      w380393 := fun b => by
        obtain ⟨⟩ := b
        rw [w198746]
        exact w063112.w656511 _
      w725041 := w776178
      w290250 := w290250
      w868008 := w091544 }
  have hw := w599225 F hZT
  have w685318 : w696289.w875043 (E.w368455 F.i) (w380554 E F.i) := fun m μ h => by
    have := w351192 F k m μ (by linarith) h
    exact ⟨this.2.2.1, this.2.2.2⟩
  have hu : E.p.1.ι (F.τ • ((F.S.P : ℕ) : 𝓞 L)) = 0 := by
    have h1 : F.τ • ((F.S.P : ℕ) : 𝓞 L) = ((F.S.P : ℕ) : 𝓞 L) := by
      first
        | simp
        | exact map_natCast (MulSemiringAction.toRingHom _ _ F.τ) _
    rw [h1, hSP]
    exact w883580.Field.w575112 _
  have hu0 : E.p.1.ι (F.τ • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have hl : Real.log (1 + NumberField.house ((((F.S.P : ℕ) : 𝓞 L)) : L)) ≤ E.sc.T := by
    have h1 : NumberField.house ((((F.S.P : ℕ) : 𝓞 L)) : L) = (F.S.P : ℝ) := by
      have := NumberField.house_intCast (K := L) (F.S.P : ℤ)
      simpa using this
    rw [h1]
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + F.S.P by positivity)
    have h3 : (F.S.P : ℝ) ≤ E.sc.T := by rw [hSP]; exact w790002
    linarith
  have w308160 : Real.log (1 + NumberField.house (((0 : 𝓞 L)) : L)) ≤ E.sc.T := by
    have h1 : NumberField.house (((0 : 𝓞 L)) : L) = 0 := by simp [NumberField.house]
    rw [h1]; simp; linarith
  have w262874 : Loc (E.w.w623945 1 (F.X.X' k)) := Loc.comp w078753.1 (fun z : w778835 E.w.D (F.S.N k) => w136914 (E.w.v072991 1) z)
  have w113084 : Loc (E.w.w623945 1 (F.X.X k)) := Loc.comp w123109.1 (fun z : w778835 E.w.D (F.S.N k) => w136914 (E.w.v072991 1) z)
  have hp1 : v780494 (fun o => E.w.w623945 1 (F.X.X' k) o ≠
      E.w.w623945 1 (F.X.X k) o + ((F.S.P : ℕ) : 𝓞 L) * E.w.w623945 1 (w434347 F k (.inr ())) o) ≤ E.sc.τ / 4 := by
    rw [w198746]; exact v068534 F hk h4
  have hp0 : v780494 (fun o => E.w.w623945 1 (F.X.X k) o ≠
      E.w.w623945 1 (F.X.X k) o + (0 : 𝓞 L) * E.w.w623945 1 (w434347 F k (.inr ())) o) ≤ E.sc.τ / 4 := by
    have : v780494 (fun o => E.w.w623945 1 (F.X.X k) o ≠
        E.w.w623945 1 (F.X.X k) o + (0 : 𝓞 L) * E.w.w623945 1 (w434347 F k (.inr ())) o) = 0 := by simp [v780494]
    rw [this]; linarith [E.sc.w282656]
  have hS := hc₀ E.w E.cp E.p E.S
  exact hS (w920300.w816080.depth E.sc F.m') E.g (w883580.Field.v690086.w178017.w451918.mono E.w (by omega) E.w654594) w790002
    (Spec k F.S.r) Unit (w772727 F k) (w778835 E.w.D (F.S.N (k + 1))) (F.S.N k) (w340002 F k) w696289
    (E.w368455 F.i) (w380554 E F.i) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 w685318
    ((F.S.P : ℕ) : 𝓞 L) 0 hu hu0 hl w308160 (E.w.w623945 1 (F.X.X' k)) (E.w.w623945 1 (F.X.X k)) w262874 w113084 hp1 hp0
    (w392675 F (k + 1)) (w392675 F k) hx1 hx0

end w920300.w541013.w346616

end

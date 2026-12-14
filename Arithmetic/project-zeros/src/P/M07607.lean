module
public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M00916
public import P.M67785
public import P.M23067
public import P.M52460
public import P.M99748

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

variable {w : w883580.w178017}

theorem w832101 {sc : w816080} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q q₁ : ℕ} [NeZero q] [NeZero q₁]
    {a b : σ → w189047} {θ c : ℝ≥0} {D R o ν e lo U δ δ₁ w943200 w801927 em : ℝ}
    (S : w682268 w sc h η σ q q₁ a b θ c D R o ν e lo U δ δ₁ w943200 w801927 em) {D' R' o' ν' e' U' δ' w584004 w956804 em' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hν : ν ≤ ν') (he : e ≤ e') (hU : U' ≤ U) (hδ : δ ≤ δ')
    (hδ₁ : δ₁ ≤ w584004) (hΛ : w801927 ≤ w956804) (hem : em ≤ em') :
    ∃ S' : w682268 w sc h η σ q q₁ a b θ c D' R' o' ν' e' lo U' δ' w584004 w943200 w956804 em', S'.y = S.y := by
  obtain ⟨ζ, hζ, w752278⟩ := S.w305471
  refine ⟨{ y := S.y
            rat := v477383.w975957 S.rat hR hD ho
            w847700 := S.w847700.trans hν
            w305471 := ⟨ζ, hζ, fun X hX => (w752278 X hX).trans
              (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))⟩
            abv := w502244.w004620 hU hδ S.abv
            upper := fun ζ₁ hζ₁ => v477383.w879698 (S.upper ζ₁ hζ₁)
              (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
            mod := v477383.w132258 S.mod hΛ hem }, rfl⟩

theorem w569966 {sc : w816080} {h η : ℝ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀] {g : σ₀ → ℤ → ℕ} {q : ℕ}
    [NeZero q] {D R o ε lo U δ : ℝ} (S : w908784 w sc h η σ₀ g q D R o ε lo U δ) {D' R' o' ε' U' δ' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hε : ε ≤ ε') (hU : U' ≤ U) (hδ : δ ≤ δ') :
    Nonempty (w908784 w sc h η σ₀ g q D' R' o' ε' lo U' δ') := by
  obtain ⟨s', hs'⟩ := w502244.v568754.mono hD hR ho hε S.st
  exact ⟨{ st := s', abv := by rw [hs']; exact w502244.w004620 hU hδ S.abv }⟩

theorem w458606 {c c' : ℕ} {Θ w223361 : ℝ} {sc : w816080} {h η : ℝ} {M M' : ℕ} (S : v274379 c Θ sc h η M)
    (hc : c' ≤ c) (hΘ : Θ ≤ w223361) (w755122 : w223361 ^ c' ≤ sc.T) (hM : (M' : ℝ) ≤ w223361) : v274379 c' w223361 sc h η M' := by
  exact ⟨S.ge.trans hΘ, w755122, hM, S.eta.trans hΘ, S.w370372.trans hΘ, S.hT.trans hΘ, S.w910063, S.w536597,
    S.w917391⟩

theorem w225010 (m r : ℕ) (Λ : Type) [Fintype Λ] (hr : r < m) :
    Fintype.card (w761229 m r Λ) = Fintype.card Λ * (r + 1) := by
  have e : w761229 m r Λ ≃ Λ × Fin (r + 1) :=
    { toFun := fun α => (α.1.1, ⟨(α.1.2 : ℕ) + r - m, by have := α.1.2.isLt; omega⟩)
      invFun := fun β => ⟨(β.1, ⟨(β.2 : ℕ) + m - r, by have := β.2.isLt; omega⟩), by
        have := β.2.isLt
        show m ≤ (β.2 : ℕ) + m - r + r
        omega⟩
      left_inv := fun α => by
        obtain ⟨⟨l, s⟩, hs⟩ := α
        have hs' : m ≤ (s : ℕ) + r := hs
        have := s.isLt
        exact Subtype.ext (Prod.ext rfl (Fin.ext (by simp only [Fin.val_mk]; omega)))
      right_inv := fun β => by
        obtain ⟨l, t⟩ := β
        have := t.isLt
        exact Prod.ext rfl (Fin.ext (by simp only [Fin.val_mk]; omega)) }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]

theorem w011560 {σ : Type} [Fintype σ] (a : σ → w189047) (ha : ∀ α j k, a α j k ≤ 1) {η : ℝ} (hη : 0 < η)
    (w387727 : η ≤ 1 / 10000) (m : ℕ) : ∑ α, w189047.wt (a α) η m 0 (w355499 η) ≤ Fintype.card σ * m := by
  have hw : (w355499 η : ℝ) ≤ Real.log 1.8 / η + 1 := by
    unfold w355499
    exact (Int.ceil_lt_add_one _).le
  have h2 : (w355499 η : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right hw hη.le
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h3 : Real.exp η * (1 - η) ≤ 1 := by
    have h5 := Real.add_one_le_exp (-η)
    have h4 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left h5 (Real.exp_pos η).le]
  have w354342 : Real.exp (w355499 η * η) ≤ 2 := by
    calc Real.exp (w355499 η * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h2
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 2 := by nlinarith [mul_nonneg (Real.exp_pos η).le (by linarith : (0 : ℝ) ≤ 1 - η - 9 / 10)]
  have hnn : (0 : ℤ) ≤ w355499 η := by
    unfold w355499
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have w313712 : ∀ α, w189047.wt (a α) η m 0 (w355499 η) ≤ m := fun α => by
    have h := w765526 (a α) (ha α) hη.le m hnn
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  calc ∑ α, w189047.wt (a α) η m 0 (w355499 η) ≤ ∑ _α : σ, (m : ℝ) := Finset.sum_le_sum fun α _ => w313712 α
    _ = Fintype.card σ * m := by simp [Finset.sum_const, nsmul_eq_mul]

theorem w810841 {ce c : ℕ} {B x : ℝ} {sc : w816080} {h : ℝ} (hs : w665743.w864537 ce c B x sc h) : 1 ≤ sc.Y := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w420040 : 1 ≤ h := (one_le_pow₀ w857782).trans hs.w712866
  have w646872 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.w654244
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have w108215 : sc.lo ≤ sc.Y := le_trans (sc.w694196 P hP).1 (sc.w694196 P hP).2
  exact ((one_le_pow₀ w646872).trans hs.w406919).trans w108215

theorem w831346 {ce c : ℕ} {B x Θ : ℝ} {sc : w816080} {h η : ℝ} {M : ℕ} (hs : w665743.w864537 ce c B x sc h)
    (hS : v274379 c Θ sc h η M) (hc : 1 ≤ c) :
    100 ≤ sc.T ∧ sc.T ≤ h ∧ Real.exp 1 ≤ sc.Y ∧ (sc.n : ℝ) ≤ Θ ∧ Real.log sc.T ≤ Θ := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have w112154 : sc.T ≤ h := (le_self_pow₀ w857782 hc0).trans hs.w712866
  have w420040 : 1 ≤ h := w857782.trans w112154
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.w654244
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have w108215 : sc.lo ≤ sc.Y := le_trans (sc.w694196 P hP).1 (sc.w694196 P hP).2
  have w646872 : 100 ≤ h * sc.T := by nlinarith [sc.w487912]
  have w462571 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) hc0
  have hY : 100 ≤ sc.Y := by linarith [hs.w406919]
  have he : Real.exp 1 ≤ sc.Y := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hY
  have w146394 : 1 ≤ Real.log sc.Y := by
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hn : (sc.n : ℝ) ≤ Θ := (le_mul_of_one_le_right (Nat.cast_nonneg _) w146394).trans hS.w370372
  have w180663 : Real.log sc.T ≤ Θ := (Real.log_le_log w404670 (by nlinarith)).trans hS.hT
  exact ⟨sc.w487912, w112154, he, hn, w180663⟩

theorem w288233 {c : ℕ} {Θ : ℝ} {sc : w816080} {h η : ℝ} {M : ℕ} (hS : v274379 c Θ sc h η M) (k : ℕ)
    (hk : 19683 * k ≤ c) : w648824.v670591 sc 9 ≤ Θ ^ (-(k : ℝ)) := by
  have w423507 : 0 < Θ := by linarith [hS.ge]
  have w650868 : 1 ≤ Θ := by linarith [hS.ge]
  have w731313 : 0 < Θ ^ c := pow_pos w423507 c
  unfold w648824.v670591
  have w462571 : ((1 / 3 : ℝ) ^ 9) = 1 / 19683 := by norm_num
  rw [w462571]
  calc sc.T ^ (-(1 / 19683 : ℝ)) ≤ (Θ ^ c) ^ (-(1 / 19683 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos w731313 hS.pow_le (by norm_num)
    _ = Θ ^ (-((c : ℝ) / 19683)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul w423507.le]
        congr 1
        ring
    _ ≤ Θ ^ (-(k : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le w650868
        have : (19683 * k : ℝ) ≤ c := by exact_mod_cast hk
        linarith

end w920300.v599355.w148757

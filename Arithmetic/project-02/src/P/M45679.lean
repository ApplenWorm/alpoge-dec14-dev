import P.M89658

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915)

private theorem w600247 {σ B : Type} [Fintype σ] [Fintype B]
    {top : B → σ} (htop : Function.Injective top) (o : σ → ℕ) :
    w684347 top o ≤ ∑ α, o α := by
  classical
  unfold w684347
  calc (Finset.univ.filter fun β => o (top β) ≠ 0).card
      ≤ ∑ β ∈ Finset.univ.filter (fun β => o (top β) ≠ 0), o (top β) := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun β hβ =>
          Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hβ).2
    _ ≤ ∑ β, o (top β) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ∑ α ∈ Finset.univ.image top, o α :=
        (Finset.sum_image fun _ _ _ _ h => htop h).symm
    _ ≤ ∑ α, o α := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

section Units
variable {A : v166225} {n : ℕ} {L : w140411 A n}

private theorem w883062 (hN : L.v502187) : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.w883062.1

private theorem w582702 (hN : L.v502187) : (1 : ℝ) ≤ L.S.lam :=
  (one_le_pow₀ (by linarith [w883062 hN])).trans hN.lam.1

private theorem w410547 (hN : L.v502187) : (L.ρ : ℝ) ≤ 2 * (L.U : ℝ) ^ 9 * L.S.lam := by
  have hu := w883062 hN
  have h₁ : 1 ≤ (L.U : ℝ) ^ 9 * L.S.lam :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (w582702 hN)
  have h₂ : (L.ρ : ℝ) < (L.U : ℝ) ^ 9 * L.S.lam + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith

private theorem w635706 (hN : L.v502187) : (L.U : ℝ) ^ 15 * L.ρ ≤ L.S.w392597 := by
  exact_mod_cast hN.low.1

private theorem w181584 (hN : L.v502187) : 8 * (L.S.w392597 : ℝ) * L.S.η ≤ 1 := by
  have h := hN.low.2.2.1
  have hη := L.S.w890138
  have h₀ : 0 ≤ 8 * (L.S.w392597 : ℝ) * L.S.η := by positivity
  have h₁ := Real.sq_sqrt h₀
  unfold v501792.v159054 at h
  nlinarith [Real.sqrt_nonneg (8 * (L.S.w392597 : ℝ) * L.S.η)]

private theorem w144903 (hN : L.v502187) : (L.U : ℝ) ^ 36 * (1 + L.U) ≤ L.J :=
  le_trans (mul_le_mul_of_nonneg_left (by linarith [hN.size.2.2.1, hN.size.2.2.2])
    (pow_nonneg (by linarith [w883062 hN]) 36)) hN.size.1

private theorem w388164 (hN : L.v502187) : 1 ≤ L.J := by
  have hu := w883062 hN
  have h₁ : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  nlinarith [w144903 hN]

private theorem w058989 (hN : L.v502187) : 0 ≤ L.top := by
  have := w388164 hN
  unfold w140411.top
  positivity

end Units

section Bounds
variable {A : v166225} {n : ℕ} {L : w140411 A n}

private theorem w447096 (hN : L.v502187) {μ : ℝ}
    (hμ : μ ≤ L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2)) :
    √(4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η) + √(2 * (L.U : ℝ) ^ 13 * μ) ≤
      (L.U : ℝ) ^ 13 * (L.ε / 2) := by
  have hu := w883062 hN
  have hl := w582702 hN
  have hη := L.S.w890138
  have hrm := w181584 hN
  have hρ := w635706 hN
  have e₁ : √(4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η) ≤ 1 := by
    have h₁ : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.w392597 :=
      le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith) (by norm_num : 13 ≤ 15)) (Nat.cast_nonneg _)) hρ
    have h₂ : 4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right h₁ hη.le]
    exact (Real.sqrt_le_sqrt h₂).trans_eq Real.sqrt_one
  have e₂ : √(2 * (L.U : ℝ) ^ 13 * μ) ≤ (L.U : ℝ) ^ 8 * L.S.lam / 4 := by
    have h₂ : 2 * (L.U : ℝ) ^ 13 * μ ≤ ((L.U : ℝ) ^ 8 * L.S.lam / 4) ^ 2 := by
      calc 2 * (L.U : ℝ) ^ 13 * μ ≤ 2 * (L.U : ℝ) ^ 13 * (L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2)) := by
            gcongr
        _ = 4 / 5 * (L.U : ℝ) ^ 14 * (L.S.lam : ℝ) ^ 2 := by ring
        _ ≤ (L.U : ℝ) ^ 2 / 16 * (L.U : ℝ) ^ 14 * (L.S.lam : ℝ) ^ 2 := by
          have h : (4 / 5 : ℝ) ≤ (L.U : ℝ) ^ 2 / 16 := by nlinarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
            (by positivity)
        _ = ((L.U : ℝ) ^ 8 * L.S.lam / 4) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt h₂).trans_eq (Real.sqrt_sq (by positivity))
  have e₃ : 1 ≤ (L.U : ℝ) ^ 8 * L.S.lam / 4 := by
    have : (100 : ℝ) ≤ (L.U : ℝ) ^ 8 := hu.trans (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have e₄ : (L.U : ℝ) ^ 13 * (L.ε / 2) = (L.U : ℝ) ^ 8 * L.S.lam / 2 := by
    have : (L.U : ℝ) ≠ 0 := by positivity
    unfold w140411.ε
    field_simp
  rw [e₄]
  linarith

private theorem w716618 (hN : L.v502187) :
    w993491 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ (L.U : ℝ) ^ 13 * L.h / 3 := by
  have hu := w883062 hN
  have hl := w582702 hN
  have hρ := w635706 hN
  have hc := L.S.w727006.nonneg
  have w575453 := hN.w194281
  unfold w993491 w140411.h
  push_cast
  set u : ℝ := (L.U : ℝ) with w428303
  set ρ : ℝ := (L.ρ : ℝ) with w287924
  set lam : ℝ := (L.S.lam : ℝ) with w977992
  set R : ℝ := (L.S.w392597 : ℝ) with w758988
  have w407711 : 0 < u := by linarith
  have w463900 : Real.log (2 * u ^ 13 * (u ^ 13 * ρ)) ≤ 2 * u ^ 13 * (u ^ 13 * ρ) :=
    Real.log_le_self (by positivity)
  have h₁ : L.S.c₀ * (u ^ 13 * ρ) ^ 2 * Real.log (2 * u ^ 13 * (u ^ 13 * ρ)) ≤
      2 * (L.S.c₀ * u ^ 52 * ρ ^ 3) := by
    calc _ ≤ L.S.c₀ * (u ^ 13 * ρ) ^ 2 * (2 * u ^ 13 * (u ^ 13 * ρ)) := by gcongr
      _ = _ := by ring
  have h₂ : u ^ 45 * ρ ^ 3 ≤ R ^ 3 := by
    calc u ^ 45 * ρ ^ 3 = (u ^ 15 * ρ) ^ 3 := by ring
      _ ≤ R ^ 3 := pow_le_pow_left₀ (by positivity) hρ 3
  have h₃ : L.S.c₀ * u ^ 105 * ρ ^ 3 ≤ L.J := by
    calc L.S.c₀ * u ^ 105 * ρ ^ 3 = u ^ 60 * (L.S.c₀ * (u ^ 45 * ρ ^ 3)) := by ring
      _ ≤ u ^ 60 * (L.S.c₀ * R ^ 3) := by gcongr
      _ ≤ L.J := w575453
  have h₄ : 2 * (L.S.c₀ * u ^ 52 * ρ ^ 3) ≤ L.S.c₀ * u ^ 105 * ρ ^ 3 := by
    have : (2 : ℝ) ≤ u ^ 53 :=
      le_trans (by norm_num) (hu.trans (le_self_pow₀ (by linarith) (by norm_num)))
    calc 2 * (L.S.c₀ * u ^ 52 * ρ ^ 3) ≤ u ^ 53 * (L.S.c₀ * u ^ 52 * ρ ^ 3) := by gcongr
      _ = _ := by ring
  have hJ₁ := w388164 hN
  have h₅ : L.J ≤ u ^ 13 * (lam ^ 2 * L.J / u ^ 3) / 3 := by
    have e : u ^ 13 * (lam ^ 2 * L.J / u ^ 3) / 3 = u ^ 10 * lam ^ 2 / 3 * L.J := by
      field_simp
    have : 1 ≤ u ^ 10 * lam ^ 2 / 3 := by
      have h₆ : (100 : ℝ) ≤ u ^ 10 := hu.trans (le_self_pow₀ (by linarith) (by norm_num))
      have h₇ : 1 ≤ lam ^ 2 := one_le_pow₀ hl
      nlinarith
    rw [e]
    nlinarith
  linarith

private theorem w714217 (hN : L.v502187) :
    (L.U : ℝ) ^ 13 * L.top + w993491 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤
      (L.U : ℝ) ^ 14 * L.top := by
  have hu := w883062 hN
  have hl := w582702 hN
  have w513829 := w388164 hN
  have hm := w716618 hN
  unfold w140411.h at hm
  unfold w140411.top
  set u : ℝ := (L.U : ℝ) with w428303
  set lam : ℝ := (L.S.lam : ℝ) with w977992
  have w407711 : 0 < u := by linarith
  have e : u ^ 13 * (lam ^ 2 * L.J / u ^ 3) / 3 = u ^ 10 * (lam ^ 2 * L.J) / 3 := by
    field_simp
  rw [e] at hm
  have hp : 0 ≤ lam ^ 2 * L.J := by positivity
  have h₁ : u ^ 10 * (lam ^ 2 * L.J) / 3 ≤ u ^ 14 * (lam ^ 2 * L.J) := by
    have h₃ : u ^ 10 ≤ u ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h₄ := mul_le_mul_of_nonneg_right h₃ hp
    have h₅ : 0 ≤ u ^ 10 * (lam ^ 2 * L.J) := by positivity
    linarith
  have h₂ : u ^ 13 * (u * lam ^ 2 * L.J) + u ^ 14 * (lam ^ 2 * L.J) ≤
      u ^ 14 * (u * lam ^ 2 * L.J) := by
    have e₁ : u ^ 13 * (u * lam ^ 2 * L.J) = u ^ 14 * (lam ^ 2 * L.J) := by ring
    have e₂ : u ^ 14 * (u * lam ^ 2 * L.J) = u * (u ^ 14 * (lam ^ 2 * L.J)) := by ring
    rw [e₁, e₂]
    nlinarith [mul_nonneg (pow_nonneg w407711.le 14) hp]
  linarith

private theorem w813744 (hN : L.v502187) {s : A.v129527} (hs : w168457 s ≤ 2 * L.J) :
    (L.U : ℝ) ^ 13 * L.top + 4 * ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * w168457 s +
        2 * ((L.U : ℝ) ^ 13 * L.ρ) * w848556 A.F +
        w993491 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ (L.U : ℝ) ^ 45 * L.top := by
  have hu := w883062 hN
  have hl := w582702 hN
  have w513829 := w388164 hN
  have hρ := w410547 hN
  have hfl := hN.size.2.1
  have hm := w714217 hN
  unfold w140411.top at hm ⊢
  set u : ℝ := (L.U : ℝ) with w428303
  set ρ : ℝ := (L.ρ : ℝ) with w287924
  set lam : ℝ := (L.S.lam : ℝ) with w977992
  have w407711 : 0 < u := by linarith
  have w150613 : 0 ≤ ρ := Nat.cast_nonneg _
  have hq : 0 ≤ lam ^ 2 * L.J := by positivity
  have h₁ : (u ^ 13 * ρ) ^ 2 ≤ 4 * u ^ 44 * lam ^ 2 := by
    calc (u ^ 13 * ρ) ^ 2 ≤ (u ^ 13 * (2 * u ^ 9 * lam)) ^ 2 := by gcongr
      _ = 4 * u ^ 44 * lam ^ 2 := by ring
  have h₂ : 4 * (u ^ 13 * ρ) ^ 2 * w168457 s ≤ 32 * u ^ 44 * (lam ^ 2 * L.J) := by
    calc 4 * (u ^ 13 * ρ) ^ 2 * w168457 s ≤ 4 * (u ^ 13 * ρ) ^ 2 * (2 * L.J) := by gcongr
      _ ≤ 4 * (4 * u ^ 44 * lam ^ 2) * (2 * L.J) := by gcongr
      _ = 32 * u ^ 44 * (lam ^ 2 * L.J) := by ring
  have h₃ : 2 * (u ^ 13 * ρ) * w848556 A.F ≤ 4 * u ^ 44 * (lam ^ 2 * L.J) := by
    have h₄ : u ^ 22 ≤ u ^ 44 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h₅ : lam ≤ lam ^ 2 := by nlinarith
    calc 2 * (u ^ 13 * ρ) * w848556 A.F ≤ 2 * (u ^ 13 * ρ) * L.J := by gcongr
      _ ≤ 2 * (u ^ 13 * (2 * u ^ 9 * lam)) * L.J := by gcongr
      _ = 4 * u ^ 22 * (lam * L.J) := by ring
      _ ≤ 4 * u ^ 44 * (lam ^ 2 * L.J) := by gcongr
  have h₆ : u ^ 14 * (u * lam ^ 2 * L.J) ≤ u ^ 44 * (lam ^ 2 * L.J) := by
    have : u ^ 15 ≤ u ^ 44 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc u ^ 14 * (u * lam ^ 2 * L.J) = u ^ 15 * (lam ^ 2 * L.J) := by ring
      _ ≤ u ^ 44 * (lam ^ 2 * L.J) := by gcongr
  have h₇ : 37 * (u ^ 44 * (lam ^ 2 * L.J)) ≤ u ^ 45 * (u * lam ^ 2 * L.J) := by
    have : (37 : ℝ) ≤ u ^ 2 := by nlinarith
    calc 37 * (u ^ 44 * (lam ^ 2 * L.J)) ≤ u ^ 2 * (u ^ 44 * (lam ^ 2 * L.J)) := by gcongr
      _ = u ^ 45 * (u * lam ^ 2 * L.J) := by ring
  have h₈ : 0 ≤ u ^ 13 * (u * lam ^ 2 * L.J) := by positivity
  linarith

private theorem w996897 (hN : L.v502187) {s : A.v129527} (hs : w168457 s ≤ 2 * L.J) :
    w168457 s + (L.U : ℝ) ^ 13 + 1 ≤ 3 * L.J := by
  have hu := w883062 hN
  have w513829 := w144903 hN
  have h₁ : (L.U : ℝ) ^ 13 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₂ : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have h₃ : 0 ≤ (L.U : ℝ) ^ 36 * L.U := by positivity
  nlinarith

private theorem w131741 (hN : L.v502187) :
    4 * ((L.U : ℝ) ^ 13 * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η +
      2 * (L.U : ℝ) ^ 13 * (3 * L.J) ≤ L.μ₁ / 2 := by
  have hu := w883062 hN
  have hρ := w635706 hN
  have w513829 := w388164 hN
  have hη := L.S.w890138
  have htop := w058989 hN
  obtain ⟨-, hμ, hμ', -⟩ := hN.w456622
  set u : ℝ := (L.U : ℝ) with w428303
  set ρ : ℝ := (L.ρ : ℝ) with w287924
  have w407711 : 0 < u := by linarith
  have h₁ : 4 * (u ^ 13 * ρ) * (u ^ 14 * L.top) / L.S.η ≤ L.μ₁ / 4 := by
    have h₂ : 4 * (u ^ 27 * ρ) ≤ 10 * (u ^ 14 * L.S.w392597) := by
      have h₃ : u ^ 27 * ρ ≤ u ^ 12 * L.S.w392597 := by
        calc u ^ 27 * ρ = u ^ 12 * (u ^ 15 * ρ) := by ring
          _ ≤ u ^ 12 * L.S.w392597 := by gcongr
      have h₄ : u ^ 12 * (L.S.w392597 : ℝ) ≤ u ^ 14 * L.S.w392597 := by
        gcongr
        · linarith
        · norm_num
      have h₅ : 0 ≤ u ^ 14 * (L.S.w392597 : ℝ) := by positivity
      linarith
    calc 4 * (u ^ 13 * ρ) * (u ^ 14 * L.top) / L.S.η = 4 * (u ^ 27 * ρ) * (L.top / L.S.η) := by
          ring
      _ ≤ 10 * (u ^ 14 * L.S.w392597) * (L.top / L.S.η) := by gcongr
      _ = 40 * L.S.w392597 * (u ^ 14 * L.top) / L.S.η / 4 := by ring
      _ ≤ L.μ₁ / 4 := by gcongr
  have h₅ : 2 * u ^ 13 * (3 * L.J) ≤ L.μ₁ / 4 := by
    have h₆ : (24 : ℝ) ≤ u ^ 2 := by nlinarith
    have h₇ : 0 ≤ u ^ 13 * L.J := by positivity
    calc 2 * u ^ 13 * (3 * L.J) = 6 * (u ^ 13 * L.J) := by ring
      _ ≤ u ^ 2 / 4 * (u ^ 13 * L.J) := by gcongr; linarith
      _ = u ^ 15 * L.J / 4 := by ring
      _ ≤ u ^ 15 * L.J ^ 2 / 4 := by gcongr; nlinarith
      _ ≤ L.μ₁ / 4 := by gcongr
  linarith

end Bounds

theorem w524163 : w061259 := by
  intro w411657 w109764 w484591 A n L hN 𝒜 σ _ _ _ _ B _ Z w o top bot y g c m hle hsum w618899 hy
    w869096
  have hM := w411657 L.S
  have hU₀ : 0 < L.U := by have := hN.w883062.1; omega
  obtain ⟨-, -, -, -, w796523⟩ := w484591 L.S o hle
  obtain ⟨hint, w749115⟩ := w796523 top bot w618899
  have w925635 : ∀ v : Fin (L.U ^ 13), |(-(((v : ℕ) : ℤ) + 1))| ≤ ((L.U ^ 13 : ℕ) : ℤ) :=
    fun v => by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.succ_le_of_lt v.2
  have hex : Nonempty (A.w569116 (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1))
      fun v => g v • y) :=
    L.S.w727006.w482450.w701285 (L.U ^ 13) L.ρ (L.U ^ 13) _ _ (fun v v' h => Fin.ext (by simpa using h))
      w925635 (Nat.one_le_pow _ _ hU₀) fun v => ⟨hy.1.v481252 (g v), w352097.w028290 hy.2.1 (g v)⟩
  obtain ⟨C⟩ := hex
  refine ⟨C, fun s hs hsN => ?_⟩
  have w551893 : ∀ v : Fin (L.U ^ 13), s ≠ ((-(((v : ℕ) : ℤ) + 1) : ℤ) : A.v129527) := fun v => hsN v v.2
  have w881833 : ∑ v : Fin (L.U ^ 13), A.D (g v • y) ≤ (L.U : ℝ) ^ 13 * L.top := by
    have w675665 : ∀ v, A.D (g v • y) = A.D y := fun v => A.w316874 (g v) hy.1
    rw [Finset.sum_congr rfl fun v _ => w675665 v, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left hy.2.2 (by positivity)
  have hX : ∑ v : Fin (L.U ^ 13), A.D (g v • y) + w993491 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤
      (L.U : ℝ) ^ 14 * L.top := by
    have := w714217 hN
    linarith
  have hT : w168457 s + ((L.U ^ 13 : ℕ) : ℝ) + 1 ≤ 3 * L.J := by
    push_cast
    exact w996897 hN hs
  have hμ : (w684347 top o : ℝ) * L.S.κ ≤ L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2) := by
    have h₁ : (w684347 top o : ℝ) ≤ L.U := by
      exact_mod_cast (w600247 (w618899.1.comp Sum.inl_injective) o).trans hsum
    exact mul_le_mul h₁ hN.lam.2.2 L.S.w963999 (Nat.cast_nonneg _)
  have w423081 := w109764 L.S Z w (w308158 o) top bot C s (c * L.ε) (95 * L.π) m
    ((L.U : ℝ) ^ 14 * L.top) (3 * L.J) (w684347 top o * L.S.κ) w618899.1 hint w749115.le w551893
    hN.low.2.2.2 hX hT w869096
  have hH := L.S.w727006.w482450.height C s w551893
  refine ⟨⟨hH.1, hH.2.1, hH.2.2.trans ?_⟩, ?_⟩
  · have := w813744 hN hs
    push_cast at this ⊢
    linarith
  · have w032394 : ((L.U ^ 13 : ℕ) : ℝ) * (c * L.ε) + √(4 * (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) * L.S.η) +
        √(2 * ((L.U ^ 13 : ℕ) : ℝ) * (w684347 top o * L.S.κ)) ≤
        (L.U : ℝ) ^ 13 * (c * L.ε + L.ε / 2) := by
      have := w447096 hN hμ
      push_cast
      linarith
    have hwt : m + (4 * (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η +
        2 * ((L.U ^ 13 : ℕ) : ℝ) * (3 * L.J)) ≤ m + L.μ₁ / 2 := by
      have := w131741 hN
      push_cast
      linarith
    exact hM.mono w423081 hwt fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans w032394⟩

end w439130.w906888.w682013.v992012

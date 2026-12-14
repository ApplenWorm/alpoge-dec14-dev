import P.M45004
import P.M25243

namespace w595962

open w242173.K Matrix

open w277889

variable {g N M : ℕ} {a : V (Fin g)} {χ : w529675 (Fin g) 2 → w529675 (Fin g) M} {γ : w618230 (Fin g)}

private theorem w199795 (hP : w824741) (hE : w735769) (hM : M ≠ 0) (h₂ : Even M)
    (ha : v154270 M a 0) (j : Option (Fin g)) : w787938 {ξ | w421579 (v348260 M ξ)} (2 * g + 2)
      fun ξ => j.elim 1 (fun _ => (M : ℂ)) * γ.w733528 (v348260 M ξ) a j := by
  obtain ⟨b, η, h₁, h₃⟩ := γ.w084924 hP hM h₂ ha
  refine ((hE g M b j).v319878 (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * M, by omega, h₁⟩)).congr fun ξ hξ => ?_
  rw [h₃ _ hξ, mul_left_comm]

private theorem w784501 (hM : M ≠ 0) {a' : V (Fin g)} (ha : v154270 M a 0) (ha' : v154270 M a' 0) :
    IsOfFinOrder (ex (sym a' a)) := by
  obtain ⟨l, rfl⟩ := w109969.1 ha
  obtain ⟨l', rfl⟩ := w109969.1 ha'
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * M ^ 2, by positivity, ?_⟩
  rw [ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1, ?_⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [sym, v422919, w502884, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    mul_mul_mul_comm _ _ (M : ℝ)⁻¹, ← Finset.mul_sum]
  push_cast
  field_simp

theorem w702268 (hP : w824741) (hE : w735769) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (ha : v154270 M a 0) (i : w315044 g N M) : w787938 {ξ | w421579 (v348260 M ξ)} (w982784 g)
      fun ξ => v220501 N M a χ (γ.w733528 (v348260 M ξ)) i := by
  have hn : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
    rw [Sym2.card, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  have hp : ∀ {n} (b : w529675 (Fin g) n), n ∣ M → v154270 M (v749107 b) 0 := fun b hn => by
    simpa using (w642523 0 b).v873494 hM hn
  have h₀ : ∀ b : w529675 (Fin g) M, w787938 {ξ | w421579 (v348260 M ξ)} (2 * g + 2) fun ξ => γ.w733528 (v348260 M ξ) (v749107 b) none :=
    fun b => by simpa using w199795 hP hE hM h₂ (hp b dvd_rfl) none
  obtain ⟨e, he⟩ : ∃ e, e = (g + 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n, n = Fintype.card (Sym2 (Fin g)) := ⟨_, rfl⟩
  have e₁ : (g + 1) * (2 * g + 2 + n) ≤ e := by
    rw [he, hn']
    nlinarith [Nat.mul_le_mul_left (g + 1) hn, Nat.zero_le (g ^ 2)]
  have e₂ : 2 * g + 2 + n ≤ e := le_trans (Nat.le_mul_of_pos_left _ g.succ_pos) e₁
  have e₃ : 1 ≤ 4 ^ g := Nat.one_le_pow _ _ (by norm_num)
  rcases i with b | b | ⟨I, b⟩
  · refine ((h₀ b).pow _).mono (Nat.mul_le_mul_left _ ?_)
    omega
  · refine (((w787938.v227210 fun c _ => h₀ (χ c)).pow 4).mul ((h₀ b).pow _)).mono ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, ← hn',
      w982784, w561475, w183200, ← he, Nat.reduceMul]
    generalize 4 ^ g = k at e₃
    nlinarith [Nat.mul_le_mul_left k e₂, Nat.mul_le_mul_left (g * k) e₂, Nat.zero_le (g * k * e), Nat.zero_le (k * e),
      Nat.zero_le (((g + 3) * (4 * k) + 1) * (g + 1).factorial)]
  · have hd := w787938.det (F := fun ξ => of fun i j => ex (sym (v749107 (I i)) a) *
      (j.elim 1 (fun _ => (M : ℂ)) * γ.w733528 (v348260 M ξ) (a + v749107 (I i)) j)) fun i j =>
        (w199795 hP hE hM h₂ (((w642523 a (I i)).v873494 hM hN).trans ha) j).v319878
          (w784501 hM ha (hp _ hN))
    refine (((hd.pow (w183200 g)).mul (h₀ b)).congr fun ξ _ => ?_).mono ?_
    · simp only [v220501, mul_left_comm (ex _)]
      congr 2
      refine (det_mul_row (fun j : Option (Fin g) => j.elim 1 fun _ => (M : ℂ))
        (of fun i j => ex (sym (v749107 (I i)) a) * γ.w733528 (v348260 M ξ) (a + v749107 (I i)) j)).trans ?_
      simp [Fintype.prod_option]
    · simp only [Fintype.card_option, Fintype.card_fin, ← hn', w982784, w561475, ← he]
      generalize w183200 g = k
      generalize (g + 1).factorial = q
      nlinarith [Nat.mul_le_mul_left k e₁, Nat.mul_le_mul_left k e₂, Nat.zero_le (g * k * e), Nat.zero_le (k * e),
        Nat.zero_le (g * k * q), Nat.zero_le (k * q), Nat.zero_le (k * g)]

end w595962

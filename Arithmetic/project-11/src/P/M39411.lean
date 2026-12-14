import P.M84950
import P.M79326
import P.M66836

noncomputable section
namespace w403962.w179356.v298554.w765833
open w439130 w439130.V w439130.V.w704960 MvPolynomial Height w439130.V.w618655
open Fintype (card)

def w991886 {ι : Type} (u : ℚ) (y : ι → ℚ) : Option ι → ℚ := fun o => o.elim u y

def w266695 {ι Φ : Type} (ξ : Φ → MvPolynomial ι ℤ) : Option (Φ ⊕ Φ ⊕ Φ) →
    MvPolynomial (Option ι) ℤ
  | none => X none
  | some (Sum.inl i) => rename some (ξ i)
  | some (Sum.inr (Sum.inl i)) => rename some (ξ i) + X none
  | some (Sum.inr (Sum.inr i)) => rename some (ξ i) + C 1

def w607650 {ι : Type} [Fintype ι] {s : ℕ} (y : ι → ℚ) (v : Fin s → ι → ℚ)
    (P : MvPolynomial ι ℤ) :
    Fin s → ℚ := fun a => w578634 y (v a) P / aeval y P

def w371680 (K : ℕ) (t : ℚ) : Fin (2 * K + 1) :=
  ⟨min (Int.toNat (⌊(2 : ℚ) * t⌋ + K)) (2 * K),
      lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_self _)⟩

theorem w840889 {σ : Type} [Fintype σ] (e v : σ → ℚ) (p q : MvPolynomial σ ℤ) :
    w578634 e v (p + q) = w578634 e v p + w578634 e v q := by
  simp [w578634, mul_add, Finset.sum_add_distrib]

theorem w340111 {σ : Type} [Fintype σ] (e v w : σ → ℚ) (f : MvPolynomial σ ℤ) :
    w578634 e (v - w) f = w578634 e v f - w578634 e w f := by
  simp [w578634, sub_mul, Finset.sum_sub_distrib]

theorem w312435 {σ : Type} [Fintype σ] (e v : σ → ℚ) (c : ℤ) : w578634 e v (C c) = 0 := by
  simp [w578634]

theorem w816583 {σ : Type} [Fintype σ] (e v : σ → ℚ) (j : σ) : w578634 e v (X j) = v j := by
  unfold w578634
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [pderiv_X_of_ne (Ne.symm hi)]; simp) (by simp)]
  simp [pderiv_X_self]

theorem w306419 {ι : Type} [Fintype ι] {s : ℕ} (y : ι → ℚ) (v : Fin s → ι → ℚ)
    (z : Fin s → ℚ)
    (P : MvPolynomial ι ℤ) : z ⬝ᵥ w607650 y v P = w578634 y (∑ a, z a • v a) P / aeval y P := by
  rw [w179356.w564534.w905610, Finset.sum_div]
  simp only [dotProduct, w607650, mul_div_assoc]

variable {ι Φ : Type} [Fintype ι]

omit [Fintype ι] in
theorem w802217 (u : ℚ) (y : ι → ℚ) (f : MvPolynomial ι ℤ) :
    aeval (w991886 u y) (rename some f) = aeval y f := by
  rw [aeval_rename]; rfl

theorem w028626 (u : ℚ) (y : ι → ℚ) (w : Option ι → ℚ) (f : MvPolynomial ι ℤ) :
    w578634 (w991886 u y) w (rename some f) = w578634 y (w ∘ some) f :=
  w179356.w564534.w953648 (Option.some_injective ι) _ _ _

omit [Fintype ι] in
theorem w255069 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) :
    aeval (w991886 u y) (w266695 ξ none) = u := by
  simp [w266695, w991886]

omit [Fintype ι] in
theorem w511816 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (w991886 u y) (w266695 ξ (some (Sum.inl i))) = aeval y (ξ i) :=
  w802217 u y (ξ i)

omit [Fintype ι] in
theorem w603172 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (w991886 u y) (w266695 ξ (some (Sum.inr (Sum.inl i)))) = aeval y (ξ i) + u := by
  show aeval (w991886 u y) (rename some (ξ i) + X none) = _
  rw [map_add, w802217, aeval_X]; rfl

omit [Fintype ι] in
theorem w117016 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (w991886 u y) (w266695 ξ (some (Sum.inr (Sum.inr i)))) = aeval y (ξ i) + 1 := by
  show aeval (w991886 u y) (rename some (ξ i) + C 1) = _
  rw [map_add, w802217, aeval_C, map_one]

theorem w807363 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (w : Option ι → ℚ) :
    w578634 (w991886 u y) w (w266695 ξ none) = w none :=
  w816583 _ _ _

theorem w272438 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (w : Option ι → ℚ)
    (i : Φ) :
    w578634 (w991886 u y) w (w266695 ξ (some (Sum.inl i))) = w578634 y (w ∘ some) (ξ i) :=
  w028626 u y w (ξ i)

theorem w267486 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)
    (w : Option ι → ℚ) (i : Φ) :
    w578634 (w991886 u y) w (w266695 ξ (some (Sum.inr (Sum.inl i)))) =
        w578634 y (w ∘ some) (ξ i) + w none := by
  show w578634 (w991886 u y) w (rename some (ξ i) + X none) = _
  rw [w840889, w028626, w816583]

theorem w706924 (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)
    (w : Option ι → ℚ) (i : Φ) :
    w578634 (w991886 u y) w (w266695 ξ (some (Sum.inr (Sum.inr i)))) =
        w578634 y (w ∘ some) (ξ i) := by
  show w578634 (w991886 u y) w (rename some (ξ i) + C 1) = _
  rw [w840889, w028626, w312435, add_zero]

theorem w322738 (n : ℕ) : logHeight₁ ((2 : ℚ) ^ n) = n * Real.log 2 := by
  rw [logHeight₁_pow]
  congr 1
  simpa using Rat.logHeight₁_natCast 2

theorem w143849 {x : ℚ} (h : ∀ q : ℕ, q.Prime → padicNorm q x ≤ 1)
    (hx : |x| < 1) :
    x = 0 := by
  have hden : x.den = 1 := by
    by_contra hd
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
    haveI := Fact.mk hp
    have hnum : ¬ (p : ℤ) ∣ x.num := by
      intro hn
      have h2 := Nat.dvd_gcd (Int.natCast_dvd.1 hn) hpd
      rw [x.reduced.gcd_eq_one] at h2
      exact hp.not_dvd_one h2
    have hn1 : padicNorm p (x.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).2 hnum
    have w110546 : padicNorm p (x.den : ℚ) < 1 := (padicNorm.nat_lt_one_iff _).2 hpd
    have w579870 : 0 < padicNorm p (x.den : ℚ) := by
      rcases (padicNorm.nonneg (p := p) (x.den : ℚ)).lt_or_eq with h' | h'
      · exact h'
      · exact absurd (padicNorm.zero_of_padicNorm_eq_zero h'.symm) (by exact_mod_cast x.den_nz)
    have h3 := h p hp
    rw [← Rat.num_div_den x, padicNorm.div, hn1, div_le_one w579870] at h3
    linarith
  obtain ⟨z, rfl⟩ : ∃ z : ℤ, x = z := ⟨x.num, (Rat.coe_int_num_of_den_eq_one hden).symm⟩
  have h3 : |z| < 1 := by exact_mod_cast hx
  have h4 : z = 0 := by rw [abs_lt] at h3; omega
  simp [h4]

theorem w767588 {M n q : ℕ} (hq : q.Prime) {x z : ℚ} (hz : z = 2 ^ n)
    (h : padicNorm q x ≤ ((if q ∣ M ∨ padicNorm q z = 1 then 1 else q : ℕ) : ℚ)) :
        padicNorm q (2 * x) ≤ 1 := by
  haveI := Fact.mk hq
  subst hz
  rw [padicNorm.mul]
  by_cases h2 : q = 2
  · subst h2
    have w209487 : padicNorm 2 (2 : ℚ) = 2⁻¹ := by
      have := padicNorm.padicNorm_p_of_prime (p := 2)
      exact_mod_cast this
    have hle : padicNorm 2 x ≤ 2 := h.trans (by split_ifs <;> norm_num)
    rw [w209487]
    linarith
  · have hnd : ¬ q ∣ 2 ^ n := fun hd => h2
        ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow hd))
    have hu : padicNorm q ((2 : ℚ) ^ n) = 1 := by
      have := (padicNorm.nat_eq_one_iff (p := q) (2 ^ n)).2 hnd
      exact_mod_cast this
    have h2' : padicNorm q (2 : ℚ) = 1 := by
      have := (padicNorm.nat_eq_one_iff (p := q) 2).2
        (fun hd => h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hd))
      exact_mod_cast this
    rw [if_pos (Or.inr hu), Nat.cast_one] at h
    rw [h2', one_mul]
    exact h

end w765833

open w439130 w439130.V w439130.V.w704960 MvPolynomial Height w439130.V.w618655
open Fintype (card)

open w765833 in
theorem w871901 : w765833 := by
  intro _ w886503 w887421 A m k M ρ C ι Φ _ _ y ξ t J w300727 hA hk hM hξ hy w513829 w298106 w725415
  classical
  have hJ1 : (1 : ℝ) ≤ J := le_trans (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))) w513829
  set n : ℕ := ⌈J⌉₊ with hn
  have w273250 : J ≤ n := Nat.le_ceil J
  have hn1 : (n : ℝ) < J + 1 := Nat.ceil_lt_add_one (by linarith)
  have w203211 := Real.log_two_gt_d9
  have w588376 := Real.log_two_lt_d9
  have w354342 : Real.exp (J / 2) < (2 : ℝ) ^ n := by
    have h2 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2, Real.exp_lt_exp]
    nlinarith [mul_le_mul_of_nonneg_right w273250 (le_of_lt (lt_trans (by norm_num) w203211))]
  have w576147 : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  have w732227 : 2 ^ A ≤ 2 ^ (3 * A + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hAn : 2 ^ A + 1 ≤ 2 ^ (3 * A + 2) := by
    calc 2 ^ A + 1 ≤ 2 ^ A + 2 ^ A := Nat.add_le_add_left w576147 _
      _ = 2 ^ (A + 1) := by ring
      _ ≤ 2 ^ (3 * A + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcard : card (Option ι) + card (Option (Φ ⊕ Φ ⊕ Φ)) ≤ 3 * A + 2 := by
    simp only [Fintype.card_option, Fintype.card_sum]; omega
  have hsym : ∀ o, v992012 (2 ^ (3 * A + 2)) (w266695 ξ o) := by
    have hX : v992012 (2 ^ A) (X none : MvPolynomial (Option ι) ℤ) :=
      w408800.v483322.w450958.w586498 w576147 (w408800.v483322.w450958.w721313 _)
    have hC : v992012 (2 ^ A) (MvPolynomial.C 1 : MvPolynomial (Option ι) ℤ) :=
      w408800.v483322.w450958.w191211 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
    rintro (_ | i | i | i)
    · exact w408800.v483322.w450958.w586498 Nat.one_le_two_pow
        (w408800.v483322.w450958.w721313 _)
    · exact w408800.v483322.w450958.w586498 w732227
        (w408800.v483322.w450958.w903527 (hξ i) _)
    · exact w408800.v483322.w450958.w586498 hAn
          (w408800.v483322.w450958.w996726 (w408800.v483322.w450958.w903527
              (hξ i) _) hX)
    · exact w408800.v483322.w450958.w586498 hAn
          (w408800.v483322.w450958.w996726 (w408800.v483322.w450958.w903527
              (hξ i) _) hC)
  have w848249 : (4 : ℝ) ≤ 2 ^ (3 * A + 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (3 * A + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have w687063 : (2 : ℝ) ^ A ≤ 2 ^ (3 * A + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have w774704 : ∀ l, logHeight₁ (w991886 (2 ^ n) y l) ≤ 2 ^ (3 * A + 2) * J := by
    rintro (_ | l)
    · show logHeight₁ ((2 : ℚ) ^ n) ≤ _
      rw [w322738]
      nlinarith [mul_le_mul_of_nonneg_left w588376.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
        mul_le_mul_of_nonneg_right w848249 (by linarith : (0 : ℝ) ≤ J)]
    · exact (hy l).trans (mul_le_mul_of_nonneg_right w687063 (by linarith))
  rcases w887421 (3 * A + 2) m k (Option ι) (Option (Φ ⊕ Φ ⊕ Φ)) (w991886 (2 ^ n) y)
      (w266695 ξ)
      (t.trans Function.Embedding.some) J hcard hk hsym w774704 w513829 with w472424 | ⟨s, v, w099518, hli, hfr⟩
  · exact Or.inl w472424
  right
  have hsA : s ≤ A + 1 := by
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_option] at this
    omega
  have w083854 : (0 : ℝ) < (ρ : ℝ) ^ k := lt_of_le_of_lt (by positivity) w725415
  have w653026 : 1 ≤ ρ := by
    rcases Nat.eq_zero_or_pos ρ with h0 | h0
    · rw [h0, Nat.cast_zero, zero_pow hk.ne'] at w083854
      exact absurd w083854 (lt_irrefl 0)
    · exact h0
  set R : ℕ := (A + 1) * ρ with hR
  have w251704 : (4 * (R : ℚ)) < 2 ^ n := by
    have h : 4 * (R : ℝ) < (2 : ℝ) ^ n := by
      have : (R : ℝ) = (A + 1) * ρ := by rw [hR]; push_cast; ring
      rw [this]
      linarith [w298106, w354342]
    exact_mod_cast h
  set N : ℕ := 2 * (2 * R) + 1 with hN
  let w236805 : (Fin s → ℚ) → Fin (C * N) := fun x =>
    finProdFinEquiv (w300727 (fun l => (∑ a, x a • v a) (some l)),
      w371680 (2 * R) (x ⬝ᵥ w607650 (w991886 (2 ^ n) y) v (w266695 ξ none)))
  have w833455 : ((C * N : ℕ) : ℝ) * M * Real.exp (2 * J) < (ρ : ℝ) ^ s := by
    have w387794 : (ρ : ℝ) ^ k ≤ (ρ : ℝ) ^ s := pow_le_pow_right₀ (by exact_mod_cast w653026) w099518
    have : ((C * N : ℕ) : ℝ) = C * (4 * ((A + 1) * ρ) + 1) := by rw [hN, hR]; push_cast; ring
    rw [this]
    linarith
  obtain ⟨x, x', w713276, hcol, w700477, w463900⟩ :=
      w886503 s {o // aeval (w991886 (2 ^ n) y) (w266695 ξ o) ≠ 0}
      (fun o => aeval (w991886 (2 ^ n) y) (w266695 ξ o.1))
      (fun o => w607650 (w991886 (2 ^ n) y) v (w266695 ξ o.1)) (2 * J) M ρ
      (C * N) w236805 (fun o => o.2) hM hfr w833455
  set X₁ : Option ι → ℚ := ∑ a, x a • v a with hX₁
  set X₂ : Option ι → ℚ := ∑ a, x' a • v a with hX₂
  set W : Option ι → ℚ := ∑ a, (x - x') a • v a with hW
  have w894875 : W = X₁ - X₂ := by
    simp only [hW, hX₁, hX₂, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have w547309 : W ≠ 0 := by
    intro h0
    have := Fintype.linearIndependent_iff.1 hli (x - x') h0
    exact w713276 (sub_eq_zero.1 (funext fun a => by simpa using this a))
  have w286148 : w300727 (fun l => X₁ (some l)) = w300727 (fun l => X₂ (some l)) ∧
      w371680 (2 * R) (x ⬝ᵥ w607650 (w991886 (2 ^ n) y) v (w266695 ξ none)) =
        w371680 (2 * R) (x' ⬝ᵥ w607650 (w991886 (2 ^ n) y) v (w266695 ξ none)) :=
    Prod.mk.inj (finProdFinEquiv.injective hcol)
  have w163277 : ∀ P, (x - x') ⬝ᵥ w607650 (w991886 (2 ^ n) y) v P =
      w578634 (w991886 (2 ^ n) y) W P / aeval (w991886 (2 ^ n) y) P :=
    fun P => w306419 _ _ (x - x') P
  have w048101 : (s : ℚ) * ρ ≤ (R : ℚ) := by
    rw [hR]; push_cast; gcongr; exact_mod_cast hsA
  have hbd' : ∀ o, aeval (w991886 (2 ^ n) y) (w266695 ξ o) ≠ 0 →
      |x ⬝ᵥ w607650 (w991886 (2 ^ n) y) v (w266695 ξ o)| ≤ R ∧
      |x' ⬝ᵥ w607650 (w991886 (2 ^ n) y) v (w266695 ξ o)| ≤ R := by
    intro o ho
    have h := w700477 ⟨o, ho⟩
    exact ⟨h.1.trans w048101, h.2.trans w048101⟩
  have w262126 : ∀ o, aeval (w991886 (2 ^ n) y) (w266695 ξ o) ≠ 0 →
      |w578634 (w991886 (2 ^ n) y) X₁ (w266695 ξ o)| ≤
          R * |aeval (w991886 (2 ^ n) y) (w266695 ξ o)| ∧
      |w578634 (w991886 (2 ^ n) y) X₂ (w266695 ξ o)| ≤
          R * |aeval (w991886 (2 ^ n) y) (w266695 ξ o)| := by
    intro o ho
    have h := hbd' o ho
    rw [w306419, w306419, abs_div, abs_div,
      div_le_iff₀ (abs_pos.2 ho), div_le_iff₀ (abs_pos.2 ho)] at h
    exact h
  have w406896 : ∀ o, aeval (w991886 (2 ^ n) y) (w266695 ξ o) ≠ 0 → ∀ q : ℕ, q.Prime →
      padicNorm q ((x - x') ⬝ᵥ w607650 (w991886 (2 ^ n) y) v (w266695 ξ o)) ≤
        ((if q ∣ M ∨ padicNorm q (aeval (w991886 (2 ^ n) y) (w266695 ξ o)) =
            1 then 1 else q : ℕ) : ℚ) :=
    fun o ho q hq => w463900 ⟨o, ho⟩ q hq
  have w579418 : ∀ o, aeval (w991886 (2 ^ n) y) (w266695 ξ o) = 2 ^ n →
      |2 * ((x - x') ⬝ᵥ w607650 (w991886 (2 ^ n) y) v (w266695 ξ o))| < 1 →
      (x - x') ⬝ᵥ w607650 (w991886 (2 ^ n) y) v (w266695 ξ o) = 0 := by
    intro o w573381 w740289
    have ho : aeval (w991886 (2 ^ n) y) (w266695 ξ o) ≠ 0 := by rw [w573381]; positivity
    have := w143849 (fun q hq =>
        w767588 hq w573381 (w406896 o ho q hq)) w740289
    linarith
  have w041106 : W none = 0 := by
    have w074567 : aeval (w991886 (2 ^ n) y) (w266695 ξ none) ≠ 0 := by
      rw [w255069]; positivity
    have hb := hbd' none w074567
    have w337904 := w179356.w564534.w058135 (c := 2) (B := (R : ℚ))
      (K := 2 * R) (by norm_num) (le_of_eq (by push_cast; ring)) hb.1 hb.2
      (congrArg Fin.val w286148.2)
    have h0 := w579418 none (w255069 _ y ξ) (by
      rw [sub_dotProduct, abs_mul, abs_two]
      linarith)
    rw [w163277, w807363, w255069] at h0
    exact (div_eq_zero_iff.1 h0).resolve_right (by positivity)
  have w823555 : W ∘ some = X₁ ∘ some - X₂ ∘ some := by rw [w894875]; rfl
  have hD : ∀ i, aeval y (ξ i) = 0 → w578634 y (W ∘ some) (ξ i) = 0 := by
    intro i h0
    have hv1 : aeval (w991886 (2 ^ n) y)
        (w266695 ξ (some (Sum.inr (Sum.inr i)))) = 1 := by
      rw [w117016, h0, zero_add]
    have hb := w262126 _ (by rw [hv1]; exact one_ne_zero)
    rw [hv1, w706924, w706924, abs_one, mul_one] at hb
    have w750152 : |w578634 y (W ∘ some) (ξ i)| ≤ 2 * R := by
      rw [w823555, w340111]
      have h1 := abs_le.1 hb.1
      have h2 := abs_le.1 hb.2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hvu : aeval (w991886 (2 ^ n) y) (w266695 ξ (some (Sum.inr (Sum.inl i)))) =
        2 ^ n := by
      rw [w603172, h0, zero_add]
    have hz := w579418 _ hvu (by
      rw [w163277, hvu, w267486, w041106, add_zero, abs_mul, abs_two, abs_div,
        abs_of_pos (by positivity : (0 : ℚ) < 2 ^ n)]
      rw [show 2 * (|w578634 y (W ∘ some) (ξ i)| / 2 ^ n) =
          2 * |w578634 y (W ∘ some) (ξ i)| / 2 ^ n by ring,
        div_lt_one (by positivity)]
      linarith)
    rw [w163277, hvu, w267486, w041106, add_zero] at hz
    exact (div_eq_zero_iff.1 hz).resolve_right (by positivity)
  have hsome : (fun l => X₁ (some l)) - (fun l => X₂ (some l)) = W ∘ some := by rw [w894875]; rfl
  refine ⟨fun l => X₁ (some l), fun l => X₂ (some l), ?_, w286148.1, fun i => ⟨?_, fun hi => ?_⟩⟩
  · intro h
    apply w547309
    funext o
    rcases o with _ | l
    · exact w041106
    · have hl := congrFun h l
      show W (some l) = 0
      rw [w894875, Pi.sub_apply]
      exact sub_eq_zero.2 hl
  · intro q hq
    rw [hsome]
    by_cases h0 : aeval y (ξ i) = 0
    · rw [hD i h0, h0]
      simp
    · haveI := Fact.mk hq
      have w573381 := w511816 (2 ^ n) y ξ i
      have h := w406896 (some (Sum.inl i)) (by rw [w573381]; exact h0) q hq
      rw [w163277, w573381, w272438] at h
      rw [show w578634 y (W ∘ some) (ξ i) =
          aeval y (ξ i) * (w578634 y (W ∘ some) (ξ i) / aeval y (ξ i)) by
        field_simp, padicNorm.mul]
      exact mul_le_mul_of_nonneg_left h (padicNorm.nonneg _)
  · have w573381 := w511816 (2 ^ n) y ξ i
    have hb := w262126 (some (Sum.inl i)) (by rw [w573381]; exact hi)
    rw [w573381, w272438, w272438] at hb
    exact hb

end w403962.w179356.v298554

end

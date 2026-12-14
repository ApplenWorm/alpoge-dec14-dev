import P.M86184

noncomputable section

open MvPolynomial w439130.V.w618655
open scoped LaurentSeries

namespace w439130.w705092.w541206.v228379.w913195
open w373150

variable {R : Type} [CommRing R] {g : ℕ}

private theorem w883338 (ν : RingSeminorm R) (hν : ν 1 ≤ 1) (k : ℕ) : ν (k : R) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    calc ν ((k : R) + 1) ≤ ν (k : R) + ν 1 := map_add_le_add ν _ _
      _ ≤ k + 1 := by linarith

private theorem w113725 (s : ℕ) : s ≤ 2 ^ s := Nat.lt_two_pow_self.le

private theorem w203348 {c x : ℕ} (hc : c ≤ x + 2) : c * x ≤ ex x := by
  unfold ex
  calc c * x ≤ (x + 2) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hc (by omega)
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem v045407 (k m s : ℕ) : ex^[k] (ex^[m] s) = ex^[m + k] s := by
  rw [← Function.iterate_add_apply, Nat.add_comm]

private theorem w090402 (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private theorem w408188 (i : Fin 2) (k : ℕ) : (X i ^ k : MvPolynomial (Fin 2) R).totalDegree ≤ k := by
  rw [X_pow_eq_monomial]
  exact (totalDegree_monomial_le _ _).trans (by simp)

private theorem w081057 {a b : ℕ} (hab : a ≤ b) {F : MvPolynomial (Fin 2) R}
    (hF : w723258 a b F) : F.totalDegree ≤ b := by
  have hG : (F - X 1 ^ a + X 0 ^ b).totalDegree ≤ b := by
    unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun m hm => ?_
    have hw := hF m hm
    rw [w090402]
    by_contra hc
    have h1 : b * a ≤ (m 0 + m 1) * a := Nat.mul_le_mul_right a (not_le.mp hc).le
    have h2 : m 1 * a ≤ m 1 * b := Nat.mul_le_mul_left (m 1) hab
    nlinarith
  have hF' : F = (F - X 1 ^ a + X 0 ^ b) + X 1 ^ a - X 0 ^ b := by ring
  rw [hF']
  exact (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
    (max_le hG ((w408188 1 a).trans hab))) (w408188 0 b))

private theorem w585398 (F : MvPolynomial (Fin 2) R) : (pderiv 1 F).totalDegree ≤ F.totalDegree := by
  conv_lhs => unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun m hm => ?_
  have hm' : m + Finsupp.single 1 1 ∈ F.support := by
    rw [mem_support_iff] at hm ⊢
    rw [coeff_pderiv] at hm
    intro h
    rw [h, zero_mul] at hm
    exact hm rfl
  have := le_totalDegree hm'
  rw [w090402] at this ⊢
  simp only [Finsupp.add_apply, Finsupp.single_apply] at this
  simp at this
  omega

private theorem w188588 (ν : RingSeminorm R) (hν : ν 1 ≤ 1) {F : MvPolynomial (Fin 2) R} {E : ℕ}
    (w795580 : F.totalDegree ≤ 2 ^ E) (hc : ∀ m, ν (F.coeff m) ≤ 2 ^ E) (m : Fin 2 →₀ ℕ) :
    ν ((pderiv 1 F).coeff m) ≤ 2 ^ (2 * E) := by
  rw [coeff_pderiv]
  by_cases h0 : F.coeff (m + Finsupp.single 1 1) = 0
  · rw [h0, zero_mul, map_zero]
    positivity
  · have hm' : m + Finsupp.single 1 1 ∈ F.support := mem_support_iff.2 h0
    have hdm := le_totalDegree hm'
    rw [w090402] at hdm
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hdm
    simp at hdm
    have hk : m 1 + 1 ≤ 2 ^ E := by omega
    have hn : ν ((m 1 : R) + 1) ≤ 2 ^ E := by
      have := w883338 ν hν (m 1 + 1)
      push_cast at this
      exact this.trans (by exact_mod_cast hk)
    calc ν (F.coeff (m + Finsupp.single 1 1) * ((m 1 : R) + 1))
        ≤ ν (F.coeff (m + Finsupp.single 1 1)) * ν ((m 1 : R) + 1) := map_mul_le_mul ν _ _
      _ ≤ 2 ^ E * 2 ^ E := mul_le_mul (hc _) hn (by positivity) (by positivity)
      _ = 2 ^ (2 * E) := by rw [← pow_add, two_mul]

private theorem w006661 (w727006 : w899759) {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {s s' : ℕ} {y : R⸨X⸩} (h : w488775 ν s y)
    (hs : s ≤ s') : w488775 ν s' y :=
  ((w727006 R ν hν).2.1 s y h).1 s' hs

private theorem w129098 (w727006 : w899759) {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {s : ℕ} (hs : 1 ≤ s) {y z : R⸨X⸩}
    (hy : w488775 ν s y) (hz : w488775 ν s z) : w488775 ν (2 * s) (y + z) := by
  have h := (w727006 R ν hν).2.2.1 (Fin 2) Finset.univ ![y, z] s
    (by simpa using (Nat.pow_le_pow_right (by norm_num) hs : 2 ^ 1 ≤ 2 ^ s))
    (fun i _ => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two] using h

private theorem w725674 (w727006 : w899759) {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {C : w569116 R g} {a s : ℕ} (hs : 1 ≤ s)
    (w994966 : a ≤ s) (b : Fin a → ℕ) (hb : ∀ h, b h ≤ s) (hf : ∀ j ≤ a, w488775 ν s (C.f j)) :
    w488775 ν (8 * s) (C.v688623 fun h => (b h : R)) := by
  have w220495 : ∀ h ∈ (Finset.univ : Finset (Fin a)), w488775 ν (2 * s) ((b h : R) • C.f h) := by
    intro h _
    refine ((w727006 R ν hν).2.1 s _ (hf h h.2.le)).2.2.2.1 _ ?_
    exact (w883338 ν hν _).trans (by exact_mod_cast (hb h).trans (w113725 s))
  have hsum := (w727006 R ν hν).2.2.1 (Fin a) Finset.univ (fun h => (b h : R) • C.f h) (2 * s)
    (by simp; exact w994966.trans ((w113725 s).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))) w220495
  have h := w129098 w727006 hν (by omega) (w006661 w727006 hν (hf a le_rfl) (by omega : s ≤ 2 * (2 * s))) hsum
  exact w006661 w727006 hν h (by omega)

private theorem w300388 (w727006 : w899759) {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {s : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (w795580 : F.totalDegree ≤ s) (hc : ∀ m, ν (F.coeff m) ≤ 2 ^ ex^[3] s)
    (hy : w488775 ν s y) (hz : w488775 ν s z) : w488775 ν (ex^[6] s) (aeval ![y, z] (pderiv 1 F)) := by
  have h3 : s ≤ ex^[3] s := w496146 (Nat.zero_le 3) s
  have h4 : 2 * ex^[3] s ≤ ex^[4] s := by
    rw [show ex^[4] s = ex (ex^[3] s) from Function.iterate_succ_apply' ex 3 s]
    exact w203348 (by omega)
  have hd : (pderiv 1 F).totalDegree ≤ ex^[4] s :=
    (w585398 F).trans (w795580.trans (h3.trans (w496146 (by norm_num) s)))
  have hcd : ∀ m, ν ((pderiv 1 F).coeff m) ≤ 2 ^ ex^[4] s := fun m =>
    (w188588 ν hν (w795580.trans (h3.trans (w113725 _))) hc m).trans
      (pow_le_pow_right₀ (by norm_num) h4)
  have w122819 : s ≤ ex^[4] s := w496146 (Nat.zero_le 4) s
  have := (w727006 R ν hν).2.2.2.1 (ex^[4] s) y z (pderiv 1 F) (w006661 w727006 hν hy w122819) (w006661 w727006 hν hz w122819) hd hcd
  have e : ex (ex (ex^[4] s)) = ex^[6] s := by rw [← v045407 2 4 s]; rfl
  rwa [e] at this

theorem w738544 (w433768 : w411010) (w848280 : w899759) {C : w569116 R g} (hg : 0 < g) {t : R}
    {b : Fin (4 * g + 2) → ℕ} {b' : Fin (4 * g + 3) → ℕ} {d : R} (hd : C.w764988 t b b' d)
    (h₁ : w371391 (2 * g) (C.f (2 * g))) (h₂ : w371391 (2 * g + 1) (C.f (2 * g + 1)))
    (h₃ : w371391 (4 * g + 2) (C.v688623 fun h => (b h : R))) (h₄ : w371391 (4 * g + 3) (C.v688623 fun h => (b' h : R)))
    (h₅ : ∀ F₁, w331596 (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁ →
      w371391 (4 * g ^ 2 - 1) (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)))
    (h₆ : ∀ F₂, w331596 (4 * g + 2) (4 * g + 3) (C.v688623 fun h => (b h : R)) (C.v688623 fun h => (b' h : R)) F₂ →
      ∀ y : R⸨X⸩, w371391 (4 * g ^ 2 - 1) y →
      w371391 (13 * (4 * g ^ 2 - 1) + 1) (aeval ![C.v688623 fun h => (b h : R), C.v688623 fun h => (b' h : R)] (pderiv 1 F₂) +
        y * C.f (12 * (4 * g ^ 2 - 1) + 1)))
    (ν : RingSeminorm R) (hν : ν 1 ≤ 1) (n : ℕ) (hn : 10000 * g ^ 4 ≤ ex^[n] g)
    (hf : ∀ j ≤ 12 * (4 * g ^ 2 - 1) + 1, w488775 ν (ex^[n] g) (C.f j)) (ht : ν t ≤ 2 ^ ex^[n] g)
    (hb : ∀ h, b h ≤ ex^[n] g) (hb' : ∀ h, b' h ≤ ex^[n] g) :
    ν d ≤ 2 ^ ex^[n + 40] g := by
  obtain ⟨F₁, F₂, F₃, y, hF₁, hF₂, rfl, w176862, rfl⟩ := hd
  set s₀ := ex^[n] g with hs₀
  set s₁ := ex s₀ with hs₁
  have hg2 : g ≤ g ^ 2 := Nat.le_self_pow (by norm_num) g
  have w273881 : g ^ 2 ≤ g ^ 4 := Nat.pow_le_pow_right hg (by norm_num)
  have w361325 : 10000 ≤ s₀ := by omega
  have w254759 : s₀ ≤ s₁ := w496146 (Nat.zero_le 1) s₀
  have w376869 : 8 * s₀ ≤ s₁ := w203348 (by omega)
  have hM : 4 * g + 3 ≤ 12 * (4 * g ^ 2 - 1) + 1 := by omega
  have hf₁ : ∀ j ≤ 12 * (4 * g ^ 2 - 1) + 1, w488775 ν s₁ (C.f j) := fun j hj => w006661 w848280 hν (hf j hj) w254759
  have hfb : w488775 ν s₁ (C.v688623 fun h => (b h : R)) :=
    w006661 w848280 hν (w725674 w848280 hν (by omega) (by omega) b hb (fun j hj => hf j (by omega))) w376869
  have w101730 : w488775 ν s₁ (C.v688623 fun h => (b' h : R)) :=
    w006661 w848280 hν (w725674 w848280 hν (by omega) (by omega) b' hb' (fun j hj => hf j (by omega))) w376869
  have w898250 : (2 * g).Coprime (2 * g + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
  have hab₁ : 2 * g * (2 * g + 1) ≤ s₁ := by
    have : 2 * g * (2 * g + 1) = 4 * g ^ 2 + 2 * g := by ring
    omega
  have w018644 : w488775 ν s₁ (C.f (2 * g)) := hf₁ (2 * g) (by omega)
  have w002227 : w488775 ν s₁ (C.f (2 * g + 1)) := hf₁ (2 * g + 1) (by omega)
  have hc₁ := ((w433768 R (2 * g) (2 * g + 1) _ _ (by omega) (by omega) w898250 h₁ h₂).2 F₁ hF₁).2.2 ν s₁ hν
    w018644 w002227 hab₁
  have hy₀ := w300388 w848280 hν ((w081057 (by omega) hF₁.1).trans (by omega)) hc₁
    w018644 w002227
  have w385473 : s₀ ≤ ex^[6] s₁ := w254759.trans (w496146 (Nat.zero_le 6) s₁)
  have w710631 : 2 * ex^[6] s₁ ≤ ex^[7] s₁ := by
    rw [show ex^[7] s₁ = ex (ex^[6] s₁) from Function.iterate_succ_apply' ex 6 s₁]
    exact w203348 (by omega)
  have hy : w488775 ν (ex^[7] s₁) (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)) :=
    w006661 w848280 hν (((w848280 R ν hν).2.1 _ _ hy₀).2.2.2.1 t
      (ht.trans (pow_le_pow_right₀ (by norm_num) w385473))) w710631
  have w282329 : (4 * g + 2).Coprime (4 * g + 3) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
  have hab₂ : (4 * g + 2) * (4 * g + 3) ≤ s₁ := by
    have : (4 * g + 2) * (4 * g + 3) = 16 * g ^ 2 + 20 * g + 6 := by ring
    omega
  have hc₂ := ((w433768 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) w282329 h₃ h₄).2 F₂ hF₂).2.2 ν s₁ hν
    hfb w101730 hab₂
  have hw₀ := w300388 w848280 hν ((w081057 (by omega) hF₂.1).trans (by omega)) hc₂ hfb w101730
  have w770823 : ex^[6] s₁ ≤ ex^[7] s₁ := w496146 (by norm_num) s₁
  have w299581 : s₁ ≤ ex^[7] s₁ := w496146 (Nat.zero_le 7) s₁
  have w804777 : 2 * ex^[7] s₁ + 1 ≤ ex^[8] s₁ := by
    rw [show ex^[8] s₁ = ex (ex^[7] s₁) from Function.iterate_succ_apply' ex 7 s₁]
    have := w203348 (c := 3) (x := ex^[7] s₁) (by omega)
    omega
  have w728137 := ((w848280 R ν hν).2.1 _ _ hy).2.2.2.2.1 _ (w006661 w848280 hν (hf₁ _ le_rfl) w299581)
  have hw : w488775 ν (2 * ex^[8] s₁) (aeval ![C.v688623 fun h => (b h : R), C.v688623 fun h => (b' h : R)] (pderiv 1 F₂) +
      t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁) * C.f (12 * (4 * g ^ 2 - 1) + 1)) :=
    w129098 w848280 hν (by omega) (w006661 w848280 hν hw₀ (w770823.trans (by omega))) (w006661 w848280 hν w728137 w804777)
  have w002413 : 2 * ex^[8] s₁ ≤ ex^[9] s₁ := by
    rw [show ex^[9] s₁ = ex (ex^[8] s₁) from Function.iterate_succ_apply' ex 8 s₁]
    exact w203348 (by omega)
  set A := 4 * g ^ 2 - 1 with hA
  have w671926 : 0 < A := by omega
  have w982840 : A.Coprime (13 * A + 1) := (Nat.coprime_mul_right_add_right A 1 13).2 (Nat.coprime_one_right _)
  have w895458 := h₅ F₁ hF₁
  have w554065 := h₆ F₂ hF₂ _ w895458
  have w164070 : s₁ ≤ ex^[9] s₁ := w496146 (Nat.zero_le 9) s₁
  have w617571 : A * (13 * A + 1) ≤ ex^[9] s₁ := by
    have e1 : A * (13 * A + 1) ≤ 4 * g ^ 2 * (13 * (4 * g ^ 2) + 1) := Nat.mul_le_mul (by omega) (by omega)
    have e2 : 4 * g ^ 2 * (13 * (4 * g ^ 2) + 1) = 208 * g ^ 4 + 4 * g ^ 2 := by ring
    omega
  have hc₃ := ((w433768 R A (13 * A + 1) _ _ w671926 (by omega) w982840 w895458 w554065).2 F₃ w176862).2.2 ν (ex^[9] s₁) hν
    (w006661 w848280 hν hy (w496146 (by norm_num) s₁)) (w006661 w848280 hν hw w002413) w617571 0
  refine hc₃.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [v045407, hs₁, show ex s₀ = ex^[1] s₀ from rfl, v045407, hs₀, v045407]
  exact w496146 (by omega) g

end w439130.w705092.w541206.v228379.w913195

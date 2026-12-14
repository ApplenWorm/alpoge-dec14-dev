module
public import P.M14627

@[expose] public section

noncomputable section

namespace w439130.w966260.v052606

open MvPolynomial w548559

variable {Λ W σ : Type*} [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ]

def w566294 (c : Λ →+* W) (a h : σ → W) : MvPolynomial σ Λ →+ W where
  toFun P := eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i
  map_zero' := by simp
  map_add' P Q := by
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]
    abel

theorem w147831 (c : Λ →+* W) (a h : σ → W) (P : MvPolynomial σ Λ) :
    w566294 c a h P = eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i :=
  rfl

def w204688 (c : Λ →+* W) (Ψ : w560912 W) (κ δ : ℕ) (a h : σ → W) (d : ℕ) (P : MvPolynomial σ Λ) :
    Prop :=
  eval₂ c a P ∈ Ψ.F (κ * d) ∧ (∀ k, eval₂ c a (pderiv k P) ∈ Ψ.F (κ * d - κ)) ∧
    w566294 c a h P ∈ Ψ.F (κ * d - 2 * δ)

variable {c : Λ →+* W} {Ψ : w560912 W} {κ δ : ℕ} {a h : σ → W}

theorem w204688.add {d : ℕ} {P Q : MvPolynomial σ Λ} (hP : w204688 c Ψ κ δ a h d P)
    (hQ : w204688 c Ψ κ δ a h d Q) : w204688 c Ψ κ δ a h d (P + Q) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_add]; exact add_mem hP.1 hQ.1
  · rw [map_add, eval₂_add]; exact add_mem (hP.2.1 k) (hQ.2.1 k)
  · rw [map_add]; exact add_mem hP.2.2 hQ.2.2

theorem w204688.v665726 (d : ℕ) : w204688 c Ψ κ δ a h d 0 := by
  refine ⟨?_, fun k => ?_, ?_⟩ <;> simp

theorem w204688.mono (hΨ : Monotone Ψ.F) {d e : ℕ} (hde : d ≤ e) {P : MvPolynomial σ Λ}
    (hP : w204688 c Ψ κ δ a h d P) : w204688 c Ψ κ δ a h e P := by
  have hle : (κ : ℤ) * d ≤ κ * e := mul_le_mul_of_nonneg_left (by exact_mod_cast hde) (by positivity)
  exact ⟨hΨ hle hP.1, fun k => hΨ (by linarith) (hP.2.1 k), hΨ (by linarith) hP.2.2⟩

theorem w348314 (hc : ∀ x, c x ∈ Ψ.F 0) (r : Λ) : w204688 c Ψ κ δ a h 0 (C r) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · simpa using hc r
  · simp
  · simp [w147831]

theorem w204688.v626329 (hΨ : Monotone Ψ.F) (w659569 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : w204688 c Ψ κ δ a h d Q) (i : σ) :
    w204688 c Ψ κ δ a h (d + 1) (X i * Q) := by
  obtain ⟨hE, hD, hR⟩ := hQ
  have ha := (w659569 i).1
  have hh : ∀ k, h k ∈ Ψ.F (-(δ : ℤ)) := fun k => (w659569 k).2
  have hκ : (0 : ℤ) ≤ κ := Nat.cast_nonneg κ
  have hδ : (0 : ℤ) ≤ δ := Nat.cast_nonneg δ
  have up : ∀ {x : W} {m n : ℤ}, x ∈ Ψ.F m → m ≤ n → x ∈ Ψ.F n := fun hx hmn => hΨ hmn hx
  have hderiv : ∀ k, eval₂ c a (pderiv k (X i * Q)) =
      (if k = i then eval₂ c a Q else 0) + a i * eval₂ c a (pderiv k Q) := by
    intro k
    rw [Derivation.leibniz, eval₂_add, smul_eq_mul, smul_eq_mul, eval₂_mul, eval₂_mul, eval₂_X]
    by_cases hki : k = i
    · subst hki; simp [pderiv_X, add_comm]
    · simp [pderiv_X, Pi.single_apply, hki, Ne.symm hki, add_comm]
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_mul, eval₂_X]
    exact up (Ψ.mul ha hE) (by push_cast; linarith)
  · rw [hderiv k]
    refine add_mem ?_ (up (Ψ.mul ha (hD k)) (by push_cast; linarith))
    split_ifs
    · exact up hE (by push_cast; linarith)
    · exact zero_mem _
  · have hsum : ∑ k, eval₂ c a (pderiv k (X i * Q)) * h k =
        eval₂ c a Q * h i + a i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      simp only [hderiv, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
    have w035530 : w566294 c a h (X i * Q) =
        (a i + h i) * w566294 c a h Q + h i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      rw [w147831, w147831, hsum, eval₂_mul, eval₂_mul, eval₂_X, eval₂_X,
        Pi.add_apply]
      ring
    rw [w035530]
    refine add_mem (up (Ψ.mul (add_mem ha (up (hh i) (by linarith))) hR) (by push_cast; linarith)) ?_
    exact up (Ψ.mul (hh i) (sum_mem fun k _ => Ψ.mul (hD k) (hh k))) (by push_cast; linarith)

theorem w204688.v957142 (hΨ : Monotone Ψ.F) (w659569 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : w204688 c Ψ κ δ a h d Q) (i : σ) (b : ℕ) :
    w204688 c Ψ κ δ a h (d + b) (X i ^ b * Q) := by
  induction b with
  | zero => simpa using hQ
  | succ b ih =>
    rw [pow_succ', mul_assoc, ← add_assoc]
    exact ih.v626329 hΨ w659569 i

theorem w997779 (hΨ : Monotone Ψ.F) (hc : ∀ x, c x ∈ Ψ.F 0)
    (w659569 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) (m : σ →₀ ℕ) (r : Λ) :
    w204688 c Ψ κ δ a h (m.sum fun _ e => e) (monomial m r) := by
  induction m using Finsupp.induction
  next =>
    rw [Finsupp.sum_zero_index, ← C_apply]
    exact w348314 hc r
  next x b f _ _ ih =>
    rw [monomial_single_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, add_comm b]
    exact ih.v957142 hΨ w659569 x b

theorem w741302 : w738273 := by
  intro Λ W σ _ _ _ _ c Ψ κ δ g a h P hΨ hc w659569 hg
  have hP : w204688 c Ψ κ δ a h g P := by
    rw [P.as_sum]
    refine Finset.sum_induction _ (w204688 c Ψ κ δ a h g) (fun _ _ => w204688.add)
      (w204688.v665726 g) fun m hm => ?_
    exact (w997779 hΨ hc w659569 m _).mono hΨ ((le_totalDegree hm).trans hg)
  obtain ⟨h1, -, h2⟩ := hP
  rw [w147831] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end w439130.w966260.v052606

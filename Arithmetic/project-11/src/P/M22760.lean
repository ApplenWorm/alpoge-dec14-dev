module

public import P.M30052

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w080701
namespace w239076
open w904492 MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

theorem w122900 (m : v174850 n) : ∑ i, m.1 i = n := (Finset.mem_piAntidiag.1 m.2).1

def mk (a : Fin 3 → ℕ) (h : ∑ i, a i = n) : v174850 n := ⟨a, Finset.mem_piAntidiag.2 ⟨h, fun _ _ => Finset.mem_univ _⟩⟩

def w986759 (m : v174850 n) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm m.1

@[simp] theorem w461521 (m : v174850 n) (i : Fin 3) : w986759 m i = m.1 i := rfl

theorem w264020 : Function.Injective (w986759 : v174850 n → _) := fun _ _ h =>
  Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)

theorem w257277 (m : v174850 n) : (w986759 m).degree = n := by
  rw [Finsupp.degree_eq_sum]; exact w122900 m

theorem w763669 (σ : Equiv.Perm (Fin 3)) (m : v174850 n) : m.1 (σ 0) + m.1 (σ 1) + m.1 (σ 2) = n := by
  have := w122900 m
  rwa [← Equiv.sum_comp σ, Fin.sum_univ_three] at this

theorem w521575 {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) :
    f = ∑ m : v174850 n, monomial (w986759 m) (f.coeff (w986759 m)) := by
  ext a
  rw [coeff_sum]
  by_cases ha : a.degree = n
  · let m : v174850 n := mk a (by rw [← ha, Finsupp.degree_eq_sum])
    have hm : w986759 m = a := Finsupp.ext fun _ => rfl
    rw [Finset.sum_eq_single m (fun m' _ h => ?_) (by simp), hm, coeff_monomial, ite_eq_left rfl]
    rw [coeff_monomial, ite_eq_right fun e => h (w264020 (e.trans hm.symm))]
  · rw [hf.coeff_eq_zero ha]
    refine (Finset.sum_eq_zero fun m _ => ?_).symm
    rw [coeff_monomial, ite_eq_right fun e => ha (by rw [← e, w257277])]

def v957874 (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : MvPolynomial (Fin 3) K := ∑ i, C (g r i) * X i
def v345744 (g : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) : MvPolynomial (Fin 3) K := ∏ r, v957874 g r ^ a r

theorem w027589 (g : Matrix (Fin 3) (Fin 3) K) (m m' : v174850 n) :
    w491520 g n m m' = (v345744 g m'.1).coeff (w986759 m) := rfl

theorem w233837 (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : (v957874 g r).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X K i).C_mul _

theorem w764330 (g : Matrix (Fin 3) (Fin 3) K) (m : v174850 n) : (v345744 g m.1).IsHomogeneous n := by
  have := IsHomogeneous.prod Finset.univ (fun r => v957874 g r ^ m.1 r) m.1 fun r _ => by
    simpa using (w233837 g r).pow (m.1 r)
  rwa [w122900] at this

theorem w651095 {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) : v957874 g r = X i := by
  rw [v957874, Finset.sum_eq_single i (fun k _ hk => by simp [h, hk]) (by simp)]
  simp [h]

theorem v635852 (m : v174850 n) : (∏ r, X r ^ m.1 r : MvPolynomial (Fin 3) K) = monomial (w986759 m) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  rfl

theorem w954805 : w491520 (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  have : ∀ r, v957874 (1 : Matrix (Fin 3) (Fin 3) K) r = X r := fun r =>
    w651095 (funext fun i => by simp [Matrix.one_apply, Pi.single_apply, eq_comm])
  simp [w027589, v345744, this, v635852, coeff_monomial, Matrix.one_apply, w264020.eq_iff, eq_comm]

theorem w050306 (g γ : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : aeval (v957874 γ) (v957874 g r) = v957874 (g * γ) r := by
  simp only [v957874, map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    algebraMap_eq, mul_assoc]
  exact Finset.sum_comm

theorem w050379 (g γ : Matrix (Fin 3) (Fin 3) K) : w491520 (g * γ) n = w491520 γ n * w491520 g n := by
  ext m m'
  have e : v345744 (g * γ) m'.1 = aeval (v957874 γ) (v345744 g m'.1) := by simp only [v345744, map_prod, map_pow, w050306]
  rw [w027589, e, w521575 (w764330 g m'), map_sum, coeff_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul, Finsupp.prod_fintype _ _ (by simp), mul_comm]
  rfl

def up (i : Fin 3) (m : v174850 n) : v174850 (n + 1) :=
  mk (m.1 + Pi.single i 1) (by simp [Finset.sum_add_distrib, w122900])

theorem w396900 (i : Fin 3) (m : v174850 n) (k : Fin 3) : (up i m).1 k = m.1 k + if k = i then 1 else 0 := by
  simp [up, mk, Pi.single_apply]

theorem w581928 (i : Fin 3) : Function.Injective (up i : v174850 n → _) := fun _ _ h =>
  Subtype.ext (add_right_cancel (congrArg Subtype.val h))

theorem w538312 {i : Fin 3} {m : v174850 (n + 1)} (h : m.1 i ≠ 0) : ∃ m', up i m' = m := by
  have hs := w122900 m
  rw [Fin.sum_univ_three] at hs
  refine ⟨mk (fun k => m.1 k - if k = i then 1 else 0) ?_, Subtype.ext (funext fun k => ?_)⟩
  · rw [Fin.sum_univ_three]
    fin_cases i <;> simp at h ⊢ <;> omega
  · rw [w396900]
    by_cases hk : k = i
    · subst hk
      simp only [mk, ite_true]
      omega
    · simp [mk, hk]

theorem w980663 {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) (m m' : v174850 n) :
    w491520 g (n + 1) (up i m) (up r m') = w491520 g n m m' := by
  have e₁ : v345744 g (up r m').1 = X i * v345744 g m'.1 := by
    simp only [v345744, w396900, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true, w651095 h, mul_comm]
  have e₂ : w986759 (up i m) = Finsupp.single i 1 + w986759 m := Finsupp.ext fun k => by
    simp [w396900, Finsupp.single_apply, eq_comm, add_comm]
  rw [w027589, w027589, e₁, e₂, coeff_X_mul]

variable {W : Type} [AddCommGroup W] [Module K W]

theorem w349584 {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) {y : v174850 (n + 1) → W}
    (hy : ∀ m, m.1 r = 0 → y m = 0) : v089970 W (w491520 g (n + 1)) y ∘ up i = v089970 W (w491520 g n) (y ∘ up r) := by
  funext m
  rw [Function.comp_apply, w830422, w830422]
  refine (Fintype.sum_of_injective (up r) (w581928 r) _ _ (fun m' hm' => ?_) fun m' => ?_).symm
  · rw [hy m' (by_contra fun h => hm' (w538312 h)), smul_zero]
  · rw [w980663 h]; rfl

def slice (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1)) : v174850 n :=
  mk (fun i => ![(r : ℕ), d - r, n - d] (σ.symm i)) (by
    rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
    have := r.2
    simp
    omega)

section
variable (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1))
theorem w517263 : (slice σ hd r).1 (σ 0) = r := by simp [slice, mk]
theorem w397725 : (slice σ hd r).1 (σ 1) = d - r := by simp [slice, mk]
theorem w084000 : (slice σ hd r).1 (σ 2) = n - d := by simp [slice, mk]
end

theorem w345371 (σ : Equiv.Perm (Fin 3)) {m m' : v174850 n} (h₀ : m.1 (σ 0) = m'.1 (σ 0))
    (h₂ : m.1 (σ 2) = m'.1 (σ 2)) : m = m' := by
  have := w763669 σ m
  have := w763669 σ m'
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨k, rfl⟩ := σ.surjective i
  fin_cases k
  exacts [h₀, by simp only [Fin.mk_one]; omega, h₂]

theorem w675834 (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) : Function.Injective (slice σ hd) :=
  fun r r' h => Fin.ext (by rw [← w517263 σ hd r, h, w517263])

theorem w928166 (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) {m : v174850 n} (h : m.1 (σ 2) = n - d) :
    ∃ r, slice σ hd r = m := by
  have := w763669 σ m
  exact ⟨⟨m.1 (σ 0), by omega⟩, w345371 σ (w517263 ..) (by rw [w084000, h])⟩

open Polynomial in
def w308761 (K : Type) [Field K] (τ : Equiv.Perm (Fin 3)) : MvPolynomial (Fin 3) K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun i => ![Polynomial.C Polynomial.X, 1, Polynomial.X] (τ.symm i)

theorem w401135 (τ : Equiv.Perm (Fin 3)) {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) (m : v174850 n) :
    ((w308761 K τ f).coeff (m.1 (τ 2))).coeff (m.1 (τ 0)) = f.coeff (w986759 m) := by
  have e : ∀ (a : v174850 n) (c : K), w308761 K τ (monomial (w986759 a) c) =
      Polynomial.monomial (a.1 (τ 2)) (Polynomial.monomial (a.1 (τ 0)) c) := fun a c => by
    rw [w308761, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), ← Equiv.prod_comp τ, Fin.prod_univ_three]
    simp [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
  conv_lhs => rw [w521575 hf]
  simp only [map_sum, e, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single m (fun a _ h => ?_) (by simp)]
  · simp
  · split_ifs with h₂
    · rw [Polynomial.coeff_monomial, ite_eq_right fun h₀ => h (w345371 τ h₀ h₂)]
    · rfl

def w014822 (g : Matrix (Fin 3) (Fin 3) K) (σ τ : Equiv.Perm (Fin 3)) (h : Matrix (Fin 2) (Fin 2) K) : Prop :=
  g.submatrix σ τ = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1]

variable {g : Matrix (Fin 3) (Fin 3) K} {σ τ : Equiv.Perm (Fin 3)} {h : Matrix (Fin 2) (Fin 2) K}

theorem w014822.w977052 (hg : w014822 g σ τ h) (a : Fin 3 → ℕ) : w308761 K τ (v345744 g a) =
    Polynomial.monomial (a (σ 2)) (w881701 h 0 ^ a (σ 0) * w881701 h 1 ^ a (σ 1)) := by
  have e : ∀ r, w308761 K τ (v957874 g (σ r)) = ![Polynomial.C (w881701 h 0), Polynomial.C (w881701 h 1), Polynomial.X] r := by
    intro r
    have hr : ∀ i, g (σ r) (τ i) = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1] r i := fun i =>
      congrFun (congrFun hg r) i
    rw [v957874, ← Equiv.sum_comp τ, Fin.sum_univ_three, hr, hr, hr]
    fin_cases r <;> simp [w308761, w881701]
  rw [v345744, ← Equiv.prod_comp σ, Fin.prod_univ_three]
  simp [e, ← Polynomial.C_mul_X_pow_eq_monomial]

theorem w014822.w517965 (hg : w014822 g σ τ h) {d : ℕ} (hd : d ≤ n) (y : v174850 n → W) :
    v089970 W (w491520 g n) y ∘ slice τ hd = v089970 W (w741098 h (d + 1)) (y ∘ slice σ hd) := by
  funext r
  have e : ∀ m', w491520 g n (slice τ hd r) m' =
      if m'.1 (σ 2) = n - d then (w881701 h 0 ^ m'.1 (σ 0) * w881701 h 1 ^ m'.1 (σ 1)).coeff r else 0 := fun m' => by
    rw [w027589, ← w401135 τ (w764330 g m'), hg.w977052, w517263, w084000,
      Polynomial.coeff_monomial]
    split_ifs <;> rfl
  rw [Function.comp_apply, w830422, w830422]
  refine (Fintype.sum_of_injective (slice σ hd) (w675834 σ hd) _ _ (fun m' hm' => ?_) fun r' => ?_).symm
  · rw [e, ite_eq_right fun h => hm' (w928166 σ hd h), zero_smul]
  · rw [e, ite_eq_left (w084000 ..), w517263, w397725]
    rfl

end w239076
end w357961.w080701

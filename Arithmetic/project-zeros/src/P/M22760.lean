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

def mk (a : Fin 3 → ℕ) (h : ∑ i, a i = n) : v174850 n :=
  ⟨a, Finset.mem_piAntidiag.2 ⟨h, fun _ _ => Finset.mem_univ _⟩⟩

def w986759 (m : v174850 n) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm m.1

@[simp] theorem w461521 (m : v174850 n) (i : Fin 3) : w986759 m i = m.1 i := rfl

theorem w264020 : Function.Injective (w986759 : v174850 n → _) := fun m m' h =>
  Subtype.ext <| funext fun i => by simpa using DFunLike.congr_fun h i

theorem w257277 (m : v174850 n) : (w986759 m).degree = n := by
  simp [Finsupp.degree_eq_sum, w122900]

theorem w763669 (σ : Equiv.Perm (Fin 3)) (m : v174850 n) : m.1 (σ 0) + m.1 (σ 1) + m.1 (σ 2) = n := by
  simpa [Fin.sum_univ_three] using (Equiv.sum_comp σ m.1).trans (w122900 m)

theorem w521575 {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) :
    f = ∑ m : v174850 n, monomial (w986759 m) (f.coeff (w986759 m)) := by
  ext d
  simp only [coeff_sum, coeff_monomial]
  by_cases hd : d.degree = n
  · have he : w986759 (mk d (by rw [← Finsupp.degree_eq_sum, hd])) = d := by ext; rfl
    rw [← he]
    simp [w264020.eq_iff]
  · rw [hf.coeff_eq_zero hd]
    exact (Finset.sum_eq_zero fun m _ =>
      ite_eq_right_iff.2 fun hm => absurd (hm ▸ w257277 m) hd).symm

def v957874 (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : MvPolynomial (Fin 3) K := ∑ i, C (g r i) * X i
def v345744 (g : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) : MvPolynomial (Fin 3) K :=
  ∏ r, v957874 g r ^ a r

theorem w027589 (g : Matrix (Fin 3) (Fin 3) K) (m m' : v174850 n) :
    w491520 g n m m' = (v345744 g m'.1).coeff (w986759 m) := rfl

theorem w233837 (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) :
    (v957874 g r).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

theorem w764330 (g : Matrix (Fin 3) (Fin 3) K) (m : v174850 n) :
    (v345744 g m.1).IsHomogeneous n := by
  simpa [w122900, v345744] using IsHomogeneous.prod Finset.univ (fun r => v957874 g r ^ m.1 r) _
    fun r _ => (w233837 g r).pow (m.1 r)

theorem w651095 {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) :
    v957874 g r = X i := by
  simp [v957874, h, Pi.single_apply]

theorem v635852 (m : v174850 n) :
    (∏ r, X r ^ m.1 r : MvPolynomial (Fin 3) K) = monomial (w986759 m) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl

private theorem w041431 (k : v174850 n) (c : K) :
    monomial (w986759 k) c = C c * ∏ r, (X r : MvPolynomial (Fin 3) K) ^ k.1 r := by
  rw [v635852, C_mul_monomial, mul_one]

theorem w954805 : w491520 (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  simp [w027589, v345744, v957874, Matrix.one_apply, v635852, coeff_monomial,
    w264020.eq_iff, eq_comm]

theorem w050306 (g γ : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) :
    aeval (v957874 γ) (v957874 g r) = v957874 (g * γ) r := by
  simp only [v957874, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem w050379 (g γ : Matrix (Fin 3) (Fin 3) K) :
    w491520 (g * γ) n = w491520 γ n * w491520 g n := by
  ext m m'
  have hc : v345744 (g * γ) m'.1 = ∑ k : v174850 n, C ((v345744 g m'.1).coeff (w986759 k)) * v345744 γ k.1 := by
    simpa only [map_sum, w041431, map_mul, aeval_C, algebraMap_eq, map_prod, map_pow,
      aeval_X, w050306, v345744] using congrArg (aeval (v957874 γ)) (w521575 (w764330 g m'))
  simp only [w027589, hc, coeff_sum, coeff_C_mul, Matrix.mul_apply]
  simp [mul_comm]

def up (i : Fin 3) (m : v174850 n) : v174850 (n + 1) :=
  mk (m.1 + Pi.single i 1) (by simp [Finset.sum_add_distrib, w122900])

theorem w396900 (i : Fin 3) (m : v174850 n) (k : Fin 3) :
    (up i m).1 k = m.1 k + if k = i then 1 else 0 := by
  simp [up, mk, Pi.single_apply]

theorem w581928 (i : Fin 3) : Function.Injective (up i : v174850 n → _) := fun m m' h =>
  Subtype.ext <| funext fun k => by simpa [w396900] using congrFun (congrArg Subtype.val h) k

theorem w538312 {i : Fin 3} {m : v174850 (n + 1)} (h : m.1 i ≠ 0) : ∃ m', up i m' = m := by
  have hle : Pi.single i 1 ≤ m.1 := fun k => by
    rcases eq_or_ne k i with rfl | hk <;> simp [*, Nat.one_le_iff_ne_zero]
  have hs : ∑ k, (m.1 - Pi.single i 1 : Fin 3 → ℕ) k = n := by
    simp [Finset.sum_tsub_distrib _ fun k _ => hle k, w122900]
  exact ⟨mk _ hs, Subtype.ext (funext fun k => Nat.sub_add_cancel (hle k))⟩

theorem w980663 {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1)
    (m m' : v174850 n) : w491520 g (n + 1) (up i m) (up r m') = w491520 g n m m' := by
  have hcol : v345744 g (up r m').1 = v345744 g m'.1 * X i := by
    simp only [v345744, w396900, pow_add, Finset.prod_mul_distrib]
    simp [← w651095 h, pow_ite]
  have he : w986759 (up i m) = w986759 m + Finsupp.single i 1 := by
    ext k
    simp [w396900, Finsupp.single_apply, eq_comm]
  rw [w027589, w027589, hcol, he, coeff_mul_X]

variable {W : Type} [AddCommGroup W] [Module K W]

theorem w349584 {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1)
    {y : v174850 (n + 1) → W} (hy : ∀ m, m.1 r = 0 → y m = 0) :
    v089970 W (w491520 g (n + 1)) y ∘ up i = v089970 W (w491520 g n) (y ∘ up r) := by
  funext m
  simp only [Function.comp_apply, w830422]
  refine (Fintype.sum_of_injective (up r) (w581928 r) _ _ (fun x hx => ?_) fun x => ?_).symm
  · rw [hy x (not_ne_iff.1 fun h0 => hx (w538312 h0)), smul_zero]
  · rw [w980663 h]

def slice (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1)) : v174850 n :=
  mk (fun i => ![(r : ℕ), d - r, n - d] (σ.symm i)) (by
    have := r.isLt
    rw [Equiv.sum_comp σ.symm ![(r : ℕ), d - r, n - d], Fin.sum_univ_three]
    change (r : ℕ) + (d - r) + (n - d) = n
    omega)

section
variable (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1))
theorem w517263 : (slice σ hd r).1 (σ 0) = r := by simp [slice, mk]
theorem w397725 : (slice σ hd r).1 (σ 1) = d - r := by simp [slice, mk]
theorem w084000 : (slice σ hd r).1 (σ 2) = n - d := by simp [slice, mk]
end

theorem w345371 (σ : Equiv.Perm (Fin 3)) {m m' : v174850 n} (h₀ : m.1 (σ 0) = m'.1 (σ 0))
    (h₂ : m.1 (σ 2) = m'.1 (σ 2)) : m = m' := by
  have h₁ : m.1 (σ 1) = m'.1 (σ 1) := by
    have := w763669 σ m
    have := w763669 σ m'
    omega
  refine Subtype.ext (funext fun k => ?_)
  obtain ⟨j, rfl⟩ := σ.surjective k
  fin_cases j <;> assumption

theorem w675834 (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) :
    Function.Injective (slice σ hd) := fun r r' h =>
  Fin.ext (by rw [← w517263 σ hd r, ← w517263 σ hd r', h])

theorem w928166 (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) {m : v174850 n}
    (h : m.1 (σ 2) = n - d) : ∃ r, slice σ hd r = m := by
  have hs := w763669 σ m
  refine ⟨⟨m.1 (σ 0), by omega⟩, w345371 σ ?_ ?_⟩
  · rw [w517263]
  · rw [w084000, h]

open Polynomial in
def w308761 (K : Type) [Field K] (τ : Equiv.Perm (Fin 3)) : MvPolynomial (Fin 3) K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun i => ![Polynomial.C Polynomial.X, 1, Polynomial.X] (τ.symm i)

private theorem w166157 (τ : Equiv.Perm (Fin 3)) (k : v174850 n) (c : K) :
    w308761 K τ (monomial (w986759 k) c) =
      Polynomial.monomial (k.1 (τ 2)) (Polynomial.monomial (k.1 (τ 0)) c) := by
  rw [w041431, map_mul, map_prod, ← Equiv.prod_comp τ, Fin.prod_univ_three]
  simp [w308761, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.algebraMap_apply]
  ring

theorem w401135 (τ : Equiv.Perm (Fin 3)) {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n)
    (m : v174850 n) : ((w308761 K τ f).coeff (m.1 (τ 2))).coeff (m.1 (τ 0)) = f.coeff (w986759 m) := by
  conv_lhs => rw [w521575 hf]
  simp only [map_sum, w166157, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
  · simp
  · intro k _ hk
    by_cases h2 : k.1 (τ 2) = m.1 (τ 2) <;> simp [Polynomial.coeff_monomial, h2]
    exact fun h0 => absurd (w345371 τ h0 h2) hk

def w014822 (g : Matrix (Fin 3) (Fin 3) K) (σ τ : Equiv.Perm (Fin 3))
    (h : Matrix (Fin 2) (Fin 2) K) : Prop :=
  g.submatrix σ τ = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1]

variable {g : Matrix (Fin 3) (Fin 3) K} {σ τ : Equiv.Perm (Fin 3)} {h : Matrix (Fin 2) (Fin 2) K}

theorem w014822.w977052 (hg : w014822 g σ τ h) (a : Fin 3 → ℕ) : w308761 K τ (v345744 g a) =
    Polynomial.monomial (a (σ 2)) (w881701 h 0 ^ a (σ 0) * w881701 h 1 ^ a (σ 1)) := by
  have e : ∀ j k, g (σ j) (τ k) = _ := fun j k => congrFun (congrFun hg j) k
  have hl : ∀ j, w308761 K τ (v957874 g (σ j)) =
      ![Polynomial.C (w881701 h 0), Polynomial.C (w881701 h 1), Polynomial.X] j := by
    intro j
    rw [v957874, ← Equiv.sum_comp τ, Fin.sum_univ_three]
    fin_cases j <;> simp [e, w308761, w881701, Polynomial.algebraMap_apply]
  rw [v345744, map_prod, ← Equiv.prod_comp σ, Fin.prod_univ_three]
  simp only [map_pow, hl]
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp

theorem w014822.w517965 (hg : w014822 g σ τ h) {d : ℕ} (hd : d ≤ n) (y : v174850 n → W) :
    v089970 W (w491520 g n) y ∘ slice τ hd = v089970 W (w741098 h (d + 1)) (y ∘ slice σ hd) := by
  have hT : ∀ (r : Fin (d + 1)) (m' : v174850 n), w491520 g n (slice τ hd r) m' =
      if m'.1 (σ 2) = n - d then (w881701 h 0 ^ m'.1 (σ 0) * w881701 h 1 ^ m'.1 (σ 1)).coeff (r : ℕ)
      else 0 := by
    intro r m'
    rw [w027589, ← w401135 τ (w764330 g m') (slice τ hd r), hg.w977052,
      w084000, w517263, Polynomial.coeff_monomial]
    split_ifs <;> simp
  funext r
  simp only [Function.comp_apply, w830422, hT, ite_smul, zero_smul]
  refine (Fintype.sum_of_injective (slice σ hd) (w675834 σ hd) _ _
    (fun x hx => ite_eq_right_iff.2 fun h2 => absurd (w928166 σ hd h2) hx) fun x => ?_).symm
  simp [w517263, w397725, w084000, w741098]

end w239076
end w357961.w080701

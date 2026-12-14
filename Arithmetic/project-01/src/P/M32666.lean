module
public import P.M13085
public import P.M40612

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669.w946554
open MvPolynomial w439130.V.w618655
open scoped Nat

private theorem w453411 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem w401766 {G : ℕ → ℕ} (hG : w767388 G) : ∀ n b, b ≤ G^[n] b
  | 0, _ => le_rfl
  | n + 1, b => by
    rw [Function.iterate_succ_apply]
    exact (w453411 hG b).trans (w401766 hG n (G b))

private theorem w499235 {σ K : Type} [DecidableEq σ] [CommRing K] (w : σ → K) (l i : σ) :
    aeval w (pderiv l (X i : MvPolynomial σ ℤ)) = if l = i then 1 else 0 := by
  by_cases h : l = i
  · subst h; simp
  · simp [pderiv_X, Pi.single_apply, h, Ne.symm h]

private theorem w936188 {σ K : Type} [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]
    (D : Derivation ℚ K K) (w : σ → K) (p : MvPolynomial σ ℤ) :
    D (aeval w p) = ∑ l, aeval w (pderiv l p) * D (w l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp [map_add, hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, w499235, add_mul,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.mul_sum, mul_assoc]

private theorem w775957 {s : ℕ} {E : w198150} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [DecidableEq ι]
    [Field F] {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {w107538 : E.τ → Derivation ℚ E.K E.K} {x : ι → F}
    {v : E.τ → ι → F} (hgen : w597018 s E w a₀ T w107538 x v) (t : E.τ) (P : MvPolynomial ι ℤ) (hP : aeval w P = 0) :
    ∑ l, v t l * aeval x (pderiv l P) = 0 := by
  have key := hgen.w312409 (∑ l, rename Sum.inl (pderiv l P) * X (Sum.inr (t, l))) (by
    simp only [map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr]
    rw [← w936188, hP, map_zero])
  simp only [map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr] at key
  rw [← key]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem w659820 {s : ℕ} {E : w198150} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F]
    {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {w107538 : E.τ → Derivation ℚ E.K E.K} {x : ι → F} {v : E.τ → ι → F}
    (hgen : w597018 s E w a₀ T w107538 x v) (t : E.τ) : v t a₀ = 0 := by
  have key := hgen.w312409 (X (Sum.inr (t, a₀))) (by
    rw [aeval_X, Sum.elim_inr, hgen.one, Derivation.map_one_eq_zero])
  rwa [aeval_X, Sum.elim_inr] at key

private theorem w786394 {s : ℕ} {E : w198150} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F]
    {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {w107538 : E.τ → Derivation ℚ E.K E.K} {x : ι → F} {v : E.τ → ι → F}
    (hgen : w597018 s E w a₀ T w107538 x v) (t t' : E.τ) : v t (T t') = if t = t' then 1 else 0 := by
  have hy : w (T t') = E.y t' := congrFun hgen.free t'
  have hd := hgen.dual t t'
  rw [← hy] at hd
  by_cases h : t = t'
  · rw [if_pos h] at hd ⊢
    have key := hgen.w312409 (X (Sum.inr (t, T t')) - 1) (by
      rw [map_sub, aeval_X, Sum.elim_inr, map_one, hd, sub_self])
    rwa [map_sub, aeval_X, Sum.elim_inr, map_one, sub_eq_zero] at key
  · rw [if_neg h] at hd ⊢
    have key := hgen.w312409 (X (Sum.inr (t, T t'))) (by rw [aeval_X, Sum.elim_inr, hd])
    rwa [aeval_X, Sum.elim_inr] at key

private theorem w815034 {ι K : Type} [Field K] [CharZero K] {s : ℕ} {I : Ideal (MvPolynomial ι ℤ)}
    {f : Fin s → MvPolynomial ι ℤ} (w477261 : ∀ F ∈ I, ∃ a : ℕ, s ! ^ a • F ∈ Ideal.span (Set.range f))
    {w : ι → K} (w029106 : ∀ j, aeval w (f j) = 0) : ∀ P ∈ I, aeval w P = 0 := by
  have w441061 : Ideal.span (Set.range f) ≤ RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K) :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact RingHom.mem_ker.mpr (w029106 j))
  intro P hP
  obtain ⟨a, ha⟩ := w477261 P hP
  have h0 := RingHom.mem_ker.mp (w441061 ha)
  rw [map_nsmul, nsmul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.factorial_ne_zero s)))

public theorem w510170 : w001329 := by
  intro G hG hT s e g 𝒞 𝓗 E _ F _ _ w a₀ T w107538 x v E₀ f₀ hS w671154 hgen hx hD hW
  have w912555 : v074912.v047363 G := hT.1.1.2.2.2.2.2.2.2.2.1
  have w217862 : w440010 w x := by
    have h := w260890 Sum.inl hgen.w312409
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inl] at h
  have w713276 : ∀ p : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ, aeval x p ≠ 0 → aeval w p ≠ 0 := fun p hp h => hp (w217862 p h)
  obtain ⟨f, hf, w477261⟩ := hS.generated
  by_cases w029106 : ∃ j, aeval w (f j) ≠ 0
  · left
    obtain ⟨j, hj⟩ := w029106
    obtain ⟨H, w152520, w954584, w387121⟩ := w912555 E e (𝒞.θ ⊕ 𝒞.η) w (Sum.inl ∘ T) (f j) hgen.free
      (fun l => hgen.w002935.2.2 l) (w586498 w671154 (hf j).2) hj
    have hle : G e ≤ G^[9] e := by
      rw [Function.iterate_succ_apply]
      exact w401766 hG 8 (G e)
    exact ⟨H, w152520, w586498 hle w954584, w387121 F x w217862 (hx.1 _ (hf j).1)⟩
  · have hI := w815034 w477261 (w := w) (fun j => not_not.mp fun h => w029106 ⟨j, h⟩)
    refine Or.inr ⟨⟨hI, ?_⟩, w713276 _ hD, w713276 _ hW, fun t => ⟨fun P hP => w775957 hgen t P (hI P hP),
      w659820 hgen t, fun t' => w786394 hgen t t'⟩⟩
    obtain ⟨α, hα⟩ := hx.2
    exact ⟨α, (w713276 _ hα.ne_zero).isUnit⟩

end w439130.w611278.w960669.w946554

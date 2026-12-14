module
public import P.M38538
public import P.M45269

@[expose] public section

noncomputable section
namespace w387988.w430892.w146430
open MvPolynomial w939290

theorem w008508 (S : w192698) (w889387 : w353635) (w257914 : w766761)
    {O : ValuationSubring S.E}
    (w926297 : S.w966096 O) {p : ℕ} (hp : p.Prime) (w710571 : O.valuation (p : S.E) < 1) (R : v775962 S O)
    (hG₀ : R.G₀ = ⊤) (hunit : O.valuation (R.n : S.E) = 1) (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    (w794032 : w402338 O p I) (σ : S.E ≃ₐ[S.k] S.E) (Φ₀ : Polynomial ℤ)
    (w946323 : ∀ u : S.G.v294081 S.E, IsOfFinAddOrder u → S.v154270 O (Polynomial.aeval
        (S.v089970 σ) Φ₀ u) 0)
    {A : Set (S.G.v294081 S.E)} (w117268 : ∀ x ∈ A, S.v089970 σ x ∈ A) (w660186 : ∀ τ ∈ I, ∀ x ∈ A,
        S.v089970 τ x - x ∈ R.S₀)
    {x x' : S.G.v294081 S.E} (hx : x ∈ A) (hx' : x' ∈ A) (w537724 : IsOfFinAddOrder (x' - x)) :
    Polynomial.aeval (S.v089970 σ) ((R.n * p ^ w794032.toFinset.card) • Φ₀) (x' - x) ∈ R.S₀ := by
  obtain ⟨-, H₁, -, hH₁, -⟩ := w889387 S O w926297
  set y := Polynomial.aeval (S.v089970 σ) Φ₀ (x' - x) with hy
  have hyc : S.v154270 O y 0 := w946323 _ w537724
  have w500833 : IsOfFinAddOrder y := by
    obtain ⟨m, hm, w917482⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 w537724
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, hm, by rw [hy, ← map_nsmul, w917482, map_zero]⟩
  obtain ⟨a, ha⟩ := w278155.w807547 S hp w710571 (w257914 S O w926297).2 hH₁
      ((hH₁ y).2 hyc)
    w500833.addOrderOf_pos.ne' (addOrderOf_nsmul_eq_zero y)
  have w841855 : ∀ j : ℕ, ∀ t ∈ A, (S.v089970 σ ^ j) t ∈ A := by
    intro j
    induction j with
    | zero => intro t ht; simpa using ht
    | succ j ih => intro t ht; rw [pow_succ, Module.End.mul_apply]; exact ih _ (w117268 t ht)
  have w399197 : ∀ τ ∈ I, S.v089970 τ y - y ∈ R.S₀ := by
    intro τ hτ
    let M : AddSubgroup (S.G.v294081 S.E) :=
      R.S₀.comap (S.v089970 τ - 1 : Module.End ℤ (S.G.v294081 S.E)).toAddMonoidHom
    have w259243 : ∀ z, z ∈ M ↔ S.v089970 τ z - z ∈ R.S₀ := fun z => Iff.rfl
    have w967500 : ∀ i : ℕ, ((S.v089970 σ) ^ i) (x' - x) ∈ M := by
      intro i
      rw [w259243, map_sub, map_sub, show ∀ a b : S.G.v294081 S.E, S.v089970 τ a - S.v089970 τ b - (a - b) =
        (S.v089970 τ a - a) - (S.v089970 τ b - b) from fun a b => by abel]
      exact sub_mem (w660186 τ hτ _ (w841855 i _ hx')) (w660186 τ hτ _ (w841855 i _ hx))
    have w573381 : y ∈ M := by
      rw [hy, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
      exact M.sum_mem fun i _ => by rw [LinearMap.smul_apply]; exact M.zsmul_mem (w967500 i) _
    exact (w259243 _).1 w573381
  have h := w833515 R hunit p hp w710571 I hI w794032 y a (by rw [hG₀]; trivial)
    (w289150.w932668 R.tow289150 hyc) ha w399197
  rw [map_nsmul, LinearMap.smul_apply]
  exact h

end w387988.w430892.w146430

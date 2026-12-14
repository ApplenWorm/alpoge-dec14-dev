import P.M34125
import P.M95505
import P.M92032

noncomputable section

open MvPolynomial

namespace w439130.w772194.w739462

open w439130.w772194

theorem w617098 (hD : w030284) {k K κ ι : Type} [Field k] [Algebra k ℂ]
    [Field K] [Algebra k K]
    [Fintype κ] [Fintype ι] {n : ℕ} {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k}
    {Z : v748001 n}
    {c : ι → ℂ} {F : ι → Polynomial (MvPolynomial (Fin n) k)}
    {G : κ → Polynomial (MvPolynomial (Fin n) k)}
    {B : ℝ}
    (w418967 : ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B],
      IsReduced (TensorProduct k ℂ B))
    (w512847 : w744866 ξ t Δ Z) (hc : LinearIndependent k c)
    (hB : ∀ p ∈ Z.w715738, ‖∑ a, c a * w021680 (w379750 (F a)) p‖ ^ 2 ≤
      B * w142498 fun j => w021680 (w379750 (G j)) p)
    (O : ValuationSubring K) (hO : ∀ a : k, algebraMap k K a ∈ O) (a0 : ι)
    (w029106 : w492717 ξ t (F a0) ≠ 0)
    (hu : ∀ a, w492717 ξ t (F a) / w492717 ξ t (F a0) ∈ O)
    (hw : ∀ j, O.valuation (w492717 ξ t (G j) / w492717 ξ t (F a0)) < 1) : False := by
  classical
  set w085608 := w492717 ξ t (F a0) with w595623
  set u : ι → K := fun a => w492717 ξ t (F a) / w085608 with w657862
  set w : κ → K := fun j => w492717 ξ t (G j) / w085608 with w381514
  set w005195 : Fin n → K := fun i => if ξ i ∈ O then ξ i else (ξ i)⁻¹ with w431583
  set t' : K := if t ∈ O then t else t⁻¹ with w536805
  have w530441 : ∀ i, w005195 i ∈ O := fun i => by
    simp only [w431583]
    split_ifs with h
    exacts [h, (O.mem_or_inv_mem _).resolve_left h]
  have w150122 : t' ∈ O := by
    simp only [w536805]
    split_ifs with h
    exacts [h, (O.mem_or_inv_mem _).resolve_left h]
  set w083519 : Set K := Set.range u ∪ Set.range w ∪ Set.range w005195 ∪ {t'} with w480907
  set A : Subalgebra k K := Algebra.adjoin k w083519 with w948971
  have hgf : w083519.Finite :=
    (((Set.finite_range u).union (Set.finite_range w)).union (Set.finite_range w005195)).union
      (Set.finite_singleton t')
  have : Algebra.FiniteType k A := by
    rw [← Subalgebra.fg_iff_finiteType, w948971, ← hgf.coe_toFinset]
    exact Subalgebra.fg_adjoin_finset _
  have w287946 : ∀ x ∈ A, x ∈ O := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨a, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) | hx
      · exact hu a
      · exact (O.valuation_le_one_iff _).1 (hw j).le
      · exact w530441 i
      · rw [Set.mem_singleton_iff.1 hx]; exact w150122
    | algebraMap r => exact hO r
    | add x y _ _ hx hy => exact O.add_mem _ _ hx hy
    | mul x y _ _ hx hy => exact O.mul_mem _ _ hx hy
  have w598513 : ∀ a, u a ∈ A := fun a => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, rfl⟩)))
  have w056385 : ∀ j, w j ∈ A := fun j => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have w892859 : ∀ i, ξ i ∈ A ∨ (ξ i)⁻¹ ∈ A := fun i => by
    have : w005195 i ∈ A := Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    simp only [w431583] at this
    split_ifs at this
    exacts [Or.inl this, Or.inr this]
  have htA : t ∈ A ∨ t⁻¹ ∈ A := by
    have : t' ∈ A := Algebra.subset_adjoin (Or.inr rfl)
    simp only [w536805] at this
    split_ifs at this
    exacts [Or.inl this, Or.inr this]
  obtain ⟨h, w147219, w767044, hhx⟩ := w741993 A (w212318 w512847 A w892859 htA)
    (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, w085608, w085608⁻¹] : Fin n ⊕ Fin 4 → K)
  let ρ : A →+* O := (A.val.toRingHom).codRestrict O.toSubring (fun x => w287946 x x.2)
  let q : Ideal A := (IsLocalRing.maximalIdeal O).comap ρ
  have : q.IsPrime := Ideal.comap_isPrime _ _
  let φ : ι → A ⧸ q := fun a => Ideal.Quotient.mk q ⟨u a, w598513 a⟩
  have hu0 : (⟨u a0, w598513 a0⟩ : A) = 1 := Subtype.ext (show w085608 / w085608 = 1 from div_self w029106)
  have hφ : φ ≠ 0 := by
    intro h0
    have := congrFun h0 a0
    simp only [φ, hu0, map_one, Pi.zero_apply] at this
    exact one_ne_zero this
  obtain ⟨w965372, hzb⟩ := w997635 (w418967 (A ⧸ q)) hc hφ
  let z : A →ₐ[k] ℂ := w965372.comp (Ideal.Quotient.mkₐ k q)
  have hzw : ∀ j, z ⟨w j, w056385 j⟩ = 0 := by
    intro j
    have : (⟨w j, w056385 j⟩ : A) ∈ q := by
      change ρ _ ∈ IsLocalRing.maximalIdeal O
      rw [ValuationSubring.valuation_lt_one_iff]
      exact hw j
    simp [z, Ideal.Quotient.eq_zero_iff_mem.2 this]
  obtain ⟨ε, hε, w567088⟩ := w683829 (κ := κ) c (fun a => z ⟨u a, w598513 a⟩) B hzb
  have w613789 : (⟨h, w147219⟩ : A) ≠ 0 := fun h0 => w767044 (congrArg Subtype.val h0)
  obtain ⟨z', w438308, hz'⟩ := hD k A (ι ⊕ κ) ⟨h, w147219⟩
    (Sum.elim (fun a => (⟨u a, w598513 a⟩ : A)) (fun j => (⟨w j, w056385 j⟩ : A))) z w613789 ε hε
  obtain ⟨R, w180920, w963894, hR, w447218⟩ := v230108 A ⟨h, w147219⟩ w613789 z' w438308
  have hxR : ∀ e, (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, w085608, w085608⁻¹] : Fin n ⊕ Fin 4 → K) e ∈ R :=
    fun e => hR _ (hhx e)
  have w448493 : ∀ i, ξ i ∈ R := fun i => hxR (Sum.inl i)
  have w733085 : t ∈ R := hxR (Sum.inr 0)
  have w844863 : (aeval ξ Δ)⁻¹ ∈ R := hxR (Sum.inr 1)
  have w174682 : w085608 ∈ R := hxR (Sum.inr 2)
  have w027476 : w085608⁻¹ ∈ R := hxR (Sum.inr 3)
  obtain ⟨p, hp, hpS⟩ := v950857 w512847 R w448493 w733085 w844863 w963894
  set w492572 := w963894 ⟨w085608, w174682⟩ with w285343
  have w547309 : w492572 ≠ 0 := by
    intro h0
    have h1 : (⟨w085608, w174682⟩ * ⟨w085608⁻¹, w027476⟩ : R) = 1 := Subtype.ext (mul_inv_cancel₀ w029106)
    have := congrArg w963894 h1
    rw [map_mul, ← w285343, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have w107972 : ∀ (S : Polynomial (MvPolynomial (Fin n) k))
      (x : K) (hx : x ∈ A), w492717 ξ t S = x * w085608 →
      w021680 (w379750 S) p = z' ⟨x, hx⟩ * w492572 := by
    intro S x hx hS
    rw [← w426176, hpS, ← w447218, w285343, ← map_mul]
    congr 1
    apply Subtype.ext
    simp [w940518, hS]
  have hFa : ∀ a, w021680 (w379750 (F a)) p = z' ⟨u a, w598513 a⟩ * w492572 := fun a =>
    w107972 _ _ _ (by simp [w657862, div_mul_cancel₀ _ w029106])
  have w462811 : ∀ j, w021680 (w379750 (G j)) p = z' ⟨w j, w056385 j⟩ * w492572 := fun j =>
    w107972 _ _ _ (by simp [w381514, div_mul_cancel₀ _ w029106])
  have hbound := hB p hp
  simp only [hFa, w462811] at hbound
  have hsum : ∑ a, c a * (z' ⟨u a, w598513 a⟩ * w492572) = (∑ a, c a * z' ⟨u a, w598513 a⟩) * w492572 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have w654061 : (w142498 fun j => z' ⟨w j, w056385 j⟩ * w492572) = (w142498 fun j => z' ⟨w j, w056385 j⟩) * ‖w492572‖ ^ 2 := by
    unfold w142498
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [norm_mul, mul_pow]
  rw [hsum, w654061, norm_mul, mul_pow] at hbound
  have hlt := w567088 (fun a => z' ⟨u a, w598513 a⟩) (fun j => z' ⟨w j, w056385 j⟩)
    (fun a => by simpa using hz' (Sum.inl a)) (fun j => by simpa [hzw] using hz' (Sum.inr j))
  have hW : 0 < ‖w492572‖ ^ 2 := by positivity
  nlinarith

end w439130.w772194.w739462

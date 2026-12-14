module
public import P.M09459
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section
namespace w439130.V.v817492.w187995
open NumberField Module MvPolynomial
open scoped Pointwise
open NumberField Module

theorem w107371 {K : Type} [NormedField K] {n : ℕ} (x : K) (a : Fin n → K)
    (h : x ^ n + ∑ k, a k * x ^ (k : ℕ) = 0) : ‖x‖ ≤ 1 + ∑ k, ‖a k‖ := by
  have hs : 0 ≤ ∑ k, ‖a k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hx : ‖x‖ ≤ 1
  · linarith
  push Not at hx
  cases n with
  | zero => simp at h
  | succ n =>
    have hxn : ‖x‖ ^ n * ‖x‖ ≤ ‖x‖ ^ n * ∑ k, ‖a k‖ := by
      have e : x ^ (n + 1) = -∑ k, a k * x ^ (k : ℕ) := eq_neg_of_add_eq_zero_left h
      rw [← pow_succ, ← norm_pow, e, norm_neg, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx.le (Nat.lt_succ_iff.mp k.2)) (norm_nonneg _)
    have := le_of_mul_le_mul_left hxn (pow_pos (by linarith) n)
    linarith

theorem w802934 {E : Type} [Field E] {n : ℕ} (x : E) (e : Fin n → E) (he : ∀ k, IsIntegral ℤ (e k))
    (h : x ^ n + ∑ k, e k * x ^ (k : ℕ) = 0) : IsIntegral ℤ x := by
  let A := integralClosure ℤ E
  let f : Fin n → A := fun k => ⟨e k, he k⟩
  have hm : (Polynomial.X ^ n + ∑ k, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).Monic :=
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt f)
  refine isIntegral_trans (R := ℤ) (A := A) x ⟨_, hm, ?_⟩
  simpa [Polynomial.eval₂_finsetSum, f] using h

theorem w320515 {E : Type} [Field E] [NumberField E] {x : E} (hx : IsIntegral ℤ x) :
    ∃ m : ℤ, (m : ℚ) = Algebra.trace ℚ E x := by
  obtain ⟨m, hm⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1
    (Algebra.isIntegral_trace (R := ℤ) (L := ℚ) (F := E) hx)
  exact ⟨m, by simpa using hm⟩

theorem w637302 {E : Type} [Field E] [NumberField E] (x : E) :
    |((Algebra.trace ℚ E x : ℚ) : ℝ)| ≤ ∑ τ : E →ₐ[ℚ] ℂ, ‖τ x‖ := by
  have h := trace_eq_sum_embeddings ℂ (K := ℚ) (L := E) (x := x)
  have e : |((Algebra.trace ℚ E x : ℚ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.trace ℚ E x)‖ := by
    rw [eq_ratCast, Complex.norm_ratCast]
  rw [e, h]
  exact norm_sum_le _ _

theorem w352922 {E : Type} [Field E] [NumberField E] (x : E) (φ : E →+* ℂ) :
    ‖φ x‖ ≤ Height.mulHeight₁ x := by
  classical
  rw [NumberField.mulHeight₁_eq, ← InfinitePlace.apply]
  have hinf : ∀ v : InfinitePlace E, 1 ≤ max (v x) 1 ^ v.mult := fun v => one_le_pow₀ (le_max_right _ _)
  have w728137 : 1 ≤ ∏ v : InfinitePlace E, max (v x) 1 ^ v.mult := Finset.one_le_prod₀ fun v _ => hinf v
  have hfin : 1 ≤ ∏ᶠ v : FinitePlace E, max (v x) 1 := one_le_finprod fun v => le_max_right _ _
  have hw : max (InfinitePlace.mk φ x) 1 ^ (InfinitePlace.mk φ).mult ≤
      ∏ v : InfinitePlace E, max (v x) 1 ^ v.mult := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (InfinitePlace.mk φ))]
    exact le_mul_of_one_le_right (zero_le_one.trans (hinf _)) (Finset.one_le_prod₀ fun v _ => hinf v)
  calc InfinitePlace.mk φ x ≤ max (InfinitePlace.mk φ x) 1 := le_max_left _ _
    _ ≤ max (InfinitePlace.mk φ x) 1 ^ (InfinitePlace.mk φ).mult :=
        le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_ne_zero
    _ ≤ ∏ v : InfinitePlace E, max (v x) 1 ^ v.mult := hw
    _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans w728137) hfin

theorem w477088 {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : padicNorm p x ≤ 1) : padicNorm p (x.den : ℤ) = 1 := by
  rw [padicNorm.int_eq_one_iff]
  intro hd
  have hnum : ¬ (p : ℤ) ∣ x.num := fun hn => by
    have := Nat.Coprime.coprime_dvd_left (Int.natCast_dvd_natCast.mp (by simpa using hd)) x.reduced.symm
    exact (Nat.Prime.one_lt (Fact.out : p.Prime)).ne' (Nat.Coprime.eq_one_of_dvd this
      (Int.natCast_dvd.mp hn))
  have e : padicNorm p x * padicNorm p (x.den : ℤ) = padicNorm p (x.num : ℤ) := by
    rw [← padicNorm.mul]; push_cast; rw [Rat.mul_den_eq_num]
  rw [(padicNorm.int_eq_one_iff _).2 hnum] at e
  have hlt := (padicNorm.int_lt_one_iff (p := p) _).2 hd
  have h0 : 0 ≤ padicNorm p x := padicNorm.nonneg _
  nlinarith [padicNorm.nonneg (p := p) (x.den : ℤ)]

open NumberField Module

theorem w782496 {K E : Type} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    (M : Submodule K E) (h1 : (1 : E) ∈ M) : ∃ j ≤ finrank K E, M ^ (j + 1) = M ^ j := by
  by_contra w713276
  push Not at w713276
  have hle : ∀ j, M ^ j ≤ M ^ (j + 1) := fun j => by
    rw [pow_succ]
    conv_lhs => rw [← mul_one (M ^ j)]
    exact Submodule.mul_le.2 fun a ha b hb => Submodule.mul_mem_mul ha (Submodule.one_le.2 h1 hb)
  have key : ∀ j ≤ finrank K E, j + 1 ≤ finrank K ↥(M ^ j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [pow_zero, Nat.zero_add, Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
      intro h0
      have : (1 : E) ∈ (1 : Submodule K E) := Submodule.one_le.1 le_rfl
      rw [h0, Submodule.mem_bot] at this
      exact one_ne_zero this
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have hlt : M ^ j < M ^ (j + 1) := lt_of_le_of_ne (hle j) (w713276 j (by omega)).symm
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  have := key _ le_rfl
  have := Submodule.finrank_le (M ^ finrank K E)
  omega

theorem w189020 {K E : Type} [Field K] [Field E] [Algebra K E] {M F : Submodule K E} (h : F * M ≤ F) (i : ℕ) :
    F * M ^ i ≤ F := by
  induction i with
  | zero => rw [pow_zero, mul_one]
  | succ i ih =>
    rw [pow_succ, ← mul_assoc]
    exact (Submodule.mul_le.2 fun a ha b hb => Submodule.mul_mem_mul (ih ha) hb).trans h

theorem w722458 {E : Type} [Field E] [NumberField E] (F : Submodule ℚ E) (w421579 : Set E)
    (hF : Submodule.span ℚ w421579 = F) (hinv : ∀ x ∈ F, x⁻¹ ∈ F) :
    ∃ (ι : Type) (_ : Fintype ι) (ω : ι → E) (β : ι → E), (∀ i, ω i ∈ w421579) ∧
      ∀ x ∈ F, x = ∑ i, algebraMap ℚ E (Algebra.trace ℚ E (ω i * x)) * β i := by
  classical
  obtain ⟨t, htS, w477261, hli⟩ := exists_linearIndependent ℚ w421579
  have hfin : t.Finite := LinearIndependent.setFinite hli
  have : Fintype t := hfin.fintype
  let Φ : F →ₗ[ℚ] (t → ℚ) :=
    { toFun := fun x i => Algebra.trace ℚ E (i * x)
      map_add' := fun x y => by funext i; simp [mul_add]
      map_smul' := fun a x => by
        funext i
        simp only [SetLike.val_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_smul_comm, map_smul, smul_eq_mul] }
  have w307406 : ∀ x : F, Φ x = 0 → ∀ f ∈ F, Algebra.trace ℚ E (f * x) = 0 := by
    intro x hx f hf
    rw [← hF, ← w477261] at hf
    induction hf using Submodule.span_induction with
    | mem f hf => exact congrFun hx ⟨f, hf⟩
    | zero => simp
    | add f g _ _ hf hg => rw [add_mul, map_add, hf, hg, add_zero]
    | smul a f _ hf => rw [smul_mul_assoc, map_smul, hf, smul_zero]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    have w961844 : (x : E) ≠ 0 := fun h => hx0 (Subtype.ext h)
    have := w307406 x hx _ (hinv x x.2)
    rw [inv_mul_cancel₀ w961844, ← map_one (algebraMap ℚ E), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one,
      Nat.cast_eq_zero] at this
    exact finrank_pos.ne' this
  have hdim : finrank ℚ F = finrank ℚ (t → ℚ) := by
    rw [Module.finrank_fintype_fun_eq_card, ← hF, ← w477261]
    have := finrank_span_eq_card (R := ℚ) (b := ((↑) : t → E)) hli
    rwa [Subtype.range_coe] at this
  let e := Φ.linearEquivOfInjective hinj hdim
  refine ⟨↥t, inferInstance, fun i : t => (i : E), fun i : t => (e.symm (Pi.single i 1) : E), fun i => htS i.2, fun x hx => ?_⟩
  have key : e (∑ i : t, Algebra.trace ℚ E ((i : E) * x) • e.symm (Pi.single i 1)) = e ⟨x, hx⟩ := by
    rw [map_sum]
    funext j
    simp only [map_smul, LinearEquiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [LinearMap.linearEquivOfInjective_apply]
    rfl
  have h2 : ((∑ i : t, Algebra.trace ℚ E ((i : E) * x) • e.symm (Pi.single i 1) : F) : E) = x :=
    congrArg Subtype.val (e.injective key)
  conv_lhs => rw [← h2]
  simp [Algebra.smul_def]

open Module

theorem w196189 {K ι κ τ σ' : Type} [Field K] [Fintype σ'] [Fintype κ] [Fintype τ] {m : ℕ}
    (A : Matrix κ σ' K) (T : Matrix τ σ' K) (U : ι → κ → K) (z : Fin m → κ → K)
    (hz : ∀ b, z b ∈ Submodule.span K (Set.range U))
    (w477261 : ∀ v : σ' → K, ∃ (y : τ → K) (y' : Fin m → K), v = Matrix.vecMul (∑ b, y' b • z b) A + Matrix.vecMul y T) :
    ∃ e : Fin (Fintype.card σ') → Option ι, ∀ v : σ' → K, ∃ (y : τ → K) (y' : Fin (Fintype.card σ') → K),
      v = Matrix.vecMul (∑ b, y' b • (e b).elim 0 U) A + Matrix.vecMul y T := by
  classical
  let w427552 : (κ → K) →ₗ[K] (σ' → K) := Matrix.vecMulLinear A
  let R := LinearMap.range (Matrix.vecMulLinear T)
  let π := R.mkQ
  have w651083 : ∀ y, π (Matrix.vecMul y T) = 0 := fun y =>
    (Submodule.Quotient.mk_eq_zero R).2 ⟨y, rfl⟩
  let X : Set ((σ' → K) ⧸ R) := Set.range fun i => π (w427552 (U i))
  have hX : Submodule.span K X = ⊤ := by
    rw [eq_top_iff]
    rintro w -
    obtain ⟨v, rfl⟩ := R.mkQ_surjective w
    obtain ⟨y, y', w573381⟩ := w477261 v
    have hmem : ∑ b, y' b • z b ∈ Submodule.span K (Set.range U) :=
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hz b)
    have e1 : R.mkQ v = (π ∘ₗ w427552) (∑ b, y' b • z b) := by
      rw [w573381, map_add, w651083, add_zero]
      rfl
    rw [e1]
    have := Submodule.mem_map_of_mem (f := π ∘ₗ w427552) hmem
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
  obtain ⟨t, htX, w487726, hli⟩ := exists_linearIndependent K X
  have hfin : t.Finite := LinearIndependent.setFinite hli
  have : Fintype t := hfin.fintype
  have hcard : Fintype.card t ≤ Fintype.card σ' := by
    have h1 : Fintype.card t ≤ finrank K ((σ' → K) ⧸ R) := by convert hli.fintype_card_le_finrank
    have h2 := Submodule.finrank_quotient_le R
    rw [Module.finrank_fintype_fun_eq_card] at h2
    omega
  have w816570 : ∀ x : t, ∃ i, π (w427552 (U i)) = x := fun x => htX x.2
  let e : Fin (Fintype.card σ') → Option ι := fun b =>
    if h : b.val < Fintype.card t then some (Classical.choose (w816570 ((Fintype.equivFin t).symm ⟨b, h⟩))) else none
  refine ⟨e, fun v => ?_⟩
  let g : Fin (Fintype.card σ') → (σ' → K) ⧸ R := fun b => π (w427552 ((e b).elim 0 U))
  have hg : Submodule.span K (Set.range g) = ⊤ := by
    rw [eq_top_iff, ← hX, ← w487726]
    refine Submodule.span_le.2 fun x hx => Submodule.subset_span ?_
    let k := Fintype.equivFin t ⟨x, hx⟩
    refine ⟨⟨k, lt_of_lt_of_le k.2 hcard⟩, ?_⟩
    have hk : (k : ℕ) < Fintype.card t := k.2
    simp only [g, e, hk, ↓reduceDIte, Option.elim_some]
    rw [Classical.choose_spec (w816570 _)]
    simp [k]
  have w573381 : R.mkQ v ∈ Submodule.span K (Set.range g) := hg ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 w573381
  have hc' : π (v - w427552 (∑ b, c b • (e b).elim 0 U)) = 0 := by
    rw [map_sub, ← hc]
    simp [g, map_sum, map_smul]
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero R).1 hc'
  refine ⟨y, c, ?_⟩
  have hy' : Matrix.vecMul y T = v - Matrix.vecMul (∑ b, c b • (e b).elim 0 U) A := hy
  rw [hy']
  abel

open MvPolynomial

theorem w797177 {E ι : Type} [CommRing E] [Fintype ι] {n : ℕ} (P : MvPolynomial ι E)
    (hP : P.totalDegree ≤ n) : P.support.card ≤ (n + 1) ^ Fintype.card ι := by
  classical
  have hle : ∀ α ∈ P.support, ∀ i, α i < n + 1 := fun α hα i =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf i hα).trans ((degreeOf_le_totalDegree P i).trans hP))
  calc P.support.card ≤ (Finset.univ : Finset (ι → Fin (n + 1))).card :=
        Finset.card_le_card_of_injOn (fun α i => ⟨min (α i) n, Nat.lt_succ_of_le (min_le_right _ _)⟩)
          (fun _ _ => Finset.mem_univ _) (fun α hα β hβ h => by
            ext i
            have := congrArg Fin.val (congrFun h i)
            simp only at this
            rwa [min_eq_left (Nat.le_of_lt_succ (hle α hα i)), min_eq_left (Nat.le_of_lt_succ (hle β hβ i))] at this)
    _ = (n + 1) ^ Fintype.card ι := by simp

theorem w694409 {E ι : Type} [Field E] [CharZero E] [Fintype ι] {n : ℕ} (P : MvPolynomial ι E) (hP : P.totalDegree ≤ n)
    (y : Set E) (hy : ∀ α, P.coeff α ∈ insert 0 y) (τ : E →+* ℂ) {R : ℝ} (w221876 : 0 ≤ R) (hR : ∀ x ∈ y, ‖τ x‖ ≤ R)
    (ρ : ι → ℚ) (hρ : ∀ i, |(ρ i : ℝ)| ≤ 1) :
    ‖τ (aeval (fun i => algebraMap ℚ E (ρ i)) P)‖ ≤ (n + 1) ^ Fintype.card ι * R := by
  classical
  rw [aeval_def, eval₂_eq', Algebra.algebraMap_self, map_sum]
  calc ‖∑ α ∈ P.support, τ (RingHom.id E (P.coeff α) * ∏ i, algebraMap ℚ E (ρ i) ^ α i)‖
      ≤ ∑ α ∈ P.support, R := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        rw [map_mul, map_prod, norm_mul, norm_prod]
        have hc : ‖τ (P.coeff α)‖ ≤ R := by
          rcases hy α with h | h
          · rw [h, map_zero, norm_zero]; exact w221876
          · exact hR _ h
        have hp : ∏ i, ‖τ (algebraMap ℚ E (ρ i) ^ α i)‖ ≤ 1 := by
          refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
          rw [map_pow, norm_pow, eq_ratCast, map_ratCast, Complex.norm_ratCast]
          exact pow_le_one₀ (abs_nonneg _) (hρ i)
        calc ‖τ (RingHom.id E (P.coeff α))‖ * ∏ i, ‖τ (algebraMap ℚ E (ρ i) ^ α i)‖ ≤ R * 1 :=
              mul_le_mul hc hp (Finset.prod_nonneg fun _ _ => norm_nonneg _) w221876
          _ = R := mul_one R
    _ = P.support.card * R := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n + 1) ^ Fintype.card ι * R := by
        refine mul_le_mul_of_nonneg_right ?_ w221876
        exact_mod_cast w797177 P hP

theorem w660523 {E ι : Type} [Field E] [CharZero E] [Fintype ι] {n : ℕ} (P : MvPolynomial ι E) (hP : P.totalDegree ≤ n)
    (y : Set E) (hy : ∀ α, P.coeff α ∈ insert 0 y) (D : ℕ) (hD : ∀ x ∈ y, IsIntegral ℤ ((D : E) * x)) (ρ : ι → ℚ) :
    IsIntegral ℤ (((∏ i, (ρ i).den : ℕ) : E) ^ n * D * aeval (fun i => algebraMap ℚ E (ρ i)) P) := by
  classical
  rw [aeval_def, eval₂_eq', Algebra.algebraMap_self, Finset.mul_sum]
  refine IsIntegral.sum _ fun α hα => ?_
  have w470264 : ∀ i, α i ≤ n := fun i => (monomial_le_degreeOf i hα).trans ((degreeOf_le_totalDegree P i).trans hP)
  have hq : ((∏ i, (ρ i).den : ℕ) : ℚ) ^ n * ∏ i, ρ i ^ α i =
      ((∏ i, ((ρ i).den : ℤ) ^ (n - α i) * (ρ i).num ^ α i : ℤ) : ℚ) := by
    push_cast
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Rat.mul_den_eq_num, mul_pow, show ((ρ i).den : ℚ) ^ n = ((ρ i).den : ℚ) ^ (n - α i) * ((ρ i).den : ℚ) ^ α i by
      rw [← pow_add, Nat.sub_add_cancel (w470264 i)]]
    ring
  have hint : IsIntegral ℤ (((∏ i, (ρ i).den : ℕ) : E) ^ n * ∏ i, algebraMap ℚ E (ρ i) ^ α i) := by
    have := congrArg (algebraMap ℚ E) hq
    simp only [map_mul, map_pow, map_prod, map_natCast, map_intCast] at this
    rw [this, ← eq_intCast (algebraMap ℤ E)]
    exact isIntegral_algebraMap
  have hc : IsIntegral ℤ ((D : E) * P.coeff α) := by
    rcases hy α with h | h
    · rw [h, mul_zero]; exact isIntegral_zero
    · exact hD _ h
  convert hint.mul hc using 1
  simp only [RingHom.id_apply]
  ring


theorem w972245 {E : Type} [Field E] [NumberField E] (Y : Set E) (D : ℕ) {R : ℝ} (hR : 1 ≤ R)
    (hY : ∀ x ∈ Y, (∀ τ : E →+* ℂ, ‖τ x‖ ≤ R) ∧ IsIntegral ℤ ((D : E) * x)) (j : ℕ) :
    ∀ w ∈ (insert 1 Y) ^ j, (∀ τ : E →+* ℂ, ‖τ w‖ ≤ R ^ j) ∧ IsIntegral ℤ ((D : E) ^ j * w) := by
  induction j with
  | zero =>
    intro w hw
    rw [pow_zero, Set.mem_one] at hw
    subst hw
    simp only [map_one, norm_one, pow_zero, le_refl, implies_true, mul_one, true_and]
    exact isIntegral_one
  | succ j ih =>
    intro w hw
    rw [pow_succ, Set.mem_mul] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := hw
    obtain ⟨w350689, w158765⟩ := ih a ha
    have hb' : (∀ τ : E →+* ℂ, ‖τ b‖ ≤ R) ∧ IsIntegral ℤ ((D : E) * b) := by
      rcases hb with rfl | hb
      · refine ⟨fun τ => by simpa using hR, ?_⟩
        have : IsIntegral ℤ (algebraMap ℤ E (D : ℤ)) := isIntegral_algebraMap
        simpa using this
      · exact hY b hb
    refine ⟨fun τ => ?_, ?_⟩
    · rw [map_mul, norm_mul, pow_succ]
      exact mul_le_mul (w350689 τ) (hb'.1 τ) (norm_nonneg _) (pow_nonneg (by linarith) _)
    · convert w158765.mul hb'.2 using 1
      ring

theorem w604432 {E κ : Type} [Field E] [NumberField E] [Fintype κ] (ω : E) (x : κ → E) (a : κ → ℚ) :
    Algebra.trace ℚ E (ω * ∑ k, x k * algebraMap ℚ E (a k)) = ∑ k, Algebra.trace ℚ E (ω * x k) * a k := by
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show ω * (x k * algebraMap ℚ E (a k)) = a k • (ω * x k) by rw [Algebra.smul_def]; ring, map_smul,
    smul_eq_mul, mul_comm]

theorem w718361 {E : Type} [Field E] [NumberField E] (m : ℕ) (x : E) :
    Algebra.trace ℚ E ((m : E) * x) = m * Algebra.trace ℚ E x := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

end w439130.V.v817492.w187995

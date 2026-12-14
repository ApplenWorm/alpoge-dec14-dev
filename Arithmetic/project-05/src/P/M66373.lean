import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.TotallySplit
import P.M58405

namespace w277889

open MvPolynomial

theorem w142117 {A R : Type} [CommRing A] [IsDomain A] [CharZero A] [CommRing R]
    [IsDomain R]
    [Algebra A R] (inj : Function.Injective (algebraMap A R)) {x : R} {P : Polynomial A}
      (hP : P ≠ 0)
    (hx : Polynomial.aeval x P = 0) :
    ∃ (Q : Polynomial A) (D : A), Q.natDegree ≤ P.natDegree ∧ Polynomial.aeval x Q = 0 ∧ D ≠ 0 ∧
      Polynomial.aeval x Q.derivative ∣ algebraMap A R D := by
  classical
  have ex : ∃ n, ∃ Q : Polynomial A, Q ≠ 0 ∧ Polynomial.aeval x Q = 0 ∧ Q.natDegree = n :=
    ⟨_, P, hP, hx, rfl⟩
  obtain ⟨Q, hQ, hQx, hn⟩ := Nat.find_spec ex
  have least : ∀ S : Polynomial A, S ≠ 0 → Polynomial.aeval x S = 0 → Q.natDegree ≤ S.natDegree :=
    fun S h1 h2 => hn ▸ Nat.find_min' ex ⟨S, h1, h2, rfl⟩
  have pos : Q.natDegree ≠ 0 := by
    intro h
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at hQx hQ
    rw [Polynomial.aeval_C] at hQx
    exact hQ (by rw [inj (hQx.trans (map_zero _).symm), map_zero])
  have ne : Polynomial.aeval x Q.derivative ≠ 0 := fun h =>
    absurd (least _ (fun h0 => pos (Polynomial.derivative_eq_zero.1 h0)) h)
      (not_le.2 (Polynomial.natDegree_derivative_lt pos))
  have w846424 : IsAlgebraic A x := ⟨P, hP, hx⟩
  have alg : ∀ S : Polynomial A, IsAlgebraic A (Polynomial.aeval x S) := by
    intro S
    induction S using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      exact (isAlgebraic_algebraMap a).mul (w846424.pow n)
  obtain ⟨D, hD, hdvd⟩ := (alg _).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ne)
  exact ⟨Q, D, least P hP hx, hQx, hD, hdvd⟩

theorem w224059 {ι τ : Type} [Fintype ι] (w : (ι → ℂ) →ₗ[ℂ] (τ → ℂ)) :
    ∃ ψ : MvPolynomial τ ℂ →+* MvPolynomial ι ℂ, ∀ p, (eval p).comp ψ = eval (w p) := by
  classical
  refine ⟨eval₂Hom C fun t => ∑ i, X i * C (w (fun j => if i = j then 1 else 0) t), fun p => ?_⟩
  refine MvPolynomial.ringHom_ext (fun a => by simp) fun t => ?_
  rw [LinearMap.pi_apply_eq_sum_univ w p]
  simp

theorem w648147 {ι τ : Type} [Fintype ι] [Fintype τ] {T : Set (ι → ℂ)} (w : (ι →
    ℂ) →ₗ[ℂ] (τ → ℂ)) {r : ℕ}
    (prime : ∀ G H : MvPolynomial ι ℂ, (∀ p ∈ T, eval p (G * H) = 0) →
      (∀ p ∈ T, eval p G = 0) ∨ ∀ p ∈ T, eval p H = 0)
    (free : ∀ q : MvPolynomial τ ℂ, (∀ p ∈ T, eval (w p) q = 0) → q = 0)
    (dep : ∀ L : (ι → ℂ) →ₗ[ℂ] (Option τ → ℂ), ∃ P : MvPolynomial (Option τ) ℂ, P ≠ 0 ∧
      P.IsHomogeneous r ∧
      ∀ p ∈ T, eval (L p) P = 0) {f : ι} (hf : ∃ p ∈ T, p f ≠ 0) :
    ∃ (D : MvPolynomial τ ℂ) (P : ι → Polynomial (MvPolynomial τ ℂ)), D ≠ 0 ∧
      (∀ i, (P i).natDegree ≤ r) ∧
      (∀ p ∈ T, ∀ i, (P i).eval₂ (eval (w p)) (p i) = 0) ∧ ∀ p ∈ closure T, eval (w p) D ≠ 0 →
        p f ≠ 0 ∧ ∀ i, (P i).derivative.eval₂ (eval (w p)) (p i) ≠ 0 := by
  classical
  obtain ⟨ψ, hψ⟩ := w224059 w
  have hψ' : ∀ p q, eval p (ψ q) = eval (w p) q := fun p q => by rw [← hψ p]; rfl
  have w000881 : ∀ p i (Q : Polynomial (MvPolynomial τ ℂ)),
      eval p (Q.eval₂ ψ (X i)) = Q.eval₂ (eval (w p)) (p i) := fun p i Q => by
    rw [Polynomial.hom_eval₂, hψ, eval_X]
  let I : Ideal (MvPolynomial ι ℂ) := RingHom.ker (RingHom.pi fun p : T => eval p.1)
  have mem : ∀ G, G ∈ I ↔ ∀ p ∈ T, eval p G = 0 := fun G => by
    simp [I, RingHom.mem_ker, funext_iff]
  obtain ⟨p₀, hp₀, hf₀⟩ := hf
  have : I.IsPrime := ⟨fun h => by simpa using (mem 1).1 (h ▸ Submodule.mem_top) p₀ hp₀,
    fun {G H} h => by rw [mem, mem]; exact prime G H ((mem _).1 h)⟩
  let : Algebra (MvPolynomial τ ℂ) (MvPolynomial ι ℂ ⧸ I) :=
    ((Ideal.Quotient.mk I).comp ψ).toAlgebra
  have w789970 : ∀ q, algebraMap (MvPolynomial τ ℂ) (MvPolynomial ι ℂ ⧸ I) q = Ideal.Quotient.mk I
    (ψ q) :=
    fun _ => rfl
  have inj : Function.Injective (algebraMap (MvPolynomial τ ℂ) (MvPolynomial ι ℂ ⧸ I)) := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    rw [w789970, Ideal.Quotient.eq_zero_iff_mem, mem] at hq
    exact free q fun p hp => by rw [← hψ', hq p hp]
  have hae : ∀ i (Q : Polynomial (MvPolynomial τ ℂ)),
      Polynomial.aeval (Ideal.Quotient.mk I (X i)) Q = Ideal.Quotient.mk I (Q.eval₂ ψ (X i)) :=
        fun i Q => by
    rw [Polynomial.hom_eval₂]; rfl
  have pass : ∀ G q, Ideal.Quotient.mk I G ∣ algebraMap (MvPolynomial τ ℂ)
    (MvPolynomial ι ℂ ⧸ I) q →
      ∀ p ∈ closure T, eval (w p) q ≠ 0 → eval p G ≠ 0 := by
    rintro G q ⟨H, hH⟩ p hp hq hG
    obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective H
    rw [w789970, ← map_mul, Ideal.Quotient.eq, mem] at hH
    have h : closure T ⊆ {p | eval p (ψ q - G * H) = 0} :=
      closure_minimal hH (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const)
    have h' : eval p (ψ q - G * H) = 0 := h hp
    rw [map_sub, map_mul, hG, zero_mul, sub_zero, hψ'] at h'
    exact hq h'
  have rel : ∀ i, ∃ P : Polynomial (MvPolynomial τ ℂ), P ≠ 0 ∧ P.natDegree ≤ r ∧
      Polynomial.aeval (Ideal.Quotient.mk I (X i)) P = 0 := by
    intro i
    obtain ⟨P, hP, hr, hz⟩ := dep (LinearMap.pi fun o : Option τ =>
      o.elim (LinearMap.proj i) fun t => (LinearMap.proj t).comp w)
    refine ⟨optionEquivLeft ℂ τ P, by simpa using hP, ?_, ?_⟩
    · rw [natDegree_optionEquivLeft]
      exact (degreeOf_le_totalDegree _ _).trans hr.totalDegree_le
    · rw [hae, Ideal.Quotient.eq_zero_iff_mem, mem]
      intro p hp
      rw [w000881, ← Polynomial.eval_map, ← optionEquivLeft_elim_eval, ← hz p hp]
      congr 2
      funext o
      cases o <;> rfl
  choose P₀ hP₀ hr₀ hz₀ using rel
  choose P D w795580 hz hD hdvd using fun i => w142117 inj (hP₀ i) (hz₀ i)
  have w636690 : Ideal.Quotient.mk I (X f) ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, mem]
    exact fun h => hf₀ (by simpa using h p₀ hp₀)
  obtain ⟨E, hE, w426862⟩ := IsAlgebraic.exists_nonzero_dvd ⟨P₀ f, hP₀ f, hz₀ f⟩
    (mem_nonZeroDivisors_of_ne_zero w636690)
  refine ⟨E * ∏ i, D i, P, mul_ne_zero hE (Finset.prod_ne_zero_iff.2 fun i _ => hD i),
    fun i => (w795580 i).trans (hr₀ i), fun p hp i => ?_, fun p hp h => ?_⟩
  · have h := hz i
    rw [hae, Ideal.Quotient.eq_zero_iff_mem, mem] at h
    rw [← w000881, h p hp]
  · rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at h
    refine ⟨by simpa using pass _ _ w426862 p hp h.1, fun i => ?_⟩
    rw [← w000881]
    exact pass _ _ (hae i _ ▸ hdvd i) p hp (h.2 i (Finset.mem_univ i))

end w277889

namespace w277889

open MvPolynomial Module

theorem w310208 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {r : ℕ}
    (h : P.IsHomogeneous r)
    (c : ℂ) (x : σ → ℂ) : eval (c • x) P = c ^ r * eval x P := by
  simp only [eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d m => ?_
  have : ∑ i, d i = r := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h (mem_support_iff.1 m)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, this]
  ring

theorem w126808 {α β : Type} [Fintype α] [Fintype β] (π : (α → ℂ) →ₗ[ℂ] (β →
    ℂ)) {V : Set (α → ℂ)}
    (hV : IsClosed V) (hs : ∀ (c : ℂ), ∀ x ∈ V, c • x ∈ V) (hk : ∀ x ∈ V, π x = 0 → x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ V, ‖x‖ ≤ C * ‖π x‖ := by
  obtain ⟨c, c0, hc⟩ := ((isCompact_sphere 0 1).inter_left hV).exists_forall_le' (a := 0)
    π.continuous_of_finiteDimensional.norm.continuousOn fun x m => norm_pos_iff.2 fun z => by
      simpa [hk x m.1 z] using m.2
  refine ⟨c⁻¹, by positivity, fun x m => ?_⟩
  rcases eq_or_ne x 0 with rfl | z
  · simp
  have n : 0 < ‖x‖ := norm_pos_iff.2 z
  have := hc _ ⟨hs (‖x‖⁻¹ : ℝ) x m, by simp [norm_smul, n.ne']⟩
  rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, le_inv_mul_iff₀ n] at this
  rwa [le_inv_mul_iff₀ c0, mul_comm]

theorem w704754 {σ : Type} [Fintype σ] {n r : ℕ} (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (σ →
    ℂ))
    (hM : Function.Surjective M) {P : MvPolynomial σ ℂ} (P0 : P ≠ 0) (h : P.IsHomogeneous r)
    {S : Submodule ℂ (Fin (n + 1) → ℂ)} (hS : S ≠ ⊤) :
    ∃ (π : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (C : ℝ), 0 ≤ C ∧ (∀ x ∈ S, π x = 0 → x = 0) ∧
      ∀ x, eval (M x) P = 0 → ‖x‖ ≤ C * ‖π x‖ := by
  have cl : IsClosed {x | eval (M x) P = 0} :=
    isClosed_eq (P.continuous_eval.comp M.continuous_of_finiteDimensional) continuous_const
  obtain ⟨a, a₁, a₂⟩ : ∃ a, eval (M a) P ≠ 0 ∧ a ∉ S := by
    by_contra! k
    obtain ⟨b, hb⟩ : ∃ b, eval b P ≠ 0 := by
      by_contra! z
      exact P0 (MvPolynomial.funext fun b => by simp [z b])
    obtain ⟨b, rfl⟩ := hM b
    exact hS (S.eq_top_of_nonempty_interior' ⟨b, interior_maximal k cl.isOpen_compl hb⟩)
  have a0 : a ≠ 0 := fun z => a₂ (z ▸ S.zero_mem)
  have e : ((Fin (n + 1) → ℂ) ⧸ ℂ ∙ a) ≃ₗ[ℂ] (Fin n → ℂ) := .ofFinrankEq _ _ (by
    simp [Submodule.finrank_quotient, finrank_span_singleton a0])
  have k : ∀ x, (e.toLinearMap ∘ₗ (ℂ ∙ a).mkQ) x = 0 → ∃ c : ℂ, c • a = x := fun x z => by
    simpa [Submodule.mem_span_singleton] using z
  obtain ⟨C, C0, hC⟩ := w126808 (e.toLinearMap ∘ₗ (ℂ ∙ a).mkQ) cl
    (fun c x (m : _ = _) => show _ = _ by rw [map_smul, w310208 h, m, mul_zero])
    fun x (m : _ = _) z => by
      obtain ⟨c, rfl⟩ := k x z
      rw [map_smul, w310208 h] at m
      rw [pow_eq_zero_iff'.1 ((mul_eq_zero.1 m).resolve_right a₁) |>.1, zero_smul]
  refine ⟨_, C, C0, fun x m z => ?_, hC⟩
  obtain ⟨c, rfl⟩ := k x z
  exact smul_eq_zero_of_left (by_contra fun o => a₂ ((S.smul_mem_iff o).1 m)) a

theorem w381583 {κ τ E : Type} [Fintype κ] [Fintype τ] [AddCommGroup E] [Module ℂ E]
    (hτ : Fintype.card τ = finrank ℂ E) {T : Set (κ → ℂ)} {A : E →ₗ[ℂ] (κ →
      ℂ)} (hA : Function.Injective A) {r : ℕ}
    (dep : ∀ L : (κ → ℂ) →ₗ[ℂ] (Option τ → ℂ), ∃ P : MvPolynomial (Option τ) ℂ, P ≠ 0 ∧
      P.IsHomogeneous r ∧
      ∀ p ∈ T, eval (L p) P = 0) :
    ∃ (w : (κ → ℂ) →ₗ[ℂ] (τ → ℂ)) (C : ℝ), Function.Injective (w ∘ₗ A) ∧ ∀ p ∈ T,
      ‖p‖ ≤ C * ‖w p‖ := by
  have : FiniteDimensional ℂ E := .of_injective A hA
  have key : ∀ n, Fintype.card τ ≤ n → ∀ (L : (κ → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (C : ℝ), 0 ≤ C →
      Function.Injective (L ∘ₗ A) → (∀ p ∈ T, ‖p‖ ≤ C * ‖L p‖) →
      ∃ (w : (κ → ℂ) →ₗ[ℂ] (τ → ℂ)) (C : ℝ), Function.Injective (w ∘ₗ A) ∧ ∀ p ∈ T,
        ‖p‖ ≤ C * ‖w p‖ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro L C C0 i b
      have e : (Fin (Fintype.card τ) → ℂ) ≃ₗ[ℂ] (τ → ℂ) := .ofFinrankEq _ _ (by simp)
      obtain ⟨D, -, hD⟩ := w126808 e.toLinearMap isClosed_univ (fun _ _ _ => trivial)
        fun x _ => e.map_eq_zero_iff.1
      refine ⟨e.toLinearMap ∘ₗ L, C * D, ?_, fun p m => ?_⟩
      · rw [LinearMap.comp_assoc, LinearMap.coe_comp]
        exact e.injective.comp i
      · rw [mul_assoc, LinearMap.comp_apply]
        exact (b p m).trans (mul_le_mul_of_nonneg_left (hD _ trivial) C0)
    | succ n hn ih =>
      intro L C C0 i b
      obtain ⟨ι⟩ : Nonempty (Option τ ↪ Fin (n + 1)) :=
        Function.Embedding.nonempty_of_card_le (by simpa using hn)
      obtain ⟨P, P0, h, z⟩ := dep (LinearMap.funLeft ℂ ℂ ι ∘ₗ L)
      obtain ⟨π, D, w109557, k, hD⟩ :=
        w704754 _ (LinearMap.funLeft_surjective_of_injective ℂ ℂ ι ι.injective)
        P0 h (S := LinearMap.range (L ∘ₗ A)) fun o => by
          have := LinearMap.finrank_range_le (L ∘ₗ A)
          rw [o, finrank_top, finrank_fin_fun] at this
          omega
      refine ih (π ∘ₗ L) (C * D) (mul_nonneg C0 w109557) ((injective_iff_map_eq_zero _).2 fun x o =>
        ?_) fun p m => ?_
      · exact (map_eq_zero_iff _ i).1 (k _ ⟨x, rfl⟩ o)
      · rw [mul_assoc, LinearMap.comp_apply]
        exact (b p m).trans (mul_le_mul_of_nonneg_left (hD (L p) (z p m)) C0)
  have e : (κ → ℂ) ≃ₗ[ℂ] (Fin (Fintype.card κ) → ℂ) := .ofFinrankEq _ _ (by simp)
  obtain ⟨D, w109557, hD⟩ := w126808 e.toLinearMap isClosed_univ (fun _ _ _ => trivial)
    fun x _ => e.map_eq_zero_iff.1
  exact key _ (by simpa [hτ] using LinearMap.finrank_le_finrank_of_injective hA) e.toLinearMap D w109557
    (by rw [LinearMap.coe_comp]; exact e.injective.comp hA) fun p _ => hD p trivial

end w277889

namespace w277889

open MvPolynomial Module Filter Topology

variable {ι τ E : Type} [Fintype ι] [Fintype τ] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
  {φ : E → ι → ℂ} {e : E} (w : (ι → ℂ) →ₗ[ℂ] (τ → ℂ))

omit [Fintype τ] in
private theorem w080072 {a : ℂ → τ → ℂ} (ha : HasDerivAt a 0 0) (q : MvPolynomial τ ℂ) :
    HasDerivAt (fun t => eval (a t) q) 0 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℂ) c
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p n hp => simpa using hp.fun_mul (hasDerivAt_pi.1 ha n)

omit [Fintype τ] in
private theorem w199273 {a : ℂ → τ → ℂ} (ha : HasDerivAt a 0 0) {b : ℂ → ℂ} {d : ℂ}
    (hb : HasDerivAt b d 0) (P : Polynomial (MvPolynomial τ ℂ)) :
    HasDerivAt (fun t => P.eval₂ (eval (a t)) (b t)) (P.derivative.eval₂ (eval (a 0)) (b 0) * d)
      0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa [Polynomial.eval₂_add, add_mul] using hp.fun_add hq
  | monomial n q =>
    have h := (w080072 ha q).fun_mul (hb.fun_pow n)
    simp only [Polynomial.derivative_monomial, Polynomial.eval₂_monomial, map_mul, map_natCast]
    convert h using 1
    ring

private theorem w493848 {σ : Type} {G : MvPolynomial σ ℂ} {n : ℕ}
    (hG : G.IsHomogeneous n)
    (c : ℂ) (p : σ → ℂ) : eval (c • p) G = c ^ n * eval p G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : ∑ i ∈ d.support, d i = n := by
    have := hG (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, h]
  ring

private theorem w458412 {σ : Type} {F : MvPolynomial σ ℂ} {p : σ → ℂ}
    (h : ∀ c : ℂ, c ≠ 0 → eval (c • p) F = 0) (r : ℕ) : eval p (homogeneousComponent r F) = 0 := by
  rcases lt_or_ge F.totalDegree r with hr | hr
  · rw [homogeneousComponent_eq_zero _ _ hr, map_zero]
  let A : Polynomial ℂ :=
    ∑ i ∈ Finset.range (F.totalDegree + 1),
      Polynomial.monomial i (eval p (homogeneousComponent i F))
  have hA : A = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot A
      ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun c hc => ?_)
    have h1 := h c hc
    rw [← sum_homogeneousComponent F, map_sum] at h1
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, A, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial]
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by
      rw [w493848 (homogeneousComponent_isHomogeneous i F), mul_comm]
  have h2 := congrArg (fun B => Polynomial.coeff B r) hA
  simpa [A, Polynomial.coeff_monomial, Nat.lt_succ_iff, hr] using h2

theorem w742584 (hτ : Fintype.card τ = finrank ℂ E) (hφ : AnalyticAt ℂ φ e)
    (inj : ∀ v, w (fderiv ℂ φ e v) = 0 → v = 0) :
      ∃ s : (τ → ℂ) → E, DifferentiableAt ℂ s (w (φ e)) ∧
      s (w (φ e)) = e ∧ ∀ᶠ u in 𝓝 (w (φ e)), w (φ (s u)) = u := by
  have := FiniteDimensional.complete ℂ E
  let A : E →ₗ[ℂ] τ → ℂ := w ∘ₗ (fderiv ℂ φ e : E →ₗ[ℂ] ι → ℂ)
  have hA : Function.Injective A := (injective_iff_map_eq_zero A).2 inj
  let B : E ≃L[ℂ] τ → ℂ :=
    (A.linearEquivOfInjective hA (by
      rw [← hτ, finrank_fintype_fun_eq_card])).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt (fun x => w (φ x)) (B : E →L[ℂ] τ → ℂ) e := by
    have h := (LinearMap.toContinuousLinearMap w).hasStrictFDerivAt.comp e hφ.hasStrictFDerivAt
    exact h.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  exact ⟨hs.localInverse _ _ _, hs.to_localInverse.hasFDerivAt.differentiableAt,
    hs.localInverse_apply_image,
    hs.eventually_right_inverse⟩

omit [FiniteDimensional ℂ E] in
theorem w578704 (hφ : AnalyticAt ℂ φ e) {P : Polynomial (MvPolynomial τ ℂ)} {i : ι}
    (root : ∀ᶠ x in 𝓝 e, P.eval₂ (eval (w (φ x))) (φ x i) = 0)
    (simple : P.derivative.eval₂ (eval (w (φ e))) (φ e i) ≠ 0) {v : E}
      (w573381 : w (fderiv ℂ φ e v) = 0) :
    fderiv ℂ φ e v i = 0 := by
  have hl : HasDerivAt (fun t : ℂ => e + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add e
  have hg : HasDerivAt (fun t : ℂ => φ (e + t • v)) (fderiv ℂ φ e v) 0 :=
    hφ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have ha : HasDerivAt (fun t : ℂ => w (φ (e + t • v))) 0 0 := by
    have h := (LinearMap.toContinuousLinearMap w).hasFDerivAt.comp_hasDerivAt 0 hg
    rwa [LinearMap.coe_toContinuousLinearMap', w573381] at h
  have h1 := w199273 ha (hasDerivAt_pi.1 hg i) P
  have ht : Tendsto (fun t : ℂ => e + t • v) (𝓝 0) (𝓝 e) := by simpa using hl.continuousAt.tendsto
  have h2 := (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (ht.eventually root)
  have h3 := h1.unique h2
  simp only [zero_smul, add_zero] at h3
  exact (mul_eq_zero.1 h3).resolve_left simple

omit [Fintype τ] in
theorem w648709 {κ : Type} [Fintype κ] {T : Set (Option κ → ℂ)}
    (cone : ∀ p ∈ T, ∀ c : ℂ, c ≠ 0 → c • p ∈ T) (u : (κ → ℂ) →ₗ[ℂ] (τ →
      ℂ)) {Q : Polynomial (MvPolynomial τ ℂ)}
    (hQ : Q.Monic) {r : ℕ} (hr : Q.natDegree ≤ r) (h : ∀ p ∈ T,
      Q.eval₂ (eval (u (p ∘ some))) (p none) = 0) :
    ∃ G : MvPolynomial (Option κ) ℂ, G.IsHomogeneous r ∧ G.coeff (Finsupp.single none r) ≠ 0 ∧
      ∀ p ∈ T, eval p G = 0 := by
  classical
  let L : τ → MvPolynomial κ ℂ := fun t => ∑ k, C (u (Pi.single k 1) t) * X k
  have hL : ∀ (s : κ → ℂ) (t : τ), eval s (L t) = u s t := fun s t => by
    conv_rhs => rw [pi_eq_sum_univ' s, map_sum]
    simp [L, Finset.sum_apply, mul_comm]
  let ψ : MvPolynomial τ ℂ →+* MvPolynomial κ ℂ := eval₂Hom C L
  have hψ : ∀ s : κ → ℂ, (eval s).comp ψ = eval (u s) := fun s => by
    ext <;> simp [ψ, hL]
  let Q' := Polynomial.X ^ (r - Q.natDegree) * Q
  have hQ' : Q'.coeff r = 1 := by
    have : r = Q.natDegree + (r - Q.natDegree) := by omega
    conv_lhs => rw [this]
    rw [Polynomial.coeff_X_pow_mul, hQ.coeff_natDegree]
  let F := (optionEquivLeft ℂ κ).symm (Q'.map ψ)
  have hF : ∀ p ∈ T, eval p F = 0 := fun p hp => by
    have hp' : p = fun x => Option.elim x (p none) (p ∘ some) := funext fun x => by cases x <;> rfl
    rw [hp', optionEquivLeft_elim_eval, AlgEquiv.apply_symm_apply, Polynomial.map_map, hψ,
      Polynomial.eval_map,
      Polynomial.eval₂_mul, h p hp, mul_zero]
  refine ⟨homogeneousComponent r F, homogeneousComponent_isHomogeneous r F, ?_, fun p hp =>
    w458412 (fun c hc => hF _ (cone p hp c hc)) r⟩
  rw [coeff_homogeneousComponent, Finsupp.degree_single, ite_eq_left rfl, ← Finsupp.optionElim_zero,
    ← optionEquivLeft_coeff_coeff, AlgEquiv.apply_symm_apply, Polynomial.coeff_map, hQ', map_one]
  simp

end w277889

namespace w277889

open MvPolynomial Module Filter Topology

theorem w382734 {κ τ E : Type} [Fintype κ] [Fintype τ]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hτ : Fintype.card τ = finrank ℂ E) {T : Set (Option κ → ℂ)} {r : ℕ}
      {C : ℝ}
    (cone : ∀ p ∈ T, ∀ c : ℂ, c ≠ 0 → c • p ∈ T)
    (w667821 : ∀ p ∈ T, ∃ (φ : E → Option κ → ℂ) (e : E), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ T) ∧
      ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0)
    {o : Option κ} (hf : ∃ p ∈ T, p o ≠ 0)
    (closed : ∀ p ∈ closure T, p o ≠ 0 → p ∈ T) (bound : ∀ p ∈ T, ‖p none‖ ≤ C * ‖p ∘ some‖)
    (identity : ∀ G : MvPolynomial (Option κ) ℂ, ∀ p ∈ T, (∀ᶠ q in 𝓝[T] p, eval q G = 0) → ∀ q ∈ T,
      eval q G = 0)
    (dep : ∀ L : (Option κ → ℂ) →ₗ[ℂ] (Option τ → ℂ), ∃ P : MvPolynomial (Option τ) ℂ, P ≠ 0 ∧
      P.IsHomogeneous r ∧
      ∀ p ∈ T, eval (L p) P = 0) :
    ∃ G : MvPolynomial (Option κ) ℂ, G.IsHomogeneous r ∧ G.coeff (Finsupp.single none r) ≠ 0 ∧
      ∀ p ∈ T, eval p G = 0 := by
  classical
  let π : (Option κ → ℂ) →ₗ[ℂ] (κ → ℂ) := LinearMap.funLeft ℂ ℂ some
  obtain ⟨p₀, hp₀, -⟩ := id hf
  obtain ⟨φ₀, e₀, w522841, -, mem₀, w176173⟩ := w667821 p₀ hp₀
  obtain ⟨u, C', inj, prop⟩ :=
    w381583 (T := π '' T) (A := π ∘ₗ (fderiv ℂ φ₀ e₀).toLinearMap) hτ
    ((injective_iff_map_eq_zero _).2 w176173) (r := r) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := dep (L ∘ₗ π)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  let w := u ∘ₗ π
  have w364621 : Continuous w := w.continuous_of_finiteDimensional
  have free : ∀ q : MvPolynomial τ ℂ, (∀ p ∈ T, eval (w p) q = 0) → q = 0 := fun q hq => by
    obtain ⟨s, h₁, h₂, h₃⟩ := w742584 w hτ w522841 ((injective_iff_map_eq_zero _).1 inj)
    have h₄ : ∀ᶠ x in 𝓝 (w (φ₀ e₀)), φ₀ (s x) ∈ T := h₁.continuousAt.eventually (h₂.symm ▸ mem₀)
    refine MvPolynomial.funext fun x => ?_
    refine (AnalyticOnNhd.eval_mvPolynomial q).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (z₀ := w (φ₀ e₀)) trivial ?_ trivial
    filter_upwards [h₃, h₄] with z a b
    simpa [a] using hq _ b
  obtain ⟨D, P, w109557, deg, root, simple⟩ := w648147 w (fun G H h => by
    refine or_iff_not_imp_left.2 fun hG => ?_
    push Not at hG
    obtain ⟨p, hp, hG⟩ := hG
    refine identity H p hp ?_
    filter_upwards [((MvPolynomial.continuous_eval G).continuousAt.eventually_ne hG).filter_mono
      nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with q a b
    simpa [a] using h q b) free dep hf
  obtain ⟨p₁, hp₁, hD⟩ : ∃ p ∈ T, eval (w p) D ≠ 0 := by
    by_contra h
    push Not at h
    exact w109557 (free D h)
  let Ψ : (Option κ → ℂ) → (τ → ℂ) × ℂ := fun p => (w p, p none)
  have w856394 : Continuous Ψ := w364621.prodMk (continuous_apply none)
  have b₁ : ∀ p ∈ T, ‖p ∘ some‖ ≤ |C'| * ‖w p‖ := fun p hp =>
    (prop _ ⟨p, hp, rfl⟩).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  obtain ⟨Q, mon, w926911, hQ⟩ :=
    w858941 (Z := Ψ '' T) (D := D) (P := P none) (C := |C| * |C'|)
    (by rintro _ ⟨p, hp, rfl⟩; exact root p hp none)
    (by rintro _ ⟨p, hp, rfl⟩ h; exact (simple p (subset_closure hp) h).2 none)
    (by
      rintro _ ⟨p, hp, rfl⟩ h
      obtain ⟨φ, e, w464246, rfl, mem, w729444⟩ := w667821 p hp
      obtain ⟨s, h₁, h₂, h₃⟩ := w742584 w hτ w464246 fun v w573381 => w729444 v (funext fun i =>
        w578704 w w464246 (mem.mono fun x hx => root _ hx (some i))
          ((simple _ (subset_closure hp) h).2 _) w573381)
      refine ⟨fun x => φ (s x) none, ?_, by simp only [Ψ, h₂], ?_⟩
      · exact differentiableAt_pi.1 ((h₂.symm ▸ w464246.differentiableAt).comp _ h₁) none
      · filter_upwards [h₃, h₁.continuousAt.eventually (h₂.symm ▸ mem)] with x a b
        exact ⟨_, b, Prod.ext a rfl⟩)
    (fun z hz h => by
      have cp : IsCompact (Ψ '' (closure T ∩ Metric.closedBall 0 ((|C'| + 1) * (‖z‖ + 1)))) :=
        ((isCompact_closedBall _ _).inter_left isClosed_closure).image w856394
      have hz' : z ∈ closure (Metric.ball 0 (‖z‖ + 1) ∩ Ψ '' T) :=
        Metric.isOpen_ball.inter_closure ⟨by simp, hz⟩
      obtain ⟨p, ⟨hp, -⟩, rfl⟩ := cp.isClosed.closure_subset_iff.2 (by
        rintro _ ⟨hb, p, hp, rfl⟩
        rw [mem_ball_zero_iff] at hb
        have n₁ : ‖w p‖ ≤ ‖z‖ + 1 := (norm_fst_le (Ψ p)).trans hb.le
        have n₂ : ‖p none‖ ≤ ‖z‖ + 1 := (norm_snd_le (Ψ p)).trans hb.le
        have n₃ := mul_le_mul_of_nonneg_left n₁ (abs_nonneg C')
        have n₄ : 0 ≤ |C'| * (‖z‖ + 1) := by positivity
        refine ⟨p, ⟨subset_closure hp, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by
          positivity)).2 ?_)⟩, rfl⟩
        rintro (_ | i)
        · linarith
        · linarith [norm_le_pi_norm (p ∘ some) i, b₁ p hp, norm_nonneg z,
            show ‖p (some i)‖ = ‖(p ∘ some) i‖ from rfl]) hz'
      exact ⟨p, closed p hp (simple p hp h).1, rfl⟩)
    (by
      rintro _ ⟨p, hp, rfl⟩
      rw [mul_assoc]
      exact (bound p hp).trans (mul_le_mul (le_abs_self _) (b₁ p hp) (norm_nonneg _)
        (abs_nonneg _))) hD
  let l : τ → MvPolynomial (Option κ) ℂ := fun j => ∑ i, MvPolynomial.C (w (Pi.single i 1) j) * X i
  have hl : ∀ p j, eval p (l j) = w p j := fun p j => by
    conv_rhs => rw [pi_eq_sum_univ' p, map_sum]
    simp [l, mul_comm]
  have hG : ∀ p, eval p (Q.eval₂ (aeval l).toRingHom (X none)) = Q.eval₂ (eval (w p)) (p none) :=
    fun p => by
    rw [Polynomial.hom_eval₂, eval_X]
    congr 1
    exact ringHom_ext (fun c => by simp) fun j => by simp [hl]
  refine w648709 cone u mon (w926911.trans (deg none)) fun p hp =>
    (hG p).symm.trans ?_
  refine identity _ p₁ hp₁ ?_ p hp
  filter_upwards [(w364621.continuousAt.eventually hQ).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with q a b
  rw [hG]
  exact a _ ⟨q, b, rfl⟩

theorem w630919 {κ τ E : Type} [Fintype κ] [Fintype τ] [NormedAddCommGroup E]
    [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hτ : Fintype.card τ = finrank ℂ E) {T : Set (Option κ → ℂ)} {r : ℕ}
      {C : ℝ}
    (cone : ∀ p ∈ T, ∀ c : ℂ, c ≠ 0 → c • p ∈ T)
    (w667821 : ∀ p ∈ T, ∃ (φ : E → Option κ → ℂ) (e : E), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ T) ∧
      ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0)
    (closed : ∀ p ∈ closure T, p none ≠ 0 → p ∈ T) (bound : ∀ p ∈ T, ‖p none‖ ≤ C * ‖p ∘ some‖)
    (identity : ∀ G : MvPolynomial (Option κ) ℂ, ∀ p ∈ T, (∀ᶠ q in 𝓝[T] p, eval q G = 0) → ∀ q ∈ T,
      eval q G = 0)
    (dep : ∀ L : (Option κ → ℂ) →ₗ[ℂ] (Option τ → ℂ), ∃ P : MvPolynomial (Option τ) ℂ, P ≠ 0 ∧
      P.IsHomogeneous r ∧
      ∀ p ∈ T, eval (L p) P = 0) :
    ∃ G : MvPolynomial (Option κ) ℂ, G.IsHomogeneous r ∧ G.coeff (Finsupp.single none r) ≠ 0 ∧
      ∀ p ∈ T, eval p G = 0 := by
  classical
  by_cases hf : ∃ p ∈ T, p none ≠ 0
  swap
  · push Not at hf
    obtain ⟨P, P0, hP, h⟩ := dep 0
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · refine ⟨1, isHomogeneous_one _ _, by simp, fun p hp => absurd (h p hp) ?_⟩
      rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hP)] at P0 ⊢
      simpa using P0
    · exact ⟨X none ^ r, isHomogeneous_X_pow _ _, by
        simp [coeff_X_pow], fun p hp => by simp [hf p hp, hr.ne']⟩
  exact w382734 hτ cone w667821 hf closed bound identity dep

end w277889

import Mathlib

set_option autoImplicit false
noncomputable section
namespace w258468.w982976
open MvPolynomial Set
variable {ι κ K : Type} [Field K] [Algebra ℂ K]

theorem gen {P : MvPolynomial ι ℂ} (p : Prime P) : ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (z : ι → K),
    (∀ f, aeval z f = 0 ↔ P ∣ f) ∧ IntermediateField.adjoin ℂ (range z) = ⊤ := by
  have : (Ideal.span {P}).IsPrime := (Ideal.span_singleton_prime p.ne_zero).2 p
  let φ : MvPolynomial ι ℂ →ₐ[ℂ] FractionRing (MvPolynomial ι ℂ ⧸ Ideal.span {P}) :=
    (IsScalarTower.toAlgHom ℂ (MvPolynomial ι ℂ ⧸ Ideal.span {P}) _).comp (Ideal.Quotient.mkₐ ℂ _)
  have e : ∀ f, aeval (fun i => φ (X i)) f = φ f := fun f => (DFunLike.congr_fun (aeval_unique φ) f).symm
  refine ⟨_, inferInstance, inferInstance, fun i => φ (X i), fun f => ?_, eq_top_iff.2 fun a _ => ?_⟩
  · rw [e, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    exact FaithfulSMul.algebraMap_eq_zero_iff (MvPolynomial ι ℂ ⧸ Ideal.span {P}) (FractionRing (MvPolynomial ι ℂ ⧸ Ideal.span {P}))
  · obtain ⟨r, s, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι ℂ ⧸ Ideal.span {P}) a
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    exact (IntermediateField.mem_adjoin_range_iff ℂ _ _).2 ⟨r, s, by rw [e, e]; rfl⟩

theorem v072991 {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ} (p : Prime P) {z : Fin (n + 1) → K} (h : ∀ f, aeval z f = 0 ↔ P ∣ f)
    (t : IntermediateField.adjoin ℂ (range z) = ⊤) : ∃ s : Fin n → K, IsTranscendenceBasis ℂ s := by
  obtain ⟨i, hi⟩ : P.vars.Nonempty := Finset.nonempty_iff_ne_empty.2 fun e => by
    rw [vars_eq_empty_iff_eq_C] at e
    exact p.not_isUnit (e ▸ (IsUnit.mk0 _ fun c => p.ne_zero (by rw [e, c, C_0])).map C)
  have ind : AlgebraicIndependent ℂ (z ∘ i.succAbove) := algebraicIndependent_iff.2 fun f hf => by
    by_contra w085608
    obtain ⟨g, hg⟩ := (h (rename i.succAbove f)).1 (by rw [aeval_rename, hf])
    have w575353 : rename i.succAbove f ≠ 0 := fun e => w085608 (rename_injective _ Fin.succAbove_right_injective (e.trans (map_zero _).symm))
    have : i ∈ (rename i.succAbove f).vars := by
      rw [mem_vars_iff_degreeOf_ne_zero] at hi ⊢
      rw [hg, degreeOf_mul_eq p.ne_zero (right_ne_zero_of_mul (hg ▸ w575353))]
      omega
    obtain ⟨j, -, e⟩ := mem_vars_rename _ _ this
    exact Fin.succAbove_ne i j e
  have w174531 : IsAlgebraic (Algebra.adjoin ℂ (range (z ∘ i.succAbove))) (z i) := by
    by_contra hn
    have h1 := ((ind.option_iff_transcendental (z i)).2 hn).comp _ (finSuccEquiv' i).injective
    have : (fun o : Option (Fin n) => o.elim (z i) (z ∘ i.succAbove)) ∘ finSuccEquiv' i = z := funext fun j => by
      refine Fin.succAboveCases i ?_ (fun j => ?_) j <;> simp
    rw [this] at h1
    exact p.ne_zero (algebraicIndependent_iff.1 h1 P ((h P).2 dvd_rfl))
  have al : ∀ f, IsAlgebraic (Algebra.adjoin ℂ (range (z ∘ i.succAbove))) (aeval z f) := fun f =>
    IsAlgebraic.adjoin_of_forall_isAlgebraic (s := range z) (by
      rintro _ ⟨⟨j, rfl⟩, hj⟩
      revert hj
      refine Fin.succAboveCases i (fun _ => w174531) (fun j hj => (hj ⟨j, rfl⟩).elim) j)
      (isAlgebraic_algebraMap (⟨aeval z f, (Algebra.adjoin_range_eq_range_aeval ℂ z).ge ⟨f, rfl⟩⟩ : Algebra.adjoin ℂ (range z)))
  refine ⟨_, ind.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a => ?_⟩⟩
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_range_iff ℂ _ a).1 (t ▸ IntermediateField.mem_top)
  exact div_eq_mul_inv (aeval z r) _ ▸ (al r).mul (al s).inv

theorem den [Fintype κ] {z : ι → K} (t : IntermediateField.adjoin ℂ (range z) = ⊤) (a : κ → K) :
    ∃ (g : MvPolynomial ι ℂ) (f : κ → MvPolynomial ι ℂ), aeval z g ≠ 0 ∧ ∀ j, aeval z (f j) = a j * aeval z g := by
  classical
  have : ∀ j, ∃ r s : MvPolynomial ι ℂ, aeval z s ≠ 0 ∧ aeval z r = a j * aeval z s := fun j => by
    obtain ⟨r, s, e⟩ := (IntermediateField.mem_adjoin_range_iff ℂ _ (a j)).1 (t ▸ IntermediateField.mem_top)
    by_cases h : aeval z s = 0
    · exact ⟨0, 1, by simp, by simp [e, h]⟩
    · exact ⟨r, s, h, by rw [e, div_mul_cancel₀ _ h]⟩
  choose r s s0 e using this
  refine ⟨∏ j, s j, fun j => r j * ∏ l ∈ Finset.univ.erase j, s l, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => s0 j, fun j => ?_⟩
  rw [map_mul, e, mul_assoc, ← map_mul, Finset.mul_prod_erase _ _ (Finset.mem_univ j)]

theorem w029846 (a : MvPolynomial ι ℂ) (A : κ → MvPolynomial ι ℂ) (G : MvPolynomial κ ℂ) : ∃ (N : ℕ) (H : MvPolynomial ι ℂ),
    ∀ (L : Type) [CommRing L] [Algebra ℂ L] (w : ι → L) (q : κ → L), (∀ i, aeval w a * q i = aeval w (A i)) → aeval w H = aeval w a ^ N * aeval q G := by
  induction G using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, fun L _ _ w q _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨N, H, h⟩ := hp
    obtain ⟨N', H', h'⟩ := hq
    refine ⟨N + N', a ^ N' * H + a ^ N * H', fun L _ _ w q e => ?_⟩
    simp only [map_add, map_mul, map_pow, h L w q e, h' L w q e]
    ring
  | mul_X p k hp =>
    obtain ⟨N, H, h⟩ := hp
    refine ⟨N + 1, H * A k, fun L _ _ w q e => ?_⟩
    simp only [map_mul, aeval_X, h L w q e, ← e]
    ring

theorem w646030 [Finite ι] {P H : MvPolynomial ι ℂ} (p : Prime P) (h : ¬ P ∣ H) : ∃ w, eval w P = 0 ∧ eval w H ≠ 0 := by
  by_contra hn
  push Not at hn
  have : H ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {P})) := fun w hw => hn w (hw P (Ideal.subset_span rfl))
  rw [vanishingIdeal_zeroLocus_eq_radical, ((Ideal.span_singleton_prime p.ne_zero).2 p).radical] at this
  exact h (Ideal.mem_span_singleton.1 this)

theorem v537254 [Fintype ι] [Fintype κ] {P : MvPolynomial ι ℂ} (p : Prime P) {z : ι → K} (h : ∀ f, aeval z f = 0 ↔ P ∣ f)
    (t : IntermediateField.adjoin ℂ (range z) = ⊤) {x : κ → K} {o : κ} (w296434 : x o = 1) (t' : IntermediateField.adjoin ℂ (range x) = ⊤) (x0 : ∀ c, x c ≠ 0) :
    ∃ (A : κ → MvPolynomial ι ℂ) (g : MvPolynomial κ ℂ) (f : ι → MvPolynomial κ ℂ),
      (∃ w q, (eval w P = 0 ∧ eval w (A o) ≠ 0 ∧ ∀ i, eval w (A o) * q i = eval w (A i)) ∧ (∀ i, q i ≠ 0) ∧ eval q g ≠ 0) ∧
      ∀ w c q, eval w P = 0 → eval w (A c) ≠ 0 → (∀ i, eval w (A c) * q i = eval w (A i)) →
        (c = o → ∀ i, eval q (f i) = w i * eval q g) ∧ ∀ G, aeval (fun i => x i / x c) G = 0 → eval q G = 0 := by
  obtain ⟨a, A, a0, hA⟩ := den t x
  obtain ⟨g, f, w586492, hf⟩ := den t' z
  have w160042 : ∀ i, aeval z (A i) ≠ 0 := fun i => hA i ▸ mul_ne_zero (x0 i) a0
  have r : ∀ c i, aeval z (A c) * (x i / x c) = aeval z (A i) := fun c i => by
    rw [hA, hA, mul_right_comm, mul_div_cancel₀ _ (x0 c)]
  have w723876 : ∀ i, aeval z (A o) * x i = aeval z (A i) := fun i => by simpa only [w296434, div_one] using r o i
  have w807418 : ∀ w H, eval w P = 0 → aeval z H = 0 → aeval w H = 0 := fun w H e k => by
    obtain ⟨u, rfl⟩ := (h H).1 k
    rw [aeval_eq_eval, map_mul, e, zero_mul]
  obtain ⟨N, H, hH⟩ := w029846 (A o) A g
  refine ⟨A, g, f, ?_, fun w c q e c0 k => ⟨?_, fun G hG => ?_⟩⟩
  · obtain ⟨w, e, k⟩ := w646030 (H := H * ∏ i, A i) p fun d => by
      have := (h _).2 d
      rw [map_mul, map_prod, hH K z x w723876] at this
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (w160042 o)) w586492) (Finset.prod_ne_zero_iff.2 fun i _ => w160042 i) this
    rw [map_mul, map_prod] at k
    have w475049 := fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul k) i (Finset.mem_univ i)
    have w303567 : ∀ i, eval w (A o) * (eval w (A i) / eval w (A o)) = eval w (A i) := fun i => mul_div_cancel₀ _ (w475049 o)
    exact ⟨w, _, ⟨e, w475049 o, w303567⟩, fun i => div_ne_zero (w475049 i) (w475049 o), right_ne_zero_of_mul ((hH ℂ w _ w303567).symm.trans_ne (left_ne_zero_of_mul k))⟩
  · rintro rfl i
    obtain ⟨N', H', w837062⟩ := w029846 (A c) A (f i)
    have := w807418 w (A c ^ N * H' - X i * A c ^ N' * H) e (by
      simp only [map_sub, map_mul, map_pow, aeval_X, hH K z x w723876, w837062 K z x w723876, hf]
      ring)
    simp only [map_sub, map_mul, map_pow, aeval_X, hH ℂ w q k, w837062 ℂ w q k] at this
    simp only [aeval_eq_eval] at this
    refine mul_left_cancel₀ (pow_ne_zero (N + N') c0) ?_
    linear_combination this
  · obtain ⟨N', H', w837062⟩ := w029846 (A c) A G
    have := w807418 w H' e (by rw [w837062 K z _ (r c), hG, mul_zero])
    rw [w837062 ℂ w q k] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ c0)

theorem v343061 {x : κ → K} {o : κ} (w296434 : x o = 1) (t : IntermediateField.adjoin ℂ (range x) = ⊤) {c : κ} (x0 : x c ≠ 0) :
    IntermediateField.adjoin ℂ (range fun i => x i / x c) = ⊤ := by
  refine eq_top_iff.2 (t ▸ IntermediateField.adjoin_le_iff.2 ?_)
  rintro _ ⟨i, rfl⟩
  have := div_mem (IntermediateField.subset_adjoin ℂ (range fun i => x i / x c) ⟨i, rfl⟩) (IntermediateField.subset_adjoin ℂ _ ⟨o, rfl⟩)
  simpa [w296434, x0] using this

theorem v758983 [Finite ι] [Finite κ] (I : κ → Ideal (MvPolynomial ι ℂ)) : ∃ b₀, ∀ b ≥ b₀, ∃ F : κ → Fin b → MvPolynomial ι ℂ,
    (∀ c l, (F c l).totalDegree ≤ b) ∧ ∀ c, Ideal.span (range (F c)) = I c := by
  choose m s hs using fun c => Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (I c))
  obtain ⟨w747348, h1⟩ := Finite.exists_le m
  obtain ⟨w583709, h2⟩ := Finite.exists_le fun p : Σ c, Fin (m c) => (s p.1 p.2).totalDegree
  refine ⟨w747348 + w583709, fun b hb => ⟨fun c l => if h : l.1 < m c then s c ⟨l, h⟩ else 0, fun c l => ?_, fun c => (hs c) ▸ le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_mono ?_)⟩⟩
  · beta_reduce
    split_ifs with h
    · exact (h2 ⟨c, l, h⟩).trans (by omega)
    · simp
  · rintro _ ⟨l, rfl⟩
    beta_reduce
    split_ifs with h
    exacts [Submodule.subset_span ⟨_, rfl⟩, zero_mem _]
  · rintro _ ⟨l, rfl⟩
    exact ⟨⟨l, by have := h1 c; omega⟩, dite_eq_left l.2⟩

theorem w142141 [Fintype ι] {F : κ → MvPolynomial ι ℂ} {q : ι → ℂ} (h : ∀ l, eval q (F l) = 0) : ∀ G ∈ Ideal.span (range F),
    eval q G = 0 ∧ ∀ w : ι → ℂ, (∀ l, ∑ i, w i * eval q (pderiv i (F l)) = 0) → ∑ i, w i * eval q (pderiv i G) = 0 := by
  intro G hG
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact ⟨h l, fun w k => k l⟩
  | zero => simp
  | add a b _ _ h1 h2 => exact ⟨by rw [map_add, h1.1, h2.1, add_zero], fun w k => by
      simp only [map_add, mul_add, Finset.sum_add_distrib, h1.2 w k, h2.2 w k, add_zero]⟩
  | smul a b _ h1 => exact ⟨by rw [smul_eq_mul, map_mul, h1.1, mul_zero], fun w k => by
      simp only [smul_eq_mul, pderiv_mul, map_add, map_mul, h1.1, mul_zero, zero_add, mul_left_comm (w _)]
      rw [← Finset.mul_sum, h1.2 w k, mul_zero]⟩
end w258468.w982976

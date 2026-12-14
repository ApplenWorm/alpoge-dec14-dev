import Mathlib

set_option autoImplicit false
noncomputable section
namespace w803620.w301416
open Filter MvPolynomial Set

section
variable {A B : ℕ → Type} [∀ n, Field (A n)] [∀ n, Field (B n)] {F G E : Type} [Field F] [Field G] [Field E]

structure w977758 (π : (∀ n, A n) →+* F) : Prop where
  w069986 : Function.Surjective π
  ker : ∀ f, π f = 0 ↔ ∀ᶠ n in hyperfilter ℕ, f n = 0

variable (A) in
theorem w302246 : ∃ (F : Type) (_ : Field F) (π : (∀ n, A n) →+* F), w977758 π := by
  let I : Ideal (∀ n, A n) :=
    { carrier := {f | ∀ᶠ n in hyperfilter ℕ, f n = 0}
      add_mem' := fun ha hb => by filter_upwards [ha, hb] with n p q using by simp [p, q]
      zero_mem' := Eventually.of_forall fun _ => rfl
      smul_mem' := fun c f h => by filter_upwards [h] with n p using by simp [p] }
  have : I.IsMaximal := Ideal.isMaximal_iff.2 ⟨fun h => by
      obtain ⟨n, hn⟩ := Eventually.exists h
      exact one_ne_zero hn, fun J x le hx w955980 => by
      have h : 1 - x⁻¹ * x ∈ I := by
        filter_upwards [Ultrafilter.eventually_not.2 hx] with n p using by simp [p]
      simpa using J.add_mem (le h) (J.mul_mem_left x⁻¹ w955980)⟩
  letI := Ideal.Quotient.field I
  exact ⟨_, inferInstance, Ideal.Quotient.mk I, Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

variable {π : (∀ n, A n) →+* F} {ϖ : (∀ n, B n) →+* G}

theorem w977758.eq (h : w977758 π) (f g : ∀ n, A n) : π f = π g ↔ ∀ᶠ n in hyperfilter ℕ, f n = g n := by
  rw [← sub_eq_zero, ← map_sub, h.ker]
  simp only [Pi.sub_apply, sub_eq_zero]

theorem w977758.map (h : w977758 π) (h' : w977758 ϖ) (g : ∀ n, A n →+* B n) : ∃ γ : F →+* G, ∀ f, γ (π f) = ϖ fun n => g n (f n) :=
  ⟨π.liftOfSurjective h.w069986 ⟨ϖ.comp (RingHom.pi fun n => (g n).comp (Pi.evalRingHom A n)), fun f hf => (h'.ker _).2 (by
    filter_upwards [(h.ker f).1 hf] with n p using (congrArg (g n) p).trans (map_zero _))⟩,
    fun f => π.liftOfRightInverse_comp_apply _ _ _ f⟩

theorem w977758.v417229 [∀ n, IsAlgClosed (A n)] (h : w977758 π) : IsAlgClosed F := by
  refine IsAlgClosed.of_exists_root _ fun p m i => ?_
  obtain ⟨q, rfl, e, m'⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := π) (Polynomial.map_surjective π h.w069986 p) m
  choose x hx using fun n => IsAlgClosed.exists_root (q.map (Pi.evalRingHom A n)) (by
    rw [m'.degree_map, e]; exact (Polynomial.degree_pos_of_irreducible i).ne')
  refine ⟨π x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show q.eval x = 0 from funext fun n => ?_, map_zero]
  exact (Polynomial.eval₂_at_apply (Pi.evalRingHom A n) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx n))

theorem w418405 {R σ : Type} [CommRing R] (ρ : E →+* F) {g : ∀ n, R →+* A n} {γ : R →+* E} (hγ : ∀ r, ρ (γ r) = π fun n => g n r)
    {z : ∀ n, σ → A n} {y : σ → E} (hy : ∀ i, ρ (y i) = π fun n => z n i) (P : MvPolynomial σ R) :
    ρ (eval₂ γ y P) = π fun n => eval₂ (g n) (z n) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa only [eval₂_C] using hγ r
  | add p q hp hq => simp only [eval₂_add]; rw [map_add, hp, hq, ← map_add]; rfl
  | mul_X p i hp => simp only [eval₂_mul, eval₂_X]; rw [map_mul, hp, hy, ← map_mul]; rfl

theorem w977758.w418405 (h : w977758 π) {R σ : Type} [CommRing R] (ρ : E →+* F) {g : ∀ n, R →+* A n} {γ : R →+* E}
    (hγ : ∀ r, ρ (γ r) = π fun n => g n r) {z : ∀ n, σ → A n} {y : σ → E} (hy : ∀ i, ρ (y i) = π fun n => z n i) (P : MvPolynomial σ R) :
    eval₂ γ y P = 0 ↔ ∀ᶠ n in hyperfilter ℕ, eval₂ (g n) (z n) P = 0 := by
  rw [← h.ker, ← w301416.w418405 ρ hγ hy, map_eq_zero]

theorem w977758.fin (h : w977758 π) {k σ : Type} [Field k] [Finite σ] [∀ n, Algebra k (A n)] [Algebra k E] (ρ : E →+* F)
    (hγ : ∀ r, ρ (algebraMap k E r) = π fun n => algebraMap k (A n) r) {z : ∀ n, σ → A n} {y : σ → E}
    (hy : ∀ i, ρ (y i) = π fun n => z n i) : ∀ᶠ n in hyperfilter ℕ, ∀ P : MvPolynomial σ k, aeval y P = 0 → aeval (z n) P = 0 := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker (aeval y : MvPolynomial σ k →ₐ[k] E))
  have : ∀ᶠ n in hyperfilter ℕ, ∀ P ∈ s, aeval (z n) P = 0 := (eventually_all_finset s).2 fun P m =>
    (h.w418405 ρ hγ hy P).1 (show P ∈ RingHom.ker (aeval y : MvPolynomial σ k →ₐ[k] E) from hs ▸ Submodule.subset_span m)
  filter_upwards [this] with n p P hP
  exact (Submodule.span_le (p := RingHom.ker (aeval (z n) : MvPolynomial σ k →ₐ[k] A n))).2 p (hs.ge hP)
end

theorem w053006 (m : ℕ) : ∀ᶠ n in hyperfilter ℕ, m ≤ n :=
  (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le) (eventually_ge_atTop m)

theorem clear {k L L' σ ν : Type} [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L'] {ξ : σ → L} {τ : σ → L'}
    (h : ∀ Q : MvPolynomial σ k, aeval ξ Q = 0 → aeval τ Q = 0) {y : ν → L} {x : ν → L'}
    (hy : ∀ i, ∃ a b : MvPolynomial σ k, aeval τ b ≠ 0 ∧ y i * aeval ξ b = aeval ξ a ∧ x i * aeval τ b = aeval τ a)
    (P : MvPolynomial ν k) (hP : aeval y P = 0) : aeval x P = 0 := by
  have : ∃ a b : MvPolynomial σ k, aeval τ b ≠ 0 ∧ aeval y P * aeval ξ b = aeval ξ a ∧ aeval x P * aeval τ b = aeval τ a := by
    clear hP
    induction P using MvPolynomial.induction_on with
    | C r => exact ⟨C r, 1, by simp, by simp, by simp⟩
    | add p q hp hq =>
      obtain ⟨a, b, p0, p1, p2⟩ := hp
      obtain ⟨a', b', q0, w087246, w105579⟩ := hq
      refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero p0 q0, ?_, ?_⟩
      · simp only [map_add, map_mul]; rw [← p1, ← w087246]; ring
      · simp only [map_add, map_mul]; rw [← p2, ← w105579]; ring
    | mul_X p i hp =>
      obtain ⟨a, b, p0, p1, p2⟩ := hp
      obtain ⟨a', b', q0, w087246, w105579⟩ := hy i
      refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero p0 q0, ?_, ?_⟩
      · simp only [map_mul, aeval_X]; rw [← p1, ← w087246]; ring
      · simp only [map_mul, aeval_X]; rw [← p2, ← w105579]; ring
  obtain ⟨a, b, p0, p1, p2⟩ := this
  rw [hP, zero_mul] at p1
  exact (mul_eq_zero.1 (p2.trans (h a p1.symm))).resolve_right p0

theorem w529103 {k σ : Type} [Field k] [CharZero k] [Fintype σ] {t : Set k} (ht : AlgebraicIndepOn ℚ id t) (y : σ → k)
    (hy : ∀ i, y i ∈ IntermediateField.adjoin ℚ t) : ∃ x : σ → ℚ, ∀ P : MvPolynomial σ ℚ, aeval y P = 0 → aeval x P = 0 := by
  have inj : ∀ Q : MvPolynomial t ℚ, aeval (Subtype.val : t → k) Q = 0 → Q = 0 := fun Q => ht.eq_zero_of_aeval_eq_zero Q
  have : ∀ i, ∃ a b : MvPolynomial t ℚ, b ≠ 0 ∧ y i * aeval (Subtype.val : t → k) b = aeval Subtype.val a := fun i => by
    obtain ⟨a, b, e⟩ := (IntermediateField.mem_adjoin_iff ℚ _).1 (hy i)
    by_cases w277002 : b = 0
    · exact ⟨0, 1, one_ne_zero, by simp [e, w277002]⟩
    · exact ⟨a, b, w277002, by rw [e, div_mul_cancel₀ _ fun z => w277002 (inj b z)]⟩
  choose a b w277002 e using this
  obtain ⟨τ, hτ⟩ : ∃ τ : t → ℚ, eval τ (∏ i, b i) ≠ 0 := by
    by_contra! c
    exact Finset.prod_ne_zero_iff.2 (fun i _ => w277002 i) (MvPolynomial.funext fun x => (c x).trans (map_zero _).symm)
  rw [map_prod, Finset.prod_ne_zero_iff] at hτ
  exact ⟨fun i => aeval τ (a i) / aeval τ (b i), clear (τ := τ) (fun Q z => by rw [inj Q z, map_zero]) fun i =>
    ⟨a i, b i, hτ i (Finset.mem_univ i), e i, div_mul_cancel₀ _ (hτ i (Finset.mem_univ i))⟩⟩

theorem w977758.w715738 {k Ω : Type} [Field k] [CharZero k] [Field Ω] [CharZero Ω] {t : ℕ → Set k} (ht : ∀ n, AlgebraicIndepOn ℚ id (t n))
    {π : (∀ n, IntermediateField.adjoin ℚ (t n)) →+* Ω} (h : w977758 π) (S : Finset Ω) :
    Nonempty (Algebra.adjoin ℚ (S : Set Ω) →ₐ[ℚ] ℚ) := by
  choose z hz using fun i : (S : Set Ω) => h.w069986 i.1
  obtain ⟨n, hn⟩ := (h.fin (k := ℚ) (RingHom.id Ω) (fun r => (map_ratCast (π.comp (algebraMap ℚ _)) r).symm)
    (z := fun n i => z i n) (y := Subtype.val) fun i => (hz i).symm).exists
  obtain ⟨x, hx⟩ := w529103 (ht n) (fun i => (z i n).1) fun i => (z i n).2
  rw [Algebra.adjoin_eq_range]
  refine ⟨AlgHom.liftOfSurjective _ (AlgHom.rangeRestrict_surjective _) (aeval x) fun P hP => hx P ?_⟩
  exact (comp_aeval_apply _ (IntermediateField.adjoin ℚ (t n)).val P).symm.trans (by rw [hn P (congrArg Subtype.val hP), map_zero])

theorem v519385 {k σ : Type} [Field k] [Finite σ] (δ : ℕ) (A : ℕ → MvPolynomial σ k) :
    ∃ Q : MvPolynomial σ (ℕ → k), ∀ n, (A n).totalDegree ≤ δ → MvPolynomial.map (Pi.evalRingHom (fun _ => k) n) Q = A n := by
  classical
  refine ⟨∑ α ∈ (Finsupp.finite_of_degree_le (σ := σ) δ).toFinset, monomial α fun n => (A n).coeff α, fun n h => ?_⟩
  ext α
  rw [coeff_map, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finite.mem_toFinset, mem_ofPred_eq]
  split_ifs with c
  · rfl
  · exact (coeff_eq_zero_of_totalDegree_lt (h.trans_lt (not_le.1 c))).symm

theorem v010477 (k F : Type) {E ν : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]
    [Finite ν] (η : ν → E) : ∃ S : Finset F, ∀ x : ν → F,
      (∀ P : MvPolynomial (S ⊕ ν) k, aeval (Sum.elim (algebraMap F E ∘ Subtype.val) η) P = 0 → aeval (Sum.elim Subtype.val x) P = 0) →
      ∀ P : MvPolynomial ν F, aeval η P = 0 → aeval x P = 0 := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker (aeval η : MvPolynomial ν F →ₐ[F] E))
  obtain ⟨S, hS⟩ : ∃ S : Finset F, ∀ G ∈ s, ∀ α ∈ G.support, G.coeff α ∈ S :=
    ⟨s.biUnion coeffs, fun G m α c => Finset.mem_biUnion.2 ⟨G, m, coeff_mem_coeffs _ (mem_support_iff.1 c)⟩⟩
  refine ⟨S, fun x h P hP => (Submodule.span_le (p := RingHom.ker (aeval x : MvPolynomial ν F →ₐ[F] F))).2 (fun G m => ?_) (hs.ge hP)⟩
  let ψ : MvPolynomial (S ⊕ ν) k →ₐ[k] MvPolynomial ν F := aeval (Sum.elim (C ∘ Subtype.val) X)
  obtain ⟨Q, hQ⟩ : G ∈ ψ.range := by
    rw [G.as_sum]
    refine sum_mem fun α c => ?_
    rw [monomial_eq]
    exact mul_mem ⟨X (.inl ⟨_, hS G m α c⟩), aeval_X _ _⟩ (prod_mem fun i _ => pow_mem (show X i ∈ ψ.range from ⟨X (.inr i), aeval_X _ _⟩) _)
  have e1 : ((aeval η : MvPolynomial ν F →ₐ[F] E).restrictScalars k).comp ψ = aeval (Sum.elim (algebraMap F E ∘ Subtype.val) η) :=
    algHom_ext fun i => by cases i <;> simp [ψ]
  have e2 : ((aeval x : MvPolynomial ν F →ₐ[F] F).restrictScalars k).comp ψ = aeval (Sum.elim Subtype.val x) :=
    algHom_ext fun i => by cases i <;> simp [ψ]
  have w586492 : aeval η G = 0 := show G ∈ RingHom.ker (aeval η : MvPolynomial ν F →ₐ[F] E) from hs ▸ Submodule.subset_span m
  obtain rfl : ψ Q = G := hQ
  exact (DFunLike.congr_fun e2 Q).trans (h Q ((DFunLike.congr_fun e1 Q).symm.trans w586492))

theorem w223354 {Q k : Type} [Field Q] [Field k] [Algebra Q k] (K : IntermediateField Q k) {d : ℕ} (h : Module.rank Q K ≤ d) :
    ∃ α : Fin d → k, ∀ x, ∃ e : Fin d → Q, x ∈ K → x = ∑ j, algebraMap Q k (e j) * α j := by
  have : Module.Finite Q K := Module.rank_lt_aleph0_iff.1 (h.trans_lt Cardinal.natCast_lt_aleph0)
  have le := Module.finrank_le_of_rank_le h
  let b := Module.finBasis Q K
  let α : Fin d → K := fun j => if c : j.1 < Module.finrank Q K then b ⟨j, c⟩ else 0
  refine ⟨fun j => α j, fun x => ?_⟩
  by_cases m : x ∈ K
  · have : (⟨x, m⟩ : K) ∈ Submodule.span Q (range α) :=
      Submodule.span_mono (s := range b) (range_subset_iff.2 fun j => show b j ∈ range α from ⟨j.castLE le, dif_pos j.2⟩) (b.span_eq.ge trivial)
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun Q).1 this
    exact ⟨e, fun _ => by simpa [Algebra.smul_def] using congrArg Subtype.val he.symm⟩
  · exact ⟨0, fun c => (m c).elim⟩

theorem w903254 {F E μ : Type} [Field F] [Field E] [Algebra F E] (w : μ → E) :
    IntermediateField.adjoin F (range fun i => (⟨w i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩ : IntermediateField.adjoin F (range w))) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← range_comp]
  rfl

theorem w287822 {F G μ : Type} [Field F] [Field G] (β : F →+* G) (g : μ → G) : ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (ρ : E →+* G)
    (y : μ → E), IntermediateField.adjoin F (range y) = ⊤ ∧ (∀ i, ρ (y i) = g i) ∧ ∀ c, ρ (algebraMap F E c) = β c :=
  letI := β.toAlgebra
  ⟨IntermediateField.adjoin F (range g), _, _, (IntermediateField.val _).toRingHom, _, w903254 g, fun _ => rfl, fun _ => rfl⟩

section
variable {k F G E σ : Type} [Field k] [Field F] [Field G] [Field E] {B : ℕ → Type} [∀ n, Field (B n)] {ϖ : (∀ n, B n) →+* G}

theorem w977758.v964276 (h : w977758 ϖ) (u v : ∀ n, B n) (v0 : ∀ n, v n ≠ 0) : ϖ u / ϖ v = ϖ fun n => u n / v n := by
  rw [div_eq_iff fun z => ((h.ker v).1 z).exists.elim v0, ← map_mul]
  exact congrArg ϖ (funext fun n => (div_mul_cancel₀ _ (v0 n)).symm)

theorem w487973 [∀ n, Algebra k (B n)] [Algebra F E] {π : (ℕ → k) →+* F} (ρ : E →+* G)
    (h : ∀ f, ρ (algebraMap F E (π f)) = ϖ fun n => algebraMap k (B n) (f n)) {z : ∀ n, σ → B n} {y : σ → E}
    (hy : ∀ i, ρ (y i) = ϖ fun n => z n i) (Q : MvPolynomial σ (ℕ → k)) :
    ρ (aeval y (MvPolynomial.map π Q)) = ϖ fun n => aeval (z n) (MvPolynomial.map (Pi.evalRingHom (fun _ => k) n) Q) := by
  simp only [aeval_def, eval₂_map]
  exact w418405 ρ h hy Q

theorem w977758.v814383 {A : ℕ → Type} [∀ n, Field (A n)] [∀ n, Algebra (A n) k] {Ω : Type} [Field Ω] [Algebra Ω F] {π : (ℕ → k) →+* F}
    (l : w977758 π) {π₀ : (∀ n, A n) →+* Ω} (h : ∀ f, algebraMap Ω F (π₀ f) = π fun n => algebraMap _ k (f n)) {d : ℕ}
    (K : ∀ n, IntermediateField (A n) k) (hK : ∀ n, Module.rank (A n) (K n) ≤ d) :
    ∃ U : Submodule Ω F, U.FG ∧ ∀ x : ℕ → k, (∀ᶠ n in hyperfilter ℕ, x n ∈ K n) → π x ∈ U := by
  choose α e he using fun n => w223354 (K n) (hK n)
  refine ⟨_, Submodule.fg_span (finite_range fun j => π fun n => α n j), fun x hx => ?_⟩
  rw [(l.eq x (∑ j, (fun n => algebraMap _ k (e n (x n) j)) * fun n => α n j)).2
    (hx.mono fun n p => (he n _ p).trans (by rw [Finset.sum_apply]; rfl)), map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_mul, ← h, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

variable [∀ n, Algebra k (B n)] [Algebra F E] {π : (ℕ → k) →+* F} (l : w977758 π) (w570789 : w977758 ϖ) (ρ : E →+* G)
  (h : ∀ f, ρ (algebraMap F E (π f)) = ϖ fun n => algebraMap k (B n) (f n)) {ξ : ∀ n, σ → B n} {Y : ℕ → Set (σ → k)}
  (hξ : ∀ n P, aeval (ξ n) P = 0 ↔ ∀ x ∈ Y n, eval x P = 0)
include l w570789 h hξ

theorem v279909 {y : σ → E} (hy : ∀ i, ρ (y i) = ϖ fun n => ξ n i) {Z : ℕ → Set (σ → k)} (le : ∀ n, Z n ⊆ Y n)
    (w512847 : ∀ n (P : MvPolynomial σ k), P.totalDegree ≤ n → (∀ x ∈ Z n, eval x P = 0) → ∀ x ∈ Y n, eval x P = 0)
    (P : MvPolynomial σ F) (hP : aeval y P ≠ 0) : ∃ x : ℕ → σ → k, (∀ᶠ n in hyperfilter ℕ, x n ∈ Z n) ∧
      (∀ Q : MvPolynomial σ F, aeval y Q = 0 → aeval (fun i => π fun n => x n i) Q = 0) ∧ aeval (fun i => π fun n => x n i) P ≠ 0 := by
  obtain ⟨P, rfl⟩ := map_surjective π l.w069986 P
  have : ∀ᶠ n in hyperfilter ℕ, ∃ x, x ∈ Z n ∧ eval x (MvPolynomial.map (Pi.evalRingHom (fun _ => k) n) P) ≠ 0 := by
    filter_upwards [Ultrafilter.eventually_not.2 fun z => hP ((map_eq_zero ρ).1 ((w487973 ρ h hy P).trans ((w570789.ker _).2 z))),
      w053006 P.totalDegree] with n p q
    by_contra! c
    exact p ((hξ n _).2 (w512847 n _ (le_trans (Finset.sup_mono (support_map_subset _ _)) q) c))
  obtain ⟨x, hx⟩ := this.choice
  have e := w487973 (B := fun _ => k) (ϖ := π) (π := π) (RingHom.id F) (fun _ => rfl) (z := x) (y := fun i => π fun n => x n i) fun _ => rfl
  refine ⟨x, hx.mono fun _ p => p.1, fun Q hQ => ?_, fun z => ?_⟩
  · obtain ⟨Q, rfl⟩ := map_surjective π l.w069986 Q
    refine (e Q).trans ((l.ker _).2 ?_)
    filter_upwards [hx, (w570789.ker _).1 ((w487973 ρ h hy Q).symm.trans ((map_eq_zero ρ).2 hQ))] with n p q using (hξ n _).1 q _ (le n p.1)
  · obtain ⟨n, p, q⟩ := (hx.and ((l.ker _).1 ((e P).symm.trans z))).exists
    exact p.2 q

omit w570789 in
theorem v288850 [Finite σ] {μ : Type} [Finite μ] {δ : ℕ} {T : ℕ → Set (MvPolynomial σ k)} (hT : ∀ n, ∀ A ∈ T n, A.totalDegree ≤ δ)
    (hY : ∀ n, Y n = {x | ∀ A ∈ T n, eval x A = 0}) {a : ℕ → μ → MvPolynomial σ k} {b : ℕ → MvPolynomial σ k}
    (ha : ∀ n i, (a n i).totalDegree ≤ δ) (hb : ∀ n, (b n).totalDegree ≤ δ) (w277002 : ∀ n, aeval (ξ n) (b n) ≠ 0) (o : μ) (ho : ∀ n, a n o = 1)
    {y : σ ⊕ μ → E} (hy : ∀ i, ρ (y i) = ϖ fun n => Sum.elim (ξ n) (fun i => aeval (ξ n) (a n i) / aeval (ξ n) (b n)) i)
    (x : ℕ → σ ⊕ μ → k) (hx : ∀ Q : MvPolynomial (σ ⊕ μ) F, aeval y Q = 0 → aeval (fun i => π fun n => x n i) Q = 0) :
    ∀ᶠ n in hyperfilter ℕ, ∀ P : MvPolynomial (σ ⊕ μ) k,
      aeval (Sum.elim (ξ n) fun i => aeval (ξ n) (a n i) / aeval (ξ n) (b n)) P = 0 → aeval (x n) P = 0 := by
  have e := w487973 (B := fun _ => k) (ϖ := π) (π := π) (RingHom.id F) (fun _ => rfl) (z := x) (y := fun i => π fun n => x n i) fun _ => rfl
  have key (Q) (hQ : ∀ n, aeval (Sum.elim (ξ n) fun i => aeval (ξ n) (a n i) / aeval (ξ n) (b n))
      (MvPolynomial.map (Pi.evalRingHom (fun _ => k) n) Q) = 0) :=
    (l.ker _).1 ((e Q).symm.trans (hx _ ((map_eq_zero ρ).1 ((w487973 ρ h hy Q).trans ((congrArg ϖ (funext hQ)).trans (map_zero ϖ))))))
  have : ∀ n, ∃ A : MvPolynomial σ k, A.totalDegree ≤ δ ∧ aeval (ξ n) A = 0 ∧ (eval (x n ∘ .inl) A = 0 → x n ∘ .inl ∈ Y n) := fun n => by
    by_cases m : ∀ A ∈ T n, eval (x n ∘ .inl) A = 0
    · exact ⟨0, by simp, map_zero _, fun _ => (hY n).ge m⟩
    · push Not at m
      obtain ⟨A, w636913, ne⟩ := m
      exact ⟨A, hT n A w636913, (hξ n A).2 fun z hz => (hY n).le hz A w636913, fun z => (ne z).elim⟩
  choose A A1 A2 w800264 using this
  obtain ⟨A', hA⟩ := v519385 δ A
  obtain ⟨b', hb'⟩ := v519385 δ b
  choose a' ha' using fun i => v519385 δ fun n => a n i
  have w456038 := key (rename .inl A') fun n => by rw [map_rename, hA n (A1 n), aeval_rename]; exact A2 n
  have w475049 (i) := key (X (.inr i) * rename .inl b' - rename .inl (a' i)) fun n => by
    simp only [map_sub, map_mul, map_X, map_rename, hb' n (hb n), ha' i n (ha n i), aeval_rename, aeval_X]
    exact sub_eq_zero.2 (div_mul_cancel₀ _ (w277002 n))
  filter_upwards [w456038, eventually_all.2 w475049] with n w087246 w105579
  simp only [map_sub, map_mul, map_X, map_rename, hA n (A1 n), hb' n (hb n), fun i => ha' i n (ha n i), aeval_rename, aeval_X,
    sub_eq_zero] at w087246 w105579
  refine clear (ξ := ξ n) (τ := x n ∘ .inl) (fun Q z => (hξ n Q).1 z _ (w800264 n w087246)) fun i => ?_
  cases i with
  | inl i => exact ⟨X i, 1, by simp, by simp, by simp⟩
  | inr i => exact ⟨a n i, b n, right_ne_zero_of_mul (by rw [w105579 o, ho, map_one]; exact one_ne_zero), div_mul_cancel₀ _ (w277002 n), w105579 i⟩

omit hξ in
theorem spec [Finite σ] [Algebra k F] [Algebra k E] [IsScalarTower k F E] (hk : ∀ r, algebraMap k F r = π fun _ => r) {y : σ → E}
    (hy : ∀ i, ρ (y i) = ϖ fun n => ξ n i) (pt : ∀ x : ℕ → σ → k,
      (∀ Q : MvPolynomial σ F, aeval y Q = 0 → aeval (fun i => π fun n => x n i) Q = 0) →
        ∀ᶠ n in hyperfilter ℕ, ∀ P : MvPolynomial σ k, aeval (ξ n) P = 0 → aeval (x n) P = 0) :
    ∃ S : Finset F, ∀ s : MvPolynomial S k, aeval (algebraMap F E ∘ Subtype.val) s ≠ 0 → ∃ (n : ℕ) (c : S → k), aeval c s ≠ 0 ∧
      (∀ P : MvPolynomial (S ⊕ σ) k, aeval (Sum.elim (algebraMap F E ∘ Subtype.val) y) P = 0 →
        aeval (Sum.elim (algebraMap k (B n) ∘ c) (ξ n)) P = 0) ∧
      ∀ x : σ → k, (∀ P : MvPolynomial (S ⊕ σ) k, aeval (Sum.elim (algebraMap F E ∘ Subtype.val) y) P = 0 → aeval (Sum.elim c x) P = 0) →
        ∀ P : MvPolynomial σ k, aeval (ξ n) P = 0 → aeval x P = 0 := by
  obtain ⟨S, hS⟩ := v010477 k F y
  choose c hc using fun i : S => l.w069986 i.1
  refine ⟨S, fun s s0 => ?_⟩
  have w926895 : ∀ᶠ n in hyperfilter ℕ, ¬ aeval (fun i => c i n) s = 0 := Ultrafilter.eventually_not.2 fun z => s0
    ((aeval_algebraMap_apply E Subtype.val s).trans ((map_eq_zero _).2 ((l.w418405 (RingHom.id F) (g := fun _ => algebraMap k k)
      (γ := algebraMap k F) hk (z := fun n i => c i n) (fun i => (hc i).symm) s).2 z)))
  have E2 := w570789.fin (k := k) ρ (fun r => by rw [IsScalarTower.algebraMap_apply k F E, hk, h])
    (y := Sum.elim (algebraMap F E ∘ Subtype.val) y) (z := fun n => Sum.elim (algebraMap k (B n) ∘ fun i => c i n) (ξ n)) fun i => by
    cases i with
    | inl i => exact (congrArg (fun z => ρ (algebraMap F E z)) (hc i).symm).trans (h _)
    | inr i => exact hy i
  have w209888 : ∀ᶠ n in hyperfilter ℕ, ∀ x : σ → k, (∀ P : MvPolynomial (S ⊕ σ) k, aeval (Sum.elim (algebraMap F E ∘ Subtype.val) y) P = 0 →
      aeval (Sum.elim (fun i => c i n) x) P = 0) → ∀ P : MvPolynomial σ k, aeval (ξ n) P = 0 → aeval x P = 0 := by
    by_contra z
    obtain ⟨x, hx⟩ := ((Ultrafilter.eventually_not.2 z).mono fun n p => not_forall.1 p).choice
    obtain ⟨n, p, q⟩ := (hx.and (pt x (hS _ fun P m =>
      (l.w418405 (RingHom.id F) (g := fun _ => algebraMap k k) (γ := algebraMap k F) hk
        (z := fun n => Sum.elim (fun i => c i n) (x n)) (fun i => by
          cases i with
          | inl i => exact (hc i).symm
          | inr i => rfl) P).2 (hx.mono fun n p => (Classical.not_imp.1 p).1 P m)))).exists
    exact p fun _ => q
  obtain ⟨n, e⟩ := (w926895.and (E2.and w209888)).exists
  exact ⟨n, _, e⟩

omit l hξ in
theorem v076777 [Finite σ] {μ : Type} {δ : ℕ} {a : ℕ → μ → MvPolynomial σ k} {b : ℕ → MvPolynomial σ k}
    (ha : ∀ n i, (a n i).totalDegree ≤ δ) (hb : ∀ n, (b n).totalDegree ≤ δ) (w277002 : ∀ n, aeval (ξ n) (b n) ≠ 0) {y : σ → E}
    (hy : ∀ i, ρ (y i) = ϖ fun n => ξ n i) : ∃ η : σ ⊕ μ → E, ∀ i, ρ (η i) =
      ϖ fun n => Sum.elim (ξ n) (fun i => aeval (ξ n) (a n i) / aeval (ξ n) (b n)) i := by
  obtain ⟨b', hb'⟩ := v519385 δ b
  choose a' ha' using fun o => v519385 δ fun n => a n o
  refine ⟨Sum.elim y fun o => aeval y (MvPolynomial.map π (a' o)) / aeval y (MvPolynomial.map π b'), fun i => ?_⟩
  cases i with
  | inl i => exact hy i
  | inr o =>
    rw [Sum.elim_inr, map_div₀, w487973 ρ h hy, w487973 ρ h hy]
    simp only [fun n => hb' n (hb n), fun n => ha' o n (ha n o)]
    exact w570789.v964276 _ _ w277002

omit hξ in
theorem const [Finite σ] {y : σ → E} (hy : ∀ i, ρ (y i) = ϖ fun n => ξ n i) (b : IntermediateField.adjoin F (range y) = ⊥) :
    ∃ n, IntermediateField.adjoin k (range (ξ n)) = ⊥ := by
  choose u hu using fun i => IntermediateField.mem_bot.1 (IntermediateField.adjoin_eq_bot_iff.1 b ⟨i, rfl⟩)
  choose f hf using fun i => l.w069986 (u i)
  obtain ⟨n, hn⟩ := (eventually_all.2 fun i => (w570789.eq _ _).1 ((h (f i)).symm.trans (by rw [hf, hu, hy]))).exists
  exact ⟨n, IntermediateField.adjoin_eq_bot_iff.2 (range_subset_iff.2 fun i => IntermediateField.mem_bot.2 ⟨_, hn i⟩)⟩
end

theorem w313267 (k : Type) {σ : Type} [Field k] {B : ℕ → Type} [∀ n, Field (B n)] [∀ n, Algebra k (B n)] (ξ : ∀ n, σ → B n) :
    ∃ (F G E : Type) (_ : Field F) (_ : Field G) (_ : Field E) (_ : Algebra F E) (_ : Algebra k F) (_ : Algebra k E) (_ : IsScalarTower k F E)
      (π : (ℕ → k) →+* F) (ϖ : (∀ n, B n) →+* G) (ρ : E →+* G) (y : σ → E), w977758 π ∧ w977758 ϖ ∧
      (∀ f, ρ (algebraMap F E (π f)) = ϖ fun n => algebraMap k (B n) (f n)) ∧ (∀ r, algebraMap k F r = π fun _ => r) ∧
      (∀ i, ρ (y i) = ϖ fun n => ξ n i) ∧ IntermediateField.adjoin F (range y) = ⊤ := by
  obtain ⟨F, _, π, l⟩ := w302246 fun _ => k
  obtain ⟨G, _, ϖ, w570789⟩ := w302246 B
  obtain ⟨β, hβ⟩ := l.map w570789 fun n => algebraMap k (B n)
  obtain ⟨E, _, _, ρ, y, top, hy, hρ⟩ := w287822 β fun i => ϖ fun n => ξ n i
  let := (π.comp (Pi.constRingHom ℕ k)).toAlgebra
  let := ((algebraMap F E).comp (algebraMap k F)).toAlgebra
  exact ⟨F, G, E, _, _, _, _, _, _, .of_algebraMap_eq' rfl, π, ϖ, ρ, y, l, w570789, fun f => (hρ _).trans (hβ f), fun _ => rfl, hy, top⟩

theorem w231378 {k F : Type} (E : Type) [Field k] [CharZero k] [Field F] [Field E] [Algebra F E] {π : (ℕ → k) →+* F} (l : w977758 π) {t : ℕ → Set k}
    (ht : ∀ n, AlgebraicIndepOn ℚ id (t n)) {d : ℕ} (K : ∀ n, IntermediateField (IntermediateField.adjoin ℚ (t n)) k)
    (hK : ∀ n, Module.rank (IntermediateField.adjoin ℚ (t n)) (K n) ≤ d) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : Algebra Ω F) (_ : Algebra Ω E) (_ : IsScalarTower Ω F E) (U : Submodule Ω F),
      (∀ S : Finset Ω, Nonempty (Algebra.adjoin ℚ (S : Set Ω) →ₐ[ℚ] ℚ)) ∧ U.FG ∧ ∀ x : ℕ → k, (∀ᶠ n in hyperfilter ℕ, x n ∈ K n) → π x ∈ U := by
  obtain ⟨Ω, _, π₀, l₀⟩ := w302246 fun n => IntermediateField.adjoin ℚ (t n)
  obtain ⟨γ, hγ⟩ := l₀.map l fun n => algebraMap _ k
  let := γ.toAlgebra
  let := ((algebraMap F E).comp γ).toAlgebra
  have : CharZero Ω := charZero_of_injective_ringHom (π₀.comp (algebraMap ℚ _)).injective
  obtain ⟨U, h⟩ := l.v814383 (π₀ := π₀) hγ K hK
  exact ⟨Ω, _, this, _, _, .of_algebraMap_eq' rfl, U, l₀.w715738 ht, h⟩

end w803620.w301416

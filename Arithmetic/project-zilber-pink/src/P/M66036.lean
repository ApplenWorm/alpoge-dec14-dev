import P.M07519

set_option autoImplicit false
noncomputable section
namespace w581521.v405338.w664428
open MvPolynomial Set
open w810138 (w478944)
open w810138.F (v827334 w357546 w255389 v343061 v246913 w348426 w810372)
section
variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
def w639849 (D : A) {ι : Type} (e : ι → R) : Prop := LinearIndependent A e ∧ ∀ r, ∃ N : ℕ, D ^ N • r ∈ Submodule.span A (range e)
theorem w341874 [IsDomain A] [Algebra.IsAlgebraic A R] {s : Set R} (f : s.Finite) (h : Algebra.adjoin A s = ⊤) :
    ∃ (D : A) (ι : Type) (_ : Fintype ι) (e : ι → R), D ≠ 0 ∧ w639849 D e := by
  classical
  obtain ⟨D, w109557, i⟩ := Algebra.IsAlgebraic.exists_integral_multiples A f.toFinset
  obtain ⟨t, ht⟩ := fg_adjoin_of_finite (f.image (D • ·)) (forall_mem_image.2 fun x u => i x (f.mem_toFinset.2 u))
  obtain ⟨I, l, k⟩ := exists_maximal_linearIndepOn A (Subtype.val : t → R)
  have : ∀ i : t, ∃ a : A, a ≠ 0 ∧ a • i.1 ∈ Submodule.span A (Subtype.val '' I) := fun i => by
    by_cases u : i ∈ I
    exacts [⟨1, one_ne_zero, Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, u, rfl⟩)⟩, k i u]
  choose a a0 a1 using this
  refine ⟨D * ∏ i, a i, I, Fintype.ofFinite _, _, mul_ne_zero w109557 (Finset.prod_ne_zero_iff.2 fun i _ => a0 i), l, fun r => ?_⟩
  obtain ⟨N, u⟩ : ∃ N : ℕ, D ^ N • r ∈ Algebra.adjoin A ((D • ·) '' s) := by
    induction (h.ge trivial : r ∈ Algebra.adjoin A s) using Algebra.adjoin_induction with
    | mem x u => exact ⟨1, Algebra.subset_adjoin ⟨x, u, by simp⟩⟩
    | algebraMap c => exact ⟨0, Subalgebra.smul_mem _ (Subalgebra.algebraMap_mem _ c) _⟩
    | add x y _ _ u v =>
      obtain ⟨N, u⟩ := u
      obtain ⟨M, v⟩ := v
      refine ⟨N + M, ?_⟩
      rw [smul_add, pow_add, mul_smul _ _ y, mul_comm, mul_smul]
      exact add_mem (Subalgebra.smul_mem _ u _) (Subalgebra.smul_mem _ v _)
    | mul x y _ _ u v =>
      obtain ⟨N, u⟩ := u
      obtain ⟨M, v⟩ := v
      exact ⟨N + M, by rw [pow_add, ← smul_mul_smul_comm]; exact mul_mem u v⟩
  refine ⟨N + 1, ?_⟩
  rw [show (D * ∏ i, a i) ^ (N + 1) = (D * (∏ i, a i) ^ N) * ((∏ i, a i) * D ^ N) by ring, mul_smul, mul_smul _ _ r, ← image_eq_range]
  refine Submodule.smul_mem _ _ ((Submodule.span_le (p := (Submodule.span A _).comap (LinearMap.lsmul A R (∏ i, a i)))).2
    (fun x v => ?_) (ht.ge u))
  show (∏ i, a i) • x ∈ Submodule.span A _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ ⟨x, v⟩), mul_smul]
  exact Submodule.smul_mem _ _ (a1 ⟨x, v⟩)
variable {D : A} {ι : Type} [Fintype ι] {e : ι → R} (G : w639849 D e)
include G
theorem w639849.co (r : R) : ∃ (N : ℕ) (c : ι → A), ∑ i, c i • e i = D ^ N • r :=
  (G.2 r).imp fun _ u => (Submodule.mem_span_range_iff_exists_fun A).1 u
theorem w639849.v105279 {p : Ideal A} [p.IsPrime] {m : Ideal R} [m.IsPrime] (h : p ≤ m.comap (algebraMap A R)) (d : algebraMap A R D ∉ m) :
    ∃ q : Ideal R, q.IsPrime ∧ q ≤ m ∧ q.comap (algebraMap A R) = p := by
  have k : ∀ x ∈ p • (⊤ : Submodule A R), ∃ (N : ℕ) (c : ι → A), (∀ i, c i ∈ p) ∧ ∑ i, c i • e i = D ^ N • x := fun x u => by
    refine Submodule.smul_induction_on u (fun a v r _ => ?_) ?_
    · obtain ⟨N, c, w⟩ := G.co r
      exact ⟨N, fun i => a * c i, fun i => p.mul_mem_right _ v, by simp only [mul_smul, ← Finset.smul_sum, w]; exact smul_comm _ _ _⟩
    · rintro x y ⟨N, c, u, w⟩ ⟨M, c', u', w'⟩
      refine ⟨N + M, fun i => D ^ M * c i + D ^ N * c' i, fun i => add_mem (p.mul_mem_left _ (u i)) (p.mul_mem_left _ (u' i)), ?_⟩
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, w, w', pow_add, smul_add, smul_comm (D ^ M) (D ^ N)]
  obtain ⟨q, w087246, w105579, w358612⟩ := (p.map (algebraMap A R)).exists_le_prime_disjoint (p.primeCompl.map (algebraMap A R) ⊔ m.primeCompl)
    (disjoint_left.2 fun x u v => by
      obtain ⟨_, ⟨a, a0, rfl⟩, s, s0, rfl⟩ := Submonoid.mem_sup.1 v
      obtain ⟨N, c, c1, c2⟩ := k _ ((Ideal.smul_top_eq_map p).ge u)
      obtain ⟨M, c', w⟩ := G.co s
      have z := Fintype.linearIndependent_iff.1 G.1 (fun i => D ^ M * c i - D ^ N * a * c' i) (by
        simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, c2, w, ← Algebra.smul_def]
        module)
      have : D ^ M • s ∈ m := w ▸ sum_mem fun i _ => Algebra.smul_def (c' i) (e i) ▸ m.mul_mem_right _ (h
        ((Ideal.IsPrime.mem_or_mem ‹_› (sub_eq_zero.1 (z i) ▸ p.mul_mem_left _ (c1 i))).resolve_left fun y =>
          (Ideal.IsPrime.mem_or_mem ‹_› y).elim (fun y => d (h (Ideal.IsPrime.mem_of_pow_mem ‹_› N y))) a0))
      rw [Algebra.smul_def, map_pow] at this
      exact (Ideal.IsPrime.mem_or_mem ‹_› this).elim (fun y => d (Ideal.IsPrime.mem_of_pow_mem ‹_› M y)) s0)
  exact ⟨q, w087246, fun x u => by_contra fun v => disjoint_left.1 w358612 u (Submonoid.mem_sup_right v), le_antisymm (fun x u => by_contra fun v =>
    disjoint_left.1 w358612 u (Submonoid.mem_sup_left ⟨x, v, rfl⟩)) (Ideal.map_le_iff_le_comap.1 w105579)⟩
theorem w639849.w312980 {σ : Type} [Fintype σ] (ψ : σ → R →* ℂ) (ad : ∀ s x y, ψ s (x + y) = ψ s x + ψ s y) (i : Function.Injective ψ)
    (h : ∀ s s' a, ψ s (algebraMap A R a) = ψ s' (algebraMap A R a)) (d : ∀ s, ψ s (algebraMap A R D) ≠ 0) :
    Fintype.card σ ≤ Fintype.card ι := by
  rw [← Module.finrank_fintype_fun_eq_card ℂ (η := ι)]
  refine LinearIndependent.fintype_card_le_finrank (b := fun s i => ψ s (e i)) (Fintype.linearIndependent_iff.2 fun g u s₀ =>
    Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom R ℂ).comp ψ i) g (funext fun r => ?_) s₀)
  obtain ⟨N, c, w⟩ := G.co r
  have k : ∀ s, ψ s₀ (algebraMap A R D) ^ N * ψ s r = ∑ i, ψ s₀ (algebraMap A R (c i)) * ψ s (e i) := fun s => by
    have := map_sum (AddMonoidHom.mk' (ψ s) (ad s)) (fun i => c i • e i) Finset.univ
    rw [w] at this
    simpa only [AddMonoidHom.mk'_apply, Algebra.smul_def, map_mul, map_pow, h s s₀] using this
  refine (mul_eq_zero_iff_left (pow_ne_zero N (d s₀))).1 ?_
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Finset.mul_sum, mul_left_comm _ (g _), k]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm _ (g _), Pi.zero_apply, mul_zero] using
    congrArg (ψ s₀ (algebraMap A R (c i)) * · i) u
end
theorem v042171 {K R ι : Type} [Fintype ι] [CommRing K] [IsDomain K] [CommRing R] [IsDomain R] [Algebra K R] [FaithfulSMul K R] (v : ι → R)
    (h : Algebra.adjoin K (range v) = ⊤) : ∃ (m : ℕ) (j : Fin m → ι), IsTranscendenceBasis K (v ∘ j) := by
  have : Algebra.IsAlgebraic (Algebra.adjoin K (range v)) R := ⟨fun x => isAlgebraic_algebraMap (⟨x, h.ge trivial⟩ : Algebra.adjoin K (range v))⟩
  obtain ⟨t, s, b⟩ := exists_isTranscendenceBasis_subset (R := K) (range v)
  have := ((finite_range v).subset s).fintype
  choose j e using fun x : t => s x.2
  refine ⟨_, j ∘ (Fintype.equivFin t).symm, ?_⟩
  rw [← Function.comp_assoc, show v ∘ j = Subtype.val from funext e]
  exact (isTranscendenceBasis_equiv _).2 b
variable {κ κ' : Type} {P : MvPolynomial κ ℂ} {k : ℕ}
theorem w387345 (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  simp only [eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m u => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [mul_left_comm, ← h (mem_support_iff.1 u)]
  simp [Finsupp.weight_apply, Finsupp.sum]
theorem w157548 (h : P.IsHomogeneous k) {s : ℂ} (s0 : s ≠ 0) (x : κ → ℂ) : eval (fun c => x c / s) P = 0 ↔ eval x P = 0 := by
  rw [show (fun c => x c / s) = s⁻¹ • x from funext fun c => div_eq_inv_mul _ _, w387345 h, mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero s0))]
theorem w475112 (P : MvPolynomial κ ℂ) (c₀ : κ) : ∃ (n : ℕ) (Q : MvPolynomial κ ℂ), Q.IsHomogeneous n ∧
    ∀ x : κ → ℂ, eval x Q ≠ 0 ↔ x c₀ ≠ 0 ∧ eval (fun c => x c / x c₀) P ≠ 0 := by
  have h : (∑ i ∈ Finset.range (P.totalDegree + 1), X c₀ ^ (P.totalDegree - i) * homogeneousComponent i P).IsHomogeneous P.totalDegree :=
    IsHomogeneous.sum _ _ _ fun i u => by
      simpa [Nat.lt_succ_iff.1 (Finset.mem_range.1 u)] using ((isHomogeneous_X ℂ c₀).pow (P.totalDegree - i)).mul
        (homogeneousComponent_isHomogeneous i P)
  refine ⟨_, _, (isHomogeneous_X ℂ c₀).mul h, fun x => ?_⟩
  rw [map_mul, eval_X, mul_ne_zero_iff]
  refine and_congr_right fun u => not_congr ((w157548 h u x).symm.trans ?_)
  conv_rhs => rw [← sum_homogeneousComponent P]
  simp [u]
theorem w005356 [Fintype κ] [Fintype κ'] (𝒯 : Finset (Finset κ)) (w942810 : Finset (Finset κ')) : ∃ 𝒮 : Finset (Finset (κ × κ')), ∀ w : κ × κ' → ℂ,
    (∃ S ∈ 𝒮, ∏ i ∈ S, w i ≠ 0) ↔ ∃ T ∈ 𝒯, ∃ T' ∈ w942810, ∃ a b, ∀ i k, i = a ∨ i ∈ T → k = b ∨ k ∈ T' → w (i, k) ≠ 0 := by
  classical
  refine ⟨Finset.univ.filter fun S => ∃ T ∈ 𝒯, ∃ T' ∈ w942810, ∃ a b, S = insert a T ×ˢ insert b T', fun w => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.prod_ne_zero_iff, ← Finset.mem_insert]
  exact ⟨fun ⟨_, ⟨T, t, T', t', a, b, e⟩, p⟩ => ⟨T, t, T', t', a, b, fun i k u v => p _ (e.ge (Finset.mk_mem_product u v))⟩,
    fun ⟨T, t, T', t', a, b, p⟩ => ⟨_, ⟨T, t, T', t', a, b, rfl⟩, fun i u => p _ _ (Finset.mem_product.1 u).1 (Finset.mem_product.1 u).2⟩⟩
theorem w228768 {A A' B : Type} [Fintype κ] [Fintype κ'] {X : Set A} {X' : Set A'} {Y : Set B} {j : A → A' → B} {θ : A → κ → ℂ}
    {θ' : A' → κ' → ℂ} {η : B → κ × κ' → ℂ} {𝒯 w942810} (m : v827334 X θ 𝒯) (m' : v827334 X' θ' w942810) (o : ∀ z, ∃ x y, z = j x y)
    (h : ∀ x y, (j x y ∈ Y ↔ x ∈ X ∧ y ∈ X') ∧ ∀ p, η (j x y) p = θ x p.1 * θ' y p.2) : ∃ 𝒮, v827334 Y η 𝒮 := by
  obtain ⟨𝒮, c⟩ := w005356 𝒯 w942810
  have c' : ∀ z ∈ Y, ∃ T ∈ 𝒯, ∃ T' ∈ w942810, ∃ a b, ∀ i k, i = a ∨ i ∈ T → k = b ∨ k ∈ T' → η z (i, k) ≠ 0 := fun z u => by
    obtain ⟨x, y, rfl⟩ := o z
    obtain ⟨u, v⟩ := (h x y).1.1 u
    obtain ⟨T, t, p⟩ := m.w344779 x u
    obtain ⟨T', t', p'⟩ := m'.w344779 y v
    obtain ⟨a, q⟩ := Function.ne_iff.1 (m.ne x u)
    obtain ⟨b, q'⟩ := Function.ne_iff.1 (m'.ne y v)
    rw [Finset.prod_ne_zero_iff] at p p'
    exact ⟨T, t, T', t', a, b, fun i k w w' => ((h x y).2 _).trans_ne (mul_ne_zero (w.elim (fun e => by rw [e]; exact q) (p i))
      (w'.elim (fun e => by rw [e]; exact q') (p' k)))⟩
  refine ⟨𝒮, fun z u => ?_, fun z u => (c _).2 (c' z u), fun w _ s z => ?_⟩
  · obtain ⟨_, -, _, -, a, b, v⟩ := c' z u
    exact Function.ne_iff.2 ⟨(a, b), v a b (.inl rfl) (.inl rfl)⟩
  obtain ⟨T, t, T', t', a, b, p⟩ := (c w).1 s
  have w579066 := p a b (.inl rfl) (.inl rfl)
  replace z : ∀ k (P : MvPolynomial (κ × κ') ℂ), P.IsHomogeneous k → (∀ x ∈ X, ∀ y ∈ X', eval (fun p => θ x p.1 * θ' y p.2) P = 0) →
      eval w P = 0 := fun k P u v => z k P u fun τ q => by
    obtain ⟨x, y, rfl⟩ := o τ
    rw [funext (h x y).2]; exact v x ((h x y).1.1 q).1 y ((h x y).1.1 q).2
  obtain ⟨x, u, s, s0, e⟩ := m.image (w ∘ (·, b)) (Function.ne_iff.2 ⟨a, w579066⟩) ⟨T, t, Finset.prod_ne_zero_iff.2 fun i v =>
    p i b (.inr v) (.inl rfl)⟩ fun k P q v => by
      rw [← eval_rename]
      refine z k _ q.rename_isHomogeneous fun x u y _ => ?_
      rw [eval_rename, show ((fun p : κ × κ' => θ x p.1 * θ' y p.2) ∘ (·, b)) = θ' y b • θ x from funext fun _ => mul_comm _ _, w387345 q, v x u,
        mul_zero]
  obtain ⟨y, u', s', w906271, e'⟩ := m'.image (w ∘ (a, ·)) (Function.ne_iff.2 ⟨b, w579066⟩) ⟨T', t', Finset.prod_ne_zero_iff.2 fun i v =>
    p a i (.inl rfl) (.inr v)⟩ fun k P q v => by
      rw [← eval_rename]
      refine z k _ q.rename_isHomogeneous fun x _ y u => ?_
      rw [eval_rename, show ((fun p : κ × κ' => θ x p.1 * θ' y p.2) ∘ (a, ·)) = θ x a • θ' y from rfl, w387345 q, v y u, mul_zero]
  refine ⟨j x y, (h x y).1.2 ⟨u, u'⟩, s * s' / w (a, b), div_ne_zero (mul_ne_zero s0 w906271) w579066, funext fun i => ?_⟩
  have := z 2 _ (((isHomogeneous_X ℂ i).mul (isHomogeneous_X ℂ (a, b))).sub ((isHomogeneous_X ℂ (i.1, b)).mul (isHomogeneous_X ℂ (a, i.2))))
    fun x _ y _ => by simp only [map_sub, map_mul, eval_X]; ring
  simp only [map_sub, map_mul, eval_X, show w (i.1, b) = s * θ x i.1 from congrFun e i.1, show w (a, i.2) = s' * θ' y i.2 from congrFun e' i.2] at this
  rw [Pi.smul_apply, (h x y).2, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff w579066]
  linear_combination this
theorem w058800 {A B R : Type} [CommRing A] [IsDomain A] [CommRing B] [CommRing R] [Algebra B R] [Algebra A R] [Algebra.IsAlgebraic A R]
    {m : ℕ} (y : Fin m → R) (T : MvPolynomial (Fin m) B ≃+* A) (E : ∀ a, algebraMap A R (T a) = aeval y a) {s : Set R} (f : s.Finite)
    (h : Algebra.adjoin A s = ⊤) : ∃ (c : ℕ) (D : A), D ≠ 0 ∧ (∀ ψ : R →+* ℂ, ψ (algebraMap A R D) ≠ 0 → ∃ q : Ideal R, q.IsPrime ∧
      (∀ x ∈ q, ψ x = 0) ∧ ∀ a : MvPolynomial (Fin m) B, aeval y a ∈ q ↔ map (ψ.comp (algebraMap B R)) a = 0) ∧
    (m = 0 → ∀ (σ : Type) [Fintype σ] (ψ : σ → R →+* ℂ), Function.Injective ψ →
      (∀ s s' a, ψ s (algebraMap B R a) = ψ s' (algebraMap B R a)) → (∀ s, ψ s (algebraMap A R D) ≠ 0) → Fintype.card σ ≤ c) := by
  obtain ⟨D, ι, _, ε, w109557, G⟩ := w341874 f h
  refine ⟨Fintype.card ι, D, w109557, fun ψ d => ?_, fun z σ _ ψ w o d => ?_⟩
  · obtain ⟨p, p1, p2⟩ : ∃ p : Ideal A, p.IsPrime ∧ ∀ a, T a ∈ p ↔ map (ψ.comp (algebraMap B R)) a = 0 :=
      ⟨_, RingHom.ker_isPrime ((map (ψ.comp (algebraMap B R))).comp T.symm.toRingHom), fun a => by simp [RingHom.mem_ker]⟩
    have := RingHom.ker_isPrime ψ
    obtain ⟨q, w087246, w105579, rfl⟩ := G.v105279 (p := p) (m := RingHom.ker ψ) (fun a w => by
      obtain ⟨a, rfl⟩ := T.surjective a
      rw [Ideal.mem_comap, RingHom.mem_ker, E, map_aeval, coe_eval₂Hom, ← eval_map, (p2 a).1 w, map_zero]) d
    exact ⟨q, w087246, w105579, fun a => by rw [← p2, Ideal.mem_comap, E]⟩
  · subst z
    refine G.w312980 (fun s => (ψ s : R →* ℂ)) (fun s => (ψ s).map_add) (fun s s' y => w (RingHom.coe_monoidHom_injective y)) (fun s s' a => ?_) d
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [E, eq_C_of_isEmpty a, aeval_C]
    exact o s s' _
theorem w432227 (A : Type) {B R : Type} [CommRing A] [CommRing B] [CommRing R] [Algebra B R] [Algebra A R] [Algebra B A] [IsScalarTower B A R]
    {s : Set R} (h : Algebra.adjoin B s = ⊤) : Algebra.adjoin A s = ⊤ := eq_top_iff.2 fun x _ =>
  Algebra.adjoin_le (S := (Algebra.adjoin A s).restrictScalars B) (fun _ u => Algebra.subset_adjoin (R := A) u) (h.ge (Algebra.mem_top (x := x)))
theorem w665999 {B R : Type} [Fintype κ] [CommRing B] [IsDomain B] [CommRing R] [IsDomain R] [Algebra B R] [FaithfulSMul B R] (v : κ → R)
    (h : Algebra.adjoin B (range v) = ⊤) : ∃ (m c : ℕ) (j : Fin m → κ) (D : R), D ≠ 0 ∧ Algebra.trdeg B R = m ∧
    (∀ ψ : R →+* ℂ, ψ D ≠ 0 → ∃ q : Ideal R, q.IsPrime ∧ (∀ x ∈ q, ψ x = 0) ∧ ∀ a : MvPolynomial (Fin m) B, aeval (v ∘ j) a ∈ q ↔
      map (ψ.comp (algebraMap B R)) a = 0) ∧ (m = 0 → ∀ (σ : Type) [Fintype σ] (ψ : σ → R →+* ℂ), Function.Injective ψ →
      (∀ s s' a, ψ s (algebraMap B R a) = ψ s' (algebraMap B R a)) → (∀ s, ψ s D ≠ 0) → Fintype.card σ ≤ c) := by
  obtain ⟨m, j, b⟩ := v042171 v h
  have := b.isAlgebraic
  obtain ⟨c, D, w109557, k⟩ := w058800 (A := Algebra.adjoin B (range (v ∘ j))) (v ∘ j) b.1.aevalEquiv.toRingEquiv b.1.algebraMap_aevalEquiv (finite_range v) (w432227 _ h)
  exact ⟨m, c, j, _, fun z => w109557 (Subtype.ext z), b.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin m), k⟩
theorem v537254 {R : Type} [Fintype κ] [Fintype κ'] [CommRing R] [IsDomain R] [Algebra ℂ R] (u : κ → R) (v : κ' → R)
    (h : Algebra.adjoin ℂ (range u ∪ range v) = ⊤) : ∃ (r m c : ℕ) (i : Fin r → κ) (j : Fin m → κ') (D : R), D ≠ 0 ∧
    AlgebraicIndependent ℂ (u ∘ i) ∧ (∀ s (x : Fin s → R), AlgebraicIndependent ℂ x → s ≤ r + m) ∧
    (∀ ψ : R →ₐ[ℂ] ℂ, ψ D ≠ 0 → ∃ q : Ideal R, q.IsPrime ∧ (∀ x ∈ q, ψ x = 0) ∧ (∀ a, u a - algebraMap ℂ R (ψ (u a)) ∈ q) ∧
      ∀ Q : MvPolynomial (Fin m) ℂ, aeval (v ∘ j) Q ∈ q → Q = 0) ∧ (m = 0 → ∀ (σ : Type) [Fintype σ] (ψ : σ → R →ₐ[ℂ] ℂ),
      Function.Injective ψ → (∀ s s' a, ψ s (u a) = ψ s' (u a)) → (∀ s, ψ s D ≠ 0) → Fintype.card σ ≤ c) := by
  obtain ⟨B, u', e, h1, h2⟩ : ∃ (B : Subalgebra ℂ R) (u' : κ → B), (∀ a, u' a = u a) ∧ Algebra.adjoin ℂ (range u') = ⊤ ∧
      Algebra.adjoin B (range v) = ⊤ := ⟨Algebra.adjoin ℂ (range u), fun a => ⟨u a, Algebra.subset_adjoin ⟨a, rfl⟩⟩, fun _ => rfl,
    eq_top_iff.2 (Algebra.adjoin_adjoin_coe_preimage.ge.trans (Algebra.adjoin_mono fun _ ⟨a, e⟩ => ⟨a, Subtype.ext e⟩)),
    eq_top_iff.2 fun x _ => (Algebra.adjoin_union_eq_adjoin_adjoin ℂ _ _).le (h.ge trivial)⟩
  have := (faithfulSMul_iff_algebraMap_injective ℂ B).2 (algebraMap ℂ B).injective
  obtain ⟨r, i, b⟩ := v042171 u' h1
  obtain ⟨m, c, j, D, w109557, t, c1, c2⟩ := w665999 v h2
  refine ⟨r, m, c, i, j, D, w109557, ?_, fun s x w => ?_, fun ψ d => (c1 ψ.toRingHom d).imp fun q y => ⟨y.1, y.2.1, fun a => ?_, fun Q w => ?_⟩,
    fun z σ _ ψ w o => c2 z σ (fun s => (ψ s).toRingHom) (fun s s' y => w (AlgHom.coe_ringHom_injective y)) fun s s' => ?_⟩
  · rw [← show B.val ∘ u' ∘ i = u ∘ i from funext fun a => e (i a)]
    exact b.1.map' Subtype.val_injective
  · have := w.cardinalMk_le_trdeg
    rw [← trdeg_add_eq ℂ B, ← b.cardinalMk_eq_trdeg, t, Cardinal.mk_fin, Cardinal.mk_fin] at this
    exact_mod_cast this
  · have := (y.2.2 (C (u' a - algebraMap ℂ B (ψ (u a))))).2 (by
      rw [map_C, map_sub, ← e]; exact (congrArg C (sub_eq_zero.2 (ψ.commutes _).symm)).trans C_0)
    rw [aeval_C, map_sub] at this
    exact (congrArg (· - _ ∈ q) (e a)).mp this
  · have := (y.2.2 (map (algebraMap ℂ B) Q)).1 (by rwa [aeval_map_algebraMap])
    rwa [map_map, show (ψ.toRingHom.comp (algebraMap B R)).comp (algebraMap ℂ B) = RingHom.id ℂ from RingHom.ext ψ.commutes, map_id] at this
  · exact AlgHom.congr_fun (AlgHom.ext_of_adjoin_eq_top (φ₁ := (ψ s).comp B.val) (φ₂ := (ψ s').comp B.val) h1
      (forall_mem_range.2 fun a => (congrArg (ψ s) (e a)).trans ((o s s' a).trans (congrArg (ψ s') (e a)).symm)))
theorem w390991 {P : Ideal (MvPolynomial κ ℂ)} {r : ℕ} {j : Fin r → κ} :
    w810372 P j ↔ AlgebraicIndependent ℂ fun i => Ideal.Quotient.mkₐ ℂ P (X (j i)) := by
  refine (forall_congr' fun Q => imp_congr_left ?_).trans algebraicIndependent_iff.symm
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← comp_aeval_apply, rename_eq_aeval]
  rfl
theorem w972899 [Fintype κ] [Fintype κ'] (w456038 : w810138.F.v575289) {P : Ideal (MvPolynomial (κ × κ') ℂ)} (p : P.IsPrime) {a b}
    (h : ∀ p, X p - X (p.1, b) * X (a, p.2) ∈ P) : ∃ (r m c : ℕ) (i : Fin r → κ), ∃ D ∉ P, (w810372 P fun k => (i k, b)) ∧ w348426 P ≤ r + m ∧
    (∀ w : κ × κ' → ℂ, (∀ G ∈ P, aeval w G = 0) → aeval w D ≠ 0 → ∃ P' : Ideal (MvPolynomial κ' ℂ), P'.IsPrime ∧ m ≤ w348426 P' ∧
      (∀ Q ∈ P', aeval (fun k => w (a, k)) Q = 0) ∧ ∀ G ∈ P, aeval (fun p : κ × κ' => C (w (p.1, b)) * X p.2) G ∈ P') ∧
    (m = 0 → ∀ (σ : Type) [Fintype σ] (w : σ → κ × κ' → ℂ), Function.Injective w → (∀ s, ∀ G ∈ P, aeval (w s) G = 0) →
      (∀ s s' i, w s (i, b) = w s' (i, b)) → (∀ s, aeval (w s) D ≠ 0) → Fintype.card σ ≤ c) := by
  have z : ∀ G, Ideal.Quotient.mkₐ ℂ P G = 0 ↔ G ∈ P := fun _ => Ideal.Quotient.eq_zero_iff_mem
  have ev : ∀ w : κ × κ' → ℂ, (∀ G ∈ P, aeval w G = 0) → ∃ ψ : (_ ⧸ P) →ₐ[ℂ] ℂ, ∀ G, ψ (Ideal.Quotient.mkₐ ℂ P G) = aeval w G :=
    fun w u => ⟨Ideal.Quotient.liftₐ P _ u, fun _ => rfl⟩
  have w592866 := Ideal.Quotient.mkₐ_surjective ℂ P
  have ii := @w390991 _ P
  generalize Ideal.Quotient.mkₐ ℂ P = π at z ev w592866 ii
  have w606797 : ∀ p, π (X p) = π (X (p.1, b)) * π (X (a, p.2)) := fun p => by rw [← map_mul, ← sub_eq_zero, ← map_sub, z]; exact h p
  obtain ⟨r, m, c, i, l, D, w109557, c1, c2, w915672, w905775⟩ := v537254 (fun i => π (X (i, b))) (fun k => π (X (a, k))) (eq_top_iff.2 fun x _ => by
    obtain ⟨x, rfl⟩ := w592866 x
    induction x using MvPolynomial.induction_on with
    | C c => exact π.commutes c ▸ Subalgebra.algebraMap_mem _ c
    | add x y u v => rw [map_add]; exact add_mem (u trivial) (v trivial)
    | mul_X x p u =>
      rw [map_mul, w606797]
      exact mul_mem (u trivial) (mul_mem (Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩)) (Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩))))
  obtain ⟨D, rfl⟩ := w592866 D
  refine ⟨r, m, c, i, D, mt (z D).2 w109557, ii.2 c1, (((w456038 _ P p).1 _).1 le_rfl).elim fun f g => c2 _ _ (ii.1 g), fun w u d => ?_,
    fun m0 σ _ w v u o d => ?_⟩
  · obtain ⟨ψ, e⟩ := ev w u
    obtain ⟨q, w087246, w105579, w358612, w862949⟩ := w915672 ψ (by rwa [e])
    obtain ⟨P', p', w694113⟩ : ∃ P' : Ideal (MvPolynomial κ' ℂ), P'.IsPrime ∧ ∀ Q, Q ∈ P' ↔ aeval (fun k => π (X (a, k))) Q ∈ q :=
      ⟨_, Ideal.comap_isPrime (aeval fun k => π (X (a, k))) q, fun _ => Ideal.mem_comap⟩
    refine ⟨P', p', ((w456038 _ _ p').1 m).2 ⟨l, fun Q v => w862949 Q (by rw [← aeval_rename]; exact (w694113 _).1 v)⟩, fun Q v => ?_, fun G g => ?_⟩
    · simpa only [comp_aeval_apply, e, aeval_X] using w105579 _ ((w694113 Q).1 v)
    · rw [w694113, ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℂ, ← map_zero (Ideal.Quotient.mkₐ ℂ q), ← (z G).2 g]
      refine AlgHom.congr_fun (algHom_ext (f := (Ideal.Quotient.mkₐ ℂ q).comp ((aeval _).comp (aeval _)))
        (g := (Ideal.Quotient.mkₐ ℂ q).comp π) fun p => ?_) G
      have := Ideal.Quotient.eq.2 (w358612 p.1)
      rw [e, aeval_X] at this
      simp only [AlgHom.comp_apply, aeval_X, map_mul, aeval_C, w606797 p, Ideal.Quotient.mkₐ_eq_mk, this]
  · choose ψ e using fun s => ev _ (u s)
    exact w905775 m0 σ ψ (fun s s' g => v (funext fun p => by rw [← aeval_X (R := ℂ) (w s) p, ← e, g, e, aeval_X]))
      (fun s s' i => by rw [e, e, aeval_X, aeval_X, o s s']) fun s => by rw [e]; exact d s
theorem w842271 {A : Type} [Fintype κ] (w475049 : w810138.F.v952115) (w595371 : w810138.F.w738794) {X : Set A} {θ : A → κ → ℂ} {𝒯} (M : v827334 X θ 𝒯)
    {P : Ideal (MvPolynomial κ ℂ)} (p : P.IsPrime) {y b} (u : y ∈ X) (t : θ y b ≠ 0) (s : w255389 θ b X ≤ P) (e : ∀ Q ∈ P, aeval (v343061 θ b y) Q = 0) :
    w810138.F.w989219 X (w357546 θ) (v246913 X θ P) ∧ y ∈ v246913 X θ P ∧ w810138.F.dim X (w357546 θ) (v246913 X θ P) = w348426 P := by
  obtain ⟨T, T1, w074002⟩ := M.w344779 y u
  obtain ⟨f1, f2⟩ := (((w475049 _ _ X θ 𝒯 M).2 b).2 P s).2 p ⟨T, T1, fun v => w074002 (by simpa [v343061, t] using e _ v)⟩
  have m : y ∈ v246913 X θ P := ⟨u, fun Q v _ g => (w157548 g t _).1 (e Q v)⟩
  exact ⟨f1, m, by rw [(w595371 _ _ X θ 𝒯 M).2 _ b f1 ⟨y, m, t⟩, f2]⟩
theorem w573453 {G : MvPolynomial (κ × κ') ℂ} (g : G.IsHomogeneous k) (x : κ → ℂ) {s : ℂ} (s0 : s ≠ 0) :
    (aeval (fun p : κ × κ' => C (x p.1 / s) * X p.2) G).IsHomogeneous (1 * k) ∧
      ∀ y, eval y (aeval (fun p : κ × κ' => C (x p.1 / s) * X p.2) G) = 0 → eval (fun p => x p.1 * y p.2) G = 0 :=
  ⟨g.aeval _ fun p => (isHomogeneous_X ℂ p.2).C_mul _, fun y h => (w157548 g s0 _).1 (by
    rw [← coe_aeval_eq_eval, RingHom.coe_coe, comp_aeval_apply] at h
    simpa [div_mul_eq_mul_div, aeval_eq_eval] using h)⟩
theorem w509233 (Q : MvPolynomial κ' ℂ) (a : κ) {x : κ → ℂ} (h : x a = 1) :
    aeval (fun p : κ × κ' => C (x p.1) * X p.2) (rename (a, ·) Q) = Q ∧
      ∀ y : κ' → ℂ, aeval (fun p : κ × κ' => x p.1 * y p.2) (rename (a, ·) Q) = aeval y Q := by
  simp [aeval_rename, Function.comp_def, h, -aeval_eq_bind₁, -coe_aeval_eq_eval]
  exact aeval_X_left_apply Q
theorem w416847 {x y : κ → ℂ} {b} (u : x b ≠ 0) (v : y b ≠ 0) (h : ∀ k, x k / x b = y k / y b) : w478944 x y :=
  ⟨y b / x b, div_ne_zero v u, funext fun k => by rw [← (eq_div_iff v).1 (h k), Pi.smul_apply, smul_eq_mul]; ring⟩
end w581521.v405338.w664428

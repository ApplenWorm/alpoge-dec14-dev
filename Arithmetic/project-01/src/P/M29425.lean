import Mathlib
set_option autoImplicit false
noncomputable section
open MvPolynomial IntermediateField TensorProduct Algebra.TensorProduct Set
namespace w675311.B.v532899
variable {E Ω R R' : Type} [Field E] [Field Ω] [Field R] [Field R'] [Algebra E Ω] [Algebra E R] [Algebra Ω R'] [Algebra E R']
  [IsScalarTower E Ω R'] (j : R →ₐ[E] R')

def w779923 {A : Type} [CommRing A] (μ : A →+* R') (s : A →+* R) : Subring (R' × R) where
  carrier := {p | ∃ a b, s b ≠ 0 ∧ p.1 * μ b = μ a ∧ p.2 * s b = s a}
  mul_mem' := fun ⟨a, b, n, p, q⟩ ⟨a', b', n', p', q'⟩ => ⟨a * a', b * b', by simp [n, n'], by
    simp only [map_mul, ← p, ← p', Prod.fst_mul]; ring, by simp only [map_mul, ← q, ← q', Prod.snd_mul]; ring⟩
  add_mem' := fun ⟨a, b, n, p, q⟩ ⟨a', b', n', p', q'⟩ => ⟨a * b' + a' * b, b * b', by simp [n, n'], by
    simp only [map_add, map_mul, ← p, ← p', Prod.fst_add]; ring, by simp only [map_add, map_mul, ← q, ← q', Prod.snd_add]; ring⟩
  neg_mem' := fun ⟨a, b, n, p, q⟩ => ⟨-a, b, n, by simp [← p], by simp [← q]⟩
  one_mem' := ⟨1, 1, by simp⟩
  zero_mem' := ⟨0, 1, by simp⟩

theorem v076777 (li : LinearIndependent Ω (j ∘ Module.Basis.ofVectorSpace E R)) (top : adjoin Ω (range j) = ⊤) :
    ∃ Γ : ∀ B : Subalgebra E Ω, (B →ₐ[E] E) → Subring (R' × R), (∀ B σ, (∀ r, (0, r) ∈ Γ B σ → r = 0) ∧ (∀ r, (j r, r) ∈ Γ B σ) ∧
      ∀ b : B, (algebraMap Ω R' b, algebraMap E R (σ b)) ∈ Γ B σ) ∧
      ∀ y, ∃ T : Set Ω, T.Finite ∧ ∀ (B : Subalgebra E Ω) σ, T ⊆ B → ∃ r, (y, r) ∈ Γ B σ := by
  set β := Module.Basis.ofVectorSpace E R
  refine ⟨fun B σ => w779923 (productMap ((IsScalarTower.toAlgHom E Ω R').comp B.val) j).toRingHom
    (productMap ((Algebra.ofId E R).comp σ) (AlgHom.id E R)).toRingHom, fun B σ => ⟨fun r ⟨a, b, n, p, q⟩ => ?_,
      fun r => ⟨1 ⊗ₜ r, 1, by simp⟩, fun b => ⟨b ⊗ₜ 1, 1, by simp⟩⟩, fun y => ?_⟩
  · obtain ⟨c, rfl⟩ := eq_repr_basis_right β a
    have : c = 0 := Finsupp.ext fun i => by_contra fun m => m (Subtype.ext (linearIndependent_iff'.1 li c.support (fun i => c i) (by
      simpa [Finsupp.sum, Algebra.smul_def] using p.symm) i (Finsupp.mem_support_iff.2 m)))
    subst this
    exact (mul_eq_zero.1 (q.trans (map_zero _))).resolve_right n
  have sp : ∀ r ∈ Algebra.adjoin Ω (range j), ∃ c : _ →₀ Ω, (c.sum fun i a => a • j (β i)) = r := fun r m => by
    have a := (Subalgebra.mem_toSubmodule _).2 m
    rw [Algebra.adjoin_eq_span] at a
    refine Finsupp.mem_span_range_iff_exists_finsupp.1 (Submodule.span_le.2 (fun y p => ?_) a)
    obtain ⟨u, rfl⟩ := (Submonoid.closure_le (S := j.range.toSubmonoid)).2 (fun _ h => h) p
    have := Submodule.mem_map_of_mem (f := j.toLinearMap) (β.mem_span u)
    rw [Submodule.map_span, ← range_comp] at this
    exact Submodule.span_le_restrictScalars E Ω _ this
  obtain ⟨u, hu, v, w573381, rfl⟩ := mem_adjoin_iff_div.1 (top.ge (mem_top (x := y)))
  by_cases z : v = 0
  · exact ⟨∅, finite_empty, fun B σ _ => ⟨0, by rw [z, div_zero]; exact zero_mem _⟩⟩
  obtain ⟨a, rfl⟩ := sp u hu
  obtain ⟨b, rfl⟩ := sp v w573381
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 (show b ≠ 0 by rintro rfl; simp at z)
  refine ⟨_, (a.finite_range.union b.finite_range).insert (b i)⁻¹, fun B σ h => ?_⟩
  have n : ∑ l ∈ b.support, σ ⟨b l, h (.inr (.inr ⟨l, rfl⟩))⟩ • β l ≠ 0 := fun e => by
    have := congrArg (· * σ ⟨_, h (.inl rfl)⟩) (linearIndependent_iff'.1 β.linearIndependent _ _ e i hi)
    simp only [← map_mul, zero_mul] at this
    rw [show (_ * _ : B) = 1 from Subtype.ext (mul_inv_cancel₀ (Finsupp.mem_support_iff.1 hi)), map_one] at this
    exact one_ne_zero this
  have n' : (productMap ((Algebra.ofId E R).comp σ) (AlgHom.id E R)).toRingHom
      (∑ l ∈ b.support, (⟨b l, h (.inr (.inr ⟨l, rfl⟩))⟩ : B) ⊗ₜ β l) ≠ 0 := by simpa [Algebra.smul_def] using n
  refine ⟨_, ∑ l ∈ a.support, (⟨a l, h (.inr (.inl ⟨l, rfl⟩))⟩ : B) ⊗ₜ β l, _, n', ?_, div_mul_cancel₀ _ n'⟩
  simpa [Finsupp.sum, Algebra.smul_def] using div_mul_cancel₀ (a.sum fun i a => a • j (β i)) z

theorem v044035 (li : LinearIndependent Ω (j ∘ Module.Basis.ofVectorSpace E R)) (top : adjoin Ω (range j) = ⊤)
    (fg : (⊤ : IntermediateField E R).FG) (ι κ : Type) [Finite ι] [Finite κ] (x : ι → R') (U : κ → Set ι) (hU : ∀ u, adjoin Ω (x '' U u) = ⊤) :
    ∃ T : Set Ω, T.Finite ∧ ∀ (B : Subalgebra E Ω) (σ : B →ₐ[E] E), T ⊆ B → ∃ x' : ι → R, (∀ u, adjoin E (x' '' U u) = ⊤) ∧
      ∀ P : MvPolynomial ι B, eval₂ ((algebraMap Ω R').comp (B.val : B →+* Ω)) x P = 0 →
        eval₂ ((algebraMap E R).comp (σ : B →+* E)) x' P = 0 := by
  obtain ⟨Γ, g, t⟩ := v076777 j li top
  have un : ∀ B σ y r r', (y, r) ∈ Γ B σ → (y, r') ∈ Γ B σ → r = r' := fun B σ y r r' p q =>
    sub_eq_zero.1 ((g B σ).1 _ (by simpa using sub_mem p q))
  have key : ∀ u y, ∃ T : Set Ω, T.Finite ∧ ∀ (B : Subalgebra E Ω) σ (x' : ι → R), T ⊆ B → (∀ i, (x i, x' i) ∈ Γ B σ) →
      ∃ r ∈ adjoin E (x' '' U u), (y, r) ∈ Γ B σ := fun u y => by
    induction (hU u).ge (mem_top (x := y)) using adjoin_induction with
    | mem _ m =>
      obtain ⟨i, m, rfl⟩ := m
      exact ⟨∅, finite_empty, fun B σ x' _ h => ⟨_, subset_adjoin E _ ⟨i, m, rfl⟩, h i⟩⟩
    | algebraMap c => exact ⟨{c}, finite_singleton c, fun B σ x' s _ => ⟨_, IntermediateField.algebraMap_mem _ _, (g B σ).2.2 ⟨c, s rfl⟩⟩⟩
    | add _ _ _ _ p q =>
      obtain ⟨T, f, p⟩ := p
      obtain ⟨T', f', q⟩ := q
      refine ⟨_, f.union f', fun B σ x' s h => ?_⟩
      obtain ⟨r, a, b⟩ := p B σ x' (subset_union_left.trans s) h
      obtain ⟨r', a', b'⟩ := q B σ x' (subset_union_right.trans s) h
      exact ⟨_, add_mem a a', add_mem b b'⟩
    | mul _ _ _ _ p q =>
      obtain ⟨T, f, p⟩ := p
      obtain ⟨T', f', q⟩ := q
      refine ⟨_, f.union f', fun B σ x' s h => ?_⟩
      obtain ⟨r, a, b⟩ := p B σ x' (subset_union_left.trans s) h
      obtain ⟨r', a', b'⟩ := q B σ x' (subset_union_right.trans s) h
      exact ⟨_, mul_mem a a', mul_mem b b'⟩
    | inv y _ p =>
      by_cases z : y = 0
      · rwa [z, inv_zero, ← z]
      obtain ⟨T, f, p⟩ := p
      obtain ⟨T', f', q⟩ := t y⁻¹
      refine ⟨_, f.union f', fun B σ x' s h => ?_⟩
      obtain ⟨r, a, b⟩ := p B σ x' (subset_union_left.trans s) h
      obtain ⟨r', b'⟩ := q B σ (subset_union_right.trans s)
      have := un B σ 1 (r * r') 1 (by simpa [z] using mul_mem b b') (one_mem _)
      exact ⟨_, inv_mem a, eq_inv_of_mul_eq_one_right this ▸ b'⟩
  choose T f t using t
  choose T' f' key using key
  obtain ⟨s, hs⟩ := fg
  refine ⟨_, (finite_iUnion fun i => f (x i)).union (finite_iUnion fun p : κ × s => f' p.1 (j p.2)), fun B σ h => ?_⟩
  choose x' hx using fun i => t (x i) B σ (((subset_iUnion (fun i => T (x i)) i).trans subset_union_left).trans h)
  refine ⟨x', fun u => top_unique (hs.ge.trans (adjoin_le_iff.2 fun r m => ?_)), fun P e => (g B σ).1 _ (e ▸ ?_)⟩
  · obtain ⟨r', a, b⟩ := key u (j r) B σ x' (((subset_iUnion (fun p : κ × s => T' p.1 (j p.2)) (u, ⟨r, m⟩)).trans subset_union_right).trans h) hx
    exact un B σ _ _ _ b ((g B σ).2.1 r) ▸ a
  · clear e
    induction P using MvPolynomial.induction_on with
    | C b => simpa using (g B σ).2.2 b
    | add p q a b => simpa [eval₂_add] using add_mem a b
    | mul_X p i a => simpa [eval₂_mul] using mul_mem a (hx i)

end w675311.B.v532899

import P.M17918
import P.M52858
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField
namespace w675311.C.w478572
theorem v224196 {A : Type} [CommRing A] [IsDedekindDomain A] (J : Ideal A) : ∃ x y, J = Ideal.span {x, y} := by
  obtain rfl | n := eq_or_ne J ⊥
  · exact ⟨0, 0, by simp⟩
  obtain ⟨x, m, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  exact ⟨x, IsDedekindDomain.exists_eq_span_pair m n⟩
theorem w312980 {A σ : Type} [CommRing A] [IsDedekindDomain A] (s : Finset (σ →₀ ℕ)) (Λ : Submodule A (MvPolynomial σ A)) (h : ∀ f ∈ Λ, f.support ⊆ s) :
    ∃ T : Finset (MvPolynomial σ A), T.Nonempty ∧ T.card ≤ 2 * s.card + 1 ∧ Submodule.span A T = Λ := by
  classical
  induction s using Finset.induction_on generalizing Λ with
  | empty => exact ⟨{0}, by simp, by simp, by simpa using (Λ.eq_bot_iff.2 fun f m => support_eq_empty.1 (Finset.subset_empty.1 (h f m))).symm⟩
  | insert a s n ih =>
    obtain ⟨x, y, e⟩ := v224196 (Λ.map (lcoeff A a))
    obtain ⟨f, w187845, rfl⟩ := e.ge (Ideal.subset_span (Set.mem_insert x _))
    obtain ⟨g, w894435, rfl⟩ := e.ge (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton y)))
    obtain ⟨T, -, c, b⟩ := ih (Λ ⊓ LinearMap.ker (lcoeff A a)) fun p m β q => (Finset.mem_insert.1 (h p m.1 q)).resolve_left fun z => mem_support_iff.1 q (z ▸ m.2)
    refine ⟨insert f (insert g T), Finset.insert_nonempty _ _, ?_, le_antisymm ?_ fun p m => ?_⟩
    · have := Finset.card_insert_le f (insert g T)
      have := Finset.card_insert_le g T
      rw [Finset.card_insert_of_notMem n]
      omega
    · rw [Finset.coe_insert, Finset.coe_insert, Submodule.span_insert, Submodule.span_insert, b]
      exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 w187845) (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 w894435) inf_le_left)
    obtain ⟨u, v, z⟩ := Ideal.mem_span_pair.1 (e.le ⟨p, m, rfl⟩)
    rw [Finset.coe_insert, Finset.coe_insert]
    refine Submodule.mem_span_insert.2 ⟨u, _, Submodule.mem_span_insert.2 ⟨v, p - (u • f + v • g), b.ge ⟨sub_mem m (add_mem (Λ.smul_mem _ w187845) (Λ.smul_mem _ w894435)), ?_⟩, rfl⟩, by abel⟩
    change lcoeff A a _ = 0
    rw [map_sub, map_add, map_smul, map_smul, ← z]
    exact sub_self _
theorem v469795 {N D c : ℕ} (l : 2 * (D + 1) ^ N ≤ c) {K : Type} [Field K] [NumberField K] (I : Ideal (v288669 N K)) : ∃ G : Fin (c + 1) → v288669 N K, ∀ O : ValuationSubring K,
    ∃ G₀ : Fin (c + 1) → v288669 N O, w910061 O.subtype G₀ = G ∧ ∀ f, f ∈ Submodule.span O (Set.range G₀) ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous D := by
  classical
  obtain ⟨T, n, k, b⟩ := w312980 ((Fintype.piFinset fun _ : Fin N => Finset.range (D + 1)).map Finsupp.equivFunOnFinite.symm.toEmbedding)
    ((I.comap (map (algebraMap (𝓞 K) K))).restrictScalars (𝓞 K) ⊓ homogeneousSubmodule (Fin N) (𝓞 K) D) fun f m α q =>
      Finset.mem_map.2 ⟨α, Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ((monomial_le_degreeOf i q).trans
        ((degreeOf_le_totalDegree f i).trans (IsHomogeneous.totalDegree_le m.2)))), by simp⟩
  rw [Finset.card_map, Fintype.card_piFinset_const, Finset.card_range] at k
  have := n.to_subtype
  obtain ⟨i⟩ : Nonempty (T ↪ Fin (c + 1)) := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_fin]; omega)
  obtain ⟨y, hy⟩ : ∃ y : Fin (c + 1) → T, Function.Surjective y := ⟨_, Function.invFun_surjective i.injective⟩
  refine ⟨fun j => map (algebraMap (𝓞 K) K) (y j).1, fun O => ?_⟩
  obtain ⟨ψ, h, r⟩ := B.w341589.v807956 O
  have e : ∀ f : v288669 N (𝓞 K), map O.subtype (map ψ f) = map (algebraMap (𝓞 K) K) f := fun f => (map_map _ _ _).trans (congrArg (map · f) (RingHom.ext h))
  refine ⟨fun j => map ψ (y j).1, _root_.funext fun j => e _, fun f => ⟨fun q => ?_, fun q => ?_⟩⟩
  · refine (Submodule.span_le (p := (I.comap (map O.subtype)).restrictScalars O ⊓ homogeneousSubmodule (Fin N) O D)).2 (Set.range_subset_iff.2 fun j => ?_) q
    have m := b.le (Submodule.subset_span (y j).2)
    exact ⟨show map O.subtype (map ψ _) ∈ I from (e _).symm ▸ m.1, IsHomogeneous.map m.2 _⟩
  obtain ⟨s, p, u, z⟩ : ∃ s p, IsUnit (ψ s) ∧ C (ψ s) * f = map ψ p := by
    clear q
    induction f using induction_on' with
    | monomial α a =>
      obtain ⟨s, x, u, z⟩ := r a
      exact ⟨s, monomial α x, u, by rw [C_mul_monomial, z, map_monomial]⟩
    | add f g p q =>
      obtain ⟨s, p, u, z⟩ := p
      obtain ⟨s', p', u', z'⟩ := q
      refine ⟨s * s', C s' * p + C s * p', map_mul ψ s s' ▸ u.mul u', ?_⟩
      rw [map_add, map_mul, map_mul, map_mul, map_mul, map_C, map_C, ← z, ← z']
      ring
  have m : p ∈ Submodule.span (𝓞 K) (T : Set (v288669 N (𝓞 K))) := b.ge ⟨show map _ p ∈ I by rw [← e, ← z, map_mul]; exact I.mul_mem_left _ q.1,
    IsHomogeneous.of_map (f := ψ) (fun a a' t => Subtype.ext ((h a).symm.trans ((congrArg _ t).trans (h a')))) (z ▸ q.2.C_mul _)⟩
  refine (Submodule.smul_mem_iff_of_isUnit _ u).1 ?_
  rw [smul_eq_C_mul, z]
  clear z
  induction m using Submodule.span_induction with
  | mem f m => exact (hy ⟨f, m⟩).elim fun j t => Submodule.subset_span ⟨j, congrArg (fun x : T => map ψ x.1) t⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add f g _ _ p q => rw [map_add]; exact add_mem p q
  | smul a f _ p => rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]; exact Submodule.smul_mem _ _ p
end w675311.C.w478572

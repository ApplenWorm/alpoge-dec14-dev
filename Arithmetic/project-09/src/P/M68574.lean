module
public import P.M34407

@[expose] public section

namespace w439130.V.w618655.v074912
open MvPolynomial

private theorem w398365 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {k l : ℕ} (w794563 : k ≤ l) (b : ℕ) :
    G^[k] b ≤ G^[l] b := by
  refine monotone_nat_of_le_succ (f := fun j => G^[j] b) (fun j => ?_) w794563
  rw [Function.iterate_succ_apply']
  exact w398365 hG _

private theorem w173588 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : 2 * b + 1 ≤ G b :=
  calc 2 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem w586498 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e')
    (hP : v992012 e P) : v992012 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by omega) h)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ}
    (h : e ≤ e') (hx : w854558 e y x) : w854558 e' y x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  exact ⟨H, hH, w586498 h hb, h0⟩

private theorem w903527 {σ σ' : Type} {e : ℕ} {f : σ → σ'} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (hP : v992012 e P) : v992012 e (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem w672789 {R β α : Type} [CommSemiring R]
    (p : MvPolynomial (β ⊕ α) R) (m : β →₀ ℕ) (n : α →₀ ℕ) :
    ((sumAlgEquiv R β α p).coeff m).coeff n = p.coeff (m.sumElim n) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv, AddMonoidAlgebra.coeff_domCongr]

private theorem w887712 {β α : Type} {e : ℕ} {P : MvPolynomial (β ⊕ α) ℤ}
    (hP : v992012 e P) (m : β →₀ ℕ) : v992012 e ((sumAlgEquiv ℤ β α P).coeff m) := by
  classical
  set c := (sumAlgEquiv ℤ β α P).coeff m with hc
  have hinj : Function.Injective (m.sumElim : (α →₀ ℕ) → β ⊕ α →₀ ℕ) := fun a b h =>
    Finsupp.ext fun i => by simpa using DFunLike.congr_fun h (.inr i)
  have hsub : c.support.image m.sumElim ⊆ P.support := by
    intro d hd
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hd
    rw [mem_support_iff] at hn ⊢
    rwa [hc, w672789] at hn
  refine ⟨Finset.sup_le fun n hn => ?_, ?_⟩
  · have hd := le_totalDegree (hsub (Finset.mem_image_of_mem _ hn))
    have hsum : ((m.sumElim n).sum fun _ e => e) = (m.sum fun _ e => e) + n.sum fun _ e => e := by
      simp only [Finsupp.sum_sumElim]
      rfl
    have := hP.1
    omega
  · calc ∑ n ∈ c.support, (c.coeff n).natAbs
        = ∑ d ∈ c.support.image m.sumElim, (P.coeff d).natAbs := by
          rw [Finset.sum_image fun a _ b _ h => hinj h]
          exact Finset.sum_congr rfl fun n _ => by rw [hc, w672789]
      _ ≤ ∑ d ∈ P.support, (P.coeff d).natAbs := Finset.sum_le_sum_of_subset hsub
      _ ≤ 2 ^ e := hP.2

private theorem w896447 {β α S K : Type} [CommRing S] [CommRing K]
    [Algebra S K] {v : β → K} (w573381 : AlgebraicIndependent S v) (u : α → S) {e : ℕ}
    {P : MvPolynomial (β ⊕ α) ℤ} (hP : P ≠ 0) (hb : v992012 e P)
    (h0 : aeval (Sum.elim v (algebraMap S K ∘ u)) P = 0) :
    ∃ c : MvPolynomial α ℤ, c ≠ 0 ∧ v992012 e c ∧ aeval (algebraMap S K ∘ u) c = 0 := by
  set Q := sumAlgEquiv ℤ β α P with hQ
  obtain ⟨m, hm⟩ := ne_zero_iff.1 ((map_ne_zero_iff _ (sumAlgEquiv ℤ β α).injective).2 hP)
  refine ⟨Q.coeff m, hm, w887712 hb m, ?_⟩
  have hcomp : (aeval v).toRingHom.comp ((map (aeval u).toRingHom).comp
      (sumAlgEquiv ℤ β α).toAlgHom.toRingHom) =
      (aeval (Sum.elim v (algebraMap S K ∘ u))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · rintro (b | a) <;> simp
  have w579418 : map (aeval u).toRingHom Q = 0 := by
    refine (injective_iff_map_eq_zero (aeval (R := S) v)).1 w573381 _ ?_
    simpa [hQ] using (congrArg (· P) hcomp).trans h0
  have hm0 : aeval u (Q.coeff m) = 0 := by
    simpa [MvPolynomial.coeff_map] using congrArg (fun q => q.coeff m) w579418
  rw [aeval_algebraMap_apply]
  simpa using congrArg (algebraMap S K) hm0

private theorem w682533 {ω A : Type} [Finite ω] [Field A] [Algebra ℚ A]
    (x : ω → A) {s₀ : Finset ω} (h₀ : AlgebraicIndepOn ℚ x s₀) :
    ∃ s : Finset ω, s₀ ⊆ s ∧ AlgebraicIndepOn ℚ x s ∧
      ∀ i, IsAlgebraic (Algebra.adjoin ℚ (x '' s)) (x i) := by
  classical
  have := Fintype.ofFinite ω
  obtain ⟨s, hs, hmax⟩ := (Finset.univ.powerset.filter fun s : Finset ω =>
    s₀ ⊆ s ∧ AlgebraicIndepOn ℚ x s).exists_max_image Finset.card ⟨s₀, by simpa using h₀⟩
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hs hmax
  refine ⟨s, hs.1, hs.2, fun i => ?_⟩
  by_contra hi
  have his : i ∉ s := fun h => hi (isAlgebraic_algebraMap
    (⟨x i, Algebra.subset_adjoin ⟨i, h, rfl⟩⟩ : Algebra.adjoin ℚ (x '' s)))
  have := hmax (insert i s)
    ⟨hs.1.trans (Finset.subset_insert i s), by rw [Finset.coe_insert]; exact hs.2.insert hi⟩
  rw [Finset.card_insert_of_notMem his] at this
  omega

theorem w523646 : w856814 := by
  intro G G' hGG' w571516 hC E g ι _ z hz w578199
  classical
  have hG := hGG'.1
  obtain ⟨S, -, w324016, w708935⟩ := w682533 z (s₀ := ∅)
    (by rw [Finset.coe_empty]; exact algebraicIndependent_empty_type)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ S := by
    by_contra! h
    have hS : (S : Set ι) = Set.univ := Set.eq_univ_of_forall fun i => Finset.mem_coe.2 (h i)
    exact w578199 (AlgebraicIndepOn.univ.1 (hS ▸ w324016))
  set u : ι ⊕ E.τ → E.K := Sum.elim z E.y
  have hS' : AlgebraicIndepOn ℚ u ((S.map .inl : Finset (ι ⊕ E.τ)) : Set (ι ⊕ E.τ)) := by
    rw [Finset.coe_map]
    exact AlgebraicIndependent.image_of_comp _ Sum.inl u w324016
  obtain ⟨s, w961691, w546181, w405923⟩ := w682533 u hS'
  have w725415 : Fintype.card E.τ ≤ s.card := by
    let M := AlgebraicIndependent.matroid ℚ E.K
    have w005232 : Set.range E.y ⊆ M.closure (u '' s) := by
      rintro _ ⟨j, rfl⟩
      rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe,
        Subalgebra.mem_algebraicClosure]
      exact w405923 (.inr j)
    have hind : M.Indep (Set.range E.y) := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      exact (algebraicIndependent_subtype_range E.indep.injective).2 E.indep
    have h1 := hind.encard_le_eRk_of_subset w005232
    rw [Matroid.eRk_closure_eq, E.indep.injective.encard_range, ENat.card_eq_coe_fintype_card]
      at h1
    have h2 := (M.eRk_le_encard (u '' s)).trans
      ((Set.encard_image_le u s).trans_eq (Set.encard_coe_eq_coe_finsetCard s))
    exact_mod_cast h1.trans h2
  let f : Option S → ι := fun o => o.elim i₀ Subtype.val
  have hf : Function.Injective f := by
    rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) h <;> simp only [f, Option.elim] at h
    · rfl
    · rw [← h] at hb
      exact absurd hb hi₀
    · rw [h] at ha
      exact absurd ha hi₀
    · subst h
      rfl
  set w : ↥(s \ S.map .inl) ⊕ Option S → E.K := Sum.elim (fun k => u k) (z ∘ f)
  have w839725 : g ≤ G g := w398365 hG g
  have hy : ∀ j, w854558 (G g) E.y (E.y j) :=
    (w571516 E g (z i₀) (z i₀) (hz.2.2 i₀) (hz.2.2 i₀)).2.2.2.2.1
  have hcard : Fintype.card (↥(s \ S.map .inl) ⊕ Option S) = s.card + 1 := by
    have := Finset.card_sdiff_add_card_eq_card w961691
    rw [Finset.card_map] at this
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_coe, Fintype.card_coe]
    omega
  have w887369 : E.w889322 (G g) w := by
    refine ⟨hz.1.trans w839725, ?_, ?_⟩
    · have := Finset.card_le_univ s
      have := w173588 hG g
      have := hz.1
      have := hz.2.1
      rw [Fintype.card_sum] at *
      omega
    · rintro (⟨(i | j), -⟩ | o)
      · exact w968506 w839725 (hz.2.2 i)
      · exact hy j
      · exact w968506 w839725 (hz.2.2 (f o))
  obtain ⟨H, hH, w954584, w152520⟩ := hC E (G g) _ w w887369 (by omega)
  rw [Set.image_eq_range] at w708935
  have hv₀ : AlgebraicIndependent (Algebra.adjoin ℚ (Set.range fun i : S => z i))
      (fun k : ↥(s \ S.map .inl) => u k) := by
    let F : ↥(s \ S.map .inl) ⊕ S → (s : Set (ι ⊕ E.τ)) :=
      Sum.elim (fun k => ⟨k, (Finset.mem_sdiff.1 k.2).1⟩)
        (fun i => ⟨.inl i, w961691 (Finset.mem_map_of_mem _ i.2)⟩)
    have hF : Function.Injective F := by
      rintro (⟨k, hk⟩ | ⟨i, hi⟩) (⟨k', hk'⟩ | ⟨i', hi'⟩) h <;>
        simp only [F, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, Sum.inl.injEq] at h <;> subst h
      · rfl
      · exact absurd (Finset.mem_map_of_mem _ hi') (Finset.mem_sdiff.1 hk).2
      · exact absurd (Finset.mem_map_of_mem _ hi) (Finset.mem_sdiff.1 hk').2
      · rfl
    have hsum := w546181.comp F hF
    refine (AlgebraicIndependent.sumElim_iff.1 (?_ : AlgebraicIndependent ℚ
      (Sum.elim (fun k : ↥(s \ S.map .inl) => u k) (fun i : S => z i)))).2
    convert hsum using 1
    funext k
    rcases k with k | i <;> rfl
  let C := Subalgebra.algebraicClosure (Algebra.adjoin ℚ (Set.range fun i : S => z i)) E.K
  have w573381 : AlgebraicIndependent C (fun k : ↥(s \ S.map .inl) => u k) :=
    hv₀.subalgebraAlgebraicClosure
  let c₀ : Option S → C := fun o => ⟨z (f o), (Subalgebra.mem_algebraicClosure _ _).2 (w708935 (f o))⟩
  obtain ⟨c, hc, hcb, hc0⟩ := w896447 w573381 c₀ hH w954584 w152520
  have w633919 : G (G g) ≤ G' g := (w496146 hG (by norm_num : 2 ≤ 99) g).trans (hGG'.2 g)
  refine ⟨rename f c, by simpa using (rename_injective f hf).ne hc,
    w586498 w633919 (w903527 hf hcb), ?_⟩
  rw [aeval_rename]
  exact hc0

end w439130.V.w618655.v074912

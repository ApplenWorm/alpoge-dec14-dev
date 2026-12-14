import Mathlib

set_option autoImplicit false
namespace w858682.w207268
open MvPolynomial Matrix
variable {Ω L τ ι ι' : Type} [Field Ω] [Field L] [Algebra Ω L] {y : τ → L} {r : ℕ}

theorem v121055 {f : τ → MvPolynomial ι Ω} (h : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial τ Ω) : (aeval f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m u => ?_
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  exact ((totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (h i)).trans_eq (mul_one _)))).trans (le_totalDegree u)
theorem w396367 (f : Fin r → Fin r → ι) : (of fun j j' => (X (f j j') : MvPolynomial ι Ω)).det.totalDegree ≤ r := by
  rw [det_apply]
  refine totalDegree_finsetSum_le fun s _ => (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  simp
theorem ext (R : Fin r → ι → L) (c : Fin r → ι) (i : ι) (h : (of fun j j' => R j (c j')).det ≠ 0) : ∃ x : Fin r → L,
    (∀ x', (∀ j, R j i + ∑ l, R j (c l) * x' l = 0) → x' = x) ∧ ∀ w : ι → L,
      (of fun j j' => (Fin.cons w R : Fin (r + 1) → ι → L) j ((Fin.cons i c : Fin (r + 1) → ι) j')).det = 0 → w i + ∑ l, w (c l) * x l = 0 := by
  have U := (isUnit_iff_isUnit_det _).2 h.isUnit
  obtain ⟨x, e⟩ := mulVec_surjective_iff_isUnit.2 U fun j => -R j i
  have q : ∀ x', (∀ j, R j i + ∑ l, R j (c l) * x' l = 0) → x' = x := fun x' u =>
    mulVec_injective_iff_isUnit.2 U ((funext fun j => eq_neg_of_add_eq_zero_right (u j)).trans e.symm)
  refine ⟨x, q, fun w d => ?_⟩
  obtain ⟨z, z0, a⟩ := exists_mulVec_eq_zero_iff.2 d
  have b := fun j => congrFun a j
  simp only [mulVec, dotProduct, of_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, Fin.forall_fin_succ] at b
  have n : z 0 ≠ 0 := fun n => z0 (funext (Fin.cases n (congrFun (eq_zero_of_mulVec_eq_zero (v := fun l => z l.succ) h
    (funext fun j => by simpa [n, mulVec, dotProduct] using b.2 j)))))
  have k : ∀ w : ι → L, w i * z 0 + ∑ l, w (c l) * z l.succ = 0 → w i + ∑ l, w (c l) * (z l.succ / z 0) = 0 := fun w u => by
    simp only [← mul_div_assoc, ← Finset.sum_div]
    rw [eq_neg_of_add_eq_zero_right u, neg_div, mul_div_cancel_right₀ _ n, add_neg_cancel]
  rw [← q _ fun j => k _ (b.2 j)]
  exact k w b.1

variable [IsAlgClosed L] (h : IsTranscendenceBasis Ω y)
include h
theorem v905798 (n : τ → Ω) : ∃ ρ : L ≃ₐ[Ω] L, ∀ t, ρ (y t) = y t + algebraMap Ω L (n t) := by
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis y h
  let e : MvPolynomial τ Ω ≃ₐ[Ω] MvPolynomial τ Ω := .ofAlgHom (aeval fun t => X t + C (n t)) (aeval fun t => X t - C (n t))
    (algHom_ext fun t => by simp) (algHom_ext fun t => by simp)
  let e' := (h.1.aevalEquiv.symm.trans (e.trans h.1.aevalEquiv)).toRingEquiv
  have k : ∀ p, IsAlgClosure.equivOfEquiv L L e' (aeval y p) = aeval y (e p) := fun p => by
    rw [← h.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap, ← h.1.algebraMap_aevalEquiv]
    simp [e']
  exact ⟨.ofRingEquiv (f := IsAlgClosure.equivOfEquiv L L e') fun a => by simpa [e] using k (C a), fun t => by simpa [e] using k (X t)⟩
omit h [IsAlgClosed L] in
variable (y) in
def w681938 (N : ℕ) (σ : L ≃ₐ[Ω] L) : Prop := ∀ t, ∃ n : ℤ, n.natAbs ≤ N ∧ σ (y t) = y t + n
variable [CharZero Ω]
theorem v062926 {x : L} (f : ∀ ρ : L ≃ₐ[Ω] L, w681938 y 1 ρ → ρ x = x) : ∃ a, algebraMap Ω L a = x := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap Ω L).injective
  have a : ∀ N (n : τ → ℕ), (∀ t, n t ≤ N) → ∃ ρ : L ≃ₐ[Ω] L, ρ x = x ∧ ∀ t, ρ (y t) = y t + n t := fun N => by
    induction N with
    | zero => exact fun n u => ⟨1, rfl, fun t => by simp [Nat.le_zero.1 (u t)]⟩
    | succ N ih =>
      intro n u
      obtain ⟨ρ, p, q⟩ := ih (fun t => n t - 1) fun t => by have := u t; omega
      obtain ⟨ρ', e⟩ := v905798 h fun t => (min (n t) 1 : ℕ)
      simp only [map_natCast] at e
      refine ⟨ρ' * ρ, (congrArg ρ' p).trans (f ρ' fun t => ⟨(min (n t) 1 : ℕ), by omega, (e t).trans (by rw [Int.cast_natCast])⟩), fun t => ?_⟩
      rw [AlgEquiv.mul_apply, q, map_add, map_natCast, e, add_assoc, ← Nat.cast_add, show min (n t) 1 + (n t - 1) = n t by omega]
  let K := IntermediateField.adjoin Ω (Set.range y)
  have : Algebra.IsAlgebraic K L := h.isAlgebraic_field
  have : IsAlgClosure K L := ⟨inferInstance, this⟩
  obtain ⟨⟨_, m⟩, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) x).2 fun ρ => f (ρ.restrictScalars Ω) fun t =>
    ⟨0, by simp, (ρ.commutes ⟨y t, IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩⟩).trans (by simp)⟩
  obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff _ _ _).1 m
  obtain ⟨s, p, q, rfl, rfl⟩ := exists_finset_rename₂ p q
  replace e : algebraMap K L ⟨_, m⟩ = _ := e
  generalize algebraMap K L ⟨_, m⟩ = x at *
  rw [aeval_rename, aeval_rename] at e
  by_cases z : aeval (y ∘ Subtype.val) q = 0
  · exact ⟨0, by rw [e, z, div_zero, map_zero]⟩
  obtain ⟨μ, v⟩ := ne_zero_iff.1 fun u : q = 0 => z (by rw [u, map_zero])
  have P : C x * map (algebraMap Ω L) q = map (algebraMap Ω L) p := funext_set (fun t : s => Set.range fun n : ℕ => y t + n)
    (fun t => Set.infinite_range_of_injective ((add_right_injective _).comp Nat.cast_injective)) fun w u => by
      choose n hn using fun t => u t trivial
      obtain ⟨N, b⟩ := Finite.exists_le n
      obtain ⟨ρ, c, d⟩ := a N (fun t => if u : t ∈ s then n ⟨t, u⟩ else 0) fun t => by
        split_ifs
        exacts [b _, N.zero_le]
      have k : ∀ p : MvPolynomial s Ω, ρ (aeval (y ∘ Subtype.val) p) = eval w (map (algebraMap Ω L) p) := fun p => by
        rw [eval_map, ← aeval_def, show w = fun t : s => (ρ : L →ₐ[Ω] L) ((y ∘ Subtype.val) t) from funext fun t =>
          (hn t).symm.trans ((d t).trans (by simp [t.2])).symm, ← comp_aeval_apply]
        rfl
      rw [map_mul, eval_C, ← k, ← k, ← (eq_div_iff z).1 e, map_mul, c]
  have : (C x * map (algebraMap Ω L) q).coeff μ = (map (algebraMap Ω L) p).coeff μ := by rw [P]
  rw [coeff_C_mul, coeff_map, coeff_map] at this
  exact ⟨p.coeff μ / q.coeff μ, by rw [map_div₀, ← this, mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).2 v)]⟩

theorem w265679 [Fintype ι] (v : ι' → ι → L) : ∃ (r : ℕ) (σ : Fin r → L ≃ₐ[Ω] L) (α : Fin r → ι') (c : Fin r ↪ ι),
    (∀ j, w681938 y (Fintype.card ι) (σ j)) ∧ (of fun j j' => σ j (v (α j) (c j'))).det ≠ 0 ∧
    ∀ i ∉ Set.range c, ∃ x : Fin r → Ω, ∀ a, v a i + ∑ l, x l • v a (c l) = 0 := by
  let G := fun r => ∃ (σ : Fin r → L ≃ₐ[Ω] L) (α : Fin r → ι') (c : Fin r ↪ ι), (∀ j, w681938 y r (σ j)) ∧ (of fun j j' => σ j (v (α j) (c j'))).det ≠ 0
  have l : ∀ r, G r → r ≤ Fintype.card ι := fun r ⟨_, _, c, _⟩ => by simpa using Fintype.card_le_of_embedding c
  have m : ∀ {N N'} {σ : L ≃ₐ[Ω] L}, w681938 y N σ → N ≤ N' → w681938 y N' σ := fun u e t => (u t).imp fun _ w => ⟨w.1.trans e, w.2⟩
  obtain ⟨r, g, n⟩ : ∃ r, G r ∧ ¬ G (r + 1) := by
    by_contra! u
    exact (l _ (Nat.rec (motive := G) ⟨finZeroElim, finZeroElim, .ofIsEmpty, finZeroElim, by simp⟩ u _)).not_gt (Nat.lt_succ_self _)
  obtain ⟨σ, α, c, s, d⟩ := id g
  refine ⟨r, σ, α, c, fun j => m (s j) (l r g), d, fun i u => ?_⟩
  obtain ⟨x, p, q⟩ := ext (fun j l => σ j (v (α j) l)) c i d
  have k : ∀ ρ : L ≃ₐ[Ω] L, w681938 y (r + 1) ρ → ∀ a, ρ (v a i) + ∑ l, ρ (v a (c l)) * x l = 0 := fun ρ e a => q (fun l => ρ (v a l)) (by
    by_contra z
    refine n ⟨Fin.cons ρ σ, Fin.cons a α, ⟨Fin.cons i c, Fin.cons_injective_iff.2 ⟨u, c.2⟩⟩, Fin.cases e fun j => m (s j) r.le_succ, fun w => z ?_⟩
    rw [← w]
    congr 2
    exact funext (Fin.cases rfl fun _ => rfl))
  choose x' e using fun l => v062926 h (x := x l) fun ρ e => congrFun (p (fun l => ρ (x l)) fun j => by
    have := congrArg ρ (k (ρ⁻¹ * σ j) (fun t => ?_) (α j))
    · simpa using this
    obtain ⟨a, a1, a2⟩ := e t
    obtain ⟨b, w747348, w583709⟩ := s j t
    refine ⟨b - a, by omega, ρ.injective ?_⟩
    simp [a2, w583709]) l
  refine ⟨x', fun a => ?_⟩
  simpa only [Algebra.smul_def, e, mul_comm, AlgEquiv.one_apply] using k 1 (fun t => ⟨0, by simp, by simp⟩) a

omit h [IsAlgClosed L]
variable [Fintype ι] [DecidableEq ι] {c : Fin r ↪ ι} {i i' : ι} {x : Fin r → Ω}
omit [CharZero Ω] [Fintype ι]
variable (c i x) in
def U : ι → Ω := Pi.single i 1 + ∑ l, Pi.single (c l) (x l)
theorem w516683 (n : i' ∉ Set.range c) : U c i x i' = if i' = i then 1 else 0 := by
  rw [U, Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero fun l _ => Pi.single_eq_of_ne (fun e => n ⟨l, e.symm⟩) _, add_zero, Pi.single_apply]
theorem w894337 (n : i ∉ Set.range c) (l : Fin r) : U c i x (c l) = x l := by
  rw [U, Pi.add_apply, Finset.sum_apply, Pi.single_eq_of_ne fun e => n ⟨l, e⟩, zero_add,
    Finset.sum_eq_single_of_mem l (Finset.mem_univ l) fun l' _ e => Pi.single_eq_of_ne (c.2.ne e.symm) _, Pi.single_eq_same]
variable [Fintype ι]
theorem w240171 (w : ι → L) : ∑ l, U c i x l • w l = w i + ∑ l, x l • w (c l) := by
  rw [← Fintype.linearCombination_apply, U, map_add, map_sum]
  simp
theorem w492182 [CharZero Ω] {V : Type} [AddCommGroup V] [Module Ω V] (I : AlgebraicIndependent Ω y) (v : ι' → ι → L) (φ : (ι → Ω) →ₗ[Ω] V)
    {u : ι → Ω} (u0 : φ u ≠ 0) (k : ∀ a, ∑ l, u l • v a l = 0) : ∃ (r : ℕ) (ψ : Fin r → L →ₐ[Ω] AlgebraicClosure L) (α : Fin r → ι')
    (c : Fin r ↪ ι) (i : ι) (x : Fin r → Ω), i ∉ Set.range c ∧ (∀ j t, ∃ n : ℤ, ψ j (y t) = algebraMap L _ (y t) + n) ∧ φ (U c i x) ≠ 0 ∧
      (∀ a, ∑ l, U c i x l • v a l = 0) ∧ (of fun j j' => ψ j (v (α j) (c j'))).det ≠ 0 ∧ ∀ l, (of fun j j' => ψ j (v (α j) (c j'))).det *
        algebraMap Ω _ (x l) + (of fun j j' => ψ j (v (α j) (Function.update c l i j'))).det = 0 := by
  classical
  let J := IsScalarTower.toAlgHom Ω L (AlgebraicClosure L)
  have Ji : Function.Injective J := J.injective
  obtain ⟨s, m, B⟩ := exists_isTranscendenceBasis_superset (I.map' J.injective).to_subtype_range
  obtain ⟨r, σ, α, c, sh, d, X⟩ := w265679 B fun a l => J (v a l)
  choose x hx using fun i : {i // i ∉ Set.range c} => X i.1 i.2
  have k' : ∀ i a, ∑ l, U c i.1 (x i) l • v a l = 0 := fun i a => (w240171 _).trans (Ji (by
    simpa only [map_add, map_sum, map_smul, map_zero] using hx i a))
  obtain ⟨i, n⟩ : ∃ i, φ (U c i.1 (x i)) ≠ 0 := by
    by_contra! n
    obtain ⟨w, e⟩ : ∃ w, w = u - ∑ i, u i.1 • U c i.1 (x i) := ⟨_, rfl⟩
    have w579066 : ∀ i ∉ Set.range c, w i = 0 := fun i p => by
      rw [e, Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single_of_mem ⟨i, p⟩ (Finset.mem_univ _) fun i' _ q => by
        rw [Pi.smul_apply, w516683 p, if_neg fun t => q (Subtype.ext t.symm), smul_zero], Pi.smul_apply, w516683 p, if_pos rfl, smul_eq_mul, mul_one,
        sub_self]
    have w247127 : ∀ a, ∑ l, w (c l) • v a (c l) = 0 := fun a => by
      rw [Fintype.sum_of_injective c c.2 _ (fun l => w l • v a l) (fun i p => by rw [w579066 i p, zero_smul]) fun _ => rfl,
        ← Fintype.linearCombination_apply, e, map_sub, map_sum]
      simp only [map_smul, Fintype.linearCombination_apply, k, k', smul_zero, Finset.sum_const_zero, sub_zero]
    have w187560 := eq_zero_of_mulVec_eq_zero (v := fun l => algebraMap Ω _ (w (c l))) d (funext fun j => by
      have := congrArg (σ j <| J ·) (w247127 (α j))
      simp only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, AlgEquiv.commutes, map_zero, mul_comm] at this
      exact this)
    have w850106 : w = 0 := funext fun i => (em (i ∈ Set.range c)).elim (fun ⟨l, p⟩ => p ▸ (_root_.map_eq_zero _).1 (congrFun w187560 l)) (w579066 i)
    refine u0 ?_
    simpa only [w850106, map_sub, map_sum, map_smul, n, smul_zero, Finset.sum_const_zero, sub_zero, map_zero] using (congrArg φ e).symm
  refine ⟨r, fun j => (σ j).toAlgHom.comp J, α, c, i, x i, i.2, fun j t => (sh j ⟨_, m ⟨t, rfl⟩⟩).imp fun _ => And.right, n, k' i, d, fun l => ?_⟩
  have := det_updateCol_sum (of fun j j' => σ j (J (v (α j) (c j')))) l fun l' => -algebraMap Ω (AlgebraicClosure L) (x i l')
  refine add_eq_zero_iff_neg_eq.2 (((neg_mul_eq_mul_neg _ _).trans (mul_comm _ _)).trans (this.symm.trans (congrArg det (Matrix.ext fun j j' => ?_))))
  rw [updateCol_apply, of_apply, of_apply]
  split_ifs with q
  · have := congrArg (σ j) (eq_neg_of_add_eq_zero_left (hx i (α j)))
    simp only [map_neg, map_sum, Algebra.smul_def, map_mul, AlgEquiv.commutes] at this
    simp only [q, Function.update_self, of_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
    exact this.symm
  · rw [Function.update_of_ne q]; rfl

omit [Fintype ι] [DecidableEq ι]
variable {k β L' : Type} [Field k] [Field L'] [Algebra k Ω] [Algebra k L] [Algebra k L']
omit [Field Ω] [Algebra Ω L] [Algebra k Ω] in
theorem shift {P : MvPolynomial (Option τ) k} {a : L} {y' : τ → L'} (σ : L →ₐ[k] L') (s : ∀ t, ∃ n : ℤ, σ (y t) = y' t + n) (p : P ≠ 0)
    (e : aeval (fun o => o.elim a y) P = 0) : ∃ Q : MvPolynomial (Option τ) k, Q ≠ 0 ∧ Q.totalDegree ≤ P.totalDegree ∧
      aeval (fun o => o.elim (σ a) y') Q = 0 := by
  choose n s using s
  refine ⟨aeval (fun o => X o + C ((o.elim 0 n : ℤ) : k)) P, fun z => p ?_, v121055 (fun o => (totalDegree_add _ _).trans (by
    rw [totalDegree_X, totalDegree_C]; rfl)) P, ?_⟩
  · have := congrArg (aeval fun o : Option τ => X o - C ((o.elim 0 n : ℤ) : k)) z
    rw [comp_aeval_apply] at this
    simpa using this
  · rw [comp_aeval_apply, ← map_zero σ, ← e, comp_aeval_apply]
    exact congrArg (aeval · P) (funext fun o => by cases o <;> simp [s])
theorem w029846 [Fintype ι] {b : β → Ω} {u : ι → Ω} {G : ℕ} (h : ∀ l, ∃ p q : MvPolynomial β k, p.totalDegree ≤ G ∧ q.totalDegree ≤ G ∧
    aeval b q ≠ 0 ∧ aeval b q * u l = aeval b p) :
    ∃ s ≠ 0, ∀ l, ∃ p : MvPolynomial β k, p.totalDegree ≤ G + Fintype.card ι * G ∧ s * u l = aeval b p := by
  classical
  choose p q dp dq n e using h
  refine ⟨∏ l, aeval b (q l), Finset.prod_ne_zero_iff.2 fun l _ => n l, fun l => ⟨p l * ∏ l' ∈ Finset.univ.erase l, q l',
    (totalDegree_mul _ _).trans (add_le_add (dp l) ((totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ G fun l _ => dq l).trans
      (Nat.mul_le_mul_right G (Finset.card_le_univ _))))), ?_⟩⟩
  rw [map_mul, map_prod, ← e, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l), mul_right_comm]
variable [IsScalarTower k Ω L] {z : ι → Ω}
theorem v777704 {b : β → Ω} (t : IntermediateField.adjoin k (Set.range b) = ⊤)
    (a : ∀ l, ∃ P : MvPolynomial (Option ι) k, P ≠ 0 ∧ aeval (fun o => o.elim (b l) z) P = 0)
    (I : AlgebraicIndependent k (Sum.elim (algebraMap Ω L ∘ z) y)) : AlgebraicIndependent Ω y := by
  obtain ⟨w774279, w932084⟩ := AlgebraicIndependent.sumElim_iff.1 (show AlgebraicIndependent k (Sum.elim y (algebraMap Ω L ∘ z)) from by
    convert I.comp _ (Equiv.sumComm _ _).injective using 1
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  refine .of_ringHom_of_comp_eq ((algebraMap Ω L).codRestrict (Subalgebra.algebraicClosure _ L) fun w => ?_) (RingHom.id L)
    w932084.subalgebraAlgebraicClosure (RingHom.injective _) rfl
  have m : w ∈ IntermediateField.adjoin k (Set.range b) := t ▸ trivial
  change IsAlgebraic _ _
  induction m using IntermediateField.adjoin_induction with
  | mem w m =>
    obtain ⟨l, rfl⟩ := m
    obtain ⟨P, p, e⟩ := a l
    obtain ⟨Q, q, -, e'⟩ := shift (y' := algebraMap Ω L ∘ z) (IsScalarTower.toAlgHom k Ω L) (fun _ => ⟨0, by simp⟩) p e
    exact not_not.1 fun n => q (((w774279.option_iff_transcendental _).2 n).eq_zero_of_aeval_eq_zero Q e')
  | algebraMap w => rw [← IsScalarTower.algebraMap_apply]; exact isAlgebraic_algebraMap (algebraMap k (Algebra.adjoin k _) w)
  | add _ _ _ _ p q => rw [map_add]; exact p.add q
  | inv _ _ p => rw [map_inv₀]; exact p.inv
  | mul _ _ _ _ p q => rw [map_mul]; exact p.mul q
theorem spec [CharZero k] (I : AlgebraicIndependent Ω y) {P : MvPolynomial (Option (ι ⊕ τ)) k} {a : Ω} (p : P ≠ 0)
    (e : aeval (fun o => o.elim (algebraMap Ω L a) (Sum.elim (algebraMap Ω L ∘ z) y)) P = 0) :
    ∃ Q : MvPolynomial (Option ι) k, Q ≠ 0 ∧ Q.totalDegree ≤ P.totalDegree ∧ aeval (fun o => o.elim a z) Q = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, eval n P ≠ 0 := not_forall.1 fun u => p (MvPolynomial.funext fun n => (u n).trans (map_zero _).symm)
  have z0 : aeval (fun o : Option (ι ⊕ τ) => o.elim (C a) (Sum.elim (C ∘ z) X) : _ → MvPolynomial τ Ω) P = 0 :=
    I.eq_zero_of_aeval_eq_zero _ ((comp_aeval_apply _ ((aeval y).restrictScalars k) P).trans ((congrArg (aeval · P) (funext fun o => by
      rcases o with _ | _ | _ <;> simp)).trans e))
  refine ⟨aeval (fun o => o.elim (X none) (Sum.elim (X ∘ some) fun t => C (n (some (.inr t))))) P, fun u => hn ?_, v121055 (fun o => by
    rcases o with _ | _ | _ <;> simp) P, ?_⟩
  · have := congrArg (aeval fun o : Option ι => n (o.map .inl)) u
    rw [comp_aeval_apply, map_zero] at this
    exact (congrArg (aeval · P) (funext fun o => by rcases o with _ | _ | _ <;> simp)).trans this
  · have := congrArg ((aeval fun t => algebraMap k Ω (n (some (.inr t))) : MvPolynomial τ Ω →ₐ[Ω] Ω).restrictScalars k) z0
    rw [comp_aeval_apply, map_zero] at this
    rw [comp_aeval_apply]
    exact (congrArg (aeval · P) (funext fun o => by rcases o with _ | _ | _ <;> simp)).trans this

end w858682.w207268

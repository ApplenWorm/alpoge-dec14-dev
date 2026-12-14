import P.M12478
set_option autoImplicit false

namespace w740347.w230289
open MvPolynomial Matrix
noncomputable section
variable {E Q ι T Λ : Type} [Field E] [Field Q] [Algebra E Q] {I : Ideal (MvPolynomial ι Q)} {J : Ideal (MvPolynomial ι E)}
  {z : ι → Q} {o : ι} {f : T → ι}

def w201609 (ι : Type) (K : IntermediateField E Q) : Subring (MvPolynomial ι Q) := (map (algebraMap K Q)).range
def v893965 (I : Ideal (MvPolynomial ι Q)) (K : IntermediateField E Q) (z : ι → Q) : Prop :=
  ∀ G ∈ w201609 ι K, ∀ e, G.IsHomogeneous e → aeval z G = 0 → G ∈ I
section
variable {K K' : IntermediateField E Q} {G : MvPolynomial ι Q}
theorem w640019 : G ∈ w201609 ι K ↔ ∀ α, G.coeff α ∈ K := ⟨by rintro ⟨g, rfl⟩ α; rw [coeff_map]; exact (g.coeff α).2, fun h => by
  rw [G.as_sum]
  exact sum_mem fun α _ => ⟨monomial α ⟨_, h α⟩, map_monomial _ _ _⟩⟩
theorem w248451 (l : K ≤ K') (h : G ∈ w201609 ι K) : G ∈ w201609 ι K' := w640019.2 fun α => l (w640019.1 h α)
theorem w611232 (h : G ∈ w201609 ι K) (q : ∀ j, z j ∈ K) : aeval z G ∈ K := eval₂_mem (fun α _ => w640019.1 h α) q
theorem w953620 (h : G ∈ w201609 ι K) {F : ι → MvPolynomial ι Q} (q : ∀ j, F j ∈ w201609 ι K) : bind₁ F G ∈ w201609 ι K :=
  eval₂_mem (f := C) (p := G) (s := w201609 ι K) (fun α _ => RingHom.mem_range.2 ⟨C ⟨_, w640019.1 h α⟩, map_C _ _⟩) q
theorem ev (g : T → ι) (H : MvPolynomial T Q) : aeval (fun t => Ideal.Quotient.mk I (X (g t))) H = Ideal.Quotient.mk I (rename g H) :=
  AlgHom.congr_fun (algHom_ext fun t => by simp : aeval _ = (Ideal.Quotient.mkₐ Q I).comp (rename g)) H
theorem v105279 (b : AlgebraicIndependent Q fun t : Option T => Ideal.Quotient.mk I (X (t.elim o f))) (g : v893965 I K z) (e : z o = 1) :
    AlgebraicIndependent K (z ∘ f) := algebraicIndependent_iff.2 fun p q => by
  obtain ⟨d, G, h, u⟩ := v246913 p
  have := g (rename (fun t : Option T => t.elim o f) (map (algebraMap K Q) G)) ⟨_, map_rename _ _ _⟩ d (h.map _).rename_isHomogeneous
    (by rw [aeval_rename, aeval_map_algebraMap, u Q _ e]; exact q)
  obtain rfl : G = 0 := map_injective _ (algebraMap K Q).injective ((b.eq_zero_of_aeval_eq_zero _
    ((ev _ _).trans (Ideal.Quotient.eq_zero_iff_mem.2 this))).trans (map_zero _).symm)
  exact (aeval_X_left_apply p).symm.trans ((u _ (fun t => t.elim 1 X) rfl).symm.trans (map_zero _))
end
theorem up [Infinite E] (w513829 : J.map (map (algebraMap E Q)) = I) (c : ∀ c : Q, ∀ P ∈ I, aeval (c • z) P = 0) (e : z o = 1)
    (b : AlgebraicIndependent E (z ∘ f)) : AlgebraicIndependent Q fun t : Option T => Ideal.Quotient.mk I (X (t.elim o f)) := by
  classical
  refine algebraicIndependent_iff.2 fun g q => MvPolynomial.ext _ _ fun α => (Module.forall_dual_apply_eq_zero_iff E _).1 fun φ => ?_
  rw [ev, Ideal.Quotient.eq_zero_iff_mem, ← w513829, g.as_sum, map_sum] at q
  have := v467982 (s := g.support) (c := fun α => g.coeff α) (g := fun α => rename (fun t : Option T => t.elim o f) (monomial α 1))
    ((congrArg (· ∈ _) (Finset.sum_congr rfl fun α _ => by
      rw [map_rename, map_monomial, map_one, ← rename_C (fun t : Option T => t.elim o f), ← map_mul, C_mul_monomial, mul_one])).mpr q) φ
  simp only [← map_smul, ← map_sum] at this
  have k : (∑ β ∈ g.support, monomial β (φ (g.coeff β) • (1 : E))).coeff α = φ (g.coeff α) := by
    by_cases q : g.coeff α = 0 <;> simp [coeff_sum, coeff_monomial, q]
  generalize ∑ β ∈ g.support, monomial β (φ (g.coeff β) • (1 : E)) = H at this k
  suffices H = 0 by rw [← k, this]; rfl
  refine (mul_eq_zero.1 (MvPolynomial.funext fun u => ?_ : X none * H = 0)).resolve_left (X_ne_zero _)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
  intro u0
  have a := c (algebraMap E Q (u none)) _ (w513829.le (Ideal.mem_map_of_mem _ this))
  rw [aeval_map_algebraMap, aeval_rename] at a
  have := congrArg (aeval fun t => u (some t) / u none) (b.eq_zero_of_aeval_eq_zero (aeval (fun t => C (u none) * t.elim 1 X) H)
    ((w011106 _ _ _).trans (.trans (congrArg (aeval · H) (funext fun t => by cases t <;> simp [e, Algebra.smul_def])) a)))
  rw [w011106, map_zero] at this
  exact .trans (congrArg (aeval · H) (funext fun t => by cases t <;> simp [mul_div_cancel₀, u0])) this
theorem v042171 {y : T → Q} {W : Set Q} (b : AlgebraicIndependent E y) (m : ∀ t, y t ∈ W)
    (a : ∀ w ∈ W, IsAlgebraic (Algebra.adjoin E (Set.range y)) w) : Algebra.trdeg E (IntermediateField.adjoin E W) = Cardinal.mk T := by
  let F : IntermediateField E Q := ((Subalgebra.algebraicClosure (Algebra.adjoin E (Set.range y)) Q).restrictScalars E).toIntermediateField
    fun _ h => IsAlgebraic.inv_iff.2 h
  let y' : T → IntermediateField.adjoin E W := fun t => ⟨y t, IntermediateField.subset_adjoin _ _ (m t)⟩
  refine ((AlgebraicIndependent.of_comp (x := y') (IntermediateField.val _) b).isTranscendenceBasis_iff.2
    fun κ w i j e k => by_contra fun c => ?_).cardinalMk_eq_trdeg.symm
  refine (i.map' (f := IntermediateField.val _) Subtype.val_injective).transcendental_adjoin (s := Set.range j) c ?_
  rw [← Set.range_comp, Function.comp_assoc, e]
  exact (IntermediateField.adjoin_le_iff (T := F)).2 a (w k).2
def w588642 (I : Ideal (MvPolynomial ι Q)) (K : ℕ → IntermediateField E Q) (o : ι) (n : ℕ) (z : ι → Q) : Prop :=
  v893965 I (K n) z ∧ (∀ P ∈ I, aeval z P = 0) ∧ z o = 1 ∧ ∀ j, z j ∈ K (n + 1)
variable {K : ℕ → IntermediateField E Q} {τ : Λ → ℕ} {p : Λ → ι → Q} (w097175 : Monotone K) (i : Function.Injective τ)
  (h : ∀ l, w588642 I K o (τ l) (p l))
include w097175 i h
theorem w208398 {a l : Λ} {s : Finset Λ} (n : a ∉ s) (u : ∀ x ∈ s, τ x ≤ τ a) (m : l ∈ s) (j) : p l j ∈ K (τ a) :=
  w097175 (Nat.succ_le_of_lt ((u l m).lt_of_ne fun e => n (i e ▸ m))) ((h l).2.2.2 j)
theorem w779696 (b : AlgebraicIndependent Q fun t : Option T => Ideal.Quotient.mk I (X (t.elim o f))) (s : Finset Λ) :
    AlgebraicIndependent E fun q : s × T => p q.1 (f q.2) := by
  classical
  refine Finset.induction_on_max_value τ s algebraicIndependent_empty_type fun a s n u ih => ?_
  · refine (congrArg (AlgebraicIndependent E ·) (funext ?_)).mp ((ih.sumElim_of_tower (Set.range_subset_iff.2 fun q =>
      ⟨⟨_, w208398 w097175 i h n u q.1.2 _⟩, rfl⟩) (v105279 b (h a).1 (h a).2.2.1)).comp (fun q : {l // l ∈ insert a s} × T =>
        if e : q.1.1 = a then .inl q.2 else .inr (⟨q.1, Finset.mem_of_mem_insert_of_ne q.1.2 e⟩, q.2)) ?_)
    · rintro ⟨⟨l, m⟩, t⟩
      by_cases e : l = a <;> simp [e]
    · rintro ⟨⟨l, m⟩, t⟩ ⟨⟨l', m'⟩, t'⟩
      by_cases e : l = a <;> by_cases e' : l' = a <;> simp [e, e']
theorem w774648 [Infinite E] [I.IsPrime] {κ : ℕ} {f : Fin κ → ι} (d : Algebra.trdeg Q (MvPolynomial ι Q ⧸ I) = (κ + 1 : ℕ))
    (hm : ∀ P ∈ I, ∀ m, homogeneousComponent m P ∈ I) (w513829 : J.map (map (algebraMap E Q)) = I)
    (b : AlgebraicIndependent Q fun t : Option (Fin κ) => Ideal.Quotient.mk I (X (t.elim o f))) (s : Finset Λ) :
    Algebra.trdeg E (IntermediateField.adjoin E {a | ∃ l ∈ s, ∃ j, a = p l j}) = (s.card * κ : ℕ) := by
  have k := w779696 w097175 i h b s
  refine (v042171 k (fun q => by exact ⟨_, q.1.2, _, rfl⟩) ?_).trans (by simp)
  rintro _ ⟨l, m, j, rfl⟩
  refine IsAlgebraic.tower_top_of_subalgebra_le (Algebra.adjoin_mono (s := Set.range (p l ∘ f))
    (Set.range_subset_iff.2 fun t => by exact ⟨(⟨l, m⟩, t), rfl⟩)) (by_contra fun c => ?_)
  have := (up (f := fun t : Option (Fin κ) => t.elim j f) w513829 (v439092 hm (h l).2.1) (h l).2.2.1 ((congrArg (AlgebraicIndependent E ·)
    (funext fun t => by cases t <;> rfl)).mp (AlgebraicIndependent.option_iff.2
      ⟨k.comp (fun t => (⟨l, m⟩, t)) (Prod.mk_right_injective _), c⟩))).cardinalMk_le_trdeg
  rw [d, Cardinal.mk_fintype, Nat.cast_le] at this
  simp at this
theorem w325159 [Fintype Λ] [DecidableEq Λ] {e : ℕ} {P : Λ → MvPolynomial ι Q} (c : ∀ l, P l ∈ w201609 ι (K 0) ∧ (P l).IsHomogeneous e)
    (b : ∀ a : Λ → Q, ∑ l, C (a l) * P l ∈ I → a = 0) : (of fun l k => aeval (p l) (P k)).det ≠ 0 := by
  have : ∀ s : Finset Λ, LinearIndepOn Q (fun l k => aeval (p l) (P k)) (s : Set Λ) := fun s => by
    refine Finset.induction_on_max_value τ s (by simp) fun a s n u ih => ?_
    · have l := w097175 (τ a).zero_le
      obtain ⟨w, w247127, w579066⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := mulVecLin (of fun (x : s) k =>
        (⟨_, w611232 (w248451 l (c k).1) (w208398 w097175 i h n u x.2)⟩ : K (τ a)))) (by
          simpa using Finset.card_lt_univ_of_notMem n))
      rw [Finset.coe_insert]
      refine ih.insert fun q => w579066 (funext fun k => Subtype.ext (congrFun (b (fun k => w k) ((h a).1 _
        (sum_mem fun k _ => mul_mem ⟨C (w k), map_C _ _⟩ (w248451 l (c k).1)) e (IsHomogeneous.sum _ _ _ fun k _ => (c k).2.C_mul _) ?_)) k))
      have := Submodule.span_le (p := LinearMap.ker (dotProductBilin Q Q fun k => (w k : Q))).2 (by
        rintro _ ⟨x, m, rfl⟩
        simpa [mulVec, dotProduct, mul_comm] using congrArg Subtype.val (congrFun w247127 ⟨x, m⟩)) q
      simpa [dotProduct] using this
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 
    (LinearIndependent.comp (this Finset.univ) (fun l => ⟨l, Finset.mem_univ l⟩) fun _ _ => congrArg Subtype.val))).ne_zero
end
end w740347.w230289

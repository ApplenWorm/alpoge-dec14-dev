import P.M47078

namespace w595962

open w242173.K w123946 Matrix

variable {g h q : ℕ} {I : Type} [Fintype I] [DecidableEq I] (ε : Fin h ≃ Fin g × I) {Ω : I → Matrix (Fin g) (Fin g) ℂ}

def w141948 (Ω : I → Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin h) (Fin h) ℂ := (blockDiagonal Ω).submatrix ε ε

def v820865 {R : Type} (i : I) (a : (Fin h → R) × (Fin h → R)) : (Fin g → R) × (Fin g → R) :=
  (fun k => a.1 (ε.symm (k, i)), fun k => a.2 (ε.symm (k, i)))

omit [DecidableEq I] in
theorem w173689 {R : Type} [CommRing R] (x y : Fin h → R) :
    x ⬝ᵥ y = ∑ i, (fun k => x (ε.symm (k, i))) ⬝ᵥ fun k => y (ε.symm (k, i)) := by
  simp only [dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type_right]

theorem w650039 {R : Type} [CommRing R] (M : I → Matrix (Fin g) (Fin g) R) (x : Fin h → R) (i : I) :
    (fun k => ((blockDiagonal M).submatrix ε ε *ᵥ x) (ε.symm (k, i))) = M i *ᵥ fun k => x (ε.symm (k, i)) := by
  funext k
  simp only [mulVec, dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type]
  simp [blockDiagonal_apply]

omit [Fintype I] [DecidableEq I] in
theorem w045954 {R : Type} (x : I → (Fin g → R) × (Fin g → R)) : ∃ a, ∀ i, v820865 ε i a = x i :=
  ⟨(fun j => (x (ε j).2).1 (ε j).1, fun j => (x (ε j).2).2 (ε j).1), fun i => by simp [v820865]⟩

omit [Fintype I] [DecidableEq I] in
theorem w117230 (a : w811617 (Fin h)) : a ∈ w829584 (Fin h) ↔ ∀ i, v820865 ε i a ∈ w829584 (Fin g) := by
  simp only [w829584, v820865, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]
  exact ⟨fun H i => ⟨fun k => H.1 _, fun k => H.2 _⟩, fun H =>
    ⟨fun j => by simpa using (H (ε j).2).1 (ε j).1, fun j => by simpa using (H (ε j).2).2 (ε j).1⟩⟩

theorem w730365 (w976298 : ∀ i, w421579 (Ω i)) : w421579 (w141948 ε Ω) := by
  have hs : (w141948 ε Ω).IsSymm := by
    refine IsSymm.submatrix ?_ ε
    rw [IsSymm, blockDiagonal_transpose]
    exact congrArg _ (funext fun i => (w976298 i).1)
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun j k => by simp [hs.apply j k]) fun x hx => ?_⟩
  have e : (w141948 ε Ω).map Complex.im = (blockDiagonal fun i => (Ω i).map Complex.im).submatrix ε ε := by
    rw [w141948, ← submatrix_map, blockDiagonal_map _ _ Complex.zero_im]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  rw [e, w173689 ε]
  simp only [w650039]
  refine Finset.sum_pos' (fun i _ => (w976298 i).2.posSemidef.dotProduct_mulVec_nonneg fun k => x (ε.symm (k, i)))
    ⟨(ε j).2, Finset.mem_univ _, (w976298 _).2.dotProduct_mulVec_pos (x := fun k => x (ε.symm (k, (ε j).2))) fun h0 => hj ?_⟩
  simpa using congrFun h0 (ε j).1

omit [DecidableEq I] in
theorem w845043 (a b : w811617 (Fin h)) : w419095 a b = ∑ i, w419095 (v820865 ε i a) (v820865 ε i b) := by
  simp only [w419095, w173689 ε a.1, w173689 ε a.2, Finset.sum_sub_distrib, v820865]

omit [DecidableEq I] in
theorem w461351 (a b : V (Fin h)) : sym a b = ∑ i, sym (v820865 ε i a) (v820865 ε i b) := by
  simp only [sym, w173689 ε a.1, w173689 ε a.2, Finset.sum_sub_distrib, v820865]

omit [DecidableEq I] in
theorem w375358 (t : I → ℂ) : ex (∑ i, t i) = ∏ i, ex (t i) := by
  simp only [ex, Finset.mul_sum, Complex.exp_sum]

omit [Fintype I] [DecidableEq I] in
theorem w840369 : ∃ Q : w811617 (Fin h) ⧸ w829584 (Fin h) ≃+ (I → w811617 (Fin g) ⧸ w829584 (Fin g)),
    ∀ (a : w811617 (Fin h)) i, Q a i = (v820865 ε i a : w811617 (Fin g)) := by
  let φ : w811617 (Fin h) →+ (I → w811617 (Fin g) ⧸ w829584 (Fin g)) :=
    AddMonoidHom.mk' (fun a i => (v820865 ε i a : w811617 (Fin g))) fun a b => rfl
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := w045954 ε fun i => (y i).out
    exact ⟨a, funext fun i => (congrArg _ (ha i)).trans (y i).out_eq⟩
  have hk : w829584 (Fin h) = φ.ker := AddSubgroup.ext fun a => by
    rw [w117230 ε, AddMonoidHom.mem_ker, funext_iff]
    exact forall_congr' fun i => (QuotientAddGroup.eq_zero_iff _).symm
  exact ⟨QuotientAddGroup.liftEquiv _ hφ hk, fun a i => rfl⟩

theorem w844408 {F : I → V (Fin g) → ℂ} (hF : ∀ i, w463289 (Ω i) (w829584 _) q (F i)) :
    w463289 (w141948 ε Ω) (w829584 _) q fun x => ∏ i, F i (v820865 ε i x) := by
  choose f hf e using fun i => (hF i).1
  have hp (a : V (Fin h)) (i : I) :
      (fun k => w443008 (w141948 ε Ω) a (ε.symm (k, i))) = w443008 (Ω i) (v820865 ε i a) :=
    congrArg (· + w040329 (v820865 ε i a).2) (w650039 ε Ω (w040329 a.1) i)
  refine ⟨⟨fun z => ∏ i, f i fun k => z (ε.symm (k, i)), ?_, fun a => ?_⟩, fun l hl => funext fun a => ?_⟩
  · have hd (i : I) : Differentiable ℂ fun z : Fin h → ℂ => f i fun k => z (ε.symm (k, i)) := by
      have := hf i
      fun_prop
    exact fun z => (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e, hp, w173689 ε (w040329 a.1), Finset.mul_sum, w375358, Finset.prod_mul_distrib]
    rfl
  · simp only [v159054, w461351 ε, Complex.ofReal_sum, Finset.mul_sum, w375358, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => congrFun ((hF i).2 _ ((w117230 ε l).1 hl i)) (v820865 ε i a)

omit [DecidableEq I] in
theorem w455729 {F : I → V (Fin g) → ℂ} (hF : ∀ i, F i ≠ 0) :
    (fun x : V (Fin h) => ∏ i, F i (v820865 ε i x)) ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (hF i)
  obtain ⟨a, ha⟩ := w045954 ε x
  exact Function.ne_iff.2 ⟨a, Finset.prod_ne_zero_iff.2 fun i _ => by rw [ha]; exact hx i⟩

end w595962

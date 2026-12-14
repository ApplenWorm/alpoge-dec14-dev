import P.M51877

noncomputable section

namespace w439130.w893729.v240138

open w285463 IsLocalRing MvPolynomial

theorem w867932 {A B k ι : Type} [CommRing A] [CommRing B] [CommRing k] [Algebra A B] [Algebra A k] [Algebra B k]
    [DecidableEq ι] (d : Derivation A B k) (s : Finset ι) (f : ι → B) :
    d (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) • d (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha, d.leibniz, ih, Finset.smul_sum, add_comm]
    refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm,
      Finset.prod_insert fun h => ha (Finset.mem_of_mem_erase h), mul_smul]

theorem w592257 {A B k ι : Type} [CommRing A] [CommRing B] [CommRing k] [Algebra A B] [Algebra A k] [Algebra B k]
    [Fintype ι] [DecidableEq ι] (d : Derivation A B k) (N : Matrix ι ι B) :
    d N.det = ∑ i, ((N.map (algebraMap B k)).updateRow i fun j => d (N i j)).det := by
  simp only [← Matrix.det_transpose N, ← Matrix.det_transpose (Matrix.updateRow _ _ _), Matrix.det_apply, map_sum,
    Units.smul_def, map_zsmul, w867932, Finset.smul_sum, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => congrArg _ ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Matrix.updateRow_self, Algebra.smul_def, map_prod]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by
    rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hl), Matrix.map_apply])

theorem w836126 {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B] [Algebra A k] [Algebra B k]
    [IsScalarTower A B k] (δ : Derivation A B B) (hN : w300133 δ) (d : Derivation A B k)
    (h0 : ∀ b, algebraMap B k (δ b) = 0) (h1 : ∀ b, d (δ b) = 0) (b : B) : d b = 0 := by
  have : Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range δ)) := hN
  let φ (d : Derivation A B k) : B →ₐ[A] TrivSqZeroExt k k :=
    { toFun := fun b => .inl (algebraMap B k b) + .inr (d b)
      map_one' := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun _ _ => by ext <;> simp
      map_mul' := fun _ _ => by ext <;> simp [Algebra.smul_def, mul_comm, TrivSqZeroExt.algebraMap_eq_inl]
      commutes' := fun a => by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl', ← IsScalarTower.algebraMap_apply] }
  have w456038 (d : Derivation A B k) (h1 : ∀ b, d (δ b) = 0) : ∀ a ∈ Ideal.span (Set.range δ), φ d a = 0 := fun a ha =>
    (Ideal.span_le (I := RingHom.ker (φ d))).mpr (by rintro _ ⟨b, rfl⟩; simp [φ, h0, h1]) ha
  have := Algebra.FormallyUnramified.lift_unique' (TrivSqZeroExt.fstHom A k k)
    ⟨2, by
      rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
      intro x hx y hy
      have hx : x.fst = 0 := hx
      have hy : y.fst = 0 := hy
      ext <;> simp [hx, hy]⟩
    (Ideal.Quotient.liftₐ _ (φ d) (w456038 d h1)) (Ideal.Quotient.liftₐ _ (φ 0) (w456038 0 fun _ => rfl))
    (Ideal.Quotient.algHom_ext A (by ext; simp [φ]))
  simpa [φ] using congrArg (fun ψ => (ψ (Ideal.Quotient.mk _ b)).snd) this

end w439130.w893729.v240138

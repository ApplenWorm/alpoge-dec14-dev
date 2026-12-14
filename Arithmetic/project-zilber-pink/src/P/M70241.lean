import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w367924
open Matrix Module

variable {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] {K' K : Type} [Field K']
  [Field K] [CharZero K'] [CharZero K] {ρ' : K' →+* Matrix a a ℚ} {ρ : K →+* Matrix b b ℚ} {j : K' →+* K} {α : Matrix b a ℚ}
theorem w744206 {f : K} {v : b → ℚ} (h : ρ f *ᵥ v = 0) (z : v ≠ 0) : f = 0 := by_contra fun n => z (by
  rw [← one_mulVec v, ← ρ.map_one, ← inv_mul_cancel₀ n, map_mul, ← mulVec_mulVec, h, mulVec_zero])
theorem v602423 {v} (z : α *ᵥ v ≠ 0) (h : ∀ x, ∃ f, α * ρ' x = ρ f * α) : ∃ j : K' →+* K, ∀ x, α * ρ' x = ρ (j x) * α := by
  choose j h using h
  have u : ∀ {f g}, ρ f * α = ρ g * α → f = g := fun e => sub_eq_zero.1 (w744206 (ρ := ρ) (by
    rw [map_sub, sub_mulVec, mulVec_mulVec, mulVec_mulVec, e, sub_self]) z)
  exact ⟨⟨⟨⟨j, u (by simp [← h])⟩, fun x y => u (by rw [← h, map_mul, map_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc, h, Matrix.mul_assoc])⟩,
    u (by simp [← h]), fun x y => u (by rw [← h, map_add, map_add, Matrix.mul_add, Matrix.add_mul, h, h])⟩, h⟩
variable (ρ' ρ j α) in
structure w654880 : Prop where
  inj : Function.Injective α.mulVec
  hj : ∀ x, α * ρ' x = ρ (j x) * α
  gen : ∀ P : Submodule ℚ (b → ℚ), (∀ f x, ρ f *ᵥ α *ᵥ x ∈ P) → ∀ v, v ∈ P
  ex : ∀ s, (∀ x, ρ' x * s = s * ρ' x) → ∃ t, t * α = α * s ∧ ∀ f, ρ f * t = t * ρ f
theorem w654880.ext (h : w654880 ρ' ρ j α) {A B : Matrix c b ℚ} (e : ∀ f, A * (ρ f * α) = B * (ρ f * α)) : A = B :=
  ext_iff_mulVec.2 (h.gen (LinearMap.eqLocus A.mulVecLin B.mulVecLin) fun f x => show A *ᵥ _ = B *ᵥ _ by simp only [mulVec_mulVec, e])
variable (ρ' K) in
theorem v034202 : ∃ (m : ℕ) (c : Fin m → (a → ℚ) → K'), ∀ {b : Type} [Fintype b] [DecidableEq b] {ρ : K →+* Matrix b b ℚ} {j α},
    w654880 ρ' ρ j α → ∃ Ψ : (Fin m → K) ≃ₗ[ℚ] (b → ℚ), ∀ f v, Ψ (fun i => f * j (c i v)) = ρ f *ᵥ α *ᵥ v := by
  letI : Module K' (a → ℚ) := Module.compHom _ ((toLinAlgEquiv' (R := ℚ) (n := a)).toRingEquiv.toRingHom.comp ρ')
  have : FiniteDimensional K' (a → ℚ) := Module.Finite.right ℚ K' _
  have w942729 : ∀ (x : K') (v : a → ℚ), x • v = ρ' x *ᵥ v := fun _ _ => rfl
  let x := finBasis K' (a → ℚ)
  refine ⟨_, fun i v => x.repr v i, fun {b _ _ ρ j α} h => ?_⟩
  let Ψ : (_ → K) →ₗ[ℚ] b → ℚ := ∑ i, (mulVecBilin ℚ ℚ).flip (α *ᵥ x i) ∘ₗ ρ.toRatAlgHom.toLinearMap ∘ₗ LinearMap.proj i
  have p : ∀ f, Ψ f = ∑ i, ρ (f i) *ᵥ α *ᵥ x i := fun f => LinearMap.sum_apply _ _ _
  have q : ∀ f v, Ψ (fun i => f * j (x.repr v i)) = ρ f *ᵥ α *ᵥ v := fun f v => by
    conv_rhs => rw [← x.sum_repr v]
    simp only [p, mulVec_sum, w942729, mulVec_mulVec, h.hj, map_mul, Matrix.mul_assoc]
  refine ⟨.ofBijective Ψ ⟨(injective_iff_map_eq_zero Ψ).2 fun f z => funext fun i => ?_, h.gen Ψ.range fun f v => ⟨_, q f v⟩⟩, q⟩
  obtain ⟨s, hs⟩ : ∃ s : Matrix a a ℚ, ∀ v, s *ᵥ v = x.repr v i • x i :=
    ⟨LinearMap.toMatrix' (((x.coord i).smulRight (x i)).restrictScalars ℚ), fun v => by simp⟩
  obtain ⟨t, t1, t2⟩ := h.ex s fun y => ext_iff_mulVec.2 fun v => by
    simp only [← mulVec_mulVec, hs, ← w942729, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul]
  have : ∀ k, t *ᵥ ρ (f k) *ᵥ α *ᵥ x k = ρ (f k) *ᵥ α *ᵥ s *ᵥ x k := fun k => by
    simp only [mulVec_mulVec, ← t1, ← Matrix.mul_assoc, t2]
  replace z := congrArg (t *ᵥ ·) z
  simp only [p, mulVec_sum, this, hs, mulVec_zero] at z
  rw [Finset.sum_eq_single i (fun k _ n => by simp [Finsupp.single_eq_of_ne n.symm]) (by simp), x.repr_self, Finsupp.single_eq_same,
    one_smul] at z
  exact w744206 z fun e => x.ne_zero i (h.inj (e.trans (mulVec_zero α).symm))
theorem w593362 {ω : K →+* Matrix c c ℚ} {ι : Matrix c a ℚ} (h : w654880 ρ' ω j ι) (k : w654880 ρ' ρ j α) : ∃ η : Matrix b c ℚ,
    Function.Injective η.mulVec ∧ Fintype.card c = Fintype.card b ∧ η * ι = α ∧ ∀ f, η * ω f = ρ f * η := by
  obtain ⟨m, e, p⟩ := v034202 K ρ'
  obtain ⟨Ψ, p1⟩ := p h
  obtain ⟨Φ, p2⟩ := p k
  obtain ⟨η, q⟩ : ∃ η : Matrix b c ℚ, ∀ v, η *ᵥ v = (Ψ.symm.trans Φ) v := ⟨LinearMap.toMatrix' (Ψ.symm.trans Φ), fun v => by simp⟩
  have r : ∀ f, η * (ω f * ι) = ρ f * α := fun f => ext_iff_mulVec.2 fun v => by simp [← mulVec_mulVec, q, ← p1, p2]
  exact ⟨η, funext q ▸ (Ψ.symm.trans Φ).injective, by simpa using (Ψ.symm.trans Φ).finrank_eq, by simpa using r 1, fun f => h.ext fun g => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ω f), ← map_mul, r, Matrix.mul_assoc, r, map_mul, Matrix.mul_assoc]⟩
theorem w396367 {r : ℚ} {q : ℕ} : r.den ∣ q ↔ ∃ z : ℤ, (z : ℚ) = q * r := by
  refine ⟨fun ⟨c, e⟩ => ⟨r.num * c, by rw [e]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩, fun ⟨z, e⟩ => ?_⟩
  rcases eq_or_ne q 0 with rfl | n
  · exact dvd_zero _
  · rw [show r = Rat.divInt z q by rw [Rat.divInt_eq_div, e, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 n)]]
    exact Int.natCast_dvd_natCast.1 (Rat.den_dvd z q)
theorem w269440 {q : ℕ} (h : ∀ i k, (α i k).den ∣ q) (x : a → ℤ) : ∃ y : b → ℤ, (fun i => (y i : ℚ)) = (q : ℚ) • α *ᵥ fun i => (x i : ℚ) := by
  choose z e using fun i k => w396367.1 (h i k)
  exact ⟨of z *ᵥ x, funext fun i => by simp [mulVec, dotProduct, e, Finset.mul_sum, mul_assoc]⟩
theorem w502884 {q : ℕ} {S : Set (a → ℚ)} (s : ∀ x : a → ℤ, (fun i => (x i : ℚ)) ∈ Submodule.span ℤ S)
    (h : ∀ v ∈ S, ∃ y : b → ℤ, (fun i => (y i : ℚ)) = (q : ℚ) • α *ᵥ v) (i k) : (α i k).den ∣ q := by
  obtain ⟨y, e⟩ := (Submodule.span_le (p := ((Algebra.linearMap ℤ ℚ).compLeft b).range.comap
    (((q : ℚ) • α.mulVecLin).restrictScalars ℤ))).2 h (s (Pi.single k 1))
  exact w396367.2 ⟨y i, (congrFun e i).trans (by simp [mulVec, dotProduct, Pi.single_apply])⟩
theorem w844287 (K' K : Type) [Field K'] [Field K] [NumberField K'] [NumberField K] :
    ∃ _ : Fintype (K' →+* K), Fintype.card (K' →+* K) ≤ finrank ℚ K' := by
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have i : Function.Injective (φ.comp : (K' →+* K) → _) := fun _ _ e => (RingHom.cancel_left φ.injective).1 e
  letI := Fintype.ofInjective _ i
  exact ⟨this, (Fintype.card_le_of_injective _ i).trans_eq (NumberField.Embeddings.card K' ℂ)⟩

end w581521.w367924

module
public import P.M20477

@[expose] public section

noncomputable section

namespace w439130.w611278.w429977

open Matrix

variable {g : ℕ}

lemma w703798 {ι : Type} [DecidableEq ι] {M : Matrix ι ι ℤ} :
    w823174 2 M ↔ ∀ i j, (2 : ℤ) ∣ (M - 1) i j := by
  simp only [w823174, Nat.cast_ofNat]

lemma w394581 {ι : Type} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℤ}
    (hM : w823174 2 M) (hN : w823174 2 N) : w823174 2 (M * N) := by
  rw [w703798] at *
  intro i j
  have e : M * N - 1 = (M - 1) * N + (N - 1) := by rw [sub_mul, one_mul]; abel
  rw [e, Matrix.add_apply, mul_apply]
  exact dvd_add (Finset.dvd_sum fun k _ => (hM i k).mul_right _) (hN i j)

lemma w813851 {ι : Type} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℤ} (hNM : N * M = 1) (hM : w823174 2 M) : w823174 2 N := by
  rw [w703798] at *
  intro i j
  have e : N - 1 = -(N * (M - 1)) := by rw [mul_sub, hNM, mul_one]; abel
  rw [e, neg_apply, dvd_neg, mul_apply]
  exact Finset.dvd_sum fun k _ => (hM k j).mul_left _

lemma w328898 {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hM : w823174 2 M) (v : ι → ℤ) (x : ι) : (2 : ℤ) ∣ (M *ᵥ v) x - v x := by
  have e : (M *ᵥ v) x - v x = ((M - 1) *ᵥ v) x := by simp [sub_mulVec]
  rw [e, mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => ((w703798.1 hM) x k).mul_right _

lemma w387699.w003089 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : w387699 γ) : w823174 2 γ := by
  rw [w703798]
  rcases h with ⟨B, -, rfl⟩ | ⟨B, -, rfl⟩ | ⟨U, hU, w315701, rfl⟩
  · rintro (i | i) (j | j) <;> simp [one_apply, -nsmul_eq_mul]
  · rintro (i | i) (j | j) <;> simp [one_apply, -nsmul_eq_mul]
  · have hV := w703798.1 (w813851 (nonsing_inv_mul U hU) w315701)
    have w883629 := w703798.1 w315701
    rintro (i | i) (j | j)
    · simpa [one_apply] using w883629 i j
    · simp
    · simp
    · have := hV j i
      simp only [Matrix.sub_apply, one_apply] at this
      simp only [Matrix.sub_apply, fromBlocks_apply₂₂, transpose_apply, one_apply, Sum.inr.injEq]
      by_cases hij : i = j
      · subst hij; simpa using this
      · simpa [hij, Ne.symm hij] using this

def w989610 (g : ℕ) : Subgroup (symplecticGroup (Fin g) ℤ) :=
  Subgroup.closure {γ | w387699 γ.1}

lemma w461597 {γ : symplecticGroup (Fin g) ℤ}
    (h : γ ∈ w989610 g) : w823174 2 γ.1 := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact w387699.w003089 hx
  | one => intro i j; simp
  | mul x y _ _ hx hy => rw [MulMemClass.coe_mul]; exact w394581 hx hy
  | inv x _ hx =>
    refine w813851 ?_ hx
    rw [← MulMemClass.coe_mul, inv_mul_cancel, OneMemClass.coe_one]

lemma w387699.v308409 {γ : symplecticGroup (Fin g) ℤ} (h : w387699 γ.1) :
    w387699 (γ⁻¹).1 := by
  have key : ∀ N, γ.1 * N = 1 → (γ⁻¹).1 = N := fun N hN => by
    calc (γ⁻¹).1 = (γ⁻¹).1 * (γ.1 * N) := by rw [hN, mul_one]
      _ = N := by
        rw [← mul_assoc, ← MulMemClass.coe_mul, inv_mul_cancel, OneMemClass.coe_one, one_mul]
  rcases h with ⟨B, hB, hγ⟩ | ⟨B, hB, hγ⟩ | ⟨U, hU, w315701, hγ⟩
  · refine Or.inl ⟨-B, hB.neg, key _ ?_⟩
    rw [hγ, fromBlocks_multiply]; simp
  · refine Or.inr (Or.inl ⟨-B, hB.neg, key _ ?_⟩)
    rw [hγ, fromBlocks_multiply]; simp
  · refine Or.inr (Or.inr ⟨U⁻¹, isUnit_nonsing_inv_det U hU,
      w813851 (nonsing_inv_mul U hU) w315701, key _ ?_⟩)
    rw [hγ, nonsing_inv_nonsing_inv U hU, fromBlocks_multiply]
    simp [mul_nonsing_inv U hU, ← transpose_mul]

lemma w403777 {γ : symplecticGroup (Fin g) ℤ} (h : γ ∈ w989610 g) :
    γ.1 ∈ Submonoid.closure {δ | w387699 δ} := by
  rw [w989610, ← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at h
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact Submonoid.subset_closure hx
    · have := w387699.v308409 (γ := x⁻¹) (Set.mem_inv.1 hx)
      rw [inv_inv] at this
      exact Submonoid.subset_closure this
  | one => exact one_mem _
  | mul x y _ _ hx hy => rw [MulMemClass.coe_mul]; exact mul_mem hx hy

def w236866 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 S 0 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp [hS], by simp⟩⟩

def w560318 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 0 S 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp [hS], by simp, by simp⟩⟩

def v518422 (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks U 0 0 Vᵀ, SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
    rw [← transpose_mul, mul_eq_one_comm.1 h]; simp⟩⟩

lemma w785002 (S S' : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (hS' : S'ᵀ = S') (h : S = 2 • S') : w236866 S hS ∈ w989610 g :=
  Subgroup.subset_closure (Or.inl ⟨S', hS', by subst h; rfl⟩)

lemma w649103 (S S' : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (hS' : S'ᵀ = S') (h : S = 2 • S') : w560318 S hS ∈ w989610 g :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨S', hS', by subst h; rfl⟩))

lemma w617500 (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (hU : w823174 2 U) : v518422 U V h ∈ w989610 g :=
  Subgroup.subset_closure (Or.inr (Or.inr ⟨U, isUnit_det_of_right_inverse h, hU, by
    simp [v518422, inv_eq_right_inv h]⟩))

lemma w048510 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (w236866 S hS).1 *ᵥ Sum.elim a c = Sum.elim (a + S *ᵥ c) c := by
  simp [w236866, fromBlocks_mulVec]

lemma w900694 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (w560318 S hS).1 *ᵥ Sum.elim a c = Sum.elim a (S *ᵥ a + c) := by
  simp [w560318, fromBlocks_mulVec]

lemma w650039 (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (a c : Fin g → ℤ) :
    (v518422 U V h).1 *ᵥ Sum.elim a c = Sum.elim (U *ᵥ a) (Vᵀ *ᵥ c) := by
  simp [v518422, fromBlocks_mulVec]

def w923933 (F : Finset (Fin g)) (γ : symplecticGroup (Fin g) ℤ) : Prop :=
  ∀ j ∉ F, γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0 ∧
    γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)

lemma w923933.mul {F : Finset (Fin g)} {γ δ : symplecticGroup (Fin g) ℤ}
    (hγ : w923933 F γ) (hδ : w923933 F δ) : w923933 F (γ * δ) := by
  intro j hj
  simp only [MulMemClass.coe_mul, ← mulVec_mulVec, (hδ j hj).1, (hδ j hj).2, (hγ j hj).1,
    (hγ j hj).2, and_self]

lemma w893699 (F : Finset (Fin g)) : w923933 F 1 := by
  intro j _
  simp only [OneMemClass.coe_one, one_mulVec, and_self]

lemma w149172 (j : Fin g) :
    (Sum.elim (Pi.single j 1) 0 : Fin g ⊕ Fin g → ℤ) = Pi.single (Sum.inl j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

lemma w719511 (j : Fin g) :
    (Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) : Fin g ⊕ Fin g → ℤ) =
      Pi.single (Sum.inr j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

lemma w850176 (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inr j) y = J (Fin g) ℤ y (Sum.inl j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inl j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← w149172, h] at h2
  rw [w149172, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

lemma w036190 (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inl j) y = -J (Fin g) ℤ y (Sum.inr j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inr j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← w719511, h] at h2
  rw [w719511, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

lemma w923933.v162730 {F : Finset (Fin g)} {γ : symplecticGroup (Fin g) ℤ}
    (hγ : w923933 F γ) (v : Fin g ⊕ Fin g → ℤ) {j : Fin g} (hj : j ∉ F) :
    (γ.1 *ᵥ v) (Sum.inl j) = v (Sum.inl j) ∧ (γ.1 *ᵥ v) (Sum.inr j) = v (Sum.inr j) := by
  constructor
  · simp [mulVec, dotProduct, w036190 γ j (hγ j hj).2, J, Fintype.sum_sum_type,
      one_apply]
  · simp [mulVec, dotProduct, w850176 γ j (hγ j hj).1, J, Fintype.sum_sum_type,
      one_apply]

def v661921 (v : Fin g ⊕ Fin g → ℤ) : Prop :=
  ∀ d : ℤ, (∀ x, d ∣ v x) → IsUnit d

lemma v661921.v487987 {v : Fin g ⊕ Fin g → ℤ} (w573381 : v661921 v)
    (γ : symplecticGroup (Fin g) ℤ) : v661921 (γ.1 *ᵥ v) := by
  intro d hd
  apply w573381 d
  have hv' : v = (γ⁻¹).1 *ᵥ (γ.1 *ᵥ v) := by
    rw [mulVec_mulVec, ← MulMemClass.coe_mul, inv_mul_cancel]; simp
  intro x
  rw [hv']
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun y _ => Dvd.dvd.mul_left (hd y) _

lemma w338132 (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) : (γ.1 *ᵥ Sum.elim (Pi.single p 1) 0) x = γ.1 x (Sum.inl p) := by
  rw [w149172, mulVec_single_one]; rfl

lemma w139345 (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) :
    (γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1)) x = γ.1 x (Sum.inr p) := by
  rw [w719511, mulVec_single_one]; rfl

def w788510 (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  w236866 (single i i (2 * k)) (by simp)

def w710229 (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  w560318 (single i i (2 * k)) (by simp)

def w935015 (i j : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  w236866 (single i j (2 * k) + single j i (2 * k)) (by simp [add_comm])

def w222272 (i j : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  w560318 (single i j (2 * k) + single j i (2 * k)) (by simp [add_comm])

def w301443 (i j : Fin g) (k : ℤ) (hij : i ≠ j) : symplecticGroup (Fin g) ℤ :=
  v518422 (1 + single i j (2 * k)) (1 - single i j (2 * k)) (by
    have h0 : single i j (2 * k) * single i j (2 * k) = 0 := by simp [Ne.symm hij]
    rw [add_mul, one_mul, mul_sub, mul_one, h0]; abel)

def w714889 (p : Fin g) : symplecticGroup (Fin g) ℤ :=
  v518422 (1 - single p p 2) (1 - single p p 2) (by
    ext x y
    by_cases hx : x = p <;> by_cases hy : y = p <;>
      simp [sub_mul, mul_sub, single_mul_single_same, hx, hy, one_apply, single_apply] <;> omega)

lemma w603378 (i : Fin g) (k : ℤ) : w788510 i k ∈ w989610 g :=
  w785002 _ (single i i k) _ (by simp) (by simp [smul_single])

lemma w711642 (i : Fin g) (k : ℤ) : w710229 i k ∈ w989610 g :=
  w649103 _ (single i i k) _ (by simp) (by simp [smul_single])

lemma w435161 (i j : Fin g) (k : ℤ) : w935015 i j k ∈ w989610 g :=
  w785002 _ (single i j k + single j i k) _ (by simp [add_comm])
    (by simp [smul_add, smul_single])

lemma w158846 (i j : Fin g) (k : ℤ) : w222272 i j k ∈ w989610 g :=
  w649103 _ (single i j k + single j i k) _ (by simp [add_comm])
    (by simp [smul_add, smul_single])

lemma w122715 (i j : Fin g) (k : ℤ) (hij : i ≠ j) :
    w301443 i j k hij ∈ w989610 g := by
  refine w617500 _ _ _ (w703798.2 fun x y => ?_)
  simp only [add_sub_cancel_left, single_apply]
  split_ifs <;> simp

lemma w707440 (p : Fin g) : w714889 p ∈ w989610 g := by
  refine w617500 _ _ _ (w703798.2 fun x y => ?_)
  simp only [sub_sub_cancel_left, neg_apply, single_apply]
  split_ifs <;> simp

lemma w269461 (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (w788510 i k).1 *ᵥ Sum.elim a c = Sum.elim (a + Pi.single i (2 * k * c i)) c := by
  rw [w788510, w048510]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

lemma w964441 (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (w710229 i k).1 *ᵥ Sum.elim a c = Sum.elim a (Pi.single i (2 * k * a i) + c) := by
  rw [w710229, w900694]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

lemma w395005 (i j : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (w935015 i j k).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (2 * k * c j) + Pi.single j (2 * k * c i)) c := by
  rw [w935015, w048510]
  congr 1
  funext x
  simp [add_mulVec, single_mulVec, Pi.single_apply, Function.update_apply, add_assoc]

lemma w197728 (i j : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (w222272 i j k).1 *ᵥ Sum.elim a c =
      Sum.elim a (c + Pi.single i (2 * k * a j) + Pi.single j (2 * k * a i)) := by
  rw [w222272, w900694]
  congr 1
  funext x
  simp [add_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]
  ring

lemma w807233 (i j : Fin g) (k : ℤ) (hij : i ≠ j) (a c : Fin g → ℤ) :
    (w301443 i j k hij).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (2 * k * a j)) (c - Pi.single j (2 * k * c i)) := by
  rw [w301443, w650039]
  congr 1 <;> funext x <;>
    simp [add_mulVec, sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

lemma w593271 (p : Fin g) (a c : Fin g → ℤ) :
    (w714889 p).1 *ᵥ Sum.elim a c =
      Sum.elim (a - Pi.single p (2 * a p)) (c - Pi.single p (2 * c p)) := by
  rw [w714889, w650039]
  congr 1 <;> funext x <;>
    simp [sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

lemma w303028 {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    w923933 F (w788510 i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [w269461] <;> congr 1 <;> funext x <;> simp [Pi.single_apply, hij]

lemma w687991 {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    w923933 F (w710229 i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [w964441] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hij]

lemma w862265 {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) : w923933 F (w935015 i j k) := by
  intro l hl
  have w425870 : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [w395005] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, w425870, hjl]

lemma w427669 {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) : w923933 F (w222272 i j k) := by
  intro l hl
  have w425870 : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [w197728] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, w425870, hjl]

lemma w233767 {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) (hij : i ≠ j) : w923933 F (w301443 i j k hij) := by
  intro l hl
  have w425870 : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [w807233] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, w425870, hjl]

lemma w554146 {F : Finset (Fin g)} {p : Fin g} (hp : p ∈ F) :
    w923933 F (w714889 p) := by
  intro l hl
  have w618899 : p ≠ l := fun h => hl (h ▸ hp)
  constructor <;> rw [w593271] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, w618899]

end w439130.w611278.w429977

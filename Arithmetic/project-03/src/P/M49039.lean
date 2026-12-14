module
public import P.M53790
import P.M99598

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem w659704 (o : Option (Fin g)) (G : w034115 g) :
    w056416.w999892.w459871 (w162124 g) (Pi.single (.inr o) 1) (w874333 g G) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine w056416.w999892.w521372 _ _
    (F := fun y => w056416.w999892.v973109 G fun s => y (.inl s))
    (fun y => (w056416.w999892.w748008 G ⟨fun s => y.1 (.inl s), y.2⟩).symm) x ?_
  have h : (fun t : ℂ => w056416.w999892.v973109 G fun s =>
      (x.1 + t • (Pi.single (.inr o) 1 : w314970 g → ℂ)) (.inl s)) =
      fun _ => w056416.w999892.v973109 G fun s => x.1 (.inl s) := by
    funext t
    congr 1
    funext s
    simp
  rw [h]
  exact hasDerivAt_const _ _

private theorem w204530 (c : w935068 g M) :
    w056416.w999892.w459871 (w162124 g) (Pi.single (.inr none) 1) (w456002 M c) =
      w061606 0 M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  refine w056416.w999892.w521372 _ _
    (F := fun y => y (.inr none) *
      w970752 0 M (w144437 fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c)
    (fun _ => rfl) x ?_
  have h : (fun t : ℂ => (x.1 + t • (Pi.single (.inr none) 1 : w314970 g → ℂ)) (.inr none) *
      w970752 0 M (w144437 fun s => (x.1 + t • (Pi.single (.inr none) 1 : w314970 g → ℂ)) (.inl s))
        ((1 : ℂ) • fun i => (x.1 + t • (Pi.single (.inr none) 1 : w314970 g → ℂ)) (.inr (some i))) c) =
      fun t => (x.1 (.inr none) + t) * (w061606 0 M 1 c).1 x := by
    funext t
    simp
    exact Or.inl (by show _ = w970752 0 M _ ((1 : ℂ) • _) c; rw [one_smul])
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℂ)).const_add (x.1 (.inr none))).mul_const ((w061606 0 M 1 c).1 x)

private theorem w453308 (j : Fin g) (c : w935068 g M) :
    w056416.w999892.w459871 (w162124 g) (Pi.single (.inr (some j)) 1) (w456002 M c) =
      (2 * Real.pi * Complex.I : ℂ) • (w147241 g * w061606 {j} M 1 c) := by
  have h : w658798 j (w456002 M c) = w147241 g * w061606 {j} M 1 c := by
    rw [w456002, Derivation.leibniz, w715357, w683806, smul_zero,
      add_zero, smul_eq_mul, Multiset.cons_zero]
  rw [← h, w658798, Derivation.smul_apply, smul_smul, mul_inv_cancel₀ Complex.two_pi_I_ne_zero, one_smul]

private theorem w446725 : w317063 g (w147241 g) = w969531 g :=
  Subtype.ext (funext fun _ => rfl)

private theorem w670151 (s : Multiset (Fin g)) (c : w935068 g M) :
    w317063 g (w061606 s M 1 c) = w616038 s M c := by
  refine Subtype.ext (funext fun x => ?_)
  show w970752 s M (w144437 fun t => x.1 t) ((1 : ℂ) • fun _ => (0 : ℂ)) c = w970752 s M (w144437 x.1) 0 c
  rw [one_smul]
  rfl

private def w450659 (hM : 0 < M) : w935068 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)

private theorem w731459 (hM : 0 < M) (s : Multiset (Fin g)) (x : w144373 g) :
    (w616038 s M (w450659 (g := g) hM)).1 x = w909634 s (w144437 x.1) 0 0 := by
  show w909634 s _ (fun j => (((⟨0, hM⟩ : Fin M) : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + (((⟨0, hM⟩ : Fin M) : ℕ) : ℂ) / M) = _
  congr 1 <;> funext j <;> simp

private theorem w510202 (hM : 0 < M) (j : Fin g) :
    w616038 {j} M (w450659 (g := g) hM) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  rw [w731459]
  have h := w841944 {j} (w144437 x.1) 0 0
  rw [neg_zero, neg_zero, Multiset.card_singleton, pow_one, neg_one_mul] at h
  show _ = (0 : ℂ)
  linear_combination h / 2

private theorem w869520 : w137641 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul Complex.I, ?_⟩
  have h : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h]
  exact Matrix.PosDef.one

private theorem w019601 (u : Fin g → ℝ) :
    w745677 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 u =
      ((Real.exp (-Real.pi * ∑ j, u j ^ 2) : ℝ) : ℂ) := by
  rw [w745677, Complex.ofReal_exp]
  congr 1
  have w573381 : Matrix.mulVec (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) (fun j => (u j : ℂ)) = fun j => Complex.I * u j := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [w573381]
  simp only [dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination (Real.pi * (u j : ℂ) ^ 2) * Complex.I_sq

private theorem w558017 :
    w909634 0 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 ≠ 0 := by
  set r : (Fin g → ℤ) → ℝ := fun n => Real.exp (-Real.pi * ∑ j, ((n j : ℝ) + (0 : Fin g → ℝ) j) ^ 2) with hr
  have w220495 : ∀ n : Fin g → ℤ, w223043 0 (fun j => (n j : ℝ) + (0 : Fin g → ℝ) j) *
      w745677 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 (fun j => (n j : ℝ) + (0 : Fin g → ℝ) j) =
      ((r n : ℝ) : ℂ) := fun n => by
    rw [w019601]
    simp [w223043, hr]
  have hs : Summable r := (w153136 0 w869520 0 0).congr fun n => by
    rw [w220495, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hpos : 0 < ∑' n, r n := hs.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  rw [w909634]
  simp_rw [w220495]
  rw [← Complex.ofReal_tsum]
  exact_mod_cast hpos.ne'

private theorem w297047 (hM : 0 < M) :
    w616038 0 M (w450659 (g := g) hM) ≠ 0 := by
  obtain ⟨x, hx, -⟩ := w959643 (w869520 (g := g)) 1
  intro h0
  have h := congrArg (fun F : w034115 g => F.1 x) h0
  rw [w731459, hx] at h
  exact w558017 h

private theorem w890558 {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix (Option n) (Option n) R) (h : ∀ j, A none (some j) = 0) :
    A.det = A none none * (A.submatrix some some).det := by
  rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0, 0} n) A]
  have hA : Matrix.reindex (Equiv.optionEquivSumPUnit.{0, 0} n) (Equiv.optionEquivSumPUnit.{0, 0} n) A =
      Matrix.fromBlocks (A.submatrix some some) (Matrix.of fun i (_ : PUnit.{1}) => A (some i) none) 0
        (Matrix.of fun (_ _ : PUnit.{1}) => A none none) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Equiv.optionEquivSumPUnit_symm_inl, Equiv.optionEquivSumPUnit_symm_inr, h]
  rw [hA, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique (Matrix.of fun (_ _ : PUnit.{1}) => A none none)]
  simp only [Matrix.of_apply]
  ring

private def w079572 (hM : 0 < M) (E : Fin g → w935068 g M) (o : Option (Fin g)) :
    w935068 g M :=
  o.elim (w450659 hM) E

private def w929637 (hM : 0 < M) (f : Frame g M) (E : Fin g → w935068 g M) :
    w314970 g → w722280 g :=
  Sum.elim (fun s => w874333 g (w252331 M (f s))) fun o => w456002 M (w079572 hM E o)

private theorem w715263 (hM : 0 < M) {f : Frame g M} (hf : w725268 M f ≠ 0)
    {E : Fin g → w935068 g M} (hE : w829896 M E ≠ 0) :
    w056416.w999892.v882934 (w929637 hM f E) ≠ 0 := by
  classical
  set J := Matrix.of fun s t : w314970 g =>
    w056416.w999892.w459871 (w162124 g) (Pi.single t 1) (w929637 hM f E s) with w513829
  have h12 : J.toBlocks₁₂ = 0 := by
    ext s o
    simp [J, Matrix.toBlocks₁₂, w929637, w659704]
  have w206190 : J.toBlocks₁₁ = (w874333 g).mapMatrix (Matrix.of fun s t : w594081 g =>
      w056416.w999892.w459871 (w144373 g) (Pi.single t 1) (w252331 M (f s))) := by
    exact Matrix.ext fun s t => w476254 t _
  have w557112 : w056416.w999892.v882934 (w929637 hM f E) =
      w874333 g (w056416.w999892.v882934 fun s => w252331 M (f s)) * J.toBlocks₂₂.det := by
    show J.det = _
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks J]
    rw [h12, Matrix.det_fromBlocks_zero₁₂, w206190, ← AlgHom.map_det]
    rfl
  have hbase : w056416.w999892.v882934 (fun s => w252331 M (f s)) ≠ 0 := fun h1 => hf (by
    simp [w725268, w637918, h1])
  obtain ⟨hκ, hG⟩ : w969531 g ^ (g + 2) ≠ 0 ∧
      (Matrix.of fun i j => w616038 {j} M (E i)).det ≠ 0 := by
    rw [w829896] at hE
    exact ⟨left_ne_zero_of_mul hE, right_ne_zero_of_mul hE⟩
  have hN : (w317063 g).mapMatrix J.toBlocks₂₂ = Matrix.of fun o o' : Option (Fin g) =>
      o'.elim (w616038 0 M (w079572 hM E o)) fun j =>
        (2 * Real.pi * Complex.I : ℂ) • (w969531 g * w616038 {j} M (w079572 hM E o)) := by
    ext o o'
    rcases o' with _ | j
    · simp [J, Matrix.toBlocks₂₂, w929637, w204530, w670151]
    · simp [J, Matrix.toBlocks₂₂, w929637, w453308, w670151,
        w446725]
  have w555879 : w317063 g J.toBlocks₂₂.det ≠ 0 := by
    rw [AlgHom.map_det, hN, w890558 _ fun j => by
      simp [w079572, w510202]]
    have hsub : (Matrix.of fun o o' : Option (Fin g) =>
        o'.elim (w616038 0 M (w079572 hM E o)) fun j =>
          (2 * Real.pi * Complex.I : ℂ) • (w969531 g * w616038 {j} M (w079572 hM E o))).submatrix
          some some = (algebraMap ℂ (w034115 g) (2 * Real.pi * Complex.I) * w969531 g) •
        Matrix.of fun i j => w616038 {j} M (E i) := by
      ext i j
      simp [w079572, Algebra.smul_def, mul_assoc]
    rw [hsub, Matrix.det_smul]
    refine mul_ne_zero (w297047 hM) (mul_ne_zero (pow_ne_zero _ ?_) hG)
    refine mul_ne_zero ?_ (fun h => hκ (by rw [h, zero_pow (by omega)]))
    exact (map_ne_zero_iff _ (algebraMap ℂ (w034115 g)).injective).2 Complex.two_pi_I_ne_zero
  rw [w557112]
  refine mul_ne_zero ((map_ne_zero_iff _ w083756).2 hbase) fun h => w555879 ?_
  rw [h, map_zero]

private theorem w835648 : IsPreconnected (w162124 g : Set (w314970 g → ℂ)) :=
  (show Convex ℝ (w162124 g : Set (w314970 g → ℂ)) from
    fun _ hx _ hy _ _ ha hb hab => w947913 hx hy ha hb hab).isPreconnected

theorem w755943 (hM : 0 < M) {f : Frame g M} (hf : w725268 M f ≠ 0)
    {E : Fin g → w935068 g M} (hE : w829896 M E ≠ 0) : ∃ c : Fin (g + 1) → w935068 g M,
    AlgebraicIndependent ℚ
      (Sum.elim (fun i => w415910 g (w131093 M (f i))) fun j => w907575 M (c j)) := by
  classical
  refine ⟨fun k => w079572 hM E (finSuccEquiv g k), ?_⟩
  have hC : AlgebraicIndependent ℂ (w929637 hM f E) :=
    w056416.w999892.w924973 w835648
      (w715263 hM hf hE)
  have hF := (hC.map' (f := IsScalarTower.toAlgHom ℂ (w722280 g) (w660187 g))
    (IsFractionRing.injective _ _)).restrictScalars (R := ℚ) (algebraMap ℚ ℂ).injective
  have hc := hF.comp (Sum.map id (finSuccEquiv g))
    (Sum.map_injective.2 ⟨Function.injective_id, (finSuccEquiv g).injective⟩)
  convert hc using 1
  funext i
  rcases i with i | k
  · exact IsFractionRing.lift_algebraMap (g := (w837711 g).toRingHom) w116852 _
  · rfl

end w439130.w611278.w808686

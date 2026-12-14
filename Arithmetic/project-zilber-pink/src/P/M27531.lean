import P.M97952

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.w675311
open Matrix Complex w581521 w581521.L w175273.S Kronecker
open w810138 (w613553 w238469 v460876 w040329 v886128 w467740 w143928)
open w228282 (v602622 w601501 w683382 v453658 w694113 w772616 w599178 v918804 v708981 w419489 v879467)
variable {n g r : ℕ} {D : w194980 n} {μ₀ μ μ' : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲)

theorem w901739 {β δ} (h : ∀ x, ∃ y, e.ρ y * β = β * e.ρ x ∧ e.α *ᵥ y = δ *ᵥ e.α *ᵥ x) : ∃ γ, v667774 e β δ γ := by
  choose y p q using h
  have c : ∀ k, (of fun i k => y (Pi.single k 1) i) *ᵥ Pi.single k 1 = y (Pi.single k 1) := fun k => mulVec_single_one _ k
  refine ⟨of fun i k => y (Pi.single k 1) i, toLin'.injective ((Pi.basisFun ℚ _).ext fun k => ?_), fun x =>
    LinearMap.congr_fun (f := LinearMap.mulRight ℚ β ∘ₗ e.ρ ∘ₗ mulVecLin _) (g := LinearMap.mulLeft ℚ β ∘ₗ e.ρ)
      ((Pi.basisFun ℚ _).ext fun k => ?_) x⟩
  · simp only [Pi.basisFun_apply, toLin'_apply, ← mulVec_mulVec, c, q]
  · simp only [Pi.basisFun_apply, LinearMap.comp_apply, mulVecLin_apply, c]; exact p _
theorem w642268 : w143928 fun M => ∀ β β' δ γ, v667774 e β δ γ → β * β' = 1 → w231743 M (β - 1) → w231743 2⁻¹ β' → w231743 M (δ - 1) → w231743 1 γ := by
  obtain ⟨l, hl⟩ := (e.ρ.prod e.α.mulVecLin).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun x y h => inj e (congrArg Prod.fst h) (congrArg Prod.snd h))
  obtain ⟨N, hN, h1⟩ := w804041 (w033476 (f := fun X => of fun i (_ : Unit) => (l ∘ₗ .inl ℚ _ _) X i)
    ⟨fun _ _ => by rw [map_add]; rfl, fun _ _ => by rw [map_smul]; rfl⟩ one_pos)
  refine w583910 (w258983 (w033476 (f := fun X : w427199 B.D.n ℚ => LinearMap.toMatrix' (l ∘ₗ .inr ℚ _ _) * X * e.α)
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ one_pos) (w166279 fun k => w033476
      (f := fun X => X * e.ρ (Pi.single k 1) - e.ρ (Pi.single k 1) * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ (Nat.mul_pos hN two_pos)))
    ?_
  rintro M - ⟨h2, h3⟩ β β' δ γ h i p p' q
  suffices w231743 (1 : ℕ) (γ - 1) by simpa using this.v122109.add w008213
  intro j k
  have := LinearMap.congr_fun hl ((γ - 1) *ᵥ Pi.single k 1)
  change l (e.ρ _, e.α.mulVecLin _) = _ at this
  rw [← Prod.fst_add_snd (_, _), map_add] at this
  convert add_mem (h1 _ (((h3 k _ p).mul p').mono 1 (by simp)) j ()) (h2 _ q j k) using 1
  have c1 : ∀ v, e.ρ ((γ - 1) *ᵥ v) = ((β - 1) * e.ρ v - e.ρ v * (β - 1)) * β' := fun v => by
    rw [show (β - 1) * e.ρ v - e.ρ v * (β - 1) = (e.ρ (γ *ᵥ v) - e.ρ v) * β by rw [sub_mul (e.ρ _), h.2]; noncomm_ring, mul_assoc, i, mul_one,
      sub_mulVec, one_mulVec, map_sub]
  have c2 : ∀ v, (LinearMap.toMatrix' (l ∘ₗ .inr ℚ _ _) * (δ - 1) * e.α) *ᵥ v = l (0, e.α *ᵥ (γ - 1) *ᵥ v) := fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← toLin'_apply (LinearMap.toMatrix' _), toLin'_toMatrix', sub_mulVec, sub_mulVec, mulVec_sub, h.v599770,
      one_mulVec, one_mulVec]; rfl
  exact .trans (by simp) ((congrFun this j).symm.trans (congrArg₂ (· + ·) (congrArg (fun X => l (X, 0) j) (c1 _))
    ((congrFun (c2 _) j).symm.trans (congrFun (mulVec_single_one _ k) j))))
def v191352 : Matrix (w613553 g × w613553 g) (Fin n) ℚ :=
  LinearMap.toMatrix' (⟨⟨vec, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ v180813 e)
theorem w589379 (x : w295602 n ℚ) : v191352 e *ᵥ x = vec (v180813 e x * J (Fin g) ℚ) := by rw [← toLin'_apply, v191352, toLin'_toMatrix']; rfl
theorem w530652 {a b : Type} (X : Matrix a a ℚ) (Y : Matrix b b ℚ) :
    w246276 ℝ (fromBlocks (X ⊗ₖ X) 0 0 Y) = fromBlocks (w246276 ℝ X ⊗ₖ w246276 ℝ X) 0 0 (w246276 ℝ Y) := by
  ext (i | i) (j | j) <;> simp [w246276]
theorem w471046 {a b : Type} [DecidableEq a] [DecidableEq b] {q} {X : Matrix a a ℚ} {Y : Matrix b b ℚ} (p : w231743 q (X - 1)) (p' : w231743 1 X)
    (h : w231743 q (Y - 1)) : w231743 q (fromBlocks (X ⊗ₖ X) 0 0 Y - 1) := by
  rw [← fromBlocks_one, ← one_kronecker_one]
  rintro (i | i) (j | j)
  · convert add_mem (w489444 (q' := q) 1 (by simp) (w865032 (p i.1 j.1) (p' i.2 j.2)))
      (w489444 1 (by simp) (w865032 (w008213 i.1 j.1) (p i.2 j.2))) using 1
    change X i.1 j.1 * X i.2 j.2 - (1 : Matrix a a ℚ) i.1 j.1 * (1 : Matrix a a ℚ) i.2 j.2 = _
    simp only [Matrix.sub_apply]; ring
  exacts [sub_mem (zero_mem _) (zero_mem _), sub_mem (zero_mem _) (zero_mem _), h i j]
variable (a : w481439) (h₀ : μ₀ ∈ w715738 D)
include a
section
variable {e} {F : Fin r → Matrix (Fin n) (w613553 g) ℚ} (hF : w813652 e F)
include hF
theorem w813652.w471465 {A : v460876 g ℚ} : (∃ u : w427199 n ℚ, ∀ j, A * v510590 e j = v510590 e j * u) ↔ ∀ i j, A * (v510590 e i * F j) = v510590 e i * F j * A := by
  refine ⟨fun ⟨u, h⟩ i j => ?_, fun h => ?_⟩
  · rw [← mul_one (_ * A), ← hF.1, Finset.mul_sum, ← Matrix.mul_assoc, h, Finset.sum_eq_single j (fun k _ o => ?_) (by simp)]
    all_goals rw [mul_assoc, ← Matrix.mul_assoc A, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (v510590 e i) (F j), hF.2.2]
    exacts [by rw [if_pos rfl, w613636 e a], by simp [o.symm]]
  · rcases isEmpty_or_nonempty (Fin r) with o | ⟨⟨k⟩⟩
    · exact ⟨0, o.elim⟩
    · refine ⟨F k * A * v510590 e k, fun j => ?_⟩
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc, Matrix.mul_assoc, hF.2.2, if_pos rfl, w613636 e a]
include h₀
theorem w813652.w557006 (m : μ ∈ v202846 D μ₀) (i j) : w246276 ℝ (v510590 e i * F j) * w040329 (v918804 (e.σ μ).1) = w040329 (v918804 (e.σ μ).1) * w246276 ℝ (v510590 e i * F j) :=
  w577332 fun φ => by
    rw [w222755, w565251, w137435 e a m]
    refine ((hF.w471465 a).1 ⟨(ad D.L ℚ (φ ∘ w917840 μ) - w731930 D ℚ (φ ∘ w917840 μ) • 1) * w047994 D ℚ, fun j => w231635 fun v => ?_⟩ i j).symm
    conv_lhs => rw [← w613636 e a]
    simp only [← mulVec_mulVec, (w844588 e).1 (w691979 e a h₀ _ (w452417 (v881710 v)).1), sub_mulVec, smul_mulVec, one_mulVec]
end
theorem w336586 (m : μ ∈ v202846 D μ₀) : (w246276 ℝ (-J (Fin g) ℚ) * w040329 (v918804 (e.σ μ).1)).PosDef := by
  rw [show w246276 ℝ (-J (Fin g) ℚ) = -w246276 ℝ (J (Fin g) ℚ) from Matrix.ext fun _ _ => Rat.cast_neg _, w935606, neg_mul]
  exact ((a.G.f.w079153 g).1 _ (w023841 e m).1.1.2).2.2.1
include h₀
theorem w749941 (m : μ ∈ v202846 D μ₀) {θ} (h : θ = fromBlocks (w040329 (v918804 (e.σ μ).1) ⊗ₖ w040329 (v918804 (e.σ μ).1)) 0 0 (w178655 B.D.L (e.σ μ).2)) :
    (w246276 ℝ (fromBlocks ((-J (Fin g) ℚ) ⊗ₖ (-J (Fin g) ℚ)) 0 0 (-w825663 B.D.L ℚ)) * θ).PosDef ∧
      θ * w246276 ℝ (fromRows (v191352 e) e.α) = w246276 ℝ (fromRows (v191352 e) e.α) * (1 + (2 : ℝ)⁻¹ • ad D.L ℝ (w917840 μ) ^ 2) := by
  subst h
  have sq : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} {A : Matrix ι (Fin n) ℝ}, N * A = A * ad D.L ℝ (w917840 μ) →
      (1 + (2 : ℝ)⁻¹ • N ^ 2) * A = A * (1 + (2 : ℝ)⁻¹ • ad D.L ℝ (w917840 μ) ^ 2) := fun h => by
    simp only [pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  constructor
  · simp only [w530652, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul]
    refine w467550 ((w336586 e a m).kronecker (w336586 e a m)) ?_
    rw [show w246276 ℝ (-w825663 B.D.L ℚ) = -w246276 ℝ (w825663 B.D.L ℚ) from Matrix.ext fun _ _ => Rat.cast_neg _, S.w787352, neg_mul]
    exact (connectedComponentIn_subset _ _ (w023841 e m).1.2).2
  · rw [show w246276 ℝ (fromRows (v191352 e) e.α) = fromRows (w246276 ℝ (v191352 e)) (w246276 ℝ e.α) by ext (i | i) j <;> rfl, fromBlocks_mul_fromRows, fromRows_mul]
    simp only [Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · rw [← sq (N := 1 ⊗ₖ w040329 (v918804 (e.σ μ).1) + w040329 (v918804 (e.σ μ).1) ⊗ₖ 1) (w577332 fun φ => ?_)]
      · congr 1
        simp only [pow_two, add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one, ((a.G.f.w079153 g).1 _ (w023841 e m).1.1.2).1, v918804]
        rw [← neg_one_smul ℝ (1 : v460876 g ℝ), kronecker_smul, smul_kronecker, one_kronecker_one]
        module
      · rw [w222755, w565251, S.w194913, show Matrix.map _ φ = 1 ⊗ₖ (w040329 (v918804 (e.σ μ).1)).map φ + (w040329 (v918804 (e.σ μ).1)).map φ ⊗ₖ 1 by
          ext; simp [one_apply, apply_ite φ], w137435 e a m]
        refine w231635 fun v => ?_
        simp only [← mulVec_mulVec, w589379, add_mulVec, kronecker_mulVec_vec, (w293559 e a h₀ _ _).1, mul_assoc, w923781 (w479829 e a _).2.1, ← vec_add]
        congr 1
        simp [sub_mul, sub_eq_add_neg, add_mul, mul_assoc]
    · rw [← sq (N := ad B.D.L ℝ (w246276 ℝ e.α *ᵥ w917840 μ)) (w577332 fun φ => by rw [w222755, w565251, S.w194913, S.w194913, w783970, (e.w059037 _).2.1]),
        w639108 e m, w758509, smul_pow, smul_smul, w178655]
      norm_num
theorem v791119 : w143928 fun M => ∀ μ ∈ v202846 D μ₀, ∀ μ' ∈ v202846 D μ₀, ∀ (γ : w467740 g) δ, w581521.w323984 B.D.L B.D.y₀ δ → w810138.w217070 M γ.1 1 → w217210 M δ.1 1 →
    w246276 ℝ (v886128 γ.1) * w040329 (v918804 (e.σ μ).1) = w040329 (v918804 (e.σ μ').1) * w246276 ℝ (v886128 γ.1) → (e.σ μ').2 = v089970 δ (e.σ μ).2 → ∀ x,
      (∃ y, v180813 e y = v886128 γ.1 * v180813 e x * (v886128 γ.1)⁻¹ ∧ e.α *ᵥ y = w430843 δ *ᵥ e.α *ᵥ x) ∧ v886128 γ.1 * w165243 e x ∈ LinearMap.range (w165243 e) := by
  obtain ⟨F, hF⟩ := w439204 e a
  refine w583910 (w258983 (w496969 (fromBlocks ((-J (Fin g) ℚ) ⊗ₖ (-J (Fin g) ℚ)) 0 0 (-w825663 B.D.L ℚ)) ?_ (fromRows (v191352 e) e.α))
    (w166279 fun i => w166279 fun j => w431114 (-J (Fin g) ℚ) (v510590 e i * F j))) ?_
  · rw [fromBlocks_transpose, ← kroneckerMap_transpose, transpose_neg, transpose_neg, w804354, J_transpose]
    ext (i | i) (j | j) <;> simp
  rintro M - ⟨h, h'⟩ μ m μ' m' γ δ d p q c y x
  have s := ((a.G.f.w586532 g).2.1 γ).1
  have s' : (v886128 γ.1)ᵀ * -J (Fin g) ℚ * v886128 γ.1 = -J (Fin g) ℚ := by rw [mul_neg, neg_mul, SymplecticGroup.mem_iff'.1 s]
  have p : w231743 M (v886128 γ.1 - 1) := w981454 p
  constructor
  · obtain ⟨u, hu⟩ := h (fromBlocks (v886128 γ.1 ⊗ₖ v886128 γ.1) 0 0 (w430843 δ)) (fromBlocks (v886128 γ⁻¹.1 ⊗ₖ v886128 γ⁻¹.1) 0 0 (w430843 δ⁻¹)) _ _ _ _
      (by simp [fromBlocks_multiply, ← mul_kronecker_mul, (w798973 γ).1, (w002485 δ).1, -SymplecticGroup.coe_inv]) (w471046 p (w881329 _) (w981454 q))
      (.w683382 (((w881329 _).w595371 (w881329 _)).mono 1 (by simp)) w659632 w659632 (w881329 _))
      (by simp only [fromBlocks_transpose, ← kroneckerMap_transpose, fromBlocks_multiply, ← mul_kronecker_mul, s', transpose_zero,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; rw [mul_neg, neg_mul, (w960052 d).w825663 (w002485 δ).1])
      (w749941 e a h₀ m rfl).1 (w749941 e a h₀ m' rfl).1 (w749941 e a h₀ m rfl).2 (w749941 e a h₀ m' rfl).2 (by
        simp only [w530652, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, c]
        rw [y, v089970, ← w738304, (w125084.1 (w960052 d)).w178655 (g' := w246276 ℝ (w430843 δ⁻¹)) (by rw [← w675402, (w002485 δ).1, w568596]), mul_assoc, ← w675402,
          (w002485 δ).2, w568596, mul_one])
    rw [fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at hu
    simp only [Matrix.zero_mul, add_zero, zero_add] at hu
    refine ⟨u *ᵥ x, ?_, by rw [mulVec_mulVec, ← hu.2, mulVec_mulVec]⟩
    have := congrArg (· *ᵥ x) hu.1
    simp only [← mulVec_mulVec, w589379, kronecker_mulVec_vec, vec_inj] at this
    rw [SymplecticGroup.inv_eq_symplectic_inv _ s]
    linear_combination (norm := noncomm_ring) this * J (Fin g) ℚ + v180813 e (u *ᵥ x) * J_squared (Fin g) ℚ
  · obtain ⟨u, hu⟩ := (hF.w471465 a).2 fun i j => h' i j _ _ _ _ (w798973 γ).1 p (w881329 _) s' (w336586 e a m') (hF.w557006 a h₀ m i j) (hF.w557006 a h₀ m' i j) c
    exact ⟨u *ᵥ x, ((w844588 e).2 fun j => by rw [mulVec_mulVec, hu, mulVec_mulVec]).symm⟩
theorem w513754 {s} (h : s ∈ G D ℚ 2) : v667774 e (v453658 1 0 (w603763 e s)) 1 (1 + ad D.L ℚ s) := by
  refine ⟨by rw [Matrix.mul_add, (e.w059037 s).2.1, w550448 e h, w611040]; simp, fun x => ?_⟩
  rw [add_mulVec, one_mulVec, w605519, w454538 (w137494 h₀) x h, ← neg_smul, map_add, map_smul, v489398 e a h₀ x, v113116 e a h,
    ((a.l.w057649 g r).1 ℚ _ _ _ _ _ _ _ _ _).1, w391106 a (one_mem _) _ _ _ _ _ (w479829 e a x).2.1]
  simp [w601501]
theorem v467982 : w143928 fun M => ∀ μ ∈ v202846 D μ₀, ∀ μ' ∈ v202846 D μ₀, ∀ (β : w467740 (g + r)) δ, w419489 β → w581521.w323984 B.D.L B.D.y₀ δ →
    w810138.w217070 M (w228282.w769232 β.1) 1 → (∀ i j, (M : ℤ) ∣ β.1 (w694113 g r (.inl i)) (.inr (Fin.natAdd g j))) → w217210 M δ.1 1 →
      e.σ μ' = (w810138.v089970 β.1 (e.σ μ).1, v089970 δ (e.σ μ).2) → ∃ γ, w231743 1 γ ∧ v667774 e (v886128 β.1) (w430843 δ) γ := by
  refine w583910 (w258983 (w258983 (v791119 e a h₀) (w642268 e)) (Q := (2 ∣ ·)) ⟨2, two_pos, fun _ _ h => h⟩)
    ?_
  rintro M - ⟨⟨h, h'⟩, k, hk⟩ μ m μ' m' β δ p d c1 c2 w915672 w
  obtain ⟨-, γ, b, c, e1, e2⟩ := (a.l.w051665 g r).2.2.1 β p
  have s := ((a.G.f.w586532 g).2.1 γ).1
  have hb : w231743 M (b.map (Int.cast : ℤ → ℚ)) := by
    rw [← (congrArg (w484432 _ _) e2).trans (w800414 ..)]
    exact w992790 (Z := β.1.submatrix _ _) c2
  have hc := w881329 c
  generalize b.map (Int.cast : ℤ → ℚ) = b, c.map (Int.cast : ℤ → ℚ) = c at e2 hb hc
  have key := fun (φ : ℂ →ₗ[ℚ] ℚ) t A v S (u : e.ρ (φ ∘ ((2 * I) • μ)) = v602622 t A v S) (i : w238469 A) => v975481 e a (x := φ ∘ ((2 * I) • μ'))
    ((IsUnit.of_mul_eq_one _ (e2 ▸ (w798973 β).1)).mul_right_cancel (.trans (by
      have := congrArg (Matrix.map · φ) (w379555 a p (w023841 e m).1.1).2
      simp only [w222755, w565251, show w810138.v089970 β.1 (e.σ μ).1 = _ from (congrArg Prod.fst w).symm, (w023841 e m).2.2, (w023841 e m').2.2, w229286] at this
      rwa [← e2, ← u]) (w391106 a s b ((2 : ℚ)⁻¹ • c) t v S i)))
  replace h := h μ m μ' m' γ δ d (e1 ▸ c1) w915672 (w577332 fun φ => by
    rw [w222755, w565251, w137435 e a m, w137435 e a m', show v180813 e (φ ∘ w917840 μ') = _ from (key (φ ∘ₗ reLm.restrictScalars ℚ) _ _ _ _ (v489398 e a h₀ _)
      (w479829 e a _).2.1).1, inv_eq_right_inv (w798973 γ).1, mul_assoc, (w798973 γ).2, mul_one]; rfl) (congrArg Prod.snd w)
  have r1 : ∀ x, ∀ v ∈ LinearMap.range (w165243 e), v180813 e x * v ∈ LinearMap.range (w165243 e) := by
    rintro x _ ⟨y, rfl⟩
    exact ⟨_, by rw [← w691979 e a h₀ x (w452417 (v881710 y)).1, (w462872 e a y).2.1]⟩
  have r2 : ∀ v ∈ LinearMap.range (w165243 e), ∀ v' ∈ LinearMap.range (w165243 e), w601501 v v' ∈ LinearMap.range (w603763 e) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨_, by rw [← w356495 e a h₀ (w452417 (v881710 x)).1 (w452417 (v881710 y)).1, (w462872 e a y).2.1, (w462872 e a x).2.1]⟩
  obtain ⟨φ, q⟩ := w268028 e a
  obtain ⟨-, w456038, w475049⟩ := key φ _ _ _ _ (q μ m _ rfl).1 (by simp [w238469])
  simp only [mul_zero, zero_mul, Matrix.zero_mul, sub_zero, one_smul, (w755547 _).2.1, smul_zero, mul_one, smul_smul] at w456038 w475049
  have w841755 : b ∈ LinearMap.range (w165243 e) := by
    rw [← sub_eq_iff_eq_add'.2 w456038]; exact sub_mem ⟨_, rfl⟩ (h _).2
  obtain ⟨z, hz⟩ : (2 : ℚ)⁻¹ • c ∈ LinearMap.range (w603763 e) := Submodule.smul_mem _ _ (by
    rw [mul_inv_cancel₀ two_ne_zero, one_smul] at w475049
    rw [← sub_eq_iff_eq_add'.2 w475049]; exact sub_mem ⟨_, rfl⟩ (add_mem ⟨_, rfl⟩ (r2 _ w841755 _ (h _).2)))
  rw [← (w462872 e a z).2.2] at hz
  have w066881 := w066881 (D := D) z
  generalize w260135 D ℚ *ᵥ z = z at hz w066881
  obtain ⟨u, hu⟩ := w901739 e (β := v453658 (v886128 γ.1) b 0) (δ := w430843 δ) fun x => by
    obtain ⟨⟨y, w223984, y2⟩, w501625⟩ := h x
    obtain ⟨v, w573381⟩ := add_mem (sub_mem w501625 (r1 y _ w841755)) (Submodule.smul_mem _ (-w731930 D ℚ x) w841755)
    obtain ⟨t, ht⟩ := sub_mem (add_mem (LinearMap.mem_range_self _ x) (r2 _ w841755 _ w501625)) (Submodule.smul_mem _ (2 : ℚ)⁻¹ (r2 _ w841755 _ (r1 y _ w841755)))
    obtain ⟨u, u1, w780697⟩ := mk e a (-w731930 D ℚ x) y v t
    exact ⟨u, by rw [v489398 e a h₀ x, w391106 a s _ _ _ _ _ (w479829 e a x).2.1, u1, w573381, ht, w223984, smul_zero, add_zero], w780697.trans y2⟩
  have w694113 : v453658 1 0 (w603763 e z) * v453658 (v886128 γ.1) b 0 = v886128 β.1 := by
    rw [(((a.l.w051665 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, e2, hz]; simp [w601501]
  have w674330 : w231743 2⁻¹ (v453658 1 (0 : w772616 g r ℚ) (w603763 e z) - 1) :=
    w670045 (by simpa using w659632) w659632 (by simpa using w659632) (by simpa [hz] using hc.w942729 2⁻¹)
  have w662402 : w231743 1 (ad D.L ℚ z) := by
    have := e.w502884 z w066881 fun i j => by
      obtain ⟨k, hk⟩ := w674330 i j
      rw [v113116 e a w066881, show v602622 0 0 0 (w603763 e z) i j = (v453658 1 (0 : w772616 g r ℚ) (w603763 e z) - 1) i j by
        obtain ⟨i, rfl⟩ := (w228282.w694113 g r).surjective i
        obtain ⟨j, rfl⟩ := (w228282.w694113 g r).surjective j
        rcases i with i | i | i <;> rcases j with j | j | j <;> simp [v453658, v602622, w683382, one_apply], ← hk]
      simp [mul_left_comm]
    intro i j
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_mem fun k _ => ⟨(z k).num * D.L.c k i j, by simp [Rat.coe_int_num_of_den_eq_one (this k)]⟩
  refine ⟨_, (w008213.add w662402).w093127 (h' _ (v886128 β⁻¹.1 * v453658 1 0 (w603763 e z)) _ _ hu (mul_eq_one_comm.1 (by rw [mul_assoc, w694113, (w798973 β).2]))
    (w670045 (w981454 (e1 ▸ c1)) hb ((hb.v159054.w093127 w387731).w093127 (w881329 _)) (w659632.v121055 ((((hb.v159054.w093127 w387731).mul hb).w942729 _).mono k ?_)))
    ((w881329 _).w222759 ?_) (w981454 w915672)), by simpa [w694113] using (w513754 e a h₀ w066881).mul hu⟩
  · rw [hk]; push_cast; ring
  · simpa using w674330.add (w008213.mono 2 (by simp))
end w175273.w675311

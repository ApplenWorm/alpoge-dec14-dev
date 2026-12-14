import P.M31260

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem w795808 (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, Complex.exp_add]
theorem w622573 {ι : Type} (s : Finset ι) (f : ι → ℂ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  simp only [ex, Finset.mul_sum, Complex.exp_sum]
theorem w961412 (n : ℕ) (a : ℂ) : ex (n * a) = ex a ^ n := by
  rw [ex, ex, ← Complex.exp_nat_mul]; congr 1; ring
theorem w532189 {E E' : Subfield ℂ} (h : E ≤ E') {t : ℂ} (ht : IsAlgebraic E t) : IsAlgebraic E' t := by
  obtain ⟨P, hP, e⟩ := ht
  exact ⟨P.map (Subfield.inclusion h), (Polynomial.map_ne_zero_iff (Subfield.inclusion h).injective).2 hP,
    by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact e⟩
theorem w119619 {E : Subfield ℂ} {t : ℂ} (h : t ∈ E) : IsAlgebraic E t := isAlgebraic_algebraMap (⟨t, h⟩ : E)
theorem w589352 {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) (c₀ c : κ) : x c / x c₀ ∈ w397363 K x :=
  (le_sup_right : _ ≤ w397363 K x) (Subfield.subset_closure ⟨c₀, c, rfl⟩)
def w544947 {κ : Type} (x : κ → ℂ) (β : κ →₀ ℕ) : ℂ := β.prod fun k e => x k ^ e
theorem w984128 {κ : Type} (x : κ → ℂ) (β γ : κ →₀ ℕ) : w544947 x (β + γ) = w544947 x β * w544947 x γ :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem w690937 {κ ι : Type} (x : κ → ℂ) (s : Finset ι) (f : ι → κ →₀ ℕ) : w544947 x (∑ i ∈ s, f i) = ∏ i ∈ s, w544947 x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w544947]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, w984128, ih]
theorem w660983 {κ κ' : Type} (x : κ' → ℂ) (f : κ → κ') (β : κ →₀ ℕ) : w544947 x (β.mapDomain f) = w544947 (fun k => x (f k)) β :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem w674439 {κ : Type} (x t : κ → ℂ) (β : κ →₀ ℕ) : w544947 (fun k => x k * t k) β = w544947 x β * w544947 t β := by
  simp only [w544947, Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
theorem w694924 {M : ℕ} {𝔲 : Sub r} (D : v974137 g r M 𝔲) (K : Subfield ℂ) {T : w300491 (g + r)} (hT : T ∈ w982834 g r)
    {β β' : w247873 g r M →₀ ℕ} (h : w843587 𝔲 β β') : w544947 (co M T) β / w544947 (co M T) β' ∈ w397363 K (D.θ T) := by
  classical
  obtain ⟨γ, e, h0, hj⟩ := D.gen T hT {β, β'} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [⟨rfl, fun _ _ => rfl⟩, h, ⟨h.1.symm, fun S hS => (h.2 S hS).symm⟩, ⟨rfl, fun _ _ => rfl⟩])
  obtain ⟨j, e1⟩ := hj β (by simp)
  obtain ⟨j', e2⟩ := hj β' (by simp)
  have n0 : w544947 (co M T) γ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (h0 k hk)
  rw [← mul_div_mul_right _ _ n0, ← w984128, ← w984128, e1, e2, w690937, w690937, ← Finset.prod_div_distrib]
  exact prod_mem fun i _ => w589352 K (D.θ T) (j' i) (j i)
theorem w269490 {r' M : ℕ} {𝔲 : Sub r} {w036708 : Sub r'} (f : w247873 g r M → w247873 g r' M)
    (hf : ∀ S' ∈ w036708, ∃ S ∈ 𝔲, ∀ k, v821038 (f k).1 ⬝ᵥ S' *ᵥ v821038 (f k).1 = v821038 k.1 ⬝ᵥ S *ᵥ v821038 k.1)
    {β β' : w247873 g r M →₀ ℕ} (h : w843587 𝔲 β β') : w843587 w036708 (β.mapDomain f) (β'.mapDomain f) := by
  have dg : ∀ γ : w247873 g r M →₀ ℕ, (γ.mapDomain f).degree = γ.degree := fun γ =>
    Finsupp.sum_mapDomain_index (h := fun _ e => e) (fun _ => rfl) fun _ _ _ => rfl
  refine ⟨by rw [dg, dg, h.1], fun S' hS' => ?_⟩
  obtain ⟨S, hS, e⟩ := hf S' hS'
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring),
    Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)]
  simp only [e]; exact h.2 S hS

section
variable {n : ℕ} {R : Type} [CommRing R] {A : Matrix (Fin r) (Fin (r + n)) R}
  (hA : ∀ i j, A i j = if Fin.castAdd n i = j then 1 else 0)
include hA
theorem w156108 (x : Fin (r + n) → R) : A *ᵥ x = fun i => x (Fin.castAdd n i) := by
  ext i; simp [mulVec, dotProduct, hA]
theorem w695911 (S : Matrix (Fin r) (Fin r) R) (x : Fin (r + n) → R) :
    x ⬝ᵥ (Aᵀ * S * A) *ᵥ x = (fun i => x (Fin.castAdd n i)) ⬝ᵥ S *ᵥ fun i => x (Fin.castAdd n i) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, w156108 hA]
theorem w474470 (Y : Matrix (Fin (r + n)) (Fin (r + n)) R) : A * Y * Aᵀ = Y.submatrix (Fin.castAdd n) (Fin.castAdd n) := by
  ext i j; simp [mul_apply, hA]
theorem w643562 : A * Aᵀ = 1 := by
  have := w474470 hA 1
  rwa [Matrix.mul_one, submatrix_one _ (Fin.castAdd_injective _ _)] at this
theorem w184195 (S : Matrix (Fin r) (Fin r) R) : A * (Aᵀ * S * A) * Aᵀ = S := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, w643562 hA, Matrix.one_mul, Matrix.mul_assoc, w643562 hA, Matrix.mul_one]
end
theorem w916847 (n : ℕ) (i : Fin r) (j) : v597811 r n i j = if Fin.castAdd n i = j then 1 else 0 := rfl
theorem w237582 (n : ℕ) (i : Fin r) (j) : w343542 (v597811 r n) i j = if Fin.castAdd n i = j then 1 else 0 := by
  simp only [w343542, map_apply, w916847]; split_ifs <;> simp
theorem w877748 (n : ℕ) (i : Fin r) (j) : v708981 (w343542 (v597811 r n)) i j = if Fin.castAdd n i = j then 1 else 0 := by
  simp only [v708981, map_apply, w237582]; split_ifs <;> simp
theorem w394704 {n : ℕ} (i : Fin r) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd r j := by
  simp only [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega
theorem w124897 {n : ℕ} (o : w570889 (r + n)) : ∃ o₁ : w570889 r, ∀ i, v821038 o (Fin.castAdd n i) = v821038 o₁ i := by
  rcases o with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, fun _ => rfl⟩
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b => exact ⟨some ⟨(a, b), h⟩, fun i => by simp [v821038]⟩
    | right b => exact ⟨some ⟨(a, a), le_rfl⟩, fun i => by simp [v821038, w394704]⟩
  | right a =>
    induction b using Fin.addCases with
    | left b => exact ⟨some ⟨(b, b), le_rfl⟩, fun i => by simp [v821038, w394704]⟩
    | right b => exact ⟨none, fun i => by simp [v821038, w394704]⟩
theorem w782537 (n : ℕ) (o₁ : w570889 r) : ∃ o : w570889 (r + n), (∀ i, v821038 o (Fin.castAdd n i) = v821038 o₁ i) ∧
    ∀ j, v821038 o (Fin.natAdd r j) = 0 := by
  rcases o₁ with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨some ⟨(Fin.castAdd n a, Fin.castAdd n b), h⟩, fun i => by simp [v821038],
      fun j => by simp [v821038, (w394704 _ _).symm]⟩
theorem w276701 (o : w570889 r) (j : Fin r) : v821038 o j = 0 ∨ v821038 o j = 1 := by
  rcases o with _ | o
  · exact Or.inl rfl
  · simp only [v821038, Option.elim]; split_ifs <;> simp

theorem w949853 (l : w326116) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) {S : w300491 r} (hS : S.IsSymm) :
    T + v394629 g S ∈ w982834 g r ∧ v918804 (T + v394629 g S) = v918804 T ∧ w340883 (T + v394629 g S) = w340883 T ∧
      w833695 (T + v394629 g S) = w833695 T + S := by
  obtain ⟨-, a, -, b⟩ := (l.w176739 g r).1 T hT
  obtain ⟨c1, c2, w915672, w905775, -⟩ := (l.w176739 g r).2.1 (v918804 T) hT.2 (w340883 T) (w833695 T + S) (a.add hS)
  rw [b]; exact ⟨c1, c2, w915672, w905775⟩
theorem w234461 (l : w326116) {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) :
    pull D T ∈ w982834 g r' ∧ v918804 (pull D T) = v918804 T ∧ w340883 (pull D T) = w340883 T * w343542 D ∧
      w833695 (pull D T) = (v708981 (w343542 D))ᵀ * w833695 T * v708981 (w343542 D) := by
  have a : (w833695 T)ᵀ = w833695 T := ((l.w176739 g r).1 T hT).2.1
  obtain ⟨c1, c2, w915672, w905775, -⟩ := (l.w176739 g r').2.1 (v918804 T) hT.2 (w340883 T * w343542 D) ((v708981 (w343542 D))ᵀ * w833695 T * v708981 (w343542 D))
    (by simp only [Matrix.IsSymm, transpose_mul, transpose_transpose, a, Matrix.mul_assoc])
  exact ⟨c1, c2, w915672, w905775⟩
theorem w889847 (l : w326116) (w747348 : w971503) {n M : ℕ} {T : w300491 (g + r)} (hT : T ∈ w982834 g r) (w : Fin n → ℂ) {o : w570889 (r + n)}
    {o₁ : w570889 r} (h : ∀ i, v821038 o (Fin.castAdd n i) = v821038 o₁ i) (c : w529675 g M) : co M (v602423 T w) (o, c) = co M T (o₁, c) *
      ∏ j, ex ((v821038 o (Fin.natAdd r j) : ℂ) * (w j * v821038 o (Fin.natAdd r j)) / 2) := by
  obtain ⟨p1, p2, w042049, w182631⟩ := w234461 l (v597811 r n) hT
  obtain ⟨c1, c2, w915672, w905775⟩ := w949853 l p1 (isSymm_diagonal (Fin.addCases (fun _ => 0) w))
  rw [v602423, (((w747348 g (r + n)).1 _ c1).2.2.2 M (o, c)).1, (((w747348 g r).1 _ hT).2.2.2 M (o₁, c)).1, c2, w915672, w905775, p2, w042049, w182631,
    ← mulVec_mulVec, w156108 (w237582 n), add_mulVec, dotProduct_add, w695911 (w877748 n), add_div, w795808, ← w622573, mul_assoc]
  simp only [h]
  congr 3
  simp [dotProduct, mulVec_diagonal, Fin.sum_univ_add, Finset.sum_div]

theorem w182339 (l : w326116) (𝔢 : Sub r) {A : v460876 (g + r) ℚ} (h : w155687 A) : A ∈ (v482476 g 𝔢).normalizer := by
  obtain ⟨h1, c, hc⟩ := h
  obtain ⟨a, v, S, ha, -, rfl⟩ := ((l.w057649 g r).2.1 ℚ _ (-c)).1 ⟨h1, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun y hy => ?_
  obtain ⟨S', hS', rfl⟩ := ((l.w057649 g r).2.2.1 𝔢 y).1 hy
  refine ((l.w057649 g r).2.2.1 𝔢 _).2 ⟨(2 * c) • S', 𝔢.smul_mem _ hS', ?_⟩
  rw [Ring.lie_def, ((l.w057649 g r).1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 ha (by simp [w238469])]
  simp [w601501]
theorem w061898 {𝔲 w036708 : Sub r} (h : 𝔲 ≤ w036708) : v482476 g 𝔲 ≤ v482476 g w036708 :=
  LieSubalgebra.lieSpan_mono fun _ ⟨S, a, b⟩ => ⟨S, h a, b⟩
theorem w868578 {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) {𝔩 w431854 : Lie (g + r)} (h : 𝔩 ≤ w431854) : v132842 D 𝔩 ≤ v132842 D w431854 :=
  LieSubalgebra.lieSpan_mono fun _ ⟨c, a, v, S, x, y⟩ => ⟨c, a, v, S, h x, y⟩

theorem w288368 {n : ℕ} {κ : Fin n → ℂ} (h : AlgebraicIndependent ℚ κ) {w : ℕ → Fin n → ℂ}
    (hw : ∀ k j, ex (w k j / 2) = κ j + k) : LinearIndependent ℚ fun p : ℕ × Fin n => w p.1 p.2 := by
  classical
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff']
  have key : ∀ (s : Finset (ℕ × Fin n)) (a : ℕ × Fin n → ℤ), ∑ i ∈ s, a i • w i.1 i.2 = 0 → ∀ i ∈ s, a i ≤ 0 := by
    intro s a e i hi
    by_contra hn
    have e1 : ∑ p ∈ s, ((a p).toNat : ℂ) * (w p.1 p.2 / 2) = ∑ p ∈ s, ((-a p).toNat : ℂ) * (w p.1 p.2 / 2) := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← zero_div (2 : ℂ), ← e, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      have : ((a p).toNat : ℂ) - ((-a p).toNat : ℂ) = a p := by exact_mod_cast Int.toNat_sub_toNat_neg (a p)
      rw [← sub_mul, this, zsmul_eq_mul]; ring
    have e2 := congrArg ex e1
    simp only [w622573, w961412, hw] at e2
    have w694113 : (∏ p ∈ s, (X p.2 + C (p.1 : ℚ)) ^ (a p).toNat : MvPolynomial (Fin n) ℚ) =
        ∏ p ∈ s, (X p.2 + C (p.1 : ℚ)) ^ (-a p).toNat :=
      algebraicIndependent_iff_injective_aeval.1 h (by simpa using e2)
    have w033666 := congrArg (eval fun j => if j = i.2 then -(i.1 : ℚ) else 1) w694113
    simp only [map_prod, map_pow, map_add, eval_X, eval_C] at w033666
    rw [Finset.prod_eq_zero hi (by simp; omega)] at w033666
    refine Finset.prod_ne_zero_iff.2 (fun p _ => ?_) w033666.symm
    by_cases hp : p = i
    · rw [hp, show (-a i).toNat = 0 by omega, pow_zero]; exact one_ne_zero
    refine pow_ne_zero _ ?_
    split_ifs with h2
    · intro h3
      have : (p.1 : ℚ) = i.1 := by linarith
      exact hp (Prod.ext (by exact_mod_cast this) h2)
    · positivity
  intro s a e i hi
  have h1 := key s a e i hi
  have h2 := key s (-a) (by simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, e, neg_zero]) i hi
  simp only [Pi.neg_apply] at h2
  omega

theorem w208618 (G : w486896) (l : w326116) {n : ℕ} {X' : w300491 (g + r)} (hX : X' ∈ w982834 g r) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm)
    (E : Fin n → w599178 r ℚ) {w : ℕ → Fin n → ℂ} (hw : LinearIndependent ℚ fun p : ℕ × Fin n => w p.1 p.2)
    (hs : ∀ k, (∑ j, w k j • v708981 (w343542 (E j))).IsSymm) :
    ∃ k, v482476 g (Submodule.span ℚ (Set.range E)) ≤ w240665 𝔲 (X' + v394629 g (∑ j, w k j • v708981 (w343542 (E j)))) := by
  by_contra hn
  simp only [not_exists] at hn
  let U : Set ℂ := insert 1 (Set.range (fun p : Fin r × Fin r => w833695 X' p.1 p.2) ∪
    Set.range fun p : w613553 g × Fin r => (w340883 X' p.1 p.2 : ℂ))
  have fU : U.Finite := ((Set.finite_range _).union (Set.finite_range _)).insert 1
  have key : ∀ k, ∃ β : Fin n → ℚ, β ≠ 0 ∧ ∑ j, β j • w k j ∈ Submodule.span ℚ U := fun k => by
    obtain ⟨c1, c2, w915672, w905775⟩ := w949853 l hX (hs k)
    have hk := hn k
    generalize X' + v394629 g (∑ j, w k j • v708981 (w343542 (E j))) = X at c1 c2 w915672 w905775 hk
    obtain ⟨v₀, s₀, hs₀, hw₀⟩ := (l.w717386 g r X c1).1
    have w837989 : v879467 (v453658 1 v₀ s₀) := (((l.w051665 g r).1 ℚ).1 _).2 ⟨1, one_mem _, v₀, s₀, hs₀, rfl⟩
    obtain ⟨-, t1, t2, -⟩ := l.w207139 g r _ w837989
    have m1 := ((l.w751528 g r X c1).2.2.2 _ w837989).1
    have A1 := (((l.w556812 g r).2.2 _ m1).2.2.2.2.2 𝔲 hu).1
    have w247127 : v599993 g r ∈ w240665 𝔲 (w913766 (v453658 1 v₀ s₀) X) := (le_sup_left : _ ≤ w240665 𝔲 _) hw₀
    obtain ⟨w881442, le, eq, -⟩ := (l.w717386 g r _ m1).2.2.1 _ A1.2.1 (LieSubalgebra.le_normalizer _ w247127)
    have w942729 := (((l.w717386 g r _ m1).2.1 _ _ _ w881442).1.1 (eq w247127 ▸ A1)).2.2
    obtain ⟨j₀, hj⟩ : ∃ j, E j ∉ v638756 (w240665 𝔲 (w913766 (v453658 1 v₀ s₀) X)) := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      refine hk fun A hA => (t2 𝔲 X c1 A).2 (le ?_)
      obtain ⟨S, hS, e⟩ := ((l.w057649 g r).2.2.1 _ _).1 ((t1 _ A).1 hA)
      exact LieSubalgebra.subset_lieSpan ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S,
        Submodule.span_le.2 (Set.range_subset_iff.2 hc) hS, e⟩
    obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem hj
    let Λ : w300491 r →ₗ[ℂ] ℂ := ∑ a, ∑ b, (f (single a b 1) : ℂ) • Matrix.entryLinearMap ℂ ℂ a b
    have w809255 : ∀ Y, Λ Y = ∑ a, ∑ b, f (single a b 1) • Y a b := fun Y => by
      simp [Λ, LinearMap.sum_apply, Rat.smul_def]
    have w876692 : ∀ S : w599178 r ℚ, Λ (S.map (Rat.cast : ℚ → ℂ)) = f S := fun S => by
      conv_rhs => rw [matrix_eq_sum_single S]
      simp only [w809255, map_sum, map_apply, Rat.smul_def]
      push_cast
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [show single a b (S a b) = S a b • single a b (1 : ℚ) by simp, map_smul, smul_eq_mul]; push_cast; ring
    have w039537 : ∀ S : w599178 r ℚ, v708981 (w343542 S) = S.map (Rat.cast : ℚ → ℂ) := fun S => by ext; simp [v708981, w343542]
    have z : Λ (w833695 (w913766 (v453658 1 v₀ s₀) X)) = 0 := by
      refine (Submodule.span_le (p := LinearMap.ker Λ)).2 ?_ w942729
      rintro _ ⟨S, hS, rfl⟩
      have : f S = 0 := f2 hS
      simp [w876692, this]
    obtain ⟨x1, w838305, -⟩ := (l.w176739 g r).1 X c1
    have w862646 := ((l.w176739 g r).2.1 (v918804 X) c1.2 (w340883 X) (w833695 X) w838305).2.2.2.2 1 (one_mem _) v₀ s₀ hs₀
    have w368369 : toR (1 : v460876 g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
    rw [x1, ((G.f.w586532 g).2.2.1 _).1, w368369, Matrix.one_mul] at w862646
    have w419095 : (v708981 (w343542 s₀ + (2 : ℝ)⁻¹ • w601501 (w343542 v₀) (w340883 X))).IsSymm :=
      ((hs₀.map _).add ((((l.w057649 g r).1 ℝ 0 0 0 0 0 (w343542 v₀) (w340883 X) 0 0).2.2.2.1).smul _)).map _
    rw [w862646, ((l.w176739 g r).2.1 (v918804 X) c1.2 _ _ (w838305.add w419095)).2.2.2.1, w905775, w915672, map_add, map_add, map_sum] at z
    refine ⟨fun j => f (E j), fun h => f1 (congrFun h j₀), ?_⟩
    have e : ∑ j, f (E j) • w k j = -(Λ (w833695 X') + Λ (v708981 (w343542 s₀ + (2 : ℝ)⁻¹ • w601501 (w343542 v₀) (w340883 X')))) := by
      simp only [map_smul, w039537, w876692, smul_eq_mul] at z
      simp only [Rat.smul_def, mul_comm _ (w k _)]
      linear_combination z
    have w573381 : ∀ (q : ℚ) i b, ((q : ℂ) * (w340883 X' i b : ℂ)) ∈ Submodule.span ℚ U := fun q i b => by
      rw [← Rat.smul_def]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr ⟨(i, b), rfl⟩)))
    have w513829 : J (Fin g) ℝ = w343542 (J (Fin g) ℚ) := by
      ext (i | i) (j | j) <;> simp [w343542, J, one_apply, apply_ite]
    rw [e, w809255, w809255]
    refine neg_mem (add_mem (sum_mem fun a _ => sum_mem fun b _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Or.inr (Or.inl ⟨(a, b), rfl⟩)))) (sum_mem fun a _ => sum_mem fun b _ =>
        Submodule.smul_mem _ _ ?_))
    have e2 : v708981 (w343542 s₀ + (2 : ℝ)⁻¹ • w601501 (w343542 v₀) (w340883 X')) a b = s₀ a b • (1 : ℂ) +
        (∑ j, ∑ i, ((2⁻¹ * J (Fin g) ℚ i j * v₀ j b : ℚ) : ℂ) * (w340883 X' i a : ℂ) -
          ∑ j, ∑ i, ((2⁻¹ * J (Fin g) ℚ i j * v₀ i a : ℚ) : ℂ) * (w340883 X' j b : ℂ)) := by
      simp only [v708981, w601501, w513829, w343542, map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, mul_apply,
        transpose_apply, smul_eq_mul, Rat.smul_def, Finset.sum_mul, mul_sub, Finset.mul_sum]
      push_cast
      congr 2
      · ring
      all_goals exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e2]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (sub_mem (sum_mem fun _ _ => sum_mem fun _ _ => w573381 _ _ _) (sum_mem fun _ _ => sum_mem fun _ _ => w573381 _ _ _))
  choose β w747348 w583709 using key
  have li : LinearIndependent ℚ fun k => ∑ j, β k j • w k j := by
    rw [linearIndependent_iff'] at hw ⊢
    intro s a e k hk
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (w747348 k)
    have := hw (s ×ˢ Finset.univ) (fun p => a p.1 * β p.1 p.2) (by
      rw [Finset.sum_product, ← e]
      simp only [Finset.smul_sum, mul_smul]) (k, j) (by simp [hk])
    exact (mul_eq_zero.1 this).resolve_right hj
  have := fU.to_subtype
  have := LinearIndependent.finite_of_le_span_finite _ li U (Set.range_subset_iff.2 w583709)
  exact not_finite ℕ
end w228282

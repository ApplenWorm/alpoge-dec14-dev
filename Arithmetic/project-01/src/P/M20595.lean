import P.M97223

noncomputable section

open MvPolynomial

namespace w341306
namespace w973823
variable {k E : Type} [Field k] [Algebra k ℂ] [Field E] [Algebra k E] {n d r p : ℕ}

def w488775 (A : Subalgebra k E) (W : (A →ₐ[k] ℂ) → ℝ) (Q : ValuationSubring E → E → ℕ → Prop) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (a : κ → A) (b : A),
    (b ≠ 0 ∧ ∃ B : ℝ, ∀ φ : A →ₐ[k] ℂ, W φ * ‖φ b‖ ^ 2 ≤ B * ∑ β, ‖φ (a β)‖ ^ 2) ∧
      ∀ (O : ValuationSubring E) (w : E) (m : ℕ) (β : κ), O.valuation (w * (b : E) ^ m) ≤ O.valuation (a β : E) ^ m → Q O w m

theorem w668042 {A R : Type} [CommRing A] [CommRing R] (f : A →+* R) (g : Fin p → Fin p → A) :
    f (Matrix.of g).det = (Matrix.of fun i j => f (g i j)).det := f.map_det _

theorem w667821 (A A' : Subalgebra k E) (W : (A →ₐ[k] ℂ) → ℝ) (b : A) (N : E) (h0 : (b : E) * N ≠ 0) {q : ℕ} (y : Fin q → A)
    (B : ℝ) (hy : ∀ i, (y i : E) ∈ A') (hB : ∀ φ : A →ₐ[k] ℂ, W φ * ‖φ b‖ ^ 2 ≤ B * ∑ i, ‖φ (y i)‖ ^ 2) :
    w488775 A W fun O w m => (∀ a ∈ A', a ∈ O) → O.valuation (b * N) = 1 → O.valuation w ≤ O.valuation N ^ m := by
  refine ⟨Fin q, inferInstance, y, b, ⟨fun h => h0 (by simp [h]), B, hB⟩, fun O w m β h hO h1 => ?_⟩
  have h2 : O.valuation (w * (b : E) ^ m) ≤ 1 := h.trans (pow_le_one' ((O.valuation_le_one_iff _).2 (hO _ (hy β))) m)
  calc O.valuation w = O.valuation (w * (b : E) ^ m) * O.valuation N ^ m := by
        rw [map_mul, map_pow, mul_assoc, ← mul_pow, ← map_mul O.valuation (b : E), h1, one_pow, mul_one]
    _ ≤ O.valuation N ^ m := mul_le_of_le_one_left' h2

theorem v668078 (w582664 : w711768) (ib : w896426) {c : ℝ} {θ : w704041 n → w704041 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)}
    (w656176 : w401049 d r c θ) (e : w711835 n d) (l : Fin e.s) (A : Subalgebra k E) (δ : Fin p → Derivation k E E)
    (δ' : Fin p → Derivation k A A) (hδ : ∀ i (a : A), (δ' i a : E) = δ i a) (G : MvPolynomial (Fin n) A)
    (hG : G.IsHomogeneous d) (G₀ : MvPolynomial (Fin n) E) (e0 : map (A.val : A →+* E) G = G₀) (h0 : val G₀ (e.φ l) ≠ 0) :
    w488775 A (v034202 θ δ' G) fun O w m => (∀ α, G₀.coeff α ∈ O) → O.valuation (val G₀ (e.φ l)) = 1 → ∃ α : Fin p → v860484 n,
      O.valuation w ≤ O.valuation (Matrix.of fun b a => δ a (G₀.coeff (α b))).det ^ m := by
  classical
  obtain ⟨a, B, hB⟩ := ib n d r p c θ e l w656176
  obtain ⟨-, -, -, -, -, w215507, -, -, -, w380798⟩ := w582664 n A G
  have w573381 : val G₀ (e.φ l) = (val G (e.φ l) : A) := e0 ▸ (w215507 E (A.val : A →+* E)).2.2.2.1 _
  have hc : ∀ α, G₀.coeff α = (G.coeff α : A) := fun α => e0 ▸ coeff_map _ _ _
  obtain ⟨u, u0, u1⟩ : ∃ u : Option (w276638 n d) → A, u none = 1 ∧ ∀ α, u (some α) = G.coeff α :=
    ⟨fun o => o.elim 1 fun α => G.coeff α, rfl, fun _ => rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin p → w276638 n d) → A, ∀ α, μ α = (Matrix.of fun i j => δ' i (G.coeff (α j))).det :=
    ⟨_, fun _ => rfl⟩
  refine ⟨Option (w276638 n d) × (Fin p → w276638 n d), inferInstance, fun x => u x.1 ^ a * μ x.2, val G (e.φ l) ^ p,
    ⟨pow_ne_zero _ fun h => h0 (by rw [w573381, h]; rfl), max B 0, fun φ => ?_⟩, ?_⟩
  · obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun o => ‖φ (u o)‖) Finset.univ_nonempty
    have h1 := hB (map (φ : A →+* ℂ) G) (fun i => map (φ : A →+* ℂ) (w106649 (δ' i) G)) ‖φ (u o)‖ (hG.map _)
      (fun i => ((w380798 k _).2.1 d hG).map _) (by simpa [u0] using ho none (Finset.mem_univ _)) (fun α => by
        rw [coeff_map]
        by_cases h : α ∈ w276638 n d
        · have := ho (some ⟨α, h⟩) (Finset.mem_univ _)
          rw [u1] at this
          exact this
        · rw [hG.coeff_eq_zero fun h' => h (by simpa [w276638, Finsupp.degree_eq_sum] using h'), map_zero, norm_zero]
          exact norm_nonneg _)
    have h2 : ∀ α : Fin p → w276638 n d,
        (Matrix.of fun i j => (map (φ : A →+* ℂ) (w106649 (δ' i) G)).coeff (α j)).det = φ (μ α) := fun α => by
      rw [hμ]
      refine Eq.trans ?_ (w668042 (φ : A →+* ℂ) _).symm
      simp only [coeff_map, fun i => (w380798 k (δ' i)).1]
    simp only [h2] at h1
    rw [(w215507 ℂ (φ : A →+* ℂ)).2.2.2.1, mul_assoc] at h1
    rw [map_pow]
    refine h1.trans (mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _))
    rw [Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun o => ∑ α, ‖φ (u o ^ a * μ α)‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ o))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, map_pow, norm_mul, norm_pow]
    ring
  · rintro O w m ⟨o, α⟩ h hO h1
    refine ⟨fun b => α b, ?_⟩
    have e1 : (μ α : E) = (Matrix.of fun b a => δ a (G₀.coeff (α b))).det := by
      rw [hμ, ← Matrix.det_transpose (Matrix.of fun b a => δ a (G₀.coeff (α b)))]
      refine (w668042 (A.val : A →+* E) _).trans (congrArg Matrix.det ?_)
      ext i j
      exact (hδ _ _).trans (congrArg (δ i) (hc _).symm)
    have e2 : O.valuation (u o : E) ≤ 1 := (O.valuation_le_one_iff _).2 (by
      cases o with
      | none => rw [u0]; exact O.one_mem
      | some β => rw [u1, ← hc]; exact hO _)
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, map_mul, map_pow] at h
    rw [← w573381, h1, one_pow, one_pow, mul_one, e1] at h
    exact h.trans (pow_le_pow_left' (mul_le_of_le_one_left' (pow_le_one' e2 a)) m)

omit [Algebra k ℂ] in
theorem w061649 (A : Subalgebra k E) (h : GL (Fin n) E) (h1 : ∀ i j, h.val i j ∈ A) (h2 : ∀ i j, (h⁻¹).val i j ∈ A) :
    ∃ g : GL (Fin n) A, g.val.map (A.val : A →+* E) = h.val := by
  have inj : Function.Injective ((A.val : A →+* E).mapMatrix : Matrix (Fin n) (Fin n) A → _) :=
    Matrix.map_injective Subtype.val_injective
  exact ⟨⟨Matrix.of fun i j => ⟨_, h1 i j⟩, Matrix.of fun i j => ⟨_, h2 i j⟩,
    inj (by rw [map_mul, map_one]; exact h.mul_inv), inj (by rw [map_mul, map_one]; exact h.inv_mul)⟩, rfl⟩

omit [Algebra k ℂ] in
theorem v791575 {O : ValuationSubring E} (hO : Over k O) {x : k} (hx : x ≠ 0) : O.valuation (algebraMap k E x) = 1 := by
  refine ((O.valuation_le_one_iff _).2 (hO x)).antisymm ?_
  have := mul_le_of_le_one_right' (a := O.valuation (algebraMap k E x)) ((O.valuation_le_one_iff _).2 (hO x⁻¹))
  rwa [← map_mul, ← map_mul, mul_inv_cancel₀ hx, map_one, map_one] at this

end w973823

open w973823 in
theorem w318231 : w023567 → w629461 → w711768 → w996879 → w752521 → v240138 → v939668 → w196174 → w896426 →
    w115538 → w923689 → w874441 → w217964 → Core := by
  intro hm w221971 w582664 gi w015032 st w613781 pi ib w246440 sp w384715 w169351 n d p k E J _ _ _ _ _ τ δ F h hd hp fg tb hδ hF w942729 inj
  classical
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨r, c, θ, w656176⟩ := hm n d (by omega)
  obtain ⟨e⟩ := w221971 n d
  have w685942 : ∀ (A : Type) [CommRing A] [Algebra k A] (G : MvPolynomial (Fin n) A) (D : Derivation k A A) α,
      (w106649 D G).coeff α = D (G.coeff α) := fun A _ _ G D => ((w582664 n A G).2.2.2.2.2.2.2.2.2 k D).1
  obtain ⟨w819361, f₇, h₇⟩ := w246440 n d r p c θ k E F w656176 (by omega) hF w942729
  obtain ⟨w999275, w040727, h₈⟩ := sp n d p k E F (fun a => w106649 (δ a) F) (by omega) hF w942729 fun v Y w573381 => by
    have ap : ∀ x, (∑ a, v a • δ a : Derivation k E E) x = ∑ a, v a * δ a x := fun x => by
      have := map_sum (Derivation.coeFnAddMonoidHom : Derivation k E E →+ E → E) (fun a => v a • δ a) Finset.univ
      exact (congrFun this x).trans (Finset.sum_apply _ _ _)
    have z := inj (∑ a, v a • δ a) Y (Eq.trans (MvPolynomial.ext _ _ fun α => by
      rw [w685942, ap, coeff_sum]
      simp only [coeff_smul, w685942, smul_eq_mul]) w573381)
    funext b
    have := ap (τ b)
    rw [z] at this
    simpa [hδ] using this.symm
  obtain ⟨q, A', ε, D, z, lc, w511153⟩ := w384715 k E p τ w819361 fg tb f₇
  have ex : ∀ (D : Derivation k E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((w015032 k E).2.2 E).2 p τ δ tb hδ D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun ν => (lc ν).1.1
  obtain ⟨A, w427552, fr, hT, δ', w472162⟩ := st k E (Fin p) ((⋃ ν, (g ν : Set E)) ∪ (Set.range fun ν => (ε ν)⁻¹) ∪
    (Set.range fun x : Fin q × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪ Set.range τ ∪ F.coeffs ∪
    (Set.range fun x : J × Fin n × Fin n => (h x.1).val x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin n × Fin n => ((h x.1)⁻¹).val x.2.1 x.2.2) ∪ w999275) δ fg
    ((((((((Set.finite_iUnion fun ν => (g ν).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union F.coeffs.finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union w040727)
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, w823203⟩, w748634⟩, w874698⟩, w673434⟩, w105799⟩, t8⟩ := hT
  obtain ⟨F', w772004⟩ := (mem_range_map_iff_coeffs_subset (f := (A.val : A →+* E)) (x := F)).2 fun x hx => ⟨⟨x, w874698 hx⟩, rfl⟩
  have hF' : F'.IsHomogeneous d := IsHomogeneous.of_map (f := (A.val : A →+* E)) Subtype.val_injective (w772004 ▸ hF)
  obtain ⟨w710186, ind⟩ := h₈ A F' (fun a => w106649 (δ' a) F') t8 w772004 fun a => MvPolynomial.ext _ _ fun α => by
    rw [coeff_map, w685942, w685942, ← w772004, coeff_map]
    exact w472162 _ _
  choose h' w766643 using fun j => w061649 A (h j) (fun a b => w673434 (j, a, b)) fun a b => w105799 (j, a, b)
  have key : ∀ j : Fin q ⊕ {x : J × Fin e.s // val (subst (h x.1).val F) (e.φ x.2) ≠ 0}, w488775 A (v034202 θ δ' F') (j.elim
      (fun ν O w m => (∀ a ∈ A' ν, a ∈ O) → O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1 →
        O.valuation w ≤ O.valuation (Matrix.of fun b a => δ a (z ν b) / z ν b).det ^ m)
      fun x O w m => (∀ α, (subst (h x.1.1).val F).coeff α ∈ O) → O.valuation (val (subst (h x.1.1).val F) (e.φ x.1.2)) = 1 →
        ∃ α : Fin p → v860484 n, O.valuation w ≤
          O.valuation (Matrix.of fun b a => δ a ((subst (h x.1.1).val F).coeff (α b))).det ^ m) := by
    rintro (ν | ⟨⟨j, l⟩, hx⟩)
    · obtain ⟨q', y, B, hy, hB⟩ := h₇ (A' ν) A (ε ν) (D ν) δ' (Matrix.of fun b a => ⟨_, w823203 (ν, b, a)⟩) F' (lc ν).1
        (hg ν ▸ Algebra.adjoin_le (t1 ν)) (t2 ν) w772004 fun b x => (ex _ _).trans
          (Finset.sum_congr rfl fun a _ => by rw [w472162]; rfl)
      have w644468 : (Matrix.of fun b i => D ν b (z ν i) / z ν i).det =
          ((Matrix.of fun b a => (⟨_, w823203 (ν, b, a)⟩ : A)).det : A) * (Matrix.of fun b a => δ a (z ν b) / z ν b).det := by
        rw [← Matrix.det_transpose (Matrix.of fun b a => δ a (z ν b) / z ν b)]
        refine Eq.trans ?_ (congrArg (· * _) (w668042 (A.val : A →+* E) _).symm)
        rw [← Matrix.det_mul]
        congr 1
        ext b i
        rw [Matrix.of_apply, ex, Matrix.mul_apply, Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => mul_div_assoc _ _ _
      have := w667821 A (A' ν) _ _ _ (w644468 ▸ (lc ν).2.2) y B hy hB
      rw [← w644468] at this
      exact this
    · have := v668078 w582664 ib w656176 e l A δ δ' w472162 (subst (h' j).val F') ((w582664 n A F').2.2.1 _ d hF') (subst (h j).val F)
        (by rw [((w582664 n A F').2.2.2.2.2.1 E _).1, w766643, w772004]) hx
      rw [pi n d r p c θ k A δ' F' (h' j) w656176 hF' w710186] at this
      exact this
  choose κ w872919 a b hb hQ using key
  have := Fintype.ofFinite (Fin q ⊕ {x : J × Fin e.s // val (subst (h x.1).val F) (e.φ x.2) ≠ 0})
  obtain ⟨m, s, m0, s0, hs⟩ := w169351 k E _ p A (fun i => ⟨τ i, w748634 i⟩) δ' (v034202 θ δ' F') κ a b hp w427552 tb
    (fun i j => Subtype.ext (by
      rw [w472162, hδ]
      split_ifs <;> rfl)) (fun i => ⟨δ i, w472162 i⟩) (w613781 n d r p c θ k A δ' F' w656176.tow869881 hF' w710186 ind) hb
  refine ⟨m, s, m0, s0, fun O hO i => ?_⟩
  have w430807 : ((v122109 (fun i => (⟨τ i, w748634 i⟩ : A)) i : A) : E) = v122109 τ i := Fin.cases rfl (fun _ => rfl) i
  have hq := fun j => (hs O hO i j).elim fun β hβ => hQ j O _ m β hβ
  rw [w430807] at hq
  refine ⟨?_, fun j w113447 => ?_⟩
  · obtain ⟨ν, u, v⟩ := w511153 O hO
    exact ⟨z ν, hq (.inl ν) u v⟩
  · obtain ⟨u, l, v⟩ := (gi n d e E O _ ((w582664 n E F).2.2.1 _ d hF) (by
      rw [← map_natCast (algebraMap k E)]
      exact v791575 hO (Nat.cast_ne_zero.2 (by omega)))).1 w113447
    exact hq (.inr ⟨(j, l), fun w => by simp [w] at v⟩) u v

end w341306

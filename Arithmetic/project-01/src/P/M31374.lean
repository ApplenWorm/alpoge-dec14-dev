import P.M42459
set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace w249175.P.w442059
open w239205.T Matrix

section
variable {ι κ μ : Type}

theorem w824712 {x : ι → ℂ} {y : κ → ℂ} (σ : μ ≃ ι × κ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (fun k => x (σ k).1 * y (σ k).2) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  intro h
  have h1 := congrFun h (σ.symm (i, j))
  simp only [Equiv.apply_symm_apply] at h1
  exact mul_ne_zero hi hj h1

theorem w810068 {x x' : ι → ℂ} {y y' : κ → ℂ} {c : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ i j, x i * y j = c * (x' i * y' j)) : (∃ a : ℂ, x = a • x') ∧ ∃ b : ℂ, y = b • y' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  rw [Pi.zero_apply] at hi hj
  refine ⟨⟨c * y' j / y j, funext fun i' => ?_⟩, c * x' i / x i, funext fun j' => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
    linear_combination h i' j
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
    linear_combination h i j'

variable [Fintype ι] [Fintype κ] [Fintype μ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : E → ι → ℂ} {Y : E → κ → ℂ}

theorem w096330 (σ : μ ≃ ι × κ) (hX : Differentiable ℂ X) (hY : Differentiable ℂ Y) :
    Differentiable ℂ fun w k => X w (σ k).1 * Y w (σ k).2 :=
  differentiable_pi.2 fun k => (differentiable_pi.1 hX (σ k).1).mul (differentiable_pi.1 hY (σ k).2)

theorem w771710 (σ : μ ≃ ι × κ) (hX : Differentiable ℂ X) (hY : Differentiable ℂ Y) {z t : E} {c : ℂ} (hx : X z ≠ 0)
    (hy : Y z ≠ 0) (h : fderiv ℂ (fun w k => X w (σ k).1 * Y w (σ k).2) z t = c • fun k => X z (σ k).1 * Y z (σ k).2) :
    (∃ a : ℂ, fderiv ℂ X z t = a • X z) ∧ ∃ b : ℂ, fderiv ℂ Y z t = b • Y z := by
  have w415429 : ∀ k, X z (σ k).1 * fderiv ℂ Y z t (σ k).2 + Y z (σ k).2 * fderiv ℂ X z t (σ k).1 =
      c * (X z (σ k).1 * Y z (σ k).2) := by
    intro k
    have a1 := hasFDerivAt_pi'.1 (hX z).hasFDerivAt (σ k).1
    have a2 := hasFDerivAt_pi'.1 (hY z).hasFDerivAt (σ k).2
    have a3 := hasFDerivAt_pi'.1 (w096330 σ hX hY z).hasFDerivAt k
    have w531508 : fderiv ℂ (fun w k => X w (σ k).1 * Y w (σ k).2) z t k =
        X z (σ k).1 * fderiv ℂ Y z t (σ k).2 + Y z (σ k).2 * fderiv ℂ X z t (σ k).1 :=
      DFunLike.congr_fun (a3.unique (a1.mul a2)) t
    rw [← w531508, h]
    rfl
  have key : ∀ i j, X z i * fderiv ℂ Y z t j + Y z j * fderiv ℂ X z t i = c * (X z i * Y z j) := fun i j => by
    have := w415429 (σ.symm (i, j))
    simpa only [Equiv.apply_symm_apply] using this
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  rw [Pi.zero_apply] at hi hj
  refine ⟨⟨(c * Y z j - fderiv ℂ Y z t j) / Y z j, funext fun i' => ?_⟩,
    (c * X z i - fderiv ℂ X z t i) / X z i, funext fun j' => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
    linear_combination key i' j
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
    linear_combination key i j'
end

variable {g g' m : ℕ} {I I' : Type} [Fintype I] [Fintype I']

theorem w913258 (H : Matrix (Fin g') (Fin g') ℂ) (N : Matrix (Fin g') (Fin g) ℂ) (z l : Fin g → ℂ) :
    v229546 (Nᴴ * H * N) z l = v229546 H (N *ᵥ z) (N *ᵥ l) := by
  unfold v229546
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

theorem w534684 (H H' : Matrix (Fin g) (Fin g) ℂ) (z l : Fin g → ℂ) : v229546 (H + H') z l = v229546 H z l + v229546 H' z l := by
  unfold v229546
  rw [add_mulVec, dotProduct_add]

theorem w498068 {Λ : AddSubgroup (Fin g → ℂ)} {Λ' : AddSubgroup (Fin g' → ℂ)} {H : Matrix (Fin g') (Fin g') ℂ}
    {ϑ : (Fin g' → ℂ) → I → ℂ} (t : w292459 Λ' H ϑ) (N : Matrix (Fin g') (Fin g) ℂ) (hN : ∀ l ∈ Λ, N *ᵥ l ∈ Λ') :
    w292459 Λ (Nᴴ * H * N) fun z => ϑ (N *ᵥ z) := by
  refine ⟨isHermitian_conjTranspose_mul_mul N t.w735293,
    t.diff.comp (LinearMap.toContinuousLinearMap (Matrix.mulVecLin N)).differentiable, fun l hl => ?_⟩
  obtain ⟨χ, h1, h2⟩ := t.w443008 _ (hN l hl)
  refine ⟨χ, h1, fun z => ?_⟩
  rw [w913258, w913258, mulVec_add]
  exact h2 _

theorem w975135 {Λ : AddSubgroup (Fin g → ℂ)} {H H' : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ}
    {w769879 : (Fin g → ℂ) → I' → ℂ} (t : w292459 Λ H ϑ) (t' : w292459 Λ H' w769879) :
    w292459 Λ (H + H') fun z (p : I × I') => ϑ z p.1 * w769879 z p.2 := by
  refine ⟨t.w735293.add t'.w735293, w096330 (Equiv.refl _) t.diff t'.diff, fun l hl => ?_⟩
  obtain ⟨χ, h1, h2⟩ := t.w443008 l hl
  obtain ⟨χ', w860464, h2'⟩ := t'.w443008 l hl
  refine ⟨χ * χ', by rw [norm_mul, h1, w860464, one_mul], fun z => funext fun p => ?_⟩
  have e : (Real.pi : ℂ) * (v229546 (H + H') z l + v229546 (H + H') l l / 2) =
      Real.pi * (v229546 H z l + v229546 H l l / 2) + Real.pi * (v229546 H' z l + v229546 H' l l / 2) := by
    rw [w534684, w534684]
    ring
  rw [e, Complex.exp_add, h2, h2']
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G'] {e : Q →+* ℂ}

theorem w307322 {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {H H' : Matrix (Fin g) (Fin g) ℂ}
    {y : G → I → Q} {y' : G → I' → Q} (s : w911996 e Λ u H y) (s' : w911996 e Λ u H' y') :
    w911996 e Λ u (H + H') fun a => w401430 (y a) (y' a) := by
  obtain ⟨ϑ, t, n, v⟩ := s.ex
  obtain ⟨w769879, t', n', v'⟩ := s'.ex
  refine ⟨_, w975135 t t', fun z => w824712 (Equiv.refl _) (n z) (n' z), fun z a h => ?_⟩
  obtain ⟨c, hc⟩ := v z a h
  obtain ⟨c', hc'⟩ := v' z a h
  refine ⟨c * c', funext fun p => ?_⟩
  rw [hc, hc']
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, w401430, map_mul]
  ring

theorem w953156 {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {Λ' : AddSubgroup (Fin g' → ℂ)}
    {u' : AddSubgroup ((Fin g' → ℂ) × G')} {H : Matrix (Fin g') (Fin g') ℂ} {y : G' → I → Q} (s : w911996 e Λ' u' H y)
    (N : Matrix (Fin g') (Fin g) ℂ) (hN : ∀ l ∈ Λ, N *ᵥ l ∈ Λ') (f : G → G')
    (hf : ∀ z a, (z, a) ∈ u → (N *ᵥ z, f a) ∈ u') : w911996 e Λ u (Nᴴ * H * N) (y ∘ f) := by
  obtain ⟨ϑ, t, n, v⟩ := s.ex
  exact ⟨_, w498068 t N hN, fun z => n _, fun z a h => v _ _ (hf z a h)⟩

theorem w599334 (Λ : AddSubgroup (Fin g → ℂ)) (u : AddSubgroup ((Fin g → ℂ) × G)) :
    w911996 e Λ u 0 fun (_ : G) (_ : Unit) => (1 : Q) := by
  refine ⟨fun _ _ => 1, ⟨isHermitian_zero, differentiable_const _, fun l _ => ⟨1, norm_one, fun z => ?_⟩⟩,
    fun z h => one_ne_zero (congrFun h ()), fun z a _ => ⟨1, funext fun _ => by simp⟩⟩
  simp [v229546]

theorem w619549 {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {H : Matrix (Fin g) (Fin g) ℂ}
    {y : G → I → Q} (B : Base Λ u) (s : w911996 e Λ u H y) (a : G) : y a ≠ 0 := by
  obtain ⟨ϑ, -, n, v⟩ := s.ex
  obtain ⟨z, hz⟩ := B.w069986 a
  obtain ⟨c, hc⟩ := v z a hz
  intro h
  refine n z (funext fun i => ?_)
  rw [hc, h]
  simp

theorem hom {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {Λ' : AddSubgroup (Fin g' → ℂ)}
    {u' : AddSubgroup ((Fin g' → ℂ) × G')} (B : Base Λ u) (B' : Base Λ' u') (N : Matrix (Fin g') (Fin g) ℂ)
    (hN : ∀ l ∈ Λ, N *ᵥ l ∈ Λ') (h : ∀ z a, (z, a) ∈ u → ∃ a', (N *ᵥ z, a') ∈ u') :
    ∃ f : G →+ G', ∀ z a, (z, a) ∈ u → (N *ᵥ z, f a) ∈ u' := by
  choose ζ hζ using B.w069986
  choose f hf using fun a => h _ a (hζ a)
  have key : ∀ z a, (z, a) ∈ u → (N *ᵥ z, f a) ∈ u' := fun z a m => by
    have m1 := sub_mem m (hζ a)
    rw [Prod.mk_sub_mk, sub_self] at m1
    have w066881 := add_mem ((B'.ker.1 _).2 (hN _ ((B.ker.1 _).1 m1))) (hf a)
    rwa [Prod.mk_add_mk, zero_add, mulVec_sub, sub_add_cancel] at w066881
  refine ⟨AddMonoidHom.mk' f fun a b => ?_, key⟩
  have m := sub_mem (key _ _ (add_mem (hζ a) (hζ b))) (add_mem (hf a) (hf b))
  have m' : (N *ᵥ (ζ a + ζ b) - (N *ᵥ ζ a + N *ᵥ ζ b), f (a + b) - (f a + f b)) ∈ u' := m
  rw [mulVec_add, sub_self] at m'
  exact sub_eq_zero.1 (B'.ker.2 _ m')

theorem v258391 (hk : w678707) (w530000 : w020474) (w582676 : w385617) {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    (B : Base Λ u) {H H' : Matrix (Fin g) (Fin g) ℂ} {y : G → I → Q} {y' : G → I' → Q} (s : w911996 e Λ u H y)
    (s' : w911996 e Λ u H' y') : (H = H' → w626589 (ht ∘ y) = w626589 (ht ∘ y')) ∧
      ∀ a, w626589 (ht ∘ fun a => w401430 (y a) (y' a)) a = w626589 (ht ∘ y) a + w626589 (ht ∘ y') a := by
  refine ⟨fun h => funext fun a => le_antisymm ?_ ?_, fun a => ?_⟩
  · simpa using w582676 g G e Λ u B I Unit I' H 0 H' y _ y' 1 1 s (w599334 Λ u) s' (by rw [add_zero, h]) a
  · simpa using w582676 g G e Λ u B I' Unit I H' 0 H y' _ y 1 1 s' (w599334 Λ u) s (by rw [add_zero, h]) a
  · have t := ((w530000 g G e Λ u B I H y s).1.1 a).add ((w530000 g G e Λ u B I' H' y' s').1.1 a)
    refine Filter.Tendsto.limUnder_eq (t.congr fun n => ?_)
    have k := (hk I I' (y (n • a)) (y' (n • a))).2.2.2.1 (w619549 B s _) (w619549 B s' _)
    simp only [Function.comp_apply]
    rw [k, add_div]

theorem w590988 (L : (Fin g → ℂ) →L[ℂ] (Fin m → ℂ)) {S : Set (Fin g → ℂ)} {T : Set (Fin m → ℂ)}
    (hS : Submodule.span ℝ S = ⊤) (h : ∀ x ∈ S, L x ∈ T) (z : Fin g → ℂ) : L z ∈ Submodule.span ℝ T := by
  have k : Submodule.span ℝ S ≤ (Submodule.span ℝ T).comap (L.toLinearMap.restrictScalars ℝ) :=
    Submodule.span_le.2 fun x hx => Submodule.subset_span (h x hx)
  rw [hS] at k
  exact k Submodule.mem_top

theorem split (g g' : ℕ) : ∃ Φ : (Fin (g + g') → ℂ) ≃L[ℂ] (Fin g → ℂ) × (Fin g' → ℂ),
    ∀ z z', Φ (Fin.append z z') = (z, z') := by
  let L : (Fin (g + g') → ℂ) →ₗ[ℂ] (Fin g → ℂ) × (Fin g' → ℂ) :=
    (LinearMap.funLeft ℂ ℂ (Fin.castAdd g')).prod (LinearMap.funLeft ℂ ℂ (Fin.natAdd g))
  have e : ∀ z z', L (Fin.append z z') = (z, z') := fun z z' =>
    Prod.ext (funext fun i => Fin.append_left z z' i) (funext fun i => Fin.append_right z z' i)
  refine ⟨(LinearEquiv.ofBijective L ⟨fun w w' h => funext fun i => ?_, fun p => ⟨_, e p.1 p.2⟩⟩).toContinuousLinearEquiv, e⟩
  exact Fin.addCases (fun i => congrFun (congrArg Prod.fst h) i) (fun i => congrFun (congrArg Prod.snd h) i) i

variable (Φ : (Fin m → ℂ) ≃L[ℂ] (Fin g → ℂ) × (Fin g' → ℂ))

def v780494 (Λ : AddSubgroup (Fin g → ℂ)) (Λ' : AddSubgroup (Fin g' → ℂ)) : AddSubgroup (Fin m → ℂ) :=
  (Λ.prod Λ').comap (Φ : (Fin m → ℂ) →+ (Fin g → ℂ) × (Fin g' → ℂ))

theorem w143064 {Λ : AddSubgroup (Fin g → ℂ)} {Λ' : AddSubgroup (Fin g' → ℂ)} {w : Fin m → ℂ} :
    w ∈ v780494 Φ Λ Λ' ↔ (Φ w).1 ∈ Λ ∧ (Φ w).2 ∈ Λ' := Iff.rfl

theorem w990333 {Λ : AddSubgroup (Fin g → ℂ)} {Λ' : AddSubgroup (Fin g' → ℂ)} (h : v885827 Λ) (h' : v885827 Λ') :
    v885827 (v780494 Φ Λ Λ') := by
  haveI := h.1
  haveI := h'.1
  refine ⟨DiscreteTopology.of_continuous_injective (β := Λ × Λ')
    (f := fun w : v780494 Φ Λ Λ' => (⟨(Φ w).1, w.2.1⟩, ⟨(Φ w).2, w.2.2⟩)) ?_ fun w w' e => ?_, eq_top_iff.2 fun w _ => ?_⟩
  · have c : Continuous fun w : v780494 Φ Λ Λ' => Φ w := Φ.continuous.comp continuous_subtype_val
    exact (c.fst.subtype_mk _).prodMk (c.snd.subtype_mk _)
  · exact Subtype.ext (Φ.injective (Prod.ext (congrArg (fun p : Λ × Λ' => p.1.1) e) (congrArg (fun p : Λ × Λ' => p.2.1) e)))
  · have e : w = Φ.symm ((Φ w).1, 0) + Φ.symm (0, (Φ w).2) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, Φ.symm_apply_apply]
    rw [e]
    refine add_mem (w590988 (Φ.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ _ _)) h.2 (fun x hx => ?_) (Φ w).1)
      (w590988 (Φ.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ _ _)) h'.2 (fun x hx => ?_) (Φ w).2)
    · refine (w143064 Φ (w := Φ.symm (x, 0))).2 ?_
      rw [Φ.apply_symm_apply]
      exact ⟨hx, zero_mem _⟩
    · refine (w143064 Φ (w := Φ.symm (0, x))).2 ?_
      rw [Φ.apply_symm_apply]
      exact ⟨zero_mem _, hx⟩

theorem w014098 {μ : Type} [Fintype μ] (σ : μ ≃ I × I') {Λ : AddSubgroup (Fin g → ℂ)} {Λ' : AddSubgroup (Fin g' → ℂ)}
    {X : (Fin g → ℂ) → I → ℂ} {Y : (Fin g' → ℂ) → I' → ℂ} (h : w457959 (RingHom.id ℂ) Λ X) (h' : w457959 (RingHom.id ℂ) Λ' Y) :
    w457959 (RingHom.id ℂ) (v780494 Φ Λ Λ') fun w k => X (Φ w).1 (σ k).1 * Y (Φ w).2 (σ k).2 := by
  let p1 : (Fin m → ℂ) →L[ℂ] (Fin g → ℂ) := (ContinuousLinearMap.fst ℂ _ _).comp Φ.toContinuousLinearMap
  let p2 : (Fin m → ℂ) →L[ℂ] (Fin g' → ℂ) := (ContinuousLinearMap.snd ℂ _ _).comp Φ.toContinuousLinearMap
  have d1 : ∀ z, HasFDerivAt (fun w => X (Φ w).1) ((fderiv ℂ X (Φ z).1).comp p1) z := fun z =>
    HasFDerivAt.comp (f := p1) z (h.diff (p1 z)).hasFDerivAt p1.hasFDerivAt
  have d2 : ∀ z, HasFDerivAt (fun w => Y (Φ w).2) ((fderiv ℂ Y (Φ z).2).comp p2) z := fun z =>
    HasFDerivAt.comp (f := p2) z (h'.diff (p2 z)).hasFDerivAt p2.hasFDerivAt
  have D1 : Differentiable ℂ fun w => X (Φ w).1 := fun z => (d1 z).differentiableAt
  have D2 : Differentiable ℂ fun w => Y (Φ w).2 := fun z => (d2 z).differentiableAt
  refine ⟨w096330 σ D1 D2, fun z => w824712 σ (h.ne _) (h'.ne _), fun z w => ?_, fun z t c k => ?_, ?_,
    fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · rw [w143064, map_sub, Prod.fst_sub, Prod.snd_sub, ← h.inj, ← h'.inj]
    constructor
    · rintro ⟨c, hc⟩
      refine w810068 (c := c) (h.ne _) (h'.ne _) fun i j => ?_
      have := congrFun hc (σ.symm (i, j))
      simpa only [Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul] using this
    · rintro ⟨⟨a, ha⟩, b, hb⟩
      refine ⟨a * b, funext fun k => ?_⟩
      rw [ha, hb]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  · obtain ⟨⟨a, ha⟩, b, hb⟩ := w771710 σ D1 D2 (h.ne _) (h'.ne _) k
    rw [(d1 z).fderiv] at ha
    rw [(d2 z).fderiv] at hb
    refine Φ.injective ?_
    rw [map_zero]
    exact Prod.ext (h.w729444 _ (Φ t).1 a ha) (h'.w729444 _ (Φ t).2 b hb)
  · obtain ⟨C, hC, hc⟩ := h.w115587
    obtain ⟨C', hC', hc'⟩ := h'.w115587
    refine ⟨Φ.symm '' (C ×ˢ C'), (hC.prod hC').image Φ.symm.continuous, fun z => ?_⟩
    obtain ⟨w, m1, l1⟩ := hc (Φ z).1
    obtain ⟨w', w066881, w079641⟩ := hc' (Φ z).2
    refine ⟨_, ⟨(w, w'), ⟨m1, w066881⟩, rfl⟩, ?_⟩
    rw [w143064, map_sub, Φ.apply_symm_apply]
    exact ⟨l1, w079641⟩

def v504839 (u : AddSubgroup ((Fin g → ℂ) × G)) (u' : AddSubgroup ((Fin g' → ℂ) × G')) : AddSubgroup ((Fin m → ℂ) × (G × G')) where
  carrier := {p | ((Φ p.1).1, p.2.1) ∈ u ∧ ((Φ p.1).2, p.2.2) ∈ u'}
  add_mem' := fun {p q} hp hq => by
    have e : Φ (p + q).1 = Φ p.1 + Φ q.1 := map_add Φ p.1 q.1
    rw [Set.mem_setOf_eq, e]
    exact ⟨add_mem hp.1 hq.1, add_mem hp.2 hq.2⟩
  zero_mem' := by
    have e : Φ (0 : (Fin m → ℂ) × (G × G')).1 = 0 := map_zero Φ
    rw [Set.mem_setOf_eq, e]
    exact ⟨zero_mem u, zero_mem u'⟩
  neg_mem' := fun {p} hp => by
    have e : Φ (-p).1 = -Φ p.1 := map_neg Φ p.1
    rw [Set.mem_setOf_eq, e]
    exact ⟨neg_mem hp.1, neg_mem hp.2⟩

theorem w993272 {u : AddSubgroup ((Fin g → ℂ) × G)} {u' : AddSubgroup ((Fin g' → ℂ) × G')} {w : Fin m → ℂ} {a : G × G'} :
    (w, a) ∈ v504839 Φ u u' ↔ ((Φ w).1, a.1) ∈ u ∧ ((Φ w).2, a.2) ∈ u' := Iff.rfl

theorem w391009 {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {Λ' : AddSubgroup (Fin g' → ℂ)}
    {u' : AddSubgroup ((Fin g' → ℂ) × G')} (B : Base Λ u) (B' : Base Λ' u') : Base (v780494 Φ Λ Λ') (v504839 Φ u u') := by
  refine ⟨w990333 Φ B.w502884 B'.w502884, ?_, fun a => ?_, ⟨fun z => and_congr (B.ker.1 _) (B'.ker.1 _), fun a h => ?_⟩,
    fun z n hn h => ?_⟩
  · obtain ⟨n, Λ₁, f, le, T⟩ := B.w314679
    obtain ⟨n', w911233, f', le', T'⟩ := B'.w314679
    exact ⟨n * n', v780494 Φ Λ₁ w911233, _, fun w hw => (w143064 Φ).2 ⟨le hw.1, le' hw.2⟩, w014098 Φ finProdFinEquiv.symm T T'⟩
  · obtain ⟨z, hz⟩ := B.w069986 a.1
    obtain ⟨z', hz'⟩ := B'.w069986 a.2
    refine ⟨Φ.symm (z, z'), ?_⟩
    rw [w993272, Φ.apply_symm_apply]
    exact ⟨hz, hz'⟩
  · rw [w993272, map_zero] at h
    exact Prod.ext (B.ker.2 _ h.1) (B'.ker.2 _ h.2)
  · rw [w143064, map_nsmul] at h
    obtain ⟨a, ha⟩ := B.tor (Φ z).1 n hn h.1
    obtain ⟨a', ha'⟩ := B'.tor (Φ z).2 n hn h.2
    exact ⟨(a, a'), ha, ha'⟩

theorem w865537 {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {Λ' : AddSubgroup (Fin g' → ℂ)}
    {u' : AddSubgroup ((Fin g' → ℂ) × G')} {H : Matrix (Fin g) (Fin g) ℂ} {H' : Matrix (Fin g') (Fin g') ℂ}
    {y : G → I → Q} {y' : G' → I' → Q} (s : w911996 e Λ u H y) (s' : w911996 e Λ' u' H' y') :
    ∃ H₂, w911996 e (v780494 Φ Λ Λ') (v504839 Φ u u') H₂ fun p => w401430 (y p.1) (y' p.2) := by
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin g) (Fin m) ℂ, ∀ w, N *ᵥ w = (Φ w).1 :=
    ⟨LinearMap.toMatrix' ((LinearMap.fst ℂ _ _).comp Φ.toLinearEquiv.toLinearMap), fun w => by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
      rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N : Matrix (Fin g') (Fin m) ℂ, ∀ w, N *ᵥ w = (Φ w).2 :=
    ⟨LinearMap.toMatrix' ((LinearMap.snd ℂ _ _).comp Φ.toLinearEquiv.toLinearMap), fun w => by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
      rfl⟩
  exact ⟨_, w307322 (w953156 (Λ := v780494 Φ Λ Λ') (u := v504839 Φ u u') s N (fun l hl => by rw [hN]; exact hl.1) Prod.fst
      fun z a h => by rw [hN]; exact h.1)
    (w953156 (Λ := v780494 Φ Λ Λ') (u := v504839 Φ u u') s' N' (fun l hl => by rw [hN']; exact hl.2) Prod.snd
      fun z a h => by rw [hN']; exact h.2)⟩

end w249175.P.w442059

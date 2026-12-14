import P.M33852

set_option autoImplicit false

namespace w581521.v974137.T

theorem w024180 {B : Type*} [CommRing B] {π e e' : B} (h : π ∣ e ^ 2 - e) (h' : π ∣ e - e') (N : B → B)
    (hN : ∀ x, N x = 3 * x ^ 2 - 2 * x ^ 3) (m : ℕ) :
    π ^ (m + 1) ∣ N^[m] e ^ 2 - N^[m] e ∧ π ^ (m + 1) ∣ N^[m] e - N^[m] e' ∧ π ∣ N^[m] e - e ∧
      π ^ (m + 1) ∣ N^[m + 1] e - N^[m] e := by
  have st : ∀ x, N x - x = (x ^ 2 - x) * (1 - 2 * x) := fun x => by rw [hN]; ring
  suffices H : π ^ (m + 1) ∣ N^[m] e ^ 2 - N^[m] e ∧ π ^ (m + 1) ∣ N^[m] e - N^[m] e' ∧ π ∣ N^[m] e - e from
    ⟨H.1, H.2.1, H.2.2, by rw [Function.iterate_succ_apply', st]; exact H.1.mul_right _⟩
  induction m with
  | zero => simpa using ⟨h, h'⟩
  | succ m ih =>
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, c, hc⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    generalize N^[m] e = x at *
    generalize N^[m] e' = y at *
    obtain rfl : y = x - π ^ (m + 1) * b := by rw [← hb]; ring
    refine ⟨⟨π ^ m * a ^ 2 * (4 * x ^ 2 - 4 * x - 3), ?_⟩, ⟨π ^ m * b * (-6 * a - 3 * b + 6 * x * b - 2 * π ^ (m + 1) * b ^ 2), ?_⟩,
      π ^ m * a * (1 - 2 * x) + c, ?_⟩
    · rw [hN]; linear_combination (4 * x ^ 2 - 4 * x - 3) * (x ^ 2 - x + π ^ (m + 1) * a) * ha
    · rw [hN, hN]; linear_combination (-6 * π ^ (m + 1) * b) * ha
    · linear_combination st x + (1 - 2 * x) * ha + hc

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]

theorem w662753 {R : Subring F} [IsIntegrallyClosedIn R F] {x : L} (h : IsIntegral R x) : Algebra.trace F L x ∈ R := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral (Algebra.isIntegral_trace (L := F) h)
  exact hy ▸ y.2

omit [FiniteDimensional F L] in
theorem w079515 {R R' : Subring F} (l : R ≤ R') {x : L} (h : IsIntegral R x) : IsIntegral R' x :=
  h.map_of_comp_eq (Subring.inclusion l) (RingHom.id L) rfl

omit [FiniteDimensional F L] in
theorem v927822 {k A ι : Type*} [Field k] [CommRing A] [Algebra k A] [Finite ι] (V : ValuationSubring k) (B : Subring A)
    (hV : ∀ c ∈ V, algebraMap k A c ∈ B) (y : ι → A) (den : ∀ i, ∃ c : k, c ≠ 0 ∧ c • y i ∈ B) :
    ∃ d ∈ V, d ≠ 0 ∧ ∀ i, d • y i ∈ B := by
  choose c c0 hc using den
  obtain ⟨d, d0, hd⟩ := small V (fun o : Option ι => o.elim 1 c) fun o => by cases o <;> simp [c0]
  refine ⟨d, (V.valuation_le_one_iff _).mp (by simpa using hd none), d0, fun i => ?_⟩
  rw [← div_mul_cancel₀ d (c0 i), mul_smul, Algebra.smul_def]
  exact mul_mem (hV _ ((V.valuation_le_one_iff _).mp (by rw [map_div₀]; exact div_le_one_of_le₀ (hd (some i)) zero_le'))) (hc i)

theorem w978752 {k : Type*} [Field k] [IsAlgClosed k] [Algebra k F] [Algebra k L] [IsScalarTower k F L] [Algebra.IsSeparable F L]
    (V : ValuationSubring k) (O R R' : Subring F) [IsIntegrallyClosedIn O F] [IsIntegrallyClosedIn R F]
    [IsIntegrallyClosedIn R' F] [IsFractionRing R F] (l : R ≤ O) (l' : R' ≤ O) (hV : ∀ c ∈ V, algebraMap k F c ∈ O)
    (den : ∀ a : F, ∃ c : k, c ≠ 0 ∧ c • a ∈ O)
    (w074208 : ∀ W : Submodule k F, W.FG → ∀ f : F →ₗ[k] k, ∃ c, ∀ y ∈ W, y ∈ O → V.valuation (f y) ≤ V.valuation c)
    (w628094 : ∀ b : L, IsIntegral R b → ∃ c : F, IsIntegral R' (c • b) ∧ ∃ W : Submodule k F, W.FG ∧ ∀ η ∈ V, ∀ a ∈ R, ∀ a' ∈ R',
      ∀ o ∈ O, c * a - a' = η • o → ∃ w ∈ W, ∃ o' ∈ O, a - w = η • o')
    {π : k} (w837908 : π ≠ 0) (w988225 : π ∈ V) (arch : ∀ ε, ε ≠ 0 → ∃ m : ℕ, V.valuation (π ^ m) < V.valuation ε)
    {e e' : L} (he : IsIntegral R e) (w681963 : IsIntegral R' e') (h : IsIntegral O (π⁻¹ • (e ^ 2 - e)))
    (h' : IsIntegral O (π⁻¹ • (e - e'))) : IsIntegral O (π⁻¹ • e) ∨ IsIntegral O (π⁻¹ • (e - 1)) := by
  classical
  set B := (integralClosure O L).toSubring
  have w732234 : ∀ a ∈ O, ∀ y ∈ B, a • y ∈ B := fun a ha y hy => IsIntegral.smul (⟨a, ha⟩ : O) hy
  have w151294 : ∀ c ∈ V, algebraMap k L c ∈ B := fun c hc => by
    rw [IsScalarTower.algebraMap_apply k F L, Algebra.algebraMap_eq_smul_one]; exact w732234 _ (hV c hc) _ (one_mem _)
  have w772680 : ∀ c ∈ V, ∀ y ∈ B, c • y ∈ B := fun c hc y hy => Algebra.smul_def c y ▸ mul_mem (w151294 c hc) hy
  let ϖ : B := ⟨_, w151294 π w988225⟩
  have w321856 : ∀ (m : ℕ) (w : B), (ϖ ^ m * w).1 = (π ^ m) • w.1 := fun m w => by rw [Algebra.smul_def, map_pow]; rfl
  have w269440 : ∀ x : B, π⁻¹ • x.1 ∈ B → ϖ ∣ x := fun x hx =>
    ⟨⟨_, hx⟩, Subtype.ext (by rw [← pow_one ϖ, w321856, pow_one, smul_inv_smul₀ w837908])⟩
  let N : B → B := fun x => 3 * x ^ 2 - 2 * x ^ 3
  set E : B := ⟨e, w079515 l he⟩
  set E' : B := ⟨e', w079515 l' w681963⟩
  have it := w024180 (e := E) (e' := E') (w269440 _ h) (w269440 _ h') N fun _ => rfl
  have w685884 : ∀ (S : Subring F) (x : B), IsIntegral S x.1 → ∀ m, IsIntegral S (N^[m] x).1 := fun S x hx m => by
    induction m with
    | zero => exact hx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ((isIntegral_natCast 3).mul (ih.pow 2)).sub ((isIntegral_natCast 2).mul (ih.pow 3))
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral R F L
  have w490702 : ∀ i, b i ∈ B := fun i => w079515 l (hb i)
  obtain ⟨u, ex⟩ : ∃ u : s → L, ∀ x : L, x = ∑ i, Algebra.trace F L (x * b i) • u i :=
    ⟨(Algebra.traceForm F L).dualBasis (traceForm_nondegenerate F L) b, fun x => by
      conv_lhs => rw [← ((Algebra.traceForm F L).dualBasis (traceForm_nondegenerate F L) b).sum_repr x]
      simp only [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]⟩
  have w260618 : ∀ y : L, ∃ c : k, c ≠ 0 ∧ c • y ∈ B := fun y => by
    obtain ⟨d, -, d0, hd⟩ := v927822 V O hV (b.repr y) fun i => den _
    refine ⟨d, d0, ?_⟩
    rw [← b.sum_repr y, Finset.smul_sum]
    exact sum_mem fun i _ => smul_assoc d (b.repr y i) (b i) ▸ w732234 _ (hd i) _ (w490702 i)
  let t : s → F →ₗ[k] L := fun i => (LinearMap.toSpanSingleton F L (u i)).restrictScalars k
  choose c hc W fg hW using fun i => w628094 _ (hb i)
  obtain ⟨d, w285140, d0, hd⟩ := v927822 V B w151294 u fun i => w260618 _
  obtain ⟨ε, ε0, hε⟩ := w850467 V B w151294 w260618 (fun W fg f => by
    obtain ⟨c, hc⟩ := (v832321 V {y // y ∈ W ∧ y ∈ B}).sum_mem (t := Finset.univ)
      (f := fun i y => f (Algebra.trace F L (y.1 * b i) • u i)) fun i _ => by
        obtain ⟨c, hc⟩ := w074208 _ (fg.map (((Algebra.trace F L).comp (LinearMap.mulRight F (b i))).restrictScalars k)) (f.comp (t i))
        exact ⟨c, fun y => hc _ ⟨y, y.2.1, rfl⟩ (w662753 (mul_mem y.2.2 (w490702 i)))⟩
    exact ⟨c, fun y h h' => by simpa only [Finset.sum_apply, ← map_sum, ← ex] using hc ⟨y, h, h'⟩⟩)
    (Submodule.span k {1} ⊔ ⨆ i, (W i).map (t i))
    ((Submodule.fg_span_singleton _).sup (Submodule.fg_iSup _ fun i => (fg i).map _)) w837908
  obtain ⟨ε', w111560, hε'⟩ := small V ![ε, 1] (by simp [Fin.forall_fin_two, ε0])
  obtain ⟨m, hm⟩ := arch (ε' * d) (mul_ne_zero w111560 d0)
  have w752329 : V.valuation (π ^ m / d) < V.valuation ε' := by
    rwa [map_div₀, div_lt_iff₀ (V.valuation.pos_iff.mpr d0), ← map_mul]
  have w058469 : π ^ m / d ∈ V := (V.valuation_le_one_iff _).mp (w752329.le.trans (by simpa using hε' 1))
  obtain ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩, ⟨a₃, h₃⟩, -⟩ := it m
  replace h₁ : (N^[m] E).1 ^ 2 - (N^[m] E).1 = _ := (congrArg Subtype.val h₁).trans (w321856 ..)
  replace h₂ : (N^[m] E).1 - (N^[m] E').1 = _ := (congrArg Subtype.val h₂).trans (w321856 ..)
  replace h₃ : (N^[m] E).1 - e = algebraMap k L π * a₃ := congrArg Subtype.val h₃
  choose w w944057 o w968591 ho using fun i => hW i _ (pow_mem w988225 (m + 1)) _ (w662753 ((w685884 R E he m).mul (hb i))) _
    (w662753 ((w685884 R' E' w681963 m).mul (hc i))) _ (w662753 (mul_mem a₂.2 (w079515 l' (hc i)) : _ ∈ B)) (by
      rw [← smul_eq_mul, ← map_smul, ← mul_smul_comm, ← map_sub, ← sub_mul, h₂, smul_mul_assoc, LinearMap.map_smul_of_tower])
  have w889255 : ∑ i, o i • d • u i ∈ B := sum_mem fun i _ => w732234 _ (w968591 i) _ (hd i)
  have w625762 := (N^[m] E).2
  have w354098 : (N^[m] E).1 - π • (π ^ m / d) • ∑ i, o i • d • u i ∈ Submodule.span k {1} ⊔ ⨆ i, (W i).map (t i) := by
    rw [ex (N^[m] E).1, smul_smul, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.mem_sup_right (Submodule.sum_mem_iSup fun i => ⟨w i, w944057 i, ?_⟩)
    rw [smul_comm (o i), smul_smul, mul_assoc, div_mul_cancel₀ _ d0, ← pow_succ', ← smul_assoc, ← ho, ← sub_smul, sub_sub_cancel]
    rfl
  generalize (N^[m] E).1 = x at *
  generalize ∑ i, o i • d • u i = g at *
  have w411608 := w772680 _ w058469 _ w889255
  have w201393 := sub_mem w625762 (w772680 _ w988225 _ w411608)
  have pi : algebraMap k L π⁻¹ * algebraMap k L π = 1 := by rw [← map_mul, inv_mul_cancel₀ w837908, map_one]
  have w396367 : algebraMap k L (π ^ m / d) * algebraMap k L d = algebraMap k L π ^ m := by
    rw [← map_mul, div_mul_cancel₀ _ d0, map_pow]
  refine (hε _ w354098 _ (sub_mem w354098 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1))) w201393 (sub_mem w201393 (one_mem _)) _
    (w752329.trans_le (hε' 0)) ⟨_, w772680 _ w988225 _ (sub_mem (w772680 _ w285140 _ a₁.2) (mul_mem w889255 (add_mem w625762 (sub_mem w201393 (one_mem _))))), ?_⟩).imp
    (fun k => ?_) fun k => ?_
  · simp only [Algebra.smul_def, map_pow] at h₁ ⊢
    linear_combination h₁ - algebraMap k L π * a₁ * w396367
  all_goals
    have := sub_mem (add_mem k w411608) a₃.2
    refine (show _ ∈ B from Set.mem_of_eq_of_mem ?_ this)
    simp only [Algebra.smul_def]
    linear_combination -algebraMap _ L π⁻¹ * h₃ + (algebraMap _ L (π ^ m / d) * g - a₃) * pi

end w581521.v974137.T

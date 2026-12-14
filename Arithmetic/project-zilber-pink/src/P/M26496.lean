import P.M17472
import P.M77392
import P.M93026
import P.M39948

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w424436.w260728
open w581521 w581521.L Matrix Filter Topology
open LinearMap (ker range)
theorem v675756 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (cm : ∀ v w u, a v w = 0 → a v (a w u) = a w (a v u)) {N : Set E} (o : IsOpen N) (ne : N.Nonempty)
    (sk : ∀ v ∈ N, ∀ u, a v (a v u) = 0 → a v u = 0) : ∃ v₀ ∈ N, ∀ᶠ v in 𝓝 v₀, ∀ w w', a v w = 0 → a v w' = 0 → a w w' = 0 := by
  have w842588 : ∀ v ∈ N, ∀ᶠ v' in 𝓝 v, v' ∈ N ∧ ∀ u, a v' (a v u) = 0 → a v u = 0 := fun v m => by
    let φ : E →ₗ[ℝ] (range (a v) →L[ℝ] E) := LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ a.domRestrict₂ (range (a v))
    have e : ∀ v', Function.Injective (φ v') ↔ ∀ u, a v' (a v u) = 0 → a v u = 0 := fun v' => (injective_iff_map_eq_zero _).trans
      ⟨fun h u e => congrArg Subtype.val (h ⟨_, u, rfl⟩ e), by rintro h ⟨_, u, rfl⟩ e; exact Subtype.ext (h u e)⟩
    exact (o.eventually_mem m).and ((φ.continuous_of_finiteDimensional.continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.eventually_mem ((e v).2 (sk v m)))).mono fun v' => (e v').1)
  obtain ⟨v₀, m, w544947⟩ := (InvImage.wf (fun v => Module.finrank ℝ (ker (a v))) wellFounded_lt).has_min N ne
  refine ⟨v₀, m, (w842588 v₀ m).mono fun v ⟨m, h⟩ w w' e e' => ?_⟩
  have d := Submodule.finrank_add_finrank_le_of_disjoint (s := range (a v₀)) (t := ker (a v))
    (Submodule.disjoint_def.2 (by rintro _ ⟨u, rfl⟩; exact h u))
  rw [← (a v₀).finrank_range_add_finrank_ker, add_le_add_iff_left] at d
  obtain ⟨ε, ⟨m', h'⟩, e0⟩ := ((((Continuous.tendsto' (f := fun ε : ℝ => v + ε • w) (by fun_prop) 0 v (by simp)).eventually
    (w842588 v m)).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  have x : ∀ u, a (v + ε • w) u = a v u + ε • a w u := fun u => by rw [map_add, map_smul]; rfl
  have : a (v + ε • w) w' = 0 := (Submodule.eq_of_le_of_finrank_le (S₁ := ker (a (v + ε • w))) (S₂ := ker (a v)) (fun u k => h' u (by
    rw [x, ← cm v w u e, ← map_smul, ← map_add, ← x, show a (v + ε • w) u = 0 from k, map_zero])) (d.trans (not_lt.1 (w544947 _ m')))).ge e'
  rw [x, e', zero_add] at this
  exact (smul_eq_zero.1 this).resolve_left e0
theorem low {n : ℕ} {M : w427199 n ℝ} (h : M.PosDef) : ∃ a > 0, ∀ u, ‖u‖ * ‖u‖ * a ≤ u ⬝ᵥ M *ᵥ u := by
  obtain ⟨a, p, k⟩ := (isCompact_sphere (0 : w295602 n ℝ) 1).exists_forall_le' (f := fun u => u ⬝ᵥ M *ᵥ u) (a := 0) (by fun_prop)
    fun u m => h.dotProduct_mulVec_pos (Metric.ne_of_mem_sphere m one_ne_zero)
  refine ⟨a, p, fun u => (norm_nonneg u).eq_or_lt.elim (fun e => by simp [norm_eq_zero.1 e.symm]) fun l => ?_⟩
  have := k (‖u‖⁻¹ • u) (by simp [norm_smul, l.ne'])
  rwa [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (mul_pos l l)] at this
theorem w305471 {D : w063846} {O : Set (w295602 D.n ℝ)} (o : IsOpen O) (ne : (O ∩ D.X).Nonempty) : (interior {v | (∃ x, x ∈ O ∧ x ∈ D.X ∧ ad D.L ℝ v *ᵥ x = 0) ∧
    ∀ w w', ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ v *ᵥ w' = 0 → ad D.L ℝ w *ᵥ w' = 0}).Nonempty := by
  obtain ⟨y, yo, hy⟩ := ne
  obtain ⟨c, -, Z⟩ := w817237.w095070 D.n
  obtain ⟨a, p, l⟩ := low (connectedComponentIn_subset _ _ hy).2
  obtain ⟨r, w575353, b⟩ := Metric.isOpen_iff.1 o y yo
  have w483171 : IsOpen {v | c * w926680.v974390 D y v < min 1 (r * r * a)} := isOpen_lt (by unfold w926680.v974390 w926680.w770535; fun_prop) continuous_const
  obtain ⟨v, m, k⟩ := v675756 (toLin'.toLinearMap ∘ₗ w447472 D.L ℝ) (fun v w u (e : ad D.L ℝ v *ᵥ w = 0) => (v511422 v w u).trans (by
    rw [e, w611040, zero_mulVec, zero_add]; rfl)) w483171 ⟨y, by simp [w926680.v974390, w926680.w770535, w575353, p]⟩ fun v m u (e : ad D.L ℝ v *ᵥ ad D.L ℝ v *ᵥ u = 0) => by
      obtain ⟨x, hx, -, -, k⟩ := Z D le_rfl y hy v (lt_min_iff.1 m).1.le
      refine by_contra fun (c : ad D.L ℝ v *ᵥ u ≠ 0) => ?_
      have := (connectedComponentIn_subset _ _ hx).2.dotProduct_mulVec_pos c
      rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, k _ e, mulVec_zero,
        smul_zero, add_zero, dotProduct_neg, w519622, e, mulVec_zero, dotProduct_zero, neg_neg] at this
      exact this.false
  refine ⟨v, mem_interior_iff_mem_nhds.2 (((w483171.eventually_mem m).mono fun v m => ?_).and k)⟩
  obtain ⟨x, hx, d, e, -⟩ := Z D le_rfl y hy v (lt_min_iff.1 m).1.le
  exact ⟨x, b (mem_ball_iff_norm.2 (lt_of_mul_self_lt_mul_self₀ w575353.le (lt_of_mul_lt_mul_right
    (((l _).trans d).trans_lt (lt_min_iff.1 m).2) p.le))), hx, (e x hx).2 rfl⟩
variable {F G : Sc}
theorem v202846 (h : w961495 F G) : w390190 G := fun D R s =>
  have : K.w387423 (K.w407511 s.1) D 0 := ⟨s⟩
  K.P.w377051 (K.w078961 s.1 (h := K.w590631)) ((w476376 h.1 R).trans (h.v858917 R 1))
theorem tor (h : w961495 F G) (w833695 : w744042 F) : w804198 G := by
  intro D R O s o d ne
  have : K.w387423 (K.w407511 s.1) D 0 := ⟨s⟩
  have : ∀ (α : Type) [v405338 ℝ α] (f : α → w295602 D.n ℝ) (i : ℕ) [K.w335949 w309952 (K.w407511 s.1) f i], K.w673381 w309952 (K.w407511 s.1) (fun _ a => f a ∈ O) (max 5 i + 2) :=
    K.w673381.v325187 (S := fun _ y => y ∈ O) ⟨K.o097893 _ _ 5, K.P.w377051 d (K.o097893 _ R 5)⟩
  obtain ⟨q, a, k⟩ := K.v783589.w955998 (Fin D.n) (A 1 R) _ (s.1.trans (w060607.w214441 1 R)) (K.w294069 s.1 _)
    (K.P.w377051 (K.w402775 (K.w407511 s.1) 99) (K.w102175 s.1 99)) (w305471 o ne)
  obtain ⟨⟨x, w296434, hx, e⟩, k⟩ := k (w729349 q) ((dist_self _).trans_le (by positivity))
  have m : ∀ {z}, z ∈ D.w481399 (ℚ ∙ q) ↔ ad D.L ℚ q *ᵥ z = 0 := w860166.trans ⟨fun h => h q (Submodule.mem_span_singleton_self q), fun h x hx => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [w758509, smul_mulVec, h, smul_zero]⟩
  have c0 : ∀ z ∈ D.w481399 (ℚ ∙ q), ad D.L ℝ (w729349 q) *ᵥ w729349 z = 0 := fun z h =>
    (w412362 _ _).trans ((congrArg w729349 (m.1 h)).trans (funext fun _ => Rat.cast_zero))
  have w085426 : ∀ x ∈ D.w481399 (ℚ ∙ q), ∀ z ∈ D.w481399 (ℚ ∙ q), ad D.L ℚ x *ᵥ z = 0 := fun x a z b =>
    funext fun i => Rat.cast_eq_zero.1 (congrFun ((w412362 x z).symm.trans (k _ _ (c0 x a) (c0 z b))) i)
  have adm : D.w668408 (D.w481399 (ℚ ∙ q)) x := ⟨hx, fun x a z b => (w085426 x a z b).symm ▸ zero_mem _, w990276.2 fun φ => m.2 (by
    rw [← w717446, ← w691207, e]; exact funext fun _ => φ.map_zero)⟩
  have ce : D.w481399 (D.w481399 (ℚ ∙ q)) = D.w481399 (ℚ ∙ q) :=
    le_antisymm (fun z k => m.2 (w860166.1 k q (m.2 (w567354 q)))) fun z k => w860166.2 fun x a => w085426 x a z k
  have sl := (w428210.1 s).1.mono (w389279 h.1 R)
  have s1 := ((w833695 D _ (ℚ ∙ q) ⊥ sl).2.2.2 (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_span_singleton_self q,
    fun i => w060607.w758391 (a i) ((Function.iterate_add_apply _ 5 1 R).ge.trans (w476376 h.1 R (k := 6)))⟩))).2.1
  exact ⟨x, w296434, _, adm, ce, s1.mono (h.v858917 R 2), (((w833695 D _ _ ⊥ (sl.mono (w389279 h.1 _))).2.2.2 s1).2.2.2.2.1 x adm ce.ge).mono (h.v858917 R 3)⟩
end w399838.w424436.w260728

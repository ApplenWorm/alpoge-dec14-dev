import P.M97921
import P.M35380

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.M
open MeasureTheory Filter Topology Set BoundedContinuousFunction RealInnerProductSpace

theorem rep : w007165 := by
  intro 𝒢 _ _ _ _ _ _ _ _ ν _ Γ w614768 Δ Λ F₀ κ le h0 w464246 hΛ w277416 t0 c s w416749
  subst h0
  have w702372 : ∀ j, Λ j ≤ Λ 0 := fun j => w464246 (Nat.zero_le j)
  have w398810 : ∀ j, DiscreteTopology (Λ j) := fun j => DiscreteTopology.of_subset w614768 (w702372 j)
  have cn := fun j => w361913 (Λ j)
  obtain ⟨F, rfl, fd⟩ : ∃ F : ℕ → Set 𝒢, F 0 = F₀ ∧ ∀ j, IsFundamentalDomain (Λ j) (F j) ν :=
    ⟨fun j => j.casesOn F₀ fun j => (w554751 ν (Λ (j + 1))).choose, rfl, fun j => j.casesOn w277416 fun j => (w554751 ν _).choose_spec⟩
  have t : ∀ j, ν (F j) ≠ ⊤ := fun j => by
    have := Subgroup.fintypeOfIndexNeZero (hΛ j).1
    rw [← univ_inter (F j), v498322 ν (w702372 j) w277416 (fd j) fun _ _ _ => Iff.rfl, univ_inter, tsum_fintype]
    exact ENNReal.mul_ne_top (by simp) t0.ne
  have w357546 : ∀ j, IsFiniteMeasure (ν.restrict (F j)) := fun j => isFiniteMeasure_restrict.2 (t j)
  have w575353 : ∀ j, ν.real (F j) ≠ 0 := fun j => ENNReal.toReal_ne_zero.2 ⟨(fd j).measure_ne_zero (NeZero.ne ν), t j⟩
  have up : ∀ {i j f}, i ≤ j → w813652 (Λ i) f → w813652 (Λ j) f := fun l h γ g => h γ (w464246 l g)
  let A : Submodule ℝ (𝒢 →ᵇ ℝ) :=
    { carrier := {f | ∃ j, w813652 (Λ j) f}
      add_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨max i j, fun γ g x =>
        congrArg₂ (· + ·) (up (le_max_left i j) a γ g x) (up (le_max_right i j) b γ g x)⟩
      zero_mem' := ⟨0, fun _ _ _ => rfl⟩
      smul_mem' := fun c _ ⟨i, a⟩ => ⟨i, fun γ g x => congrArg (c * ·) (a γ g x)⟩ }
  have cm : ∀ a b d : A, ∃ j, w813652 (Λ j) a.1 ∧ w813652 (Λ j) b.1 ∧ w813652 (Λ j) d.1 := fun ⟨_, i, a⟩ ⟨_, j, b⟩ ⟨_, k, d⟩ =>
    ⟨i + j + k, up (by omega) a, up (by omega) b, up (by omega) d⟩
  have w072462 : ∀ {j} {a b : A}, w813652 (Λ j) a.1 → w813652 (Λ j) b.1 → w813652 (Λ j) fun x => a.1 x * b.1 x := fun a b γ g x =>
    congrArg₂ (· * ·) (a γ g x) (b γ g x)
  have ms : ∀ a b : A, Measurable fun x => a.1 x * b.1 x := fun a b => (a.1 * b.1).continuous.measurable
  obtain ⟨B, hB⟩ : ∃ B : A → A → ℝ, ∀ a b j, w813652 (Λ j) a.1 → w813652 (Λ j) b.1 → B a b = ⨍ x in F j, a.1 x * b.1 x ∂ν := by
    choose J h1 h2 _ using fun a b => cm a b b
    exact ⟨fun a b => ⨍ x in F (J a b), a.1 x * b.1 x ∂ν, fun a b j u w => (le_total j (J a b)).elim
      (fun l => w464008 (w464246 l) (fd _) (fd _) (t _) (ms a b) (w072462 u w)) fun l =>
        (w464008 (w464246 l) (fd _) (fd _) (t _) (ms a b) (w072462 (h1 a b) (h2 a b))).symm⟩
  have w514042 : ∀ {i j} {α : 𝒢} {f}, (∀ γ ∈ Λ i, α⁻¹ * γ * α ∈ Λ j) → w813652 (Λ j) f → w813652 (Λ i) fun x => f (α⁻¹ * x) := fun {_ _ α _} h i γ g x => by
    simpa [mul_assoc] using i _ (h γ g) (α⁻¹ * x)
  let ρ : Δ →* A →ₗ[ℝ] A :=
    { toFun := fun α =>
        { toFun := fun a => ⟨a.1.compContinuous ⟨fun x => α.1⁻¹ * x, continuous_const_mul _⟩,
            a.2.elim fun j i => ((hΛ j).2 α α.2).imp fun _ h => w514042 h i⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by ext; simp
      map_mul' := fun α β => LinearMap.ext fun a => Subtype.ext (BoundedContinuousFunction.ext fun x =>
        congrArg a.1 (show (α * β).1⁻¹ * x = β.1⁻¹ * (α.1⁻¹ * x) by simp [mul_assoc])) }
  have hρ : ∀ α a x, (ρ α a).1 x = a.1 (α.1⁻¹ * x) := fun _ _ _ => rfl
  have nn : ∀ a b : A, (∀ x, 0 ≤ a.1 x * b.1 x) → 0 ≤ B a b := fun a b h => (cm a b b).elim fun j i => by
    rw [hB a b j i.1 i.2.1, setAverage_eq]
    exact smul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg h)
  obtain ⟨R, ι, w807418, hι, hπ⟩ : ∃ (R : v208099 Δ) (ι : A →ₗ[ℝ] R.H), DenseRange ι ∧ (∀ a b, ⟪ι a, ι b⟫ = B a b) ∧
      ∀ g a, R.π g (ι a) = ι (ρ g a) := by
    refine w373326 B (fun a b => ?_) (fun a => nn a a fun _ => mul_self_nonneg _) (fun a b d => ?_) (fun a b r => ?_) ρ fun α a b => ?_
    · obtain ⟨j, u, w, -⟩ := cm a b b
      simp only [hB a b j u w, hB b a j w u, mul_comm]
    · obtain ⟨j, u, w, z⟩ := cm a b d
      rw [hB a d j u z, hB b d j w z, hB (a + b) d j (fun γ g x => congrArg₂ (· + ·) (u γ g x) (w γ g x)) z, setAverage_eq, setAverage_eq,
        setAverage_eq, ← smul_add]
      exact congrArg _ ((integral_congr_ae (.of_forall fun x => add_mul _ _ _)).trans
        (integral_add ((a.1 * d.1).integrable _) ((b.1 * d.1).integrable _)))
    · obtain ⟨j, u, w, -⟩ := cm a b b
      rw [hB a b j u w, hB (r • a) b j (fun γ g x => congrArg (r * ·) (u γ g x)) w, setAverage_eq, setAverage_eq, mul_smul_comm,
        ← integral_const_mul]
      exact congrArg _ (integral_congr_ae (.of_forall fun x => mul_assoc _ _ _))
    · obtain ⟨j, u, w, -⟩ := cm a b b
      obtain ⟨i, h⟩ := (hΛ j).2 α α.2
      rw [hB a b j u w, hB _ _ i (w514042 h u) (w514042 h w)]
      exact v588094 h (fd j) (fd i) (t i) (ms a b) (w072462 u w)
  have fix : ∀ (a : A) (α : Δ), (∀ x, a.1 (α.1⁻¹ * x) = a.1 x) → R.π α (ι a) = ι a := fun a α h =>
    (hπ α a).trans (congrArg ι (Subtype.ext (BoundedContinuousFunction.ext h)))
  choose K w456038 w475049 w303567 using fun j => v569334 (Λ j) c s
  let k : ℕ → 𝒢 → A := fun j g => ⟨K j g, j, w475049 j g⟩
  let e : A := ⟨1, 0, fun _ _ _ => rfl⟩
  have hK : ∀ j g (a : A), w813652 (Λ j) a.1 → ⟪ι a, ι (k j g)⟫ * ν.real (F j) = ∫ x, a.1 (g * x) * κ x ∂ν := fun j g a i => by
    rw [hι, hB _ _ j i (w475049 j g), setAverage_eq, smul_eq_mul, mul_comm, mul_inv_cancel_left₀ (w575353 j), ← w908866 (fd j) c s a.1.continuous i]
    simp only [k, w303567]
  have ex : ∀ g x, K 0 g x ≠ 0 → ∃ l : Λ 0, κ (g⁻¹ * (l * x)) ≠ 0 := fun g x h => by
    by_contra! z
    exact h (by simp [w303567, z])
  have w292559 : ∀ j, Continuous fun g => ι (k j g) := fun j => by
    have : Continuous fun p : 𝒢 × 𝒢 => ⟪ι (k j p.1), ι (k j p.2)⟫ :=
      ((continuousOn_univ.1 (continuousOn_integral_of_compact_support (μ := ν) (f := fun (p : 𝒢 × 𝒢) x => K j p.1 (p.2 * x) * κ x) s
        ((((w456038 j).comp (f := fun q : (𝒢 × 𝒢) × 𝒢 => (q.1.1, q.1.2 * q.2)) (by fun_prop)).mul (c.comp continuous_snd)).continuousOn)
        fun p x _ h => by rw [image_eq_zero_of_notMem_tsupport h, mul_zero])).div_const (ν.real (F j))).congr fun p =>
          (eq_div_of_mul_eq (w575353 j) (hK j p.2 (k j p.1) (w475049 j p.1))).symm
    refine continuous_iff_continuous_dist.2 ?_
    simp only [dist_eq_norm, norm_eq_sqrt_real_inner, real_inner_sub_sub_self]
    exact (((this.comp (continuous_fst.prodMk continuous_fst)).sub (continuous_const.mul this)).add
      (this.comp (continuous_snd.prodMk continuous_snd))).sqrt
  have w942729 : ∀ {Q : Type} [Fintype Q] (r : Q → Δ) (a : A) x, (∑ q, ρ (r q) a).1 x = ∑ q, a.1 ((r q).1⁻¹ * x) := fun r a x => by
    simp [hρ]
  have cls : ∀ v j, R.v050344 {α | α.1 ∈ Λ j} v → ∀ φ ψ : R.H → ℝ, Continuous φ → Continuous ψ →
      (∀ a : A, w813652 (Λ j) a.1 → φ (ι a) = ψ (ι a)) → φ v = ψ v := fun v j f φ ψ c1 c2 h => by
    refine (isClosed_eq c1 c2).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
    obtain ⟨a, d⟩ := w807418.exists_dist_lt v p
    obtain ⟨i, u⟩ := a.2
    obtain ⟨Q, _, r, q0, w⟩ := w691979 (mt (Subgroup.relIndex_eq_zero_of_le_right (w702372 j)) (hΛ i).1)
    refine ⟨_, h ((Fintype.card Q : ℝ)⁻¹ • ∑ q, ρ ⟨r q, le (w702372 j (r q).2)⟩ a) fun γ g x => congrArg (_ * ·)
      (by rw [w942729, w942729]; exact w _ u γ g x : (∑ q, ρ ⟨r q, le (w702372 j (r q).2)⟩ a).1 (γ * x) = (∑ q, ρ ⟨r q, le (w702372 j (r q).2)⟩ a).1 x),
      Metric.mem_ball'.1 ?_⟩
    rw [map_smul, map_sum, Finset.smul_sum]
    refine (convex_ball v ε).sum_mem (fun _ _ => by positivity) (by simp [q0.ne']) fun q _ => Metric.mem_ball'.2 ?_
    rwa [← hπ, ← f ⟨r q, le (w702372 j (r q).2)⟩ (r q).2, LinearIsometryEquiv.dist_map]
  refine ⟨R, fun g => ι (k 0 g), ι e, w807418.mono ?_, fun α _ => fix e α fun _ => rfl, ?_, fun g => ⟨fun α m => fix _ α (w475049 0 g _ (inv_mem m)),
    ?_, fun h => ?_, fun g' => ⟨fun α h => ?_, fun v j f d => ?_⟩⟩⟩
  · rintro _ ⟨a, rfl⟩
    exact a.2.imp fun j i α m => fix a α (i _ (inv_mem m))
  · rw [norm_eq_sqrt_real_inner, hι, hB e e 0 (fun _ _ _ => rfl) fun _ _ _ => rfl, setAverage_eq]
    simp [e, w575353 0]
  · rw [real_inner_comm, hK 0 g e fun _ _ _ => rfl]
    simp [e]
  · rw [← real_inner_self_eq_norm_sq, ← sub_nonneg, ← inner_sub_right, ← map_sub, hι]
    refine nn _ _ fun x => (eq_or_ne (K 0 g x) 0).elim (fun z => (mul_eq_zero_of_left z _).ge) fun z => ?_
    obtain ⟨l, z⟩ := ex g x z
    change 0 ≤ K 0 g x * (1 - K 0 g x)
    rw [w303567, tsum_eq_single l fun l' n => by_contra fun y => n (Subtype.ext (mul_inv_eq_one.1
      (h _ (mul_mem l'.2 (inv_mem l.2)) _ z (by simpa [mul_assoc] using y))))]
    exact mul_nonneg (w416749 _).1 (sub_nonneg.2 (w416749 _).2)
  · obtain ⟨j, u, w, -⟩ := cm (ρ α (k 0 g)) (k 0 g') e
    rw [hπ, hι, hB _ _ j u w] at h
    obtain ⟨y, z⟩ : ∃ y, K 0 g (α.1⁻¹ * y) * K 0 g' y ≠ 0 := by
      by_contra! z
      exact h (by simp only [hρ, k, z, average_zero])
    obtain ⟨l, a⟩ := ex _ _ (left_ne_zero_of_mul z)
    obtain ⟨l', b⟩ := ex _ _ (right_ne_zero_of_mul z)
    exact ⟨_, inv_mem l.2, _, l'.2, _, a, by simpa [mul_assoc] using b⟩
  have w731930 : ∀ (α : Δ) i g, (∀ γ ∈ Λ i, α.1⁻¹ * γ * α ∈ Λ j) → ⟪R.π α v, ι (k i (α * g))⟫ * ν.real (F i) = ⟪v, ι (k j g)⟫ * ν.real (F j) :=
    fun α i g h => cls v j f (fun w => ⟪R.π α w, _⟫ * _) (fun w => ⟪w, _⟫ * _) (by fun_prop) (by fun_prop) fun a u => by
      simp only [hπ, hK i _ (ρ α a) (w514042 h u), hK j g a u, hρ, mul_assoc, inv_mul_cancel_left]
  have co : ∀ g, ⟪v, ι (k j g)⟫ * ν.real (F j) = ⟪v, ι (k j 1)⟫ * ν.real (F j) := fun g =>
    (isClosed_eq ((continuous_const.inner (w292559 j)).mul continuous_const) continuous_const).closure_subset_iff.2 (by
      rintro _ ⟨α, m, rfl⟩
      obtain ⟨i, h⟩ := (hΛ j).2 α α.2
      have a := w731930 α (max i j) 1 fun γ g => h γ (w464246 (le_max_left i j) g)
      have b := w731930 1 (max i j) α fun γ g => by simpa using w464246 (le_max_right i j) g
      rw [show R.π α v = v from m, mul_one] at a
      exact b.symm.trans (by simpa using a)) (d g)
  obtain ⟨Q, _, r, q0, w⟩ := w691979 (hΛ j).1
  have w379032 : ∀ g, Fintype.card Q * ⟪v, ι (k 0 g)⟫ * ν.real (F 0) = ∑ q, ⟪v, ι (k j ((r q).1⁻¹ * g))⟫ * ν.real (F j) := fun g =>
    cls v j f (fun w => _ * ⟪w, _⟫ * _) (fun w => ∑ q, ⟪w, ι (k j ((r q).1⁻¹ * g))⟫ * _) (by fun_prop) (by fun_prop) fun a u => by
      have := hK 0 g (∑ q, ρ ⟨r q, le (r q).2⟩ a) fun γ g x => by rw [w942729, w942729]; exact w _ u γ g x
      rw [map_sum, sum_inner, Finset.sum_congr rfl fun q _ => show _ = ⟪ι a, ι (k 0 g)⟫ by
        rw [← hπ, ← (R.π ⟨r q, le (r q).2⟩).inner_map_map (ι a), fix (k 0 g) _ (w475049 0 g _ (inv_mem (r q).2))]] at this
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w942729, Finset.sum_mul] at this
      simp only [this, hK j _ a u, mul_assoc (_ : 𝒢)]
      exact integral_finset_sum _ fun q _ => Continuous.integrable_of_hasCompactSupport (by fun_prop) s.mul_left
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 q0.ne') (mul_right_cancel₀ (w575353 0) ((w379032 g).trans ((Finset.sum_congr rfl fun q _ =>
    (co _).trans (co _).symm).trans (w379032 g').symm)))

end w581521.w926680.M

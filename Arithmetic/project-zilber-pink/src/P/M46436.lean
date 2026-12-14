import P.M31260

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ}
theorem w949402 (θ : A → κ → ℂ) (c₀ : κ) (a : A) : F.v343061 θ c₀ a = (θ a c₀)⁻¹ • θ a := by
  ext c; simp [F.v343061, div_eq_inv_mul]
theorem w286968 {𝒯 : Finset (Finset κ)} (hm : F.v827334 X θ 𝒯) (hd : F.w174506 θ F.w340002 X) {x : κ → ℂ} {c₀ : κ}
    (h1 : x c₀ = 1) (hT : ∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) (hr : ∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
      Over F.w340002 P → (∀ τ ∈ X, eval (θ τ) P = 0) → eval x P = 0) : ∃ q ∈ X, θ q c₀ ≠ 0 ∧ F.v343061 θ c₀ q = x := by
  obtain ⟨q, hq, s, hs, e⟩ := hm.image x (fun h => by simp [h] at h1) hT fun k P hP h0 => by
    refine Submodule.span_induction (p := fun Q _ => eval x Q = 0) (fun Q h => hr k Q h.1 h.2.1 h.2.2) (map_zero _)
      (fun _ _ _ _ a b => by rw [map_add, a, b, add_zero]) (fun c _ _ a => by rw [smul_eval, a, mul_zero]) (hd k P hP h0)
  have h2 : s * θ q c₀ = 1 := by rw [← h1, e]; rfl
  refine ⟨q, hq, right_ne_zero_of_mul_eq_one h2, ?_⟩
  rw [w949402, e, (eq_inv_of_mul_eq_one_left h2)]
theorem w229980 {σ : Type} (K : Subfield ℂ) (T : Finset σ) : Over K (∏ i ∈ T, MvPolynomial.X i : MvPolynomial σ ℂ) :=
  v109832.2 ⟨∏ i ∈ T, MvPolynomial.X i, by simp⟩
theorem w978083.v164908 {x : ℕ → κ → ℂ} {ξ : κ → ℂ} (h : w978083 K 𝒰 x ξ) {P : MvPolynomial κ ℂ} (hP : Over K P) :
    eval ξ P ≠ 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), eval (x m) P ≠ 0 := by
  rw [Ne, h P hP]; exact Ultrafilter.eventually_not.symm
theorem w385455 {𝒯 : Finset (Finset κ)} (hm : F.v827334 X θ 𝒯) (hd : F.w174506 θ F.w340002 X) (hK : F.w340002 ≤ K) {p : ℕ → A}
    (hp : ∀ m, p m ∈ X) {c₀ : κ} {T : Finset κ} (hT : T ∈ 𝒯)
    (ev : ∀ᶠ m in (𝒰 : Filter ℕ), θ (p m) c₀ ≠ 0 ∧ ∏ i ∈ T, θ (p m) i ≠ 0) {ξ : κ → ℂ}
    (h : w978083 K 𝒰 (fun m => F.v343061 θ c₀ (p m)) ξ) : ∃ q ∈ X, θ q c₀ ≠ 0 ∧ F.v343061 θ c₀ q = ξ := by
  refine w286968 hm hd ?_ ⟨T, hT, ?_⟩ fun k P a b c => (h P fun m => hK (b m)).2 (Eventually.of_forall fun m => ?_)
  · have := (h (MvPolynomial.X c₀ - 1) (v109832.2 ⟨MvPolynomial.X c₀ - 1, by simp⟩)).2
      (ev.mono fun m y => by simp [F.v343061, y.1])
    simpa [sub_eq_zero] using this
  · have := (h.v164908 (w229980 K T)).2 (ev.mono fun m y => by
      simp only [map_prod, eval_X, F.v343061]
      exact Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 y.2 i hi) y.1)
    simpa only [map_prod, eval_X] using this
  · simp only [w949402, w145791 a, c _ (hp m), mul_zero]
theorem w114644 [Fintype κ] {𝒯 : Finset (Finset κ)} (hm : F.v827334 X θ 𝒯) (𝒰 : Ultrafilter ℕ) {p : ℕ → A} (hp : ∀ m, p m ∈ X) :
    ∃ c₀, ∃ T ∈ 𝒯, ∀ᶠ m in (𝒰 : Filter ℕ), θ (p m) c₀ ≠ 0 ∧ ∏ i ∈ T, θ (p m) i ≠ 0 := by
  obtain ⟨c₀, -, h1⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun c m => θ (p m) c ≠ 0)
    Set.finite_univ).1 (Eventually.of_forall fun m => (Function.ne_iff.1 (hm.ne _ (hp m))).imp fun _ h => ⟨trivial, h⟩)
  obtain ⟨T, hT, h2⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun T m => ∏ i ∈ T, θ (p m) i ≠ 0)
    𝒯.finite_toSet).1 (Eventually.of_forall fun m => hm.w344779 _ (hp m))
  exact ⟨c₀, T, hT, h1.and h2⟩
theorem w064024 {κ' : Type} {p : ℕ → A} {q : A} {c₀ : κ} (h : w978083 K 𝒰 (fun m => F.v343061 θ c₀ (p m)) (F.v343061 θ c₀ q))
    (h0 : θ q c₀ ≠ 0) {P : MvPolynomial κ' ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (o : Over K P) (π : κ' → κ)
    {t : κ' → ℂ} (ht : ∀ i, t i ∈ K) : eval (fun i => θ q (π i) * t i) P = 0 ↔
      ∀ᶠ m in (𝒰 : Filter ℕ), eval (fun i => θ (p m) (π i) * t i) P = 0 := by
  have e : ∀ a, θ a c₀ ≠ 0 → (eval (fun i => F.v343061 θ c₀ a (π i) * t i) P = 0 ↔ eval (fun i => θ a (π i) * t i) P = 0) :=
    fun a ha => by
      have : (fun i => F.v343061 θ c₀ a (π i) * t i) = (θ a c₀)⁻¹ • fun i => θ a (π i) * t i := by
        ext i; simp only [F.v343061, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, w145791 hP, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero ha))]
  have ev : ∀ᶠ m in (𝒰 : Filter ℕ), θ (p m) c₀ ≠ 0 :=
    ((h.v164908 (w701656 K c₀)).1 (by simp [F.v343061, h0])).mono fun m y z => by simp [F.v343061, z] at y
  have := h.v011456 (fun i => MvPolynomial.X (π i) * C (t i)) (fun i => (w701656 K _).mul (w172925 (ht i))) P o
  simp only [map_mul, eval_X, eval_C] at this
  rw [← e q h0, this]
  exact eventually_congr (ev.mono fun m y => e _ y)
theorem w466859 {𝓕 : Set (A → ℂ)} (hN : F.w937705 X 𝓕) {T : Set (A → ℂ)} (hT : T ⊆ 𝓕) :
    ∃ s ⊆ T, s.Finite ∧ ∀ τ ∈ X, (∀ f ∈ s, f τ = 0) → ∀ f ∈ T, f τ = 0 := by
  obtain ⟨Y, ⟨s, hs, hf, rfl⟩, hm⟩ := hN.wf {Y | ∃ s ⊆ T, s.Finite ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, Set.empty_subset _, Set.finite_empty, rfl⟩ (by rintro _ ⟨s, hs, -, rfl⟩; exact ⟨s, hs.trans hT, rfl⟩)
  refine ⟨s, hs, hf, fun τ h h' f hf' => ?_⟩
  have := hm (y := {τ ∈ X | ∀ f' ∈ insert f s, f' τ = 0}) ⟨_, Set.insert_subset hf' hs, hf.insert f, rfl⟩
    fun τ h => ⟨h.1, fun f' h' => h.2 f' (Or.inr h')⟩
  exact (this ⟨h, h'⟩).2 f (Or.inl rfl)
end

theorem w697751 (G : w486896) (k : w582045) (b : w920562) : w780877 := by
  intro g r M c 𝒯 hg K 𝒰 p hK hQ hp
  obtain ⟨⟨w942810, hm⟩, hd⟩ := b.w409611 g r M c 𝒯 hg
  refine ⟨fun p' hp' => ?_, fun 𝔲 D => ⟨fun q hq c₀ h0 h => ⟨hq, fun f hf => ?_⟩, fun q h => ⟨?_, fun q' h' => h.w175212 h'⟩⟩⟩
  · obtain ⟨c₀, T, hT, ev⟩ := w114644 hm 𝒰 hp
    obtain ⟨w870404, T', hT', w521630⟩ := w114644 hm 𝒰 hp'
    obtain ⟨ξ, hξ⟩ := (k.w377134 _ K 𝒰 (fun m => Sum.elim (F.v343061 (co M) c₀ (p m)) (F.v343061 (co M) w870404 (p' m))) hK).1
    obtain ⟨q, a1, a2, a3⟩ := w385455 hm hd hQ hp hT ev (hξ.comp Sum.inl)
    obtain ⟨q', w747348, w583709, w462446⟩ := w385455 hm hd hQ hp' hT' w521630 (hξ.comp Sum.inr)
    refine ⟨q, a1, q', w747348, c₀, w870404, a2, w583709, ?_⟩
    rw [a3, w462446]
    convert hξ using 1
    ext (_ | _) <;> rfl
  · obtain ⟨e, P, h1, h2, rfl⟩ := ((b.w946606 g r M c 𝒯 hg 𝔲 D).2.1 K).1 hf
    simpa using w064024 h h0 h1 h2 id (t := fun _ => 1) fun _ => K.one_mem
  · obtain ⟨s, s1, s2, w624511⟩ := w466859 (D.w318652 G) (T := {f ∈ F.w704162 D.θ K | f q = 0})
      fun f hf => w951817 _ (Set.subset_univ _) hf.1
    exact ((eventually_all_finite s2).2 fun f hf => (h.2 f (s1 hf).1).1 (s1 hf).2).mono fun m y =>
      ⟨hp m, fun f hf h0 => w624511 _ (hp m) y f ⟨hf, h0⟩⟩

theorem w881357 (s : Finset ℂ) : ∃ (n : ℕ) (κ : Fin n → ℂ) (K : Subfield ℂ), AlgebraicIndependent ℚ κ ∧
    IsAlgClosed K ∧ Countable K ∧ (∀ j, κ j ∈ K) ∧ (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) ∧
    (s : Set ℂ) ⊆ K := by
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid ℚ ℂ).exists_isBasis (s : Set ℂ) (Set.subset_univ _)
  obtain ⟨h1, h2, h3⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hI
  have := (s.finite_toSet.subset h2).fintype
  let e := (Fintype.equivFin I).symm
  have hr : Set.range (fun j => (e j : ℂ)) = I := by
    rw [show (fun j => (e j : ℂ)) = Subtype.val ∘ e from rfl, Set.range_comp, e.range_eq_univ]; simp
  have hc : Countable (Subfield.closure I) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max I).trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  have hs : ∀ x ∈ Algebra.adjoin ℚ I, x ∈ Subfield.closure I := fun x hx =>
    Algebra.adjoin_induction (fun x h => Subfield.subset_closure h) (fun q => SubfieldClass.ratCast_mem _ q)
      (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) hx
  refine ⟨_, fun j => e j, (algebraicClosure (Subfield.closure I) ℂ).toSubfield, h1.comp e e.injective,
    (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed,
    ((Algebraic.countable (Subfield.closure I) ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype,
    fun j => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨_, Subfield.subset_closure (e j).2⟩ : Subfield.closure I)),
    fun t ht => by rw [hr]; exact mem_algebraicClosure_iff.1 ht, fun t ht => mem_algebraicClosure_iff.2 ?_⟩
  obtain ⟨P, hP, h⟩ := h3 t ht
  let f : Algebra.adjoin ℚ I →+* Subfield.closure I := (Algebra.adjoin ℚ I).val.toRingHom.codRestrict _ fun x => hs x x.2
  have hf : Function.Injective f := fun a b e => Subtype.ext (congrArg Subtype.val e :)
  exact ⟨P.map f, (Polynomial.map_ne_zero_iff hf).2 hP, by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact h⟩

theorem w894360 (G : w486896) (l : w326116) (b : w920562) (w916033 : w780877) (em : w303248) : w160539 := by
  intro cls st w803227 g
  refine w143928.mono (w143928.v873474 (b.w043067 g) (w143928.v873474 (b.w866508 g) (w143928.v873474 (b.w817102 g) (w143928.v873474 (em g) (w803227 g))))) ?_
  rintro M hM ⟨⟨c, 𝒯, hg⟩, mu, al, em, core⟩ r 𝔲 D V hV hc
  by_contra hinf
  have hs : D.Spec := (al r 𝔲 D).1
  obtain ⟨s, w533624⟩ := ((G.f.w177008 _ _ (w982834 g r) D.θ).1 V hV.1).1
  obtain ⟨n, κ, K, w456038, w475049, w303567, w824431, w353047, w629055⟩ := w881357 s
  have w246706 : F.v556251 (w982834 g r) (F.w704162 D.θ K) V := w467120 (Subfield.closure_le.2 w629055) w533624
  have VX : V ⊆ w982834 g r := by obtain ⟨T, -, rfl⟩ := w246706; exact fun _ h => h.1
  have w260135 := G.f.w508321 _ _ _ D.θ D.𝒯 D.model
  have w914363 := b.w946606 g r M c 𝒯 hg
  have sub : ∀ T ∈ w982834 g r, F.w989219 (w982834 g r) D.w357546 (D.v807956 K T) := fun T hT => (w260135.2 (w914363 𝔲 D).1 K w475049 T hT).1
  let W := Set.Infinite.natEmbedding _ hinf
  have opt : ∀ m, ∀ T ∈ V, (W m).1 ⊆ D.v807956 K T → D.w342001 (D.v807956 K T) ≤ D.w342001 (W m).1 → (W m).1 = D.v807956 K T :=
    fun m T hT h1 h2 => by
      by_contra w713276
      exact absurd ((W m).2.2.2 _ (sub T (VX hT)) (h1.ssubset_of_ne w713276) (w540491 w246706 hT)) (not_lt.2 h2)
  choose p p1 p2 using fun m => w260135.1 (W m).1 K (W m).2.1 (Set.countable_coe_iff.1 w303567)
  have w119351 : ∀ m, p m ∈ V := fun m => (W m).2.2.1 (p1 m)
  have hp : ∀ m, p m ∈ w982834 g r := fun m => VX (w119351 m)
  have w638097 : ∀ m, (W m).1 = D.v807956 K (p m) := fun m => opt m _ (w119351 m) (p2 m) (by
    have e1 : D.w342001 (W m).1 = D.w293545 (D.v657442 (p m)) - D.w293545 (W m).1 :=
      ((G.f.w913482 _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs).2.1 K w475049 _ (hp m)).2 _ (p1 m) (p2 m)
    have e2 : D.w293545 (W m).1 ≤ D.w293545 (D.v807956 K (p m)) := D.w522308 G (p2 m)
    rw [e1, v974137.w523262 G hs K (hp m)]
    omega)
  have pl := w916033 g r M c 𝒯 hg K (hyperfilter ℕ) p w303567 (w374978 K) hp
  obtain ⟨q₀, hq₀, w860634, -, c₀, w268302, n0, -, w933947⟩ := pl.1 p hp
  have w763453 : w978083 K (hyperfilter ℕ) (fun m => F.v343061 (co M) c₀ (p m)) (F.v343061 (co M) c₀ q₀) := w933947.comp Sum.inl
  have w172903 := ((pl.2 𝔲 D).1 q₀ hq₀ c₀ n0 w763453).v509008 w246706 (Eventually.of_forall w119351)
  let φ : w599178 r ℚ →ₗ[ℚ] w599178 (r + n) ℚ :=
    { toFun := fun S => (v597811 r n)ᵀ * S * v597811 r n
      map_add' := fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by simp }
  have hu : ∀ S', S' ∈ 𝔲.map φ ↔ ∃ S ∈ 𝔲, S' = (v597811 r n)ᵀ * S * v597811 r n := fun S' =>
    ⟨fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩, fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩⟩
  obtain ⟨𝔮, T₀, a1, a2, a3, w560602⟩ := (st _ _ _ _ _ hc D.symm).2.2.2 n _ hu
  obtain ⟨D'⟩ := mu (r + n) _ (w986300 l a2 a1.2.1)
  obtain ⟨γ, hγ, w564880⟩ := w560602 q₀ ⟨w172903, hq₀⟩
  have hq := w893910 G l (w822929 l hγ) hq₀
  obtain ⟨t, t0, w368920⟩ := (((b.w860498 g r M c 𝒯 hg).mem γ).1 hγ).2 q₀ hq₀
  generalize v089970 γ.1 q₀ = q at w564880 hq w368920
  have n1 : co M q c₀ ≠ 0 := by rw [w368920]; exact mul_ne_zero t0 n0
  have w485201 : F.v343061 (co M) c₀ q₀ = F.v343061 (co M) c₀ q := by
    ext i; simp only [F.v343061, w368920, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ t0]
  rw [w485201] at w763453
  have lim := (pl.2 𝔲 D).1 q hq c₀ n1 w763453
  have hw : ∀ (k : ℕ) j, ∃ w, ex (w / 2) = κ j + k := fun k j => by
    have h0 : κ j + k ≠ 0 := fun h => w456038.transcendental j (by
      rw [eq_neg_of_add_eq_zero_left h]; exact (isAlgebraic_nat k).neg)
    refine ⟨Complex.log (κ j + k) / (Real.pi * I), ?_⟩
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [ex, ← Complex.exp_log h0, Complex.exp_log h0]
    convert Complex.exp_log h0 using 2
    field_simp
  choose w hw using hw
  obtain ⟨e1, e2⟩ := em r 𝔲 D n _ D' κ hu w456038 K w w475049 w824431 w353047 hw
  obtain ⟨k, hk⟩ := (e2 q hq).2
  obtain ⟨π, τ, w786875, w059865⟩ := e1 k
  have lim' : D'.w977758 F.w340002 (hyperfilter ℕ) (fun m => v602423 (p m) (w k)) (v602423 q (w k)) := ⟨(w059865 q hq).1, fun f hf => by
    obtain ⟨e, P, h1, h2, rfl⟩ := ((b.w946606 g (r + n) M c 𝒯 hg _ D').2.1 F.w340002).1 hf
    have x := w064024 w763453 n1 h1 (fun m => w374978 K (h2 m)) π w786875
    simp only [funext (w059865 q hq).2, fun m => funext (w059865 _ (hp m)).2]
    exact x⟩
  have cS := v974137.w880715 G (al _ _ D').1 (⟨𝔮, T₀, a1, a2, rfl⟩ : D'.w060384 _)
  have key := core _ _ D' _ _ _ (fun m => (w059865 _ (hp m)).1) lim'
    ((st _ _ _ _ _ a3 D'.symm).1 _ (w540491 cS (w884074 _ (a1.w784722.2 (w564880 _)))))
  have w726233 : ∀ T ∈ w982834 g r, D.w293545 (D.v807956 K T) = v857391 K (D.θ T) := fun T hT => (((w914363 𝔲 D).2.1 K).2.2 T hT).2.2.1 w475049
  have fin : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (W m).1 = D.v807956 K q := by
    filter_upwards [key, ((pl.2 𝔲 D).2 q lim).1] with m x y
    refine opt m q (lim.v509008 w246706 (Eventually.of_forall w119351)) (by rw [w638097]; exact w540491 (w434812 _ _ _ _) y) ?_
    rw [w776256 G l (al _ _ D') (w059865 q hq).1, w776256 G l (al _ _ D') (w059865 _ (hp m)).1] at x
    obtain ⟨w223984, -⟩ := (e2 q hq).1 k
    obtain ⟨y2, w501625⟩ := (e2 _ (hp m)).1 k
    have w822701 := v974137.w090634 l (al r 𝔲 D) hq
    have w372155 := v974137.w090634 l (al r 𝔲 D) (hp m)
    rw [w638097, v974137.w523262 G hs K hq, v974137.w523262 G hs K (hp m), w726233 q hq, w726233 _ (hp m)]
    omega
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m hm m' hm' => ?_) fin
  exact W.injective (Subtype.ext (hm.trans hm'.symm))
end w228282

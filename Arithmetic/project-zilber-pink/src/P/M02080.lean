import P.M96093
import P.M49642

set_option autoImplicit false
noncomputable section
namespace w228282.w139439
open Filter Topology w810138 w810138.w468798 w810138.w527224.I
open w810138.w527224 (w721935 w080832)
open MvPolynomial (eval C X aeval monomial)
variable {G G' : ℕ} {κ d e : Type} [Fintype κ] [Fintype d] [Fintype e]

theorem v294300 (dq : w721935) {A : Type} {Y : Set A} {θ : A → κ → ℂ} {ζ : ℂ} {O : (κ → ℂ) → Prop}
    (im : ∀ x, O x → (∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ Y, eval (θ τ) P = 0) →
      eval x P = 0) → ∃ τ ∈ Y, w478944 (θ τ) x)
    (w391106 : ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ p ∈ Y, ∃ p', F.v089376 Y θ σ p p') (c₀ : κ) :
    ∃ 𝓔 : Finset (MvPolynomial (Option κ) ℤ), (∀ τ ∈ Y, θ τ c₀ ≠ 0 → ∀ f ∈ 𝓔,
      aeval (fun o : Option κ => o.elim ζ (w810138.F.v343061 θ c₀ τ)) f = 0) ∧ ∀ x : κ → ℂ,
      (∀ f ∈ 𝓔, aeval (fun o : Option κ => o.elim ζ x) f = 0) → O x → ∃ τ ∈ Y, θ τ c₀ ≠ 0 ∧ w810138.F.v343061 θ c₀ τ = x := by
  let φ : MvPolynomial (Option κ) ℤ →+* MvPolynomial κ ℂ := (aeval fun o => o.elim (C ζ) X : _ →ₐ[ℤ] _).toRingHom
  have e : ∀ x f, aeval (fun o : Option κ => o.elim ζ x) f = eval x (φ f) := fun x =>
    RingHom.congr_fun (MvPolynomial.ringHom_ext' (f := (aeval fun o : Option κ => o.elim ζ x : _ →ₐ[ℤ] ℂ).toRingHom)
      (g := (eval x).comp φ) (RingHom.ext_int _ _) fun o => by cases o <;> simp [φ])
  obtain ⟨𝓔, hE⟩ := IsNoetherian.noetherian (⨅ τ ∈ {τ ∈ Y | θ τ c₀ ≠ 0}, RingHom.ker ((eval (w810138.F.v343061 θ c₀ τ)).comp φ))
  replace hE : ∀ f, f ∈ Ideal.span (𝓔 : Set _) ↔ ∀ τ ∈ Y, θ τ c₀ ≠ 0 → eval (w810138.F.v343061 θ c₀ τ) (φ f) = 0 := fun f => by
    rw [Ideal.span, hE]; simp
  simp only [e]
  refine ⟨𝓔, fun τ a b f c => (hE f).1 (Ideal.subset_span c) τ a b, fun x hx ho => ?_⟩
  replace hx : ∀ F ∈ φ.range, (∀ τ ∈ Y, θ τ c₀ ≠ 0 → eval (w810138.F.v343061 θ c₀ τ) F = 0) → eval x F = 0 := by
    rintro _ ⟨f, rfl⟩ a
    exact (Ideal.span_le (I := RingHom.ker ((eval x).comp φ))).2 hx ((hE f).2 a)
  have w295574 : ∀ c, X c ∈ φ.range := fun c => ⟨X (some c), by simp [φ]⟩
  have xC : ∀ a ∈ Subring.closure {ζ}, C a ∈ φ.range := (Subring.closure_le (t := φ.range.comap C)).2
    (Set.singleton_subset_iff.2 ⟨X none, by simp [φ]⟩)
  have one : x c₀ - 1 = 0 := by simpa using hx _ (sub_mem (w295574 c₀) (one_mem _)) fun τ _ b => by simp [w810138.F.v343061, b]
  obtain ⟨τ, a, s, -, rfl⟩ := im x ho fun k P h z => by
    refine (Submodule.span_le (p := (RingHom.ker (eval x)).restrictScalars ℂ)).2 ?_
      (dq _ _ Y θ (Subfield.closure {ζ}) (Cardinal.mk_le_aleph0_iff.1
        ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))) (fun σ u =>
          w391106 σ (u ζ (Subfield.subset_closure rfl))) k P h z)
    rintro Q ⟨w087246, w105579, w358612⟩
    have mono : ∀ m, ∃ b ≠ 0, C b ∈ φ.range ∧ C b * monomial m (Q.coeff m) ∈ φ.range := fun m => by
      obtain ⟨u, hu, v, w573381, w⟩ := Subfield.mem_closure_iff.1 (w105579 m)
      obtain rfl | v0 := eq_or_ne v 0
      · exact ⟨1, one_ne_zero, one_mem _, by rw [← w, div_zero, map_zero, mul_zero]; exact zero_mem _⟩
      refine ⟨v, v0, xC v w573381, ?_⟩
      rw [MvPolynomial.monomial_eq, ← mul_assoc, ← map_mul, ← w, mul_div_cancel₀ _ v0]
      exact mul_mem (xC u hu) (prod_mem fun i _ => pow_mem (w295574 i) _)
    obtain ⟨b, w277002, -, w747348⟩ := Finset.sum_induction (s := Q.support) (fun m => monomial m (Q.coeff m))
      (fun F => ∃ b ≠ 0, C b ∈ φ.range ∧ C b * F ∈ φ.range) (fun F G ⟨a, a0, a1, a2⟩ ⟨b, w277002, w747348, w583709⟩ =>
        ⟨a * b, mul_ne_zero a0 w277002, by
          rw [map_mul, mul_add, mul_assoc _ _ G, mul_comm (C a) (C b), mul_assoc]
          exact ⟨mul_mem w747348 a1, add_mem (mul_mem w747348 a2) (mul_mem a1 w583709)⟩⟩)
      ⟨1, one_ne_zero, one_mem _, by rw [mul_zero]; exact zero_mem _⟩ fun m _ => mono m
    rw [← Q.as_sum] at w747348
    have := hx _ w747348 fun τ a _ => by
      rw [map_mul, show w810138.F.v343061 θ c₀ τ = (θ τ c₀)⁻¹ • θ τ from funext fun _ => div_eq_inv_mul _ _, w954241.v565175 w087246,
        w358612 τ a, mul_zero, mul_zero]
    rw [map_mul, MvPolynomial.eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left w277002
  replace one : s * θ τ c₀ = 1 := sub_eq_zero.1 one
  exact ⟨τ, a, right_ne_zero_of_mul_eq_one one, funext fun c => by
    rw [w810138.F.v343061, div_eq_inv_mul, ← eq_inv_of_mul_eq_one_left one]; rfl⟩

structure w055914 (Γ : Subgroup (w467740 G)) (Y : Set (w541248 G)) (θ : w541248 G → κ → ℂ) : Prop where
  op : IsOpen Y
  w464246 : AnalyticOnNhd ℂ θ Y
  ne : ∀ v ∈ Y, θ v ≠ 0
  mv : ∀ γ ∈ Γ, ∀ v ∈ Y, (den γ.1 (sym v)).det ≠ 0 ∧ w177209 γ v ∈ Y ∧ w478944 (θ v) (θ (w177209 γ v))
  sep : ∀ v ∈ Y, ∀ v' ∈ Y, w478944 (θ v) (θ v') → ∃ γ ∈ Γ, v' = w177209 γ v
  w729444 : ∀ v ∈ Y, ∀ (w) (s : ℂ), fderiv ℂ θ v w = s • θ v → w = 0
  pr : ∀ v ∈ Y, ∀ y₀, w478944 (θ v) y₀ → ∃ K ⊆ Y, IsCompact K ∧
    ∀ᶠ y in 𝓝 y₀, ∀ v' ∈ Y, w478944 (θ v') y → ∃ γ ∈ Γ, ∃ v'' ∈ K, v' = w177209 γ v''

def w662836 (Y : Set (w541248 G)) (θ : w541248 G → κ → ℂ) (c₀ : κ) (v : w541248 G) (y : κ → ℂ) : Prop :=
  v ∈ Y ∧ θ v c₀ ≠ 0 ∧ w810138.F.v343061 θ c₀ v = y

variable {Γ : Subgroup (w467740 G)} {Y : Set (w541248 G)} {θ : w541248 G → κ → ℂ} {c₀ : κ}

omit [Fintype κ] in
theorem w662836.eq {v y} (h : w662836 Y θ c₀ v y) : θ v = θ v c₀ • y :=
  funext fun c => h.2.2 ▸ (mul_div_cancel₀ _ h.2.1).symm

theorem w055914.on (U : w055914 Γ Y θ) {v y} (h : v ∈ Y) (e : θ v = θ v c₀ • y) : w662836 Y θ c₀ v y :=
  have : θ v c₀ ≠ 0 := fun h0 => U.ne v h (by rw [e, h0, zero_smul])
  ⟨h, this, funext fun c => (div_eq_iff this).2 ((congrFun e c).trans (mul_comm _ _))⟩

theorem w055914.w660725 (U : w055914 Γ Y θ) {γ v y} (hγ : γ ∈ Γ) (h : v ∈ Y) :
    w662836 Y θ c₀ (w177209 γ v) y ↔ w662836 Y θ c₀ v y := by
  obtain ⟨-, a, s, s0, e⟩ := U.mv γ hγ v h
  have : w810138.F.v343061 θ c₀ (w177209 γ v) = w810138.F.v343061 θ c₀ v := funext fun c => by
    simp only [w810138.F.v343061, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ s0]
  simp [w662836, this, e, a, h, s0]

theorem w055914.w118672 (U : w055914 Γ Y θ) {v v' y} (h : w662836 Y θ c₀ v y) (h' : w662836 Y θ c₀ v' y) :
    ∃ γ ∈ Γ, v' = w177209 γ v := U.sep v h.1 v' h'.1 ⟨_, mul_ne_zero h'.2.1 (inv_ne_zero h.2.1), by
  rw [mul_smul, (inv_smul_eq_iff₀ h.2.1).2 h.eq, ← h'.eq]⟩

theorem w055914.lift (U : w055914 Γ Y θ) (ci : w218678) (w266215 : w490032) {v₀ y₀} (h : w662836 Y θ c₀ v₀ y₀) :
    ∃ ψ : (κ → ℂ) → w541248 G, AnalyticAt ℂ ψ y₀ ∧ (∀ᶠ v in 𝓝 v₀, ψ (w810138.F.v343061 θ c₀ v) = v) ∧
      ∀ᶠ y in 𝓝 y₀, (∃ v, w662836 Y θ c₀ v y) → w662836 Y θ c₀ (ψ y) y := by
  have a0 := analyticAt_pi_iff.1 (U.w464246 v₀ h.1)
  have a1 : AnalyticAt ℂ (w810138.F.v343061 θ c₀) v₀ := analyticAt_pi_iff.2 fun c => (a0 c).fun_div (a0 c₀) h.2.1
  obtain ⟨A, hA⟩ := (fderiv ℂ (w810138.F.v343061 θ c₀) v₀).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun w (hw : fderiv ℂ (w810138.F.v343061 θ c₀) v₀ w = 0) => U.w729444 v₀ h.1 w
      (fderiv ℂ (θ · c₀) v₀ w * (θ v₀ c₀)⁻¹) (by
        rw [(((a0 c₀).differentiableAt.hasFDerivAt.smul a1.differentiableAt.hasFDerivAt
          ).congr_of_eventuallyEq (f₁ := θ) (((a0 c₀).continuousAt.eventually_ne h.2.1).mono fun v w573381 =>
            funext fun c => (mul_div_cancel₀ _ w573381).symm)).fderiv, mul_smul, (inv_smul_eq_iff₀ h.2.1).2 h.eq]
        simp [hw, h.2.2]))
  obtain ⟨ψ, p1, k, -⟩ := ci _ (A.toContinuousLinearMap ∘ w810138.F.v343061 θ c₀) v₀
    ((A.toContinuousLinearMap.analyticAt _).comp a1) (by
      rw [(A.toContinuousLinearMap.hasFDerivAt.comp v₀ a1.differentiableAt.hasFDerivAt).fderiv]
      exact fun a b e => (LinearMap.congr_fun hA a).symm.trans (e.trans (LinearMap.congr_fun hA b)))
  refine ⟨ψ ∘ A.toContinuousLinearMap, h.2.2 ▸ p1.comp_of_eq (A.toContinuousLinearMap.analyticAt _) rfl, k, ?_⟩
  obtain ⟨K, K1, K2, w513889⟩ := U.pr v₀ h.1 y₀ ⟨_, inv_ne_zero h.2.1, ((inv_smul_eq_iff₀ h.2.1).2 h.eq).symm⟩
  have := K2.eventually_forall_of_forall_eventually (x₀ := y₀) (P := fun y v => w662836 Y θ c₀ v y →
      w662836 Y θ c₀ (ψ (A.toContinuousLinearMap y)) y) fun v w573381 => by
    by_cases h0 : θ v = θ v c₀ • y₀
    · obtain ⟨γ, hγ, rfl⟩ := U.w118672 (U.on (K1 w573381) h0) h
      filter_upwards [continuousAt_snd.eventually (((w266215 G v).2 γ (U.mv γ hγ v
        (K1 w573381)).1).1.continuousAt.eventually k)] with z hz o
      replace o := (U.w660725 hγ o.1).2 o
      rw [Function.comp_apply, o.2.2] at hz
      exact hz.symm ▸ o
    · have c := (U.w464246 v (K1 w573381)).continuousAt.comp_of_eq (continuousAt_snd (p := (y₀, v))) rfl
      exact ((c.ne_iff_eventually_ne ((continuousAt_pi.1 c c₀).smul continuousAt_fst)).1 h0).mono
        fun z h1 o => (h1 o.eq).elim
  filter_upwards [w513889, this] with y w223984 y2
  rintro ⟨v, o⟩
  obtain ⟨γ, hγ, v', m, rfl⟩ := w223984 v o.1 ⟨_, inv_ne_zero o.2.1, ((inv_smul_eq_iff₀ o.2.1).2 o.eq).symm⟩
  exact y2 _ m ((U.w660725 hγ (K1 m)).1 o)

def w649985 (Y : Set (w541248 G)) (θ : w541248 G → κ → ℂ) (c₀ : κ) (ι : (Bool → w541248 G) → w541248 G') (h : MvPolynomial d ℂ)
    (𝒞 : Set ((d → ℂ) × (e → ℂ))) (u : Bool → κ → e) : Set (w052118 G' d e) :=
  {p | eval p.1 h ≠ 0 ∧ (p.1, p.2.2) ∈ 𝒞 ∧ ∃ v, p.2.1 = ι v ∧ ∀ j, w662836 Y θ c₀ (v j) (p.2.2 ∘ u j)}

theorem v738330 (U : w055914 Γ Y θ) (c0 : w468798.v458626) (ci : w218678) (w266215 : w490032) {Q : w273579 d e} {𝒞} (b : w328365 Q 𝒞)
    {h : MvPolynomial d ℂ} {a : ℕ} (hh : Q.h = h ^ (a + 1)) {ι : (Bool → w541248 G) → w541248 G'}
    {π : w541248 G' → Bool → w541248 G} (w674330 : ∀ v, AnalyticAt ℂ ι v) (w399631 : Continuous π) (w514551 : ∀ v, π (ι v) = v)
    (φ : (Bool → Γ) →* w467740 G') (hφ : ∀ γ v, (∀ j, v j ∈ Y) → (den (φ γ).1 (sym (ι v))).det ≠ 0 ∧
      w177209 (φ γ) (ι v) = ι fun j => w177209 (γ j) (v j)) {u : Bool → κ → e}
    (hx : ∀ p ∈ 𝒞, eval p.1 h ≠ 0 → ∀ j, ∃ v, w662836 Y θ c₀ v (p.2 ∘ u j)) :
    w925139 h (w649985 Y θ c₀ ι h 𝒞 u) φ.range ∧ ∀ p ∈ w649985 Y θ c₀ ι h 𝒞 u, ∀ q ∈ w649985 Y θ c₀ ι h 𝒞 u,
      q.2.2 = p.2.2 → ∃ γ ∈ φ.range, q.2 = w468274 γ p.2 := by
  have h1 : ∀ {w}, eval w h ≠ 0 → eval w Q.h ≠ 0 := fun h0 => by
    rw [hh, map_pow]; exact pow_ne_zero _ h0
  have tr : ∀ p ∈ w649985 Y θ c₀ ι h 𝒞 u, ∀ q ∈ w649985 Y θ c₀ ι h 𝒞 u, q.2.2 = p.2.2 →
      ∃ γ ∈ φ.range, q.2 = w468274 γ p.2 := by
    rintro p ⟨-, -, v, e1, o⟩ q ⟨-, -, v', e2, o'⟩ e
    choose γ g1 g2 using fun j => U.w118672 (o j) (e ▸ o' j)
    exact ⟨_, ⟨fun j => ⟨γ j, g1 j⟩, rfl⟩, Prod.ext (by
      rw [w468274, e1, (hφ _ v fun j => (o j).1).2, e2, funext g2]) e⟩
  refine ⟨⟨fun h0 => Q.ne (by simp [hh, h0]), ?_, ?_, fun w₀ h0 => ?_, ?_⟩, tr⟩
  · rintro p ⟨a, -, v, e, o⟩
    exact ⟨a, by rintro _ ⟨γ, rfl⟩; exact e ▸ (hφ γ v fun j => (o j).1).1⟩
  · rintro _ ⟨γ, rfl⟩ p ⟨a, b, v, e, o⟩
    exact ⟨a, b, _, (congrArg (w177209 _) e).trans (hφ γ v fun j => (o j).1).2,
      fun j => (U.w660725 (γ j).2 (o j).1).2 (o j)⟩
  · obtain ⟨F, -, hF⟩ := w312980 Q (fun k => Finset.le_sup (f := fun k => (Q.P k).natDegree)
      (Finset.mem_univ k)) w₀
    have fin : {s | (w₀, s) ∈ 𝒞}.Finite := F.finite_toSet.subset fun s h => hF (h1 h0) s (b.root _ h)
    have : ∀ s, (w₀, s) ∈ 𝒞 → ∃ σ : (d → ℂ) → v996760 G' e, (∀ᶠ w in 𝓝 w₀, AnalyticAt ℂ σ w ∧
        (w, σ w) ∈ w649985 Y θ c₀ ι h 𝒞 u) ∧ ∀ᶠ q in 𝓝 (w₀, s), q ∈ 𝒞 → q.2 = (σ q.1).2 := fun s hs => by
      obtain ⟨y, w223984, y2, w501625⟩ := b.v248312 c0 hs (h1 h0)
      choose v o using hx _ hs h0
      choose ψ p1 _ p2 using fun j => U.lift ci w266215 (o j)
      obtain rfl : s = y w₀ := y2.self_of_nhds hs
      have x1 : ∀ j, AnalyticAt ℂ (fun w => y w ∘ u j) w₀ := fun j =>
        analyticAt_pi_iff.2 fun c => analyticAt_pi_iff.1 w223984 _
      refine ⟨fun w => (ι fun j => ψ j (y w ∘ u j), y w), ?_, y2⟩
      filter_upwards [(((w674330 _).comp (f := fun w j => ψ j (y w ∘ u j)) (analyticAt_pi_iff.2 fun j =>
        (p1 j).comp_of_eq (x1 j) rfl)).prod w223984).eventually_analyticAt,
        (MvPolynomial.continuous_eval h).continuousAt.eventually_ne h0, w501625,
        eventually_all.2 fun j => (x1 j).continuousAt.eventually (p2 j)] with w a1 a2 a3 w560602
      exact ⟨a1, a2, a3, _, rfl, fun j => w560602 j (hx _ a3 a2 j)⟩
    choose! σ s1 s2 using this
    obtain ⟨K, K1, K2⟩ := b.w236842 w₀
    obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 ((fin.eventually_all.2 s1).and (K2.and
      (K1.eventually_forall_of_forall_eventually (P := fun w t => (w, t) ∈ 𝒞 →
        ∃ s, (w₀, s) ∈ 𝒞 ∧ t = (σ s w).2) fun s _ => by
        by_cases hs : (w₀, s) ∈ 𝒞
        · exact (s2 s hs).mono fun q h1 h2 => ⟨s, hs, h1 h2⟩
        · exact mem_of_superset (b.cl.isOpen_compl.mem_nhds hs) fun q h1 h2 => (h1 h2).elim)))
    refine ⟨r, hr, _, fin.image σ, Set.forall_mem_image.2 fun s hs => ⟨fun w hw => ((H w hw).1 s hs).1,
      fun w hw => ((H w hw).1 s hs).2⟩, fun p hp hw => ?_⟩
    obtain ⟨a1, a2, a3⟩ := H _ hw
    obtain ⟨s, w560602, w531508⟩ := a3 _ (a2 _ hp.2.1) hp.2.1
    exact (tr _ (a1 s w560602).2 p hp w531508).imp fun γ h => ⟨h.1, _, ⟨s, w560602, rfl⟩, h.2⟩
  · rintro p ⟨a, -, v, e1, o⟩
    obtain ⟨W, w247127, w187560⟩ := b.inj c0 (p.1, p.2.2) (h1 a)
    choose ψ _ p1 _ using fun j => U.lift ci w266215 (o j)
    refine ⟨_, (((by fun_prop : Continuous fun q : w052118 G' d e => (q.1, q.2.2)).tendsto p).eventually w247127).and
      (eventually_all.2 fun j => ((by fun_prop : Continuous fun q : w052118 G' d e => π q.2.1 j).tendsto' p _
        (by rw [e1, w514551])).eventually (p1 j)), ?_⟩
    rintro q ⟨⟨-, w747348, x, e2, w802905⟩, w583709, w462446⟩ q' ⟨⟨-, c1, x', w694113, w538570⟩, c2, w915672⟩ e
    have : q.2.2 = q'.2.2 := (Prod.ext_iff.1 (w187560 ⟨w583709, w747348⟩ ⟨c2, c1⟩ e)).2
    simp only [e2, w694113, w514551, (w802905 _).2.2, (w538570 _).2.2, this] at w462446 w915672
    exact Prod.ext e (Prod.ext (by rw [e2, w694113, ← funext w462446, ← funext w915672]) this)

theorem v036057 (c2 : w468798.w817818) (w266215 : w490032) {h : MvPolynomial d ℂ} {S : Set (w052118 G d e)} (c : w925139 h S Γ)
    (tr : ∀ p ∈ S, ∀ q ∈ S, q.2.2 = p.2.2 → ∃ γ ∈ Γ, q.2 = w468274 γ p.2) {R : Type} [Monoid R] [Fintype R]
    (f : w467740 G →* R) {N : ℕ} (hF : ∀ w, ∃ F : Finset (e → ℂ), F.card ≤ N ∧ ∀ q, (w, q) ∈ S → q.2 ∈ F) {p}
    (hp : p ∈ S) : ∃ Γ₁ ≤ Γ ⊓ f.ker, w925139 h (connectedComponentIn S p) Γ₁ ∧
      w080832 (N * Fintype.card R : ℕ) (connectedComponentIn S p) Γ₁ := by
  classical
  have k : ∀ q ∈ S, ∀ a ∈ Γ, ∀ b ∈ Γ, f a = f b → ∃ γ ∈ Γ ⊓ f.ker, w468274 a q.2 = w468274 γ (w468274 b q.2) :=
    fun q hq a ha b hb e => ⟨a * b⁻¹, Subgroup.mem_inf.2 ⟨Γ.mul_mem ha (Γ.inv_mem hb), by
      rw [MonoidHom.mem_ker, map_mul, e, ← map_mul, mul_inv_cancel, map_one]⟩, Prod.ext
      ((congrArg (w177209 · q.2.1) (inv_mul_cancel_right a b)).symm.trans
        (((w266215 G _).2 b ((c.mem q hq).2 b hb)).2.2.2 _).2) rfl⟩
  choose! t t1 t2 using fun a (h : a ∈ f '' Γ) => h
  obtain ⟨Γ₁, g1, g2, w731638⟩ := v034729 c2 w266215 (Γ := Γ ⊓ f.ker) ⟨c.ne, fun q hq => ⟨(c.mem q hq).1, fun γ hγ =>
    (c.mem q hq).2 γ hγ.1⟩, fun γ hγ => c.w050415 γ hγ.1, fun w hw => by
      obtain ⟨r, hr, 𝓑, w747348, w583709, w462446⟩ := c.loc w hw
      refine ⟨r, hr, _, (f '' Γ).toFinite.image2 (fun a σ w => w468274 (t a) (σ w)) w747348,
        Set.forall_mem_image2.2 fun a ha σ hσ => ⟨fun x hx => ((((w266215 G _).2 _ ((c.mem _ ((w583709 σ hσ).2 x hx)).2 _
          (t1 a ha))).1.comp_of_eq (analyticAt_fst.comp ((w583709 σ hσ).1 x hx)) rfl).prod
          (analyticAt_snd.comp ((w583709 σ hσ).1 x hx))), fun x hx => c.w050415 _ (t1 a ha) _ ((w583709 σ hσ).2 x hx)⟩,
        fun q hq hx => ?_⟩
      obtain ⟨γ, hγ, σ, hσ, e⟩ := w462446 q hq hx
      exact (k _ ((w583709 σ hσ).2 _ hx) γ hγ _ (t1 _ ⟨γ, hγ, rfl⟩) (t2 _ ⟨γ, hγ, rfl⟩).symm).imp fun δ h =>
        ⟨h.1, _, ⟨_, ⟨γ, hγ, rfl⟩, σ, hσ, rfl⟩, e.trans h.2⟩, c.inj⟩ hp
  refine ⟨Γ₁, g1, g2, fun w => ?_⟩
  obtain ⟨F, f1, f2⟩ := hF w
  have sub := connectedComponentIn_subset S p
  generalize connectedComponentIn S p = 𝒞 at sub w731638
  choose! o f670928 using fun s (h : ∃ v, (w, v, s) ∈ S) => h
  choose! δ d1 d2 using fun q (hq : (w, q) ∈ S) => tr _ (f670928 q.2 ⟨q.1, hq⟩) _ hq rfl
  choose! x x1 w838305 using fun l (h : ∃ q, (w, q) ∈ 𝒞 ∧ (q.2, f (δ q)) = l) => h
  refine ⟨((F ×ˢ Finset.univ).filter fun l => ∃ q, (w, q) ∈ 𝒞 ∧ (q.2, f (δ q)) = l).image x, Nat.cast_le.2
    (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ((Finset.card_product _ _).trans_le
      (Nat.mul_le_mul_right _ f1)))), Finset.forall_mem_image.2 fun l hl => x1 l (Finset.mem_filter.1 hl).2,
    fun q hq => ?_⟩
  have m := x1 _ ⟨q, hq, rfl⟩
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (w838305 _ ⟨q, hq, rfl⟩)
  obtain ⟨γ, hγ, e⟩ := k _ (f670928 q.2 ⟨q.1, sub hq⟩) _ (d1 _ (sub m)) _ (d1 q (sub hq)) e2
  have w694113 := d2 _ (sub m)
  rw [show (x (q.2, f (δ q))).2 = q.2 from e1, e, ← d2 q (sub hq)] at w694113
  exact ⟨γ, w731638 γ hγ _ hq (w694113 ▸ m), Finset.mem_image.2 ⟨_, Finset.mem_filter.2
    ⟨Finset.mk_mem_product (f2 q (sub hq)) (Finset.mem_univ _), q, hq, rfl⟩, w694113⟩⟩

end w228282.w139439

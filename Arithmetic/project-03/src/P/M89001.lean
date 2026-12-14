import P.M80819
import P.M39913

noncomputable section
namespace w439130.w611278.v651840
open MvPolynomial TensorProduct Algebra Algebra.TensorProduct IsLocalRing

theorem w330054 {P B T : Type} [CommRing P] [CommRing B] [CommRing T] [IsLocalRing T] [IsNoetherianRing T]
    {g : P →+* B} (hg : g.Etale) (u v : B →+* T) (e : u.comp g = v.comp g) (h : ∀ x, u x - v x ∈
        maximalIdeal T) (b : B) :
    u b = v b := by
  algebraize [g, v.comp g]
  exact DFunLike.congr_fun (FormallyUnramified.ext_of_iInf (R := P) _ (Ideal.iInf_pow_eq_bot_of_isLocalRing _
    (maximalIdeal.isMaximal T).ne_top) (g₁ := ⟨u, DFunLike.congr_fun e⟩) (g₂ := ⟨v, fun _ => rfl⟩)
    fun x => Ideal.Quotient.eq.2 (h x)) b

variable (O : Type) {B : Type} [CommRing O] [IsDedekindDomain O] [CommRing B] [IsDomain B] [Algebra O B]
  [IsStandardSmooth O B]

theorem w616040 (q : Ideal B) [hq : q.IsPrime] [(q.under O).IsMaximal] : ∃ (T : Type) (_ : CommRing T)
    (_ : IsDomain T) (_ : IsLocalRing T) (_ : IsNoetherianRing T) (n : ℕ) (f : MvPolynomial (Fin n) B →+*
        T) (j : B →+* T),
    f.Flat ∧ (idealOfVars _ B).map f ≠ ⊤ ∧ (∀ b, f (C b) - j b ∈ (idealOfVars _ B).map f) ∧
    (∀ b, f (C b) ∈ maximalIdeal T ↔ b ∈ q) ∧ Function.Injective j ∧ (∀ o, j (algebraMap O B o) = f (C
        (algebraMap O B o))) ∧
    ∀ (η : Ideal B) [η.IsPrime] [η.LiesOver (q.under O)], η ≤ q → ∀ s, j s ∈ q.map (f.comp C) → s ∈ η := by
  obtain ⟨n, g', c, hg⟩ := ((RingHom.isStandardSmooth_algebraMap (R := O) (S := B)).2 ‹_›).exists_etale_mvPolynomial
  let g : MvPolynomial (Fin n) O →ₐ[O] B := ⟨g', DFunLike.congr_fun c⟩
  have fl : g'.Flat := by algebraize [g']; exact inferInstanceAs (Module.Flat _ B)
  let Q := q.comap (lmul' (S := B) O)
  let T := Localization.AtPrime Q
  have := IsStandardSmooth.trans O B (B ⊗[O] B)
  have := w126859 O Q
  have := FiniteType.isNoetherianRing O (B ⊗[O] B)
  let τ : MvPolynomial (Fin n) B ≃ₐ[B] MvPolynomial (Fin n) B := .ofAlgHom (aeval fun i => X i - C (g (X i)))
    (aeval fun i => X i + C (g (X i))) (by ext1; simp) (by ext1; simp)
  let l := IsScalarTower.toAlgHom O (B ⊗[O] B) T
  let f := (l.toRingHom.comp (map (.id B B) g).toRingHom).comp (τ.trans (algebraTensorAlgEquiv O
      B).symm).toRingEquiv.toRingHom
  have w464974 : ∀ b, f (C b) = l (b ⊗ₜ 1) := fun b => congrArg l
    (((map (.id B B) g).comp (τ.trans (algebraTensorAlgEquiv O B).symm).toAlgHom).commutes b)
  have w539497 : ∀ i, f (X i) = l (1 ⊗ₜ g (X i)) - l (g (X i) ⊗ₜ 1) := fun i => by
    rw [← w464974, eq_sub_iff_add_eq, ← map_add]
    simp [f, τ]
  have w382937 : ∀ c, l c ∈ maximalIdeal T ↔ lmul' O c ∈ q := IsLocalization.AtPrime.to_map_mem_maximal_iff T Q
  have w293545 : ∀ b, l (1 ⊗ₜ b) - l (b ⊗ₜ 1) ∈ maximalIdeal T := fun b => by rw [← map_sub, w382937]; simp
  have le : (idealOfVars _ B).map f ≤ maximalIdeal T := Ideal.map_le_iff_le_comap.2
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => show f (X i) ∈ _ from w539497 i ▸ w293545 _))
  have top := ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top le
  refine ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, n, f, l.comp includeRight,
    (RingHom.Flat.of_bijective (RingEquiv.bijective _)).comp ((RingHom.Flat.tensorProductMap (.id B) fl).comp
      (RingHom.flat_algebraMap_iff.2 inferInstance)), top, fun b => ?_, fun b => by rw [w464974, w382937]; simp,
    (injective_iff_map_eq_zero _).2 fun b h => ?_, fun o => by
      rw [w464974]; exact ((l.comp includeRight).commutes o).trans ((l.comp includeLeft).commutes o).symm, fun
          η _ _ le s h => ?_⟩
  · have v := fun i => Ideal.mem_map_of_mem f (Ideal.subset_span ⟨i, rfl⟩ : X i ∈ idealOfVars _ B)
    simp only [w539497] at v
    rw [w464974]
    generalize (idealOfVars _ B).map f = I at top v
    let m := (Ideal.Quotient.mkₐ O I).comp l
    have := Ideal.Quotient.nontrivial_iff.2 top
    have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := I))
    have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := I))
    exact Ideal.Quotient.eq.1 (w330054 hg (m.comp includeRight).toRingHom (m.comp includeLeft).toRingHom
      (congrArg AlgHom.toRingHom (algHom_ext (f := (m.comp includeRight).comp g) (g := (m.comp includeLeft).comp g)
        fun i => Ideal.Quotient.eq.2 (v i))) (fun x => map_nonunit (Ideal.Quotient.mk I) _ (w293545 x)) b).symm
  · obtain ⟨u, e⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl T _).1 h
    simpa [show lmul' O u.1 ≠ 0 from fun z => u.2 (show _ ∈ q from z ▸ zero_mem q)] using congrArg (lmul' O) e
  rw [show f.comp C = (algebraMap (B ⊗[O] B) T).comp includeLeftRingHom from RingHom.ext w464974, ← Ideal.map_map] at h
  obtain ⟨u, u₀, e⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl T _ _).1 h
  let k := O ⧸ q.under O
  let _ := Ideal.Quotient.field (q.under O)
  let θ : B ⊗[O] B →ₐ[O] (B ⧸ η) ⊗[k] (B ⧸ q) := productMap ((includeRight.restrictScalars O).comp
    (Ideal.Quotient.mkₐ O q)) (includeLeft.comp (Ideal.Quotient.mkₐ O η))
  let μ : (B ⧸ η) ⊗[k] (B ⧸ q) →ₐ[k] B ⧸ q := productMap ⟨Ideal.Quotient.factor le, by rintro ⟨_⟩; rfl⟩ (.id _ _)
  have z : Ideal.Quotient.mk η s • θ u = 0 := by
    have := (Ideal.map_le_iff_le_comap (K := RingHom.ker θ)).2 (fun b m => by
      simp [θ, Ideal.Quotient.eq_zero_iff_mem.2 m]) e
    rw [Algebra.smul_def, mul_comm]
    simpa [θ] using this
  have : Module.Flat k (B ⧸ q) := have := Module.Free.of_divisionRing k (B ⧸ q); .of_free
  have c : (Ideal.Quotient.mkₐ O q).comp (lmul' O) = (μ.restrictScalars O).comp θ := by ext <;> simp [θ, μ]
  exact by_contra fun m => u₀ ((Ideal.Quotient.eq_zero_iff_mem (I := q)).1 ((DFunLike.congr_fun c u).trans
    ((congrArg μ ((Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero
      (mt Ideal.Quotient.eq_zero_iff_mem.1 m))).right_eq_zero_of_smul z)).trans (map_zero μ))))

def v282432 (q : Ideal B) (y : Fin 3 → B) : Prop := ∃ z, w478944 y z ∧ ∃ i, z i ∉ q

theorem w551448 {a : O} (hΔ : IsUnit (w321856 a).Δ) {y : Fin 3 → B} (y₀ : y ≠ 0) (eq : ((w321856 a).map (algebraMap O B)).Equation y)
    (gen : ∀ p : Ideal B, p.IsPrime → p.under O = ⊥ → v282432 p y) (q : Ideal B) [hq : q.IsPrime] : v282432 q y := by
  refine (eq_or_ne _ _).elim (gen q hq) fun ne => ?_
  have max := Ring.DimensionLEOne.maximalOfPrime ne inferInstance
  obtain ⟨π, π₁, π₂⟩ := Ideal.exists_mem_pow_notMem_pow_succ _ ne max.ne_top 1
  rw [pow_one] at π₁
  obtain ⟨A, hA⟩ := Ideal.dvd_span_singleton.2 π₁
  obtain ⟨σ, σ₁, σ₂⟩ := SetLike.not_le_iff_exists.1 fun le : A ≤ q.under O => π₂ (by
    rw [pow_succ, pow_one]; exact Ideal.mul_mono_right le (hA.le (Ideal.mem_span_singleton_self π)))
  have π₀ : algebraMap O B π ≠ 0 := fun z => one_ne_zero (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B)
    (mem_nonZeroDivisors_of_ne_zero fun z : π = 0 => π₂ (z ▸ zero_mem _)) (by simp [Algebra.smul_def, z]))
  obtain ⟨T, _, _, _, _, n, f, j, hf, top, dg, w382937, j₀, w484751, w278090⟩ := w616040 O q
  have step := @w611919 B T _ _ _ _ _ _ _ f hf top
  have reg := fun (η : Ideal B) (_ : η.IsPrime) s h => v675756 hf η (s := s) h 1 (t := 1)
  have hi : (f.comp C).Flat := (RingHom.flat_algebraMap_iff.2 inferInstance).comp hf
  simp only [← f.comp_apply C, pow_one, one_mul] at dg w382937 w484751 step reg
  generalize (idealOfVars _ B).map f = I, f.comp C = i at *
  have i₀ : Function.Injective i := (injective_iff_map_eq_zero _).2 fun b h => by_contra fun b₀ => by
    simpa using v737671 hi (I := ⊥) (J := ⊥) (fun r m => (mul_eq_zero.1 m).resolve_right b₀) (t := 1) (by simp [h])
  have down : ∀ {b c t}, i b ∣ t * i c → t ∉ q.map i → ∃ s ∉ q, b ∣ s * c := fun {b c t} h m => by_contra fun k => m
    (v737671 hi (I := .span {b}) (fun r p => by_contra fun z => k ⟨r, z, Ideal.mem_span_singleton.1 p⟩)
      (by rwa [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]))
  have w693447 : q.map i ≤ maximalIdeal T := Ideal.map_le_iff_le_comap.2 fun b => (w382937 b).2
  obtain ⟨η, hη⟩ : ∃ η : Ideal B, ∀ b, b ∈ η ↔ i (algebraMap O B π) ∣ i b :=
    ⟨.comap i (.span {_}), fun _ => Ideal.mem_span_singleton⟩
  have sat : ∀ s ∉ q, ∀ b, s * b ∈ η → b ∈ η := fun s m b h => by
    rwa [hη, map_mul, (notMem_maximalIdeal.1 (mt (w382937 s).1 m)).dvd_mul_left, ← hη] at h
  have le : η ≤ q := fun b h => (w382937 b).1 (Ideal.mem_of_dvd _ ((hη b).1 h) ((w382937 _).2 π₁))
  have up : ∀ b ∈ η, ∃ s ∉ q, algebraMap O B π ∣ s * b := fun b h => down (((hη b).1 h).mul_left 1)
    fun m => (maximalIdeal.isMaximal T).isPrime.one_notMem (w693447 m)
  have w012098 : η.LiesOver (q.under O) := ⟨le_antisymm (fun c m => sat _ σ₂ _ ((hη _).2 (map_dvd i (by
    rw [mul_comm, ← map_mul]
    exact map_dvd _ (Ideal.mem_span_singleton.1 (hA.ge (Ideal.mul_mem_mul m σ₁))))))) (Ideal.comap_mono le)⟩
  have prime : η.IsPrime := ⟨ne_top_of_le_ne_top hq.ne_top le, fun {b c} h => by
    obtain ⟨s, m, d, e⟩ := up _ h
    let _ := Ideal.Quotient.field (q.under O)
    let θ := productMap (IsScalarTower.toAlgHom O (O ⧸ q.under O) (B ⧸ η)) (Ideal.Quotient.mkₐ O η)
    obtain ⟨u, p, r⟩ := split (O ⧸ q.under O) (show (includeRight (s * b) * includeRight c : (O ⧸ q.under
        O) ⊗[O] B) = 0 by
      rw [← map_mul, mul_assoc, e, map_mul, AlgHom.commutes, IsScalarTower.algebraMap_apply O (O ⧸ q.under O),
        show algebraMap O (O ⧸ q.under O) π = 0 from Ideal.Quotient.eq_zero_iff_mem.2 π₁, map_zero, zero_mul])
    obtain ⟨v, w573381⟩ := Ideal.Quotient.mk_surjective (θ u)
    exact (em' (v ∈ q)).imp (fun z => sat s m b (sat v z _ (Ideal.Quotient.eq_zero_iff_mem.1 (by
      simpa [w573381, θ] using congrArg θ p)))) fun z => sat (1 - v) (fun w => hq.one_notMem (by simpa using add_mem w z)) c
        (Ideal.Quotient.eq_zero_iff_mem.1 (by simpa [w573381, θ] using congrArg θ r))⟩
  obtain ⟨z, par, l, w954871⟩ : v282432 η y := by
    obtain ⟨l, w679534⟩ := Function.ne_iff.1 y₀
    obtain ⟨N, hN⟩ := FiniteMultiplicity.of_not_isUnit ((w382937 _).2 π₁) ((map_ne_zero_iff i i₀).2 w679534)
    suffices ∀ N z, w478944 y z → ¬ i (algebraMap O B π) ^ N ∣ i (z l) → v282432 η y from this _ y (fun _ _ => mul_comm _ _) hN
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      refine fun z p h => by_contra fun k => ?_
      choose s m d using fun t => up (z t) (by_contra fun m => k ⟨z, p, t, m⟩)
      choose w e using fun t => (d t).trans (mul_dvd_mul_right (Finset.dvd_prod_of_mem s (Finset.mem_univ t)) _)
      refine k (ih w (fun t u => mul_left_cancel₀ π₀ ?_) fun c => h ?_)
      · rw [mul_left_comm, mul_left_comm _ (y u), ← e, ← e, mul_left_comm, p, mul_left_comm]
      · rw [← (notMem_maximalIdeal.1 (mt (w382937 _).1 (prod_mem (S := q.primeCompl) fun t _ => m t))).dvd_mul_left,
          ← map_mul, e, map_mul, pow_succ']
        exact mul_dvd_mul_left _ c
  let φ := algebraMap T (FractionRing T)
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have cm : ∀ g : B →+* T, ((w321856 a).map (algebraMap O B)).map g = w321856 (g (algebraMap O B a)) := fun g => by
      ext <;> simp [w321856]
  replace hΔ : IsUnit (w321856 (i (algebraMap O B a))).Δ := by
    rw [← cm, WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ]; exact (hΔ.map _).map i
  have pt : ∀ g : B →+* T, Function.Injective g → g (algebraMap O B a) = i (algebraMap O B a) →
      ∃ P : w300491 (i (algebraMap O B a)) φ, ∀ z, w478944 y z → z ≠ 0 → P.point = ⟦φ ∘ g ∘ z⟧ := fun g g₀ e => by
    have n : ∀ z : Fin 3 → B, z ≠ 0 → φ ∘ g ∘ z ≠ 0 := fun z h k =>
      h (funext fun t => g₀ (hφ (by simpa using congrFun k t)))
    exact (w828406 hΔ (e ▸ cm g ▸ eq.map g) (n y y₀)).imp fun P h z p z₀ => h.trans ((w294847 (n y y₀) (n z z₀)).2
      fun t u => by simpa only [map_mul, Function.comp] using congrArg (φ ∘ g) (p t u))
  obtain ⟨P, hP⟩ := pt i i₀ rfl
  obtain ⟨Q, hQ⟩ := pt j j₀ (w484751 a)
  have nz : ∀ {z : Fin 3 → B} {t} {p : Ideal B}, z t ∉ p → z ≠ 0 := fun h k => h (k ▸ zero_mem _)
  have w747758 := ne_of_mem_of_not_mem (zero_mem η) w954871
  obtain ⟨w, hw, t, wt⟩ := w588642.v121055 hφ hΔ (r := ⊥) ⟨_, hQ z par (nz w954871), l, (map_ne_zero_iff j j₀).2 w747758.symm⟩
    ⟨_, hP z par (nz w954871), l, (map_ne_zero_iff i i₀).2 w747758.symm⟩
  let J : Ideal T := ⨅ u, Submodule.comap (LinearMap.toSpanSingleton T T (w u)) (Ideal.span {w 1})
  have w513829 : ∀ x, x ∈ J ↔ ∀ u, w 1 ∣ x * w u := fun x => by simp [J, Ideal.mem_span_singleton]
  have key : ∀ S : Submonoid B, (∀ p : Ideal B, p.IsPrime → p ≤ q → Disjoint (p : Set B) S → v282432 p y) →
      ∃ s ∈ S, ∃ u ∈ J, i s - u ∈ I := fun S h => by_contra fun k => by
    obtain ⟨r, _, r₁, r₂⟩ := (J ⊔ I).exists_le_prime_disjoint (S.map i) (Set.disjoint_left.2 fun x m ⟨s, p, e⟩ =>
      let ⟨u, u₁, v, v₁, c⟩ := Submodule.mem_sup.1 m
      k ⟨s, p, u, u₁, by rwa [e, ← c, add_sub_cancel_left]⟩)
    obtain ⟨z, par, l, w954871⟩ := h (r.comap i) inferInstance (fun b m => (w382937 b).1 (le_maximalIdeal
        Ideal.IsPrime.ne_top' m))
      (Set.disjoint_left.2 fun b m p => Set.disjoint_left.1 r₂ m ⟨b, p, rfl⟩)
    have c := fun u => r₁ (Ideal.mem_sup_right (dg (z u)))
    obtain ⟨v, w573381, v₁⟩ := w305471 hφ hΔ (hQ z par (nz w954871)) (hP z par (nz w954871)) (fun u => sub_mem_comm_iff.1 (c u)) (i := l)
      fun m => w954871 (by simpa using add_mem (c l) m)
    exact v₁ (r₁ (Ideal.mem_sup_left ((w513829 _).2 fun u => Dvd.intro_left _ (w416847 hφ w573381 hw u 1))))
  obtain ⟨_, ⟨N, rfl⟩, u, u₁, w188269⟩ := key (.powers (algebraMap O B π)) fun p _ le d => gen p ‹_› (by_contra fun ne =>
    Set.disjoint_left.1 d (((Ring.DimensionLEOne.maximalOfPrime ne inferInstance).eq_of_le max.ne_top
      (Ideal.comap_mono le)).ge π₁) (Submonoid.mem_powers _))
  obtain ⟨s, s₁, v, v₁, v₂⟩ := key η.primeCompl fun p _ _ d => ⟨z, par, l, fun m => Set.disjoint_left.1 d m w954871⟩
  have w₁ : w 1 ≠ 0 := fun k => (maximalIdeal.isMaximal T).isPrime.one_notMem (sup_le (le_maximalIdeal top)
    ((Ideal.map_mono le).trans w693447) (reg η prime s s₁ (Ideal.mem_sup_left (by
      rwa [(mul_eq_zero.1 (zero_dvd_iff.1 (k.symm.dvd.trans ((w513829 v).1 v₁ t)))).resolve_right wt, sub_zero] at v₂))))
  choose x hx using fun t => step π₀ s₁ (le_antisymm (Ideal.map_le_iff_le_comap.2 fun b m => Ideal.mem_span_singleton.2
    ((hη b).1 m)) ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem i ((hη _).2 dvd_rfl)))) w₁
    ((w513829 u).1 u₁ t) ((w513829 v).1 v₁ t) (map_pow i _ N ▸ w188269) v₂
  obtain ⟨r, r₀, r₁, r₂⟩ := (q.map i).exists_le_prime_disjoint (η.primeCompl.map j)
    (Set.disjoint_left.2 fun _ m ⟨s, p, e⟩ => p (w278090 η le s (e ▸ m)))
  obtain ⟨v, w573381, t, w326395⟩ := w588642.v121055 hφ hΔ (r := r) ⟨_, hQ z par (nz w954871), l, fun m => Set.disjoint_left.1 r₂
      m ⟨_, w954871, rfl⟩⟩
    ⟨x, hw.trans ((congrArg _ (funext fun t => (congrArg φ (hx t)).trans (map_mul φ _ _))).trans
      (WeierstrassCurve.Projective.smul_eq _ ((map_ne_zero_iff φ hφ).2 w₁).isUnit)), 1,
      (mul_eq_left₀ w₁).1 (hx 1).symm ▸ r₀.one_notMem⟩
  rw [sub_sub_cancel] at w573381
  choose s m d using fun u => down (Dvd.intro _ ((w416847 hφ (hP y (fun _ _ => mul_comm _ _) y₀) w573381 t u).trans
    (mul_comm _ _))) fun m => w326395 (r₁ m)
  choose x e using fun u => (d u).trans (mul_dvd_mul_right (Finset.dvd_prod_of_mem s (Finset.mem_univ u)) _)
  have s₀ : ∏ u, s u ∉ q := prod_mem (S := q.primeCompl) fun u _ => m u
  have w595534 : y t ≠ 0 := fun k => y₀ (funext fun u => (mul_eq_zero.1 ((e u).trans (by rw [k, zero_mul]))).resolve_left
    (ne_of_mem_of_not_mem (zero_mem q) s₀).symm)
  exact ⟨x, fun u u' => mul_left_cancel₀ w595534 (by rw [mul_left_comm, mul_left_comm _ (y u'), ← e, ← e]; ring), t,
    mul_left_cancel₀ w595534 ((mul_comm _ _).trans (e t)) ▸ s₀⟩

end w439130.w611278.v651840

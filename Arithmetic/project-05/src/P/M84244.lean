module
public import P.M81822
public import P.M85886
public import P.M02527
public import P.M56465

@[expose] public section

noncomputable section
namespace w387988.w430892.w986079
open MvPolynomial w473788 w010874 w439130.w408040

private theorem w847253 {E L σ : Type} [Field E] [Field L] [Algebra E L] (Q : MvPolynomial σ L) :
    ∃ (h : ℕ) (l : Fin h → L) (w843625 : Fin h → MvPolynomial σ E), LinearIndependent E l ∧
      ∀ (A : Type) [CommRing A] [Algebra E A] (f : L →+* A), (∀ a : E, f (algebraMap E L a) = algebraMap E A a) →
        ∀ z : σ → A, eval₂ f z Q = ∑ u, f (l u) * aeval z (w843625 u) := by
  classical
  let V : Submodule E L := Submodule.span E (Set.range fun α : Q.support => Q.coeff α)
  haveI : Module.Finite E V := FiniteDimensional.span_of_finite E (Set.finite_range _)
  let w490702 := Module.finBasis E V
  let l : Fin (Module.finrank E V) → L := fun u => (w490702 u : L)
  have hl : LinearIndependent E l := w490702.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hmem : ∀ α ∈ Q.support, Q.coeff α ∈ V := fun α hα => Submodule.subset_span ⟨⟨α, hα⟩, rfl⟩
  let c : (σ →₀ ℕ) → Fin (Module.finrank E V) → E := fun α u =>
    if h : α ∈ Q.support then w490702.repr ⟨Q.coeff α, hmem α h⟩ u else 0
  have w639332 : ∀ α ∈ Q.support, Q.coeff α = ∑ u, c α u • l u := by
    intro α hα
    have := congrArg Subtype.val (w490702.sum_repr ⟨Q.coeff α, hmem α hα⟩)
    rw [Submodule.coe_sum] at this
    simpa only [c, dif_pos hα, Submodule.coe_smul] using this.symm
  refine ⟨_, l, fun u => ∑ α ∈ Q.support, monomial α (c α u), hl, fun A _ _ f hf z => ?_⟩
  conv_lhs => rw [Q.as_sum]
  simp only [eval₂_sum, eval₂_monomial, map_sum, aeval_monomial, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [w639332 α hα, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Algebra.smul_def, map_mul, hf]
  ring

private theorem w099952 {k L σ ι : Type} [CommRing k] [CommRing L] [Algebra k L]
    {ρ : ι → MvPolynomial σ k} {x : σ → L} (h : ∀ i, aeval x (ρ i) = 0) {p : MvPolynomial σ k}
    (hp : p ∈ Ideal.span (Set.range ρ)) : aeval x p = 0 := by
  have hle : Ideal.span (Set.range ρ) ≤ RingHom.ker (aeval x : MvPolynomial σ k →ₐ[k] L) :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  exact RingHom.mem_ker.1 (hle hp)

private theorem w420331 {R A B n m : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [Algebra A B] [IsScalarTower R A B] (u : n → B) (z : m → A) (P : MvPolynomial (n ⊕ m) R) :
    aeval u (aeval (Sum.elim X fun s => C (z s)) P : MvPolynomial n A) =
      aeval (Sum.elim u fun s => algebraMap A B (z s)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [IsScalarTower.algebraMap_apply R A B]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem w568155 {A L n : Type} [CommRing A] [CommRing L] [Algebra A L] [Fintype n] [DecidableEq n]
    (p : MvPolynomial n A) (i : n) (u v : n → L) :
    ∑ l, aeval u (pderiv l (p * X i)) * v l = aeval u p * v i + u i * ∑ l, aeval u (pderiv l p) * v l := by
  simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · simp [Pi.single_apply, mul_comm]
  · exact Finset.sum_congr rfl fun l _ => by ring

private theorem w301898 (S : w192698) {L K₀ M : Type} [Field L] [Algebra S.E L] [Field K₀]
    [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] [Field M] [Algebra S.E M]
    (i : L →ₐ[S.E] M) (i' : K₀ →ₐ[S.E] M) {o₁ : Fin (S.r + 1)} {W : S.G.v294081 K₀} {w : Fin (S.r + 1) → K₀}
    (hW : W.v753664 w) (hwo : w o₁ = 1) (G : MvPolynomial (Fin (S.r + 1)) L)
    (hG : ∀ (P : S.G.v294081 S.E) (z : Fin (S.r + 1) → S.E), P.v753664 z → z o₁ = 1 →
      eval₂ (RingHom.id L) (fun s => algebraMap S.E L (z s)) G = 0) :
    eval₂ (i : L →+* M) (fun s => i' (w s)) G = 0 := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨h, l, w843625, hl, w354342⟩ := w847253 (E := S.E) G
  rw [w354342 M (i : L →+* M) (fun a => i.commutes a)]
  refine Finset.sum_eq_zero fun u _ => ?_
  have hQ : ∀ (P : S.G.v294081 S.E) (z : Fin (S.r + 1) → S.E), P.v753664 z → z o₁ = 1 → aeval z (w843625 u) = 0 := by
    intro P z hP hz
    have h1 := w354342 L (RingHom.id L) (fun _ => rfl) (fun s => algebraMap S.E L (z s))
    rw [hG P z hP hz] at h1
    have h2 : ∑ u, aeval z (w843625 u) • l u = 0 := by
      rw [h1]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hz := w883088.w075495 (Algebra.ofId S.E L) z (w843625 u)
      simp only [Algebra.ofId_apply] at hz
      rw [Algebra.smul_def, hz, RingHom.id_apply, mul_comm]
    exact (Fintype.linearIndependent_iff.1 hl) _ h2 u
  obtain ⟨q, hq, w221290⟩ := w810767 (w843625 u) o₁ _ le_rfl
  have w573381 : ∀ p ∈ (Set.univ : Set (S.G.v294081 S.E)), aeval p.1.rep (X o₁ * q) = 0 := by
    intro p _
    by_cases h0 : p.1.rep o₁ = 0
    · simp [h0]
    · have hz : p.v753664 ((p.1.rep o₁)⁻¹ • p.1.rep) := (v294081.w627354 p).smul (inv_ne_zero h0)
      have w884877 : ((p.1.rep o₁)⁻¹ • p.1.rep) o₁ = 1 := by simp [h0]
      have h1 := hQ p _ hz w884877
      rw [← w221290 S.E _ w884877] at h1
      have h2 : p.1.rep = p.1.rep o₁ • ((p.1.rep o₁)⁻¹ • p.1.rep) := by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
      rw [map_mul, h2, w883088.w465852 hq, h1, mul_zero, mul_zero]
  have w547309 : aeval W.1.rep (X o₁ * q) = 0 :=
    (w192698.w223748 S W W).2 (fun _ _ _ h => h) _ _ ((isHomogeneous_X _ _).mul hq)
      fun p _ => w573381 p (Set.mem_univ p)
  obtain ⟨a, ha, hwa⟩ := (v294081.w627354 W).w317189 hW
  have hw0 : aeval w (X o₁ * q) = 0 := by
    rw [hwa, w883088.w465852 ((isHomogeneous_X _ _).mul hq), w547309, mul_zero]
  rw [map_mul, aeval_X, hwo, one_mul, w221290 K₀ w hwo] at hw0
  rw [w883088.w075495 i' w, hw0, map_zero, mul_zero]

theorem w795965 (S : w192698) (hC : w366495) {K : Type} [Field K] [Algebra S.k K]
    {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K} (hgen : S.ω.v079265 o ζ) {ι : Type}
    {ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k} (w799057 : S.w431533 ρ₁) {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅)
    (c : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hc : ∀ D : Derivation S.k K K, ∑ l, aeval (fun j => ζ j / ζ b) (c l) * D (ζ l / ζ b) = 0)
    {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    {x y : Fin (S.r + 1) → L} (hxy : v732650 ρ₁ x y) (hxb : x b = 1) (hyb : y b = 0) :
    ∑ l, aeval x (c l) * y l = 0 := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have w992962 : ∀ i, aeval x (S.ρ i) = 0 := by
    intro i
    obtain ⟨e, he⟩ := S.homogeneous i
    obtain ⟨N, hN⟩ := (w799057 (S.ρ i) e he).1 (fun P => (v294081.w627354 P).v754373 S.homogeneous i) b
    have := w099952 (fun j => (hxy.2 j).1) hN
    rwa [map_mul, map_pow, aeval_X, hxb, one_pow, one_mul] at this
  have hx : S.ω.w402805 b x := ⟨hb, hxb, w992962⟩
  obtain ⟨w130748, hxP⟩ : ∃ P : S.G.v294081 L, P.v753664 x :=
    v294081.w345183 S.homogeneous hx.2.2 ⟨b, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
  have w543378 : ζ b ≠ 0 := by
    intro w543378
    have h0 := hgen.2.2 L w130748 (X b) 1 (isHomogeneous_X _ b) (by simp [w543378])
    obtain ⟨u, -, hxu⟩ := (v294081.w627354 w130748).w317189 hxP
    have := congrFun hxu b
    rw [aeval_X] at h0
    rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero, hx.2.1] at this
    exact one_ne_zero this
  obtain ⟨K₀, _, _, _, _, Z, -, w512847⟩ := w192698.w976134 hC S hgen
  obtain ⟨o₁, e, he, w340674⟩ : ∃ o₁ e, S.ω.w402805 o₁ e ∧ (0 : S.G.v294081 S.E).v753664 e :=
    v294081.w940428 S.homogeneous _
  have w019127 : Z.w440010 S.E (0 : S.G.v294081 S.E) := by
    have : (0 : S.G.v294081 S.E) ∈ S.w213036 Z := by rw [w512847]; trivial
    exact this
  have w068361 : Z.1.rep o₁ ≠ 0 := w019127.v915263 (v294081.w627354 Z) w340674 (by rw [he.2.1]; exact one_ne_zero)
  obtain ⟨w, w381514⟩ : ∃ w, w = (Z.1.rep o₁)⁻¹ • Z.1.rep := ⟨_, rfl⟩
  have w193155 : Z.v753664 w := w381514 ▸ (v294081.w627354 Z).smul (inv_ne_zero w068361)
  have hwo : w o₁ = 1 := by simp [w381514, w068361]
  have hwe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval w q = 0 → aeval e q = 0 :=
    (v294081.w486827 w193155 w340674 hwo he.2.1).1 w019127
  obtain ⟨M, _, _, _, _, i₀, i₁, hi⟩ := w883088.w384627 S.k S.E K₀ L
  have hswap : Function.Injective (Algebra.TensorProduct.productMap i₁ i₀) := by
    have e' : Algebra.TensorProduct.productMap i₁ i₀ =
        (Algebra.TensorProduct.productMap i₀ i₁).comp (Algebra.TensorProduct.comm S.E L K₀).toAlgHom :=
      Algebra.TensorProduct.ext' fun a c => by simp [mul_comm]
    rw [e']
    exact hi.comp (Algebra.TensorProduct.comm S.E L K₀).injective
  have hX : (S.G.map S.homogeneous (i₁.restrictScalars S.k) w130748).v753664 fun m => i₁ (x m) :=
    S.G.w508735 S.homogeneous _ hxP
  have hW : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z).v753664 fun m => i₀ (w m) :=
    S.G.w508735 S.homogeneous _ w193155
  generalize w836095 : S.G.map S.homogeneous (i₁.restrictScalars S.k) w130748 = w161148 at hX
  generalize w591657 : S.G.map S.homogeneous (i₀.restrictScalars S.k) Z = w043171 at hW
  have w388665 : S.w213036 (w161148 - w043171) = Set.univ := by
    obtain ⟨ex, hex⟩ := w651656.w275301 S w130748
    refine Set.eq_univ_of_forall fun p => ?_
    have h1 : Z.w440010 S.E (ex - p) := by
      have : ex - p ∈ S.w213036 Z := by rw [w512847]; trivial
      exact this
    have := w473788.w606158.w897823 S.G S.homogeneous i₁ i₀ hswap hex h1
    rw [w836095, w591657, sub_sub_cancel] at this
    exact this
  let w979009 := AlgebraicClosure K
  let w508956 : S.E →ₐ[S.k] w979009 := IsAlgClosed.lift
  letI : Algebra S.E w979009 := w508956.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E w979009 := IsScalarTower.of_algebraMap_eq fun c => (w508956.commutes c).symm
  have w817252 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k,
      aeval (fun m => algebraMap K w979009 (ζ m)) q = algebraMap K w979009 (aeval ζ q) := fun q =>
    w883088.w075495 (IsScalarTower.toAlgHom S.k K w979009) ζ q
  have w796786 : S.ω.w402805 o fun m => algebraMap K w979009 (ζ m) :=
    ⟨hgen.1.1, show algebraMap K w979009 (ζ o) = 1 by rw [hgen.1.2.1, map_one], fun i => by rw [w817252, hgen.1.2.2 i, map_zero]⟩
  obtain ⟨Z₁, w641926⟩ : ∃ P : S.G.v294081 w979009, P.v753664 fun m => algebraMap K w979009 (ζ m) :=
    v294081.w345183 S.homogeneous w796786.2.2 ⟨o, w796786.1, by simp [hgen.1.2.1]⟩
  have w191843 : (w161148 - w043171).w440010 S.E Z₁ := w651656.w104839 S w388665 w979009 Z₁
  have w373938 : (w161148 - w043171).1.rep o ≠ 0 :=
    w191843.v915263 (v294081.w627354 _) w641926 (by simp [hgen.1.2.1])
  obtain ⟨v, w826706⟩ : ∃ v, v = ((w161148 - w043171).1.rep o)⁻¹ • (w161148 - w043171).1.rep := ⟨_, rfl⟩
  have w082042 : (w161148 - w043171).v753664 v := w826706 ▸ (v294081.w627354 _).smul (inv_ne_zero w373938)
  have hvo : v o = 1 := by simp [w826706, w373938]
  have h2 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval v q = 0 → aeval ζ q = 0 := by
    intro q hq
    have h := (v294081.w486827 w082042 w641926 hvo w796786.2.1).1 w191843 (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rw [aeval_map_algebraMap, w817252] at h
    exact (map_eq_zero_iff _ (algebraMap K w979009).injective).1 h
  have h1 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval ζ q = 0 → aeval v q = 0 := by
    intro q hq
    obtain ⟨q', hq', w000881⟩ := w810767 q o _ le_rfl
    have h0 : aeval ζ q' = 0 := by rw [w000881 K ζ hgen.1.2.1, hq]
    have h3 := hgen.2.2 M (w161148 - w043171) q' _ hq' h0
    rw [← w000881 M v hvo, w826706, w883088.w465852 hq', h3, mul_zero]
  obtain ⟨κ, hκ⟩ := w800798 ζ hgen.2.1 v h1 h2
  have hvb : v b ≠ 0 := by
    rw [← hκ b]
    exact (map_ne_zero κ).2 w543378
  have hvc : ∀ m, v m / v b = κ (ζ m / ζ b) := fun m => by rw [map_div₀, hκ, hκ]
  have w766647 : (0 : S.G.v294081 L).v753664 fun m => algebraMap S.E L (e m) := by
    have := S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) w340674
    rw [map_zero] at this
    exact this
  obtain ⟨j, l₀, hjl⟩ := S.G.complete L w130748 (0 : S.G.v294081 L) x _ hxP w766647
  have hu : w130748.v753664 fun m => aeval (Sum.elim x fun m => algebraMap S.E L (e m)) (S.G.law j m) := by
    have h := S.G.sound L w130748 (0 : S.G.v294081 L) x _ hxP w766647 j l₀ hjl
    have h' : (w130748 - 0).v753664 _ := h
    rw [sub_zero] at h'
    exact h'
  obtain ⟨u₀, w407711, w960908⟩ := hxP.w317189 hu
  let Λ : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m)
  let J : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    ∑ t, C (y t) * aeval (Sum.elim (fun t => C (x t)) X) (pderiv (Sum.inl t) (S.G.law j m))
  have w990265 : ∀ (A : Type) [CommRing A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (fun s => φ (Sum.elim (fun t => C (x t)) X s)) = Sum.elim (fun t => φ (C (x t))) fun s => φ (X s) :=
    fun A _ φ => funext fun s => by cases s <;> rfl
  have hΛ : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (Λ m) = aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (S.G.law j m) := by
    intro A _ _ φ hφ m
    rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl, w306758 φ hφ, w990265]
  have w513829 : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (J m) = ∑ t, φ (C (y t)) *
          aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (pderiv (Sum.inl t) (S.G.law j m)) := by
    intro A _ _ φ hφ m
    simp only [J, map_sum, map_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [w306758 φ hφ, w990265]
  let N := Finset.univ.sup fun l => (c l).totalDegree
  choose ch hch using fun l => w810767 (c l) b N
    (Finset.le_sup (f := fun l => (c l).totalDegree) (Finset.mem_univ l))
  let Q : MvPolynomial (Fin (S.r + 1)) L := ∑ l, aeval Λ (ch l) * (J l * Λ b - Λ l * J b)
  let w652040 : MvPolynomial (Fin (S.r + 1)) L →+* M := eval₂Hom (i₁ : L →+* M) fun s => i₀ (w s)
  let w856600 : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (e s)
  have w670501 : ∀ c : S.k, w652040 (C (algebraMap S.k L c)) = algebraMap S.k M c := fun c => by
    simp [w652040, IsScalarTower.algebraMap_apply S.k S.E L, IsScalarTower.algebraMap_apply S.k S.E M]
  have w330347 : ∀ c : S.k, w856600 (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [w856600]
  have w862524 : ∀ P : MvPolynomial (Fin (S.r + 1)) L, w652040 P = 0 → w856600 P = 0 := fun P hP =>
    w648653 i₁ i₀ hi w e hwe P hP
  have w298783 : (Sum.elim (fun t => w856600 (C (x t))) fun s => w856600 (X s)) =
      Sum.elim x fun m => algebraMap S.E L (e m) := by
    funext s
    cases s <;> simp [w856600]
  have w336742 : ∀ m, w856600 (Λ m) = u₀ * x m := by
    intro m
    rw [hΛ L w856600 w330347, w298783]
    have := congrFun w960908 m
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact this
  have hcb : w856600 (Λ b) = u₀ := by rw [w336742, hx.2.1, mul_one]
  have w585917 : ∀ m, w652040 (Λ m) = aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := by
    intro m
    rw [hΛ M w652040 w670501]
    have w785962 : (Sum.elim (fun t => w652040 (C (x t))) fun s => w652040 (X s)) =
        Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s) := by
      funext s
      cases s <;> simp [w652040]
    rw [w785962]
  have hMb : w652040 (Λ b) ≠ 0 := fun h0 => w407711 (hcb ▸ w862524 _ h0)
  have w898992 : w652040 (Λ l₀) ≠ 0 := by
    intro h0
    apply hjl
    have := w862524 _ h0
    rw [hΛ L w856600 w330347, w298783] at this
    exact this
  have w012778 : (w161148 - w043171).v753664 fun m => w652040 (Λ m) := by
    have h := S.G.sound M w161148 w043171 _ _ hX hW j l₀ (by rw [← w585917]; exact w898992)
    have e' : (fun m => w652040 (Λ m)) =
        fun m => aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := funext w585917
    rw [e']
    exact h
  obtain ⟨u₁, hu₁, w255646⟩ := w082042.w317189 w012778
  have w062544 : ∀ m, w652040 (Λ m) / w652040 (Λ b) = κ (ζ m / ζ b) := fun m => by
    rw [← hvc, congrFun w255646 m, congrFun w255646 b]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hu₁]
  set U : Fin (S.r + 1) → M := fun m => κ (ζ m / ζ b) with w119769
  have w623420 : U b = 1 := by
    show κ (ζ b / ζ b) = 1
    rw [div_self w543378, map_one]
  have w225887 : ∀ m, w652040 (Λ m) = w652040 (Λ b) * U m := fun m => by
    rw [show U m = κ (ζ m / ζ b) from rfl, ← w062544 m, mul_div_cancel₀ _ hMb]
  set w844017 : Fin (S.r + 1) → M := fun m => w652040 (J m) - U m * w652040 (J b) with w021079
  have w788434 : w844017 b = 0 := by simp [w021079, w623420]
  have hξ : IntermediateField.adjoin S.k (Set.range fun m => ζ m / ζ b) = ⊤ := by
    apply top_le_iff.1
    rw [← hgen.2.1]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨m, rfl⟩
    have e1 : ζ m = (ζ m / ζ b) / (ζ o / ζ b) := by rw [hgen.1.2.1]; field_simp
    rw [e1]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩)
  have hY : ∀ f : MvPolynomial (Fin (S.r + 1)) S.k, aeval (fun m => ζ m / ζ b) f = 0 →
      ∑ l, aeval U (pderiv l f) * w844017 l = 0 := by
    intro f hf
    obtain ⟨w941228, hfh, hfe⟩ := w810767 f b f.totalDegree le_rfl
    have w315134 : ζ = ζ b • fun m => ζ m / ζ b := funext fun m => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_div_cancel₀ _ w543378]
    have w963980 : aeval ζ w941228 = 0 := by
      rw [w315134, w883088.w465852 hfh, hfe K (fun m => ζ m / ζ b) (div_self w543378), hf,
        mul_zero]
    have w299375 : ∀ (F : Type) [Field F] [Algebra S.k F] (P : S.G.v294081 F) (z : Fin (S.r + 1) → F), P.v753664 z →
        aeval z w941228 = 0 := by
      intro F _ _ P z hz
      have h0 := hgen.2.2 F P w941228 _ hfh w963980
      obtain ⟨a, -, hza⟩ := (v294081.w627354 P).w317189 hz
      rw [hza, w883088.w465852 hfh, h0, mul_zero]
    have hcc : constantCoeff w941228 = 0 := by
      have h0 : aeval ((0 : K) • ζ) w941228 = 0 := by
        rw [w883088.w465852 hfh, w963980, mul_zero]
      rw [zero_smul, aeval_zero] at h0
      exact (map_eq_zero_iff _ (algebraMap S.k K).injective).1 h0
    have w029106 : ∀ (F : Type) [Field F] [Algebra S.k F], aeval (0 : Fin (S.r + 1) → F) w941228 = 0 := fun F _ _ => by
      rw [aeval_zero, hcc, map_zero]
    let G : MvPolynomial (Fin (S.r + 1)) L := ∑ m, aeval Λ (pderiv m w941228) * J m
    have w479465 : ∀ (P' : S.G.v294081 S.E) (z' : Fin (S.r + 1) → S.E), P'.v753664 z' → z' o₁ = 1 →
        eval₂ (RingHom.id L) (fun s => algebraMap S.E L (z' s)) G = 0 := by
      intro P' z' hP' _
      let w182679 : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (z' s)
      have w836293 : ∀ c : S.k, w182679 (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [w182679]
      have w801189 : (Sum.elim (fun t => w182679 (C (x t))) fun s => w182679 (X s)) =
          Sum.elim x fun s => algebraMap S.E L (z' s) := by
        funext s
        cases s <;> simp [w182679]
      let w727768 : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun m =>
        aeval (Sum.elim X fun s => C (z' s)) (S.G.law j m)
      have w164261 : ∀ (P : S.G.v294081 S.E) (z : Fin (S.r + 1) → S.E), P.v753664 z → z b = 1 → aeval z (aeval w727768 w941228) = 0 := by
        intro P z hP _
        have hc' := w883088.w075495 ((aeval z).restrictScalars S.k) w727768 w941228
        simp only [AlgHom.restrictScalars_apply] at hc'
        rw [← hc']
        have w279884 : ∀ m, aeval z (w727768 m) = aeval (Sum.elim z z') (S.G.law j m) := fun m => by
          simp only [w727768, w420331 z z', Algebra.algebraMap_self_apply]
        simp only [w279884]
        by_cases w713276 : ∃ m, aeval (Sum.elim z z') (S.G.law j m) ≠ 0
        · obtain ⟨m, hm⟩ := w713276
          exact w299375 S.E (P - P') _ (S.G.sound S.E P P' z z' hP hP' j m hm)
        · push_neg at w713276
          rw [show (fun m => aeval (Sum.elim z z') (S.G.law j m)) = 0 from funext w713276]
          exact w029106 S.E
      have hD := w078578 S w799057 hxy hxb hyb _ w164261
      rw [w232889 w941228 w727768 x y] at hD
      refine Eq.trans ?_ hD
      show w182679 G = _
      simp only [G, map_sum, map_mul, w306758 w182679 w836293, hΛ L w182679 w836293, w513829 L w182679 w836293, w801189]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      · simp only [w727768, w420331]
      · refine Finset.sum_congr rfl fun t _ => ?_
        simp only [w727768, w492357, w420331]
        rw [mul_comm]
        simp [w182679]
    have w121071 : w652040 G = 0 := w301898 S i₁ i₀ w193155 hwo G w479465
    simp only [G, map_sum, map_mul, w306758 w652040 w670501] at w121071
    have hpd : ∀ m, aeval (fun i => w652040 (Λ i)) (pderiv m w941228) =
        w652040 (Λ b) ^ (f.totalDegree - 1) * aeval U (pderiv m w941228) := fun m => by
      rw [show (fun i => w652040 (Λ i)) = w652040 (Λ b) • U from funext fun i => by rw [w225887]; rfl,
        w883088.w465852 (hfh.pderiv (i := m))]
    simp only [hpd, mul_assoc] at w121071
    rw [← Finset.mul_sum] at w121071
    have hG' : ∑ m, aeval U (pderiv m w941228) * w652040 (J m) = 0 :=
      (mul_eq_zero.1 w121071).resolve_left (pow_ne_zero _ hMb)
    have hfU : aeval U f = 0 := by
      rw [w119769, w883088.w075495 κ (fun m => ζ m / ζ b) f, hf, map_zero]
    have w904687 : ∑ m, U m * aeval U (pderiv m w941228) = 0 := by
      have := congrArg (aeval U) hfh.sum_X_mul_pderiv
      simp only [map_sum, map_mul, aeval_X, map_nsmul] at this
      rw [this, hfe M U w623420, hfU, smul_zero]
    rw [w090289 f w941228 b (fun A _ _ z hz => (hfe A z hz).symm) U w844017 w623420 w788434]
    simp only [w021079, mul_sub, Finset.sum_sub_distrib]
    rw [hG']
    have w694113 : ∑ m, aeval U (pderiv m w941228) * (U m * w652040 (J b)) = w652040 (J b) * ∑ m, U m * aeval U (pderiv m w941228) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [w694113, w904687, mul_zero, sub_zero]
  have w187120 : w652040 Q = 0 := by
    have w649605 := w758813 hξ κ c hc w844017 hY
    simp only [Q, map_sum, map_mul, map_sub, w306758 w652040 w670501]
    have e1 : ∀ l, aeval (fun m => w652040 (Λ m)) (ch l) = w652040 (Λ b) ^ N * aeval U (c l) := fun l => by
      rw [show (fun m => w652040 (Λ m)) = w652040 (Λ b) • U from funext fun m => by rw [w225887]; rfl,
        w883088.w465852 (hch l).1, (hch l).2 M U w623420]
    simp only [e1]
    rw [show (∑ l, w652040 (Λ b) ^ N * aeval U (c l) * (w652040 (J l) * w652040 (Λ b) - w652040 (Λ l) * w652040 (J b))) =
        w652040 (Λ b) ^ (N + 1) * ∑ l, aeval U (c l) * w844017 l by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [w225887 l]
      simp only [w021079]
      ring, w649605, mul_zero]
  have w159613 : ∀ m, w856600 (J m) - x m * w856600 (J b) = u₀ * y m := by
    intro m
    let A : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l =>
      aeval (Sum.elim X fun s => C (e s)) (S.G.law j l)
    have w573381 : ∀ (P : S.G.v294081 S.E) (z : Fin (S.r + 1) → S.E), P.v753664 z → z b = 1 →
        aeval z (A m * X b - A b * X m) = 0 := by
      intro P z hP _
      have w279884 : ∀ l, aeval z (A l) = aeval (Sum.elim z e) (S.G.law j l) := fun l => by
        simp only [A, w420331 z e, Algebra.algebraMap_self_apply]
      simp only [map_sub, map_mul, aeval_X, w279884]
      by_cases w713276 : ∃ l, aeval (Sum.elim z e) (S.G.law j l) ≠ 0
      · obtain ⟨l, hl⟩ := w713276
        have h := S.G.sound S.E P (0 : S.G.v294081 S.E) z e hP w340674 j l hl
        have h' : (P - 0).v753664 _ := h
        rw [sub_zero] at h'
        obtain ⟨a, -, hza⟩ := hP.w317189 h'
        have w172296 := congrFun hza m
        have hzb := congrFun hza b
        simp only [Pi.smul_apply, smul_eq_mul] at w172296 hzb
        rw [w172296, hzb]
        ring
      · push_neg at w713276
        rw [w713276 m, w713276 b]
        ring
    have hD := w078578 S w799057 hxy hxb hyb _ w573381
    have hDA : ∀ l, ∑ t, aeval x (pderiv t (A l)) * y t = w856600 (J l) := by
      intro l
      rw [w513829 L w856600 w330347, w298783]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [A, w492357, w420331]
      rw [mul_comm]
      simp [w856600]
    have hAx : ∀ l, aeval x (A l) = u₀ * x l := fun l => by
      have hl := congrFun w960908 l
      simp only [Pi.smul_apply, smul_eq_mul] at hl
      simp only [A, w420331]
      exact hl
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, w568155, hDA, hAx, hxb, hyb] at hD
    linear_combination hD
  have w928854 := w862524 Q w187120
  simp only [Q, map_sum, map_mul, map_sub, w306758 w856600 w330347, w336742] at w928854
  have e2 : ∀ l, aeval (fun t => u₀ * x t) (ch l) = u₀ ^ N * aeval x (c l) := fun l => by
    rw [show (fun t => u₀ * x t) = u₀ • x from rfl, w883088.w465852 (hch l).1,
      (hch l).2 L x hxb]
  simp only [e2, hxb, mul_one] at w928854
  rw [show (∑ l, u₀ ^ N * aeval x (c l) * (w856600 (J l) * u₀ - u₀ * x l * w856600 (J b))) =
      u₀ ^ (N + 2) * ∑ l, aeval x (c l) * y l by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := w159613 l
    linear_combination (u₀ ^ (N + 1) * aeval x (c l)) * this] at w928854
  exact (mul_eq_zero.1 w928854).resolve_left (pow_ne_zero _ w407711)

end w387988.w430892.w986079

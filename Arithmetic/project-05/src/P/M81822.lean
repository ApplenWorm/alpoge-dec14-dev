module
public import P.M54595
public import P.M07570
public import P.M48423
public import P.M72409
public import P.M24059

@[expose] public section

noncomputable section
namespace w387988.w430892.w010874
open MvPolynomial w473788

variable (S : w192698) {K : Type} [Field K] [Algebra S.k K] {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K}

theorem w123264 (hgen : S.ω.v079265 o ζ) (Φ : S.ω.w126505 o ζ)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (w543378 : ζ b ≠ 0)
    (d : Fin S.ω.g → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hd : ∀ i l, ∑ a, algebraMap S.k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (d a l) = Φ.D i (ζ l / ζ b))
    {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] {Z : S.G.v294081 K₀}
    (w512847 : S.w213036 Z = Set.univ) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (x : Fin (S.r + 1) → L) (hx : S.ω.w402805 b x) (D : Derivation S.E L L) (l : Fin (S.r + 1)) :
    D (x l) = ∑ a, S.ω.v080867 a b x D * aeval x (d a l) := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  let N := Finset.univ.sup fun p : Fin S.ω.g × Fin (S.r + 1) => (d p.1 p.2).totalDegree
  choose w117276 w954294 using fun a m => w810767 (d a m) b N
    (Finset.le_sup (f := fun p : Fin S.ω.g × Fin (S.r + 1) => (d p.1 p.2).totalDegree) (Finset.mem_univ (a, m)))
  obtain ⟨w130748, hxP⟩ : ∃ P : S.G.v294081 L, P.v753664 x :=
    v294081.w345183 S.homogeneous hx.2.2 ⟨b, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
  obtain ⟨o₁, e, he, w340674⟩ : ∃ o₁ e, S.ω.w402805 o₁ e ∧ (0 : S.G.v294081 S.E).v753664 e :=
    v294081.w940428 S.homogeneous _
  have w019127 : Z.w440010 S.E (0 : S.G.v294081 S.E) := by
    have : (0 : S.G.v294081 S.E) ∈ S.w213036 Z := by rw [w512847]; trivial
    exact this
  have w068361 : Z.1.rep o₁ ≠ 0 := w019127.v915263 (v294081.w627354 Z) w340674 (by rw [he.2.1]; exact one_ne_zero)
  obtain ⟨w, w381514⟩ : ∃ w, w = (Z.1.rep o₁)⁻¹ • Z.1.rep := ⟨_, rfl⟩
  have w193155 : Z.v753664 w := w381514 ▸ (v294081.w627354 Z).smul (inv_ne_zero w068361)
  have hwo : w o₁ = 1 := by simp [w381514, w068361]
  have hwc : S.ω.w402805 o₁ w := ⟨he.1, hwo, fun i => w193155.v754373 S.homogeneous i⟩
  have hwe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval w q = 0 → aeval e q = 0 :=
    (v294081.w486827 w193155 w340674 hwo he.2.1).1 w019127
  obtain ⟨M, _, _, _, _, i₀, i₁, hi⟩ := w883088.w384627 S.k S.E K₀ L
  have hswap : Function.Injective (Algebra.TensorProduct.productMap i₁ i₀) := by
    have e' : Algebra.TensorProduct.productMap i₁ i₀ =
        (Algebra.TensorProduct.productMap i₀ i₁).comp (Algebra.TensorProduct.comm S.E L K₀).toAlgHom :=
      Algebra.TensorProduct.ext' fun a c => by simp [mul_comm]
    rw [e']
    exact hi.comp (Algebra.TensorProduct.comm S.E L K₀).injective
  obtain ⟨w271337, w809421, w880077⟩ := w578328.w783895 i₀ i₁ hi 0 D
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
  obtain ⟨y, w198322⟩ : ∃ y, y = ((w161148 - w043171).1.rep o)⁻¹ • (w161148 - w043171).1.rep := ⟨_, rfl⟩
  have w571957 : (w161148 - w043171).v753664 y := w198322 ▸ (v294081.w627354 _).smul (inv_ne_zero w373938)
  have hyo : y o = 1 := by simp [w198322, w373938]
  have h2 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval y q = 0 → aeval ζ q = 0 := by
    intro q hq
    have h := (v294081.w486827 w571957 w641926 hyo w796786.2.1).1 w191843 (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rw [aeval_map_algebraMap, w817252] at h
    exact (map_eq_zero_iff _ (algebraMap K w979009).injective).1 h
  have h1 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval ζ q = 0 → aeval y q = 0 := by
    intro q hq
    obtain ⟨q', hq', w000881⟩ := w810767 q o _ le_rfl
    have h0 : aeval ζ q' = 0 := by rw [w000881 K ζ hgen.1.2.1, hq]
    have h3 := hgen.2.2 M (w161148 - w043171) q' _ hq' h0
    rw [← w000881 M y hyo, w198322, w883088.w465852 hq', h3, mul_zero]
  obtain ⟨κ, hκ⟩ := w800798 ζ hgen.2.1 y h1 h2
  have hyb : y b ≠ 0 := by
    rw [← hκ b]
    exact (map_ne_zero κ).2 w543378
  have hyc : ∀ m, y m / y b = κ (ζ m / ζ b) := fun m => by rw [map_div₀, hκ, hκ]
  have w776505 : (w161148 - w043171).v753664 fun m => κ (ζ m / ζ b) := by
    have : (fun m => κ (ζ m / ζ b)) = (y b)⁻¹ • y := funext fun m => by
      rw [← hyc]
      simp [div_eq_inv_mul]
    rw [this]
    exact w571957.smul (inv_ne_zero hyb)
  have w382795 : S.ω.w402805 b fun m => κ (ζ m / ζ b) :=
    ⟨hb, show κ (ζ b / ζ b) = 1 by rw [div_self w543378, map_one], fun i => w776505.v754373 S.homogeneous i⟩
  have w107972 : ∀ a, S.ω.v080867 a b (fun m => κ (ζ m / ζ b)) (w271337.restrictScalars S.k) =
      i₁ (S.ω.v080867 a b x D) := by
    intro a
    have e1 := S.G.w326862 S.homogeneous a (w271337.restrictScalars S.k) w776505 w382795
    have e2 := S.G.w096168 S.homogeneous (i₁.restrictScalars S.k) a (D.restrictScalars S.k)
      (w271337.restrictScalars S.k) (fun t => w880077 t) w130748
    have w694113 := S.G.w096168 S.homogeneous (i₀.restrictScalars S.k) a 0 (w271337.restrictScalars S.k)
      (fun t => by simpa using w809421 t) Z
    have w033666 : S.G.v489398 S.homogeneous a (0 : Derivation S.k K₀ K₀) Z = 0 := by
      rw [S.G.w326862 S.homogeneous a _ w193155 hwc]
      simp [w473788.v080867]
    rw [w836095] at e2
    rw [w591657, w033666, map_zero] at w694113
    rw [← e1, map_sub, e2, w694113, sub_zero, S.G.w326862 S.homogeneous a _ hxP hx]
    rfl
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
  obtain ⟨c, hc, w960908⟩ := hxP.w317189 hu
  let Λ : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m)
  let J : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    ∑ t, C (D (x t)) * aeval (Sum.elim (fun t => C (x t)) X) (pderiv (Sum.inl t) (S.G.law j m))
  let v : Fin S.ω.g → L := fun a => S.ω.v080867 a b x D
  let Q : MvPolynomial (Fin (S.r + 1)) L :=
    (J l * Λ b - Λ l * J b) * Λ b ^ N - Λ b ^ 2 * ∑ a, C (v a) * aeval Λ (w117276 a l)
  have w990265 : ∀ (A : Type) [CommRing A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (fun s => φ (Sum.elim (fun t => C (x t)) X s)) = Sum.elim (fun t => φ (C (x t))) fun s => φ (X s) :=
    fun A _ φ => funext fun s => by cases s <;> rfl
  have hΛ : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (Λ m) = aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (S.G.law j m) := by
    intro A _ _ φ hφ m
    rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl, w306758 φ hφ, w990265]
  have key : ∀ (A : Type) [Field A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ Δ : Derivation S.k A A,
      (∀ t, Δ (φ (C t)) = φ (C (D t))) → (∀ s, Δ (φ (X s)) = 0) → φ (Λ b) ≠ 0 →
      φ Q = φ (Λ b) ^ (N + 2) * (Δ (φ (Λ l) / φ (Λ b)) -
        ∑ a, φ (C (v a)) * aeval (fun m => φ (Λ m) / φ (Λ b)) (d a l)) := by
    intro A _ _ φ hφ Δ w516347 w916667 w055743
    have w513829 : ∀ m, φ (J m) = Δ (φ (Λ m)) := by
      intro m
      rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl,
        w585222 φ hφ Δ D w516347 w916667 x]
      simp only [J, map_sum, map_mul]
    have hq := w941033 Δ (fun m => φ (Λ m)) w055743 N (fun a => d a l) (fun a => w117276 a l)
      (fun a => w954294 a l) (fun a => φ (C (v a))) l
    beta_reduce at hq
    rw [← hq]
    simp only [Q, map_sub, map_mul, map_pow, map_sum, w513829, w306758 φ hφ]
  let w652040 : MvPolynomial (Fin (S.r + 1)) L →+* M := eval₂Hom (i₁ : L →+* M) fun s => i₀ (w s)
  let w856600 : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (e s)
  have w670501 : ∀ c : S.k, w652040 (C (algebraMap S.k L c)) = algebraMap S.k M c := fun c => by
    simp [w652040, IsScalarTower.algebraMap_apply S.k S.E L, IsScalarTower.algebraMap_apply S.k S.E M]
  have w330347 : ∀ c : S.k, w856600 (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [w856600]
  have w862524 : ∀ P : MvPolynomial (Fin (S.r + 1)) L, w652040 P = 0 → w856600 P = 0 := fun P hP =>
    w648653 i₁ i₀ hi w e hwe P hP
  have w336742 : ∀ m, w856600 (Λ m) = c * x m := by
    intro m
    rw [hΛ L w856600 w330347]
    have := congrFun w960908 m
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    have w298783 : (Sum.elim (fun t => w856600 (C (x t))) fun s => w856600 (X s)) =
        Sum.elim x fun m => algebraMap S.E L (e m) := by
      funext s
      cases s <;> simp [w856600]
    rw [w298783]
  have w585917 : ∀ m, w652040 (Λ m) = aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := by
    intro m
    rw [hΛ M w652040 w670501]
    have w298783 : (Sum.elim (fun t => w652040 (C (x t))) fun s => w652040 (X s)) =
        Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s) := by
      funext s
      cases s <;> simp [w652040]
    rw [w298783]
  have hcb : w856600 (Λ b) = c := by rw [w336742, hx.2.1, mul_one]
  have hMb : w652040 (Λ b) ≠ 0 := fun h0 => hc (hcb ▸ w862524 _ h0)
  have w898992 : w652040 (Λ l₀) ≠ 0 := by
    intro h0
    apply hjl
    have := w862524 _ h0
    rw [hΛ L w856600 w330347] at this
    rw [← this]
    have w298783 : (Sum.elim (fun t => w856600 (C (x t))) fun s => w856600 (X s)) =
        Sum.elim x fun m => algebraMap S.E L (e m) := by
      funext s
      cases s <;> simp [w856600]
    rw [w298783]
  have w012778 : (w161148 - w043171).v753664 fun m => w652040 (Λ m) := by
    have h := S.G.sound M w161148 w043171 _ _ hX hW j l₀ (by rw [← w585917]; exact w898992)
    have e' : (fun m => w652040 (Λ m)) =
        fun m => aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := funext w585917
    rw [e']
    exact h
  obtain ⟨c', hc', hUy⟩ := w571957.w317189 w012778
  have w062544 : ∀ m, w652040 (Λ m) / w652040 (Λ b) = κ (ζ m / ζ b) := fun m => by
    rw [← hyc, congrFun hUy m, congrFun hUy b]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hc']
  have w187120 : w652040 Q = 0 := by
    rw [key M w652040 w670501 (w271337.restrictScalars S.k) (fun t => by simpa [w652040] using w880077 t)
      (fun s => by simpa [w652040] using w809421 (w s)) hMb]
    simp only [w062544]
    have w553929 : ∀ a, w652040 (C (v a)) = S.ω.v080867 a b (fun m => κ (ζ m / ζ b)) (w271337.restrictScalars S.k) :=
      fun a => by rw [w107972 a]; simp [w652040, v]
    simp only [w553929]
    rw [← w748713 S.homogeneous Φ hb w543378 d hd κ (w271337.restrictScalars S.k) l, sub_self, mul_zero]
  have w928854 := w862524 Q w187120
  rw [key L w856600 w330347 (D.restrictScalars S.k) (fun t => by simp [w856600]) (fun s => by simp [w856600])
    (by rw [hcb]; exact hc)] at w928854
  have hxq : ∀ m, w856600 (Λ m) / w856600 (Λ b) = x m := fun m => by
    rw [w336742, hcb, mul_div_cancel_left₀ _ hc]
  simp only [hxq] at w928854
  rcases mul_eq_zero.1 w928854 with h | h
  · exact absurd ((pow_eq_zero_iff (by omega)).1 h) (by rw [hcb]; exact hc)
  · rw [sub_eq_zero] at h
    simpa [w856600, v] using h

end w387988.w430892.w010874

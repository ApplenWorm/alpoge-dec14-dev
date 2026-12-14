module
public import Mathlib.RingTheory.Nullstellensatz
public import P.M82260
public import P.M60378

@[expose] public section

noncomputable section
namespace w387988.w430892.w806713
open MvPolynomial w473788


section Regular
variable {n E K : Type} [Field E] [Field K] [Algebra E K]

private def w317210 (ξ : n → K) (y : n → E) (w : K) (v : E) : Prop :=
  ∃ a h : MvPolynomial n E, aeval y h ≠ 0 ∧ w * aeval ξ h = aeval ξ a ∧ v * aeval y h = aeval y a

private theorem w151462 (ξ : n → K) (y : n → E) (q : MvPolynomial n E) :
    w317210 ξ y (aeval ξ q) (aeval y q) :=
  ⟨q, 1, by simp, by simp, by simp⟩

private theorem w317210.add {ξ : n → K} {y : n → E} {w₁ w₂ : K} {v₁ v₂ : E} (h₁ : w317210 ξ y w₁ v₁)
    (h₂ : w317210 ξ y w₂ v₂) : w317210 ξ y (w₁ + w₂) (v₁ + v₂) := by
  obtain ⟨a₁, d₁, hd₁, e₁, f₁⟩ := h₁
  obtain ⟨a₂, d₂, hd₂, e₂, f₂⟩ := h₂
  refine ⟨a₁ * d₂ + a₂ * d₁, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_, ?_⟩
  · simp only [map_add, map_mul]
    linear_combination aeval ξ d₂ * e₁ + aeval ξ d₁ * e₂
  · simp only [map_add, map_mul]
    linear_combination aeval y d₂ * f₁ + aeval y d₁ * f₂

private theorem w317210.v480196 {ξ : n → K} {y : n → E} {w : K} {v : E} (h : w317210 ξ y w v) :
    w317210 ξ y (-w) (-v) := by
  obtain ⟨a, d, hd, e, f⟩ := h
  exact ⟨-a, d, hd, by rw [map_neg, neg_mul, e], by rw [map_neg, neg_mul, f]⟩

private theorem w317210.mul {ξ : n → K} {y : n → E} {w₁ w₂ : K} {v₁ v₂ : E} (h₁ : w317210 ξ y w₁ v₁)
    (h₂ : w317210 ξ y w₂ v₂) : w317210 ξ y (w₁ * w₂) (v₁ * v₂) := by
  obtain ⟨a₁, d₁, hd₁, e₁, f₁⟩ := h₁
  obtain ⟨a₂, d₂, hd₂, e₂, f₂⟩ := h₂
  refine ⟨a₁ * a₂, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_, ?_⟩
  · simp only [map_mul]
    linear_combination w₂ * aeval ξ d₂ * e₁ + aeval ξ a₁ * e₂
  · simp only [map_mul]
    linear_combination v₂ * aeval y d₂ * f₁ + aeval y a₁ * f₂

private theorem w317210.v308409 {ξ : n → K} {y : n → E} (hy : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0)
    {w : K} {v : E} (h : w317210 ξ y w v) (w573381 : v ≠ 0) : w317210 ξ y w⁻¹ v⁻¹ := by
  obtain ⟨a, d, hd, e, f⟩ := h
  have ha : aeval y a ≠ 0 := by rw [← f]; exact mul_ne_zero w573381 hd
  have haK : aeval ξ a ≠ 0 := fun h0 => ha (hy a h0)
  have hw : w ≠ 0 := by
    rintro rfl
    rw [zero_mul] at e
    exact haK e.symm
  exact ⟨d, a, ha, by rw [← e, inv_mul_cancel_left₀ hw], by rw [← f, inv_mul_cancel_left₀ w573381]⟩

private theorem w676714 {ξ : n → K} {y : n → E} {g : n → K} {u : n → E}
    (hg : ∀ m, w317210 ξ y (g m) (u m)) (q : MvPolynomial n E) : w317210 ξ y (aeval g q) (aeval u q) := by
  induction q using MvPolynomial.induction_on with
  | C t => exact ⟨C t, 1, by simp, by simp, by simp⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact hp.add hq
  | mul_X p m hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact hp.mul (hg m)

private theorem w461945 {ξ : n → K} {y : n → E} (D : Derivation E K K)
    (hD : ∀ m, ∃ v, w317210 ξ y (D (ξ m)) v) (q : MvPolynomial n E) : ∃ v, w317210 ξ y (D (aeval ξ q)) v := by
  induction q using MvPolynomial.induction_on with
  | C t =>
    refine ⟨0, ?_⟩
    rw [aeval_C, D.map_algebraMap]
    exact ⟨0, 1, by simp, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨v₁, h₁⟩ := hp
    obtain ⟨v₂, h₂⟩ := hq
    exact ⟨v₁ + v₂, by rw [map_add, map_add]; exact h₁.add h₂⟩
  | mul_X p m hp =>
    obtain ⟨v₁, h₁⟩ := hp
    obtain ⟨v₂, h₂⟩ := hD m
    have hX : w317210 ξ y (ξ m) (y m) := by simpa using w151462 ξ y (X m)
    refine ⟨aeval y p * v₂ + y m * v₁, ?_⟩
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact ((w151462 ξ y p).mul h₂).add (hX.mul h₁)

private theorem w317210.map {ξ : n → K} {y z : n → E} (hy : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0)
    (hz : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval z q = 0) (σ : K →ₐ[E] K)
    (hσ : ∀ m, w317210 ξ y (σ (ξ m)) (z m)) {w : K} {v : E} (hw : w317210 ξ z w v) :
    ∃ v', w317210 ξ y (σ w) v' := by
  obtain ⟨a, d, hd, e, -⟩ := hw
  have w274796 : σ (aeval ξ d) ≠ 0 := (map_ne_zero σ).2 fun h0 => hd (hz d h0)
  have hw' : σ w = σ (aeval ξ a) * (σ (aeval ξ d))⁻¹ := by rw [← e, map_mul, mul_inv_cancel_right₀ w274796]
  rw [hw', comp_aeval_apply, comp_aeval_apply]
  exact ⟨_, (w676714 hσ a).mul ((w676714 hσ d).v308409 hy hd)⟩

private theorem v257294 [Finite n] [IsAlgClosed E] {ξ : n → K} {h : MvPolynomial n E} (hh : aeval ξ h ≠ 0) :
    ∃ y : n → E, (∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0) ∧ aeval y h ≠ 0 := by
  by_contra! H
  apply hh
  have hmem : h ∈ vanishingIdeal E (zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial n E →ₐ[E] K))) :=
    fun y hy => H y fun q hq => hy q (RingHom.mem_ker.2 hq)
  rw [vanishingIdeal_zeroLocus_eq_radical, (RingHom.ker_isPrime _).radical] at hmem
  exact RingHom.mem_ker.1 hmem

private theorem w958703 [Finite n] [IsAlgClosed E] {ξ : n → K} {f : K}
    (hf : ∀ y : n → E, (∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0) → ∃ v, w317210 ξ y f v) :
    f ∈ (aeval ξ : MvPolynomial n E →ₐ[E] K).range := by
  let J : Ideal (MvPolynomial n E) :=
    { carrier := {q | ∃ a, aeval ξ q * f = aeval ξ a}
      add_mem' := fun {p q} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, map_add, add_mul, ha, hb]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c {q} ⟨a, ha⟩ => ⟨c * a, by rw [smul_eq_mul, map_mul, map_mul, mul_assoc, ha]⟩ }
  by_cases w513829 : J = ⊤
  · obtain ⟨a, ha⟩ : (1 : MvPolynomial n E) ∈ J := w513829 ▸ Submodule.mem_top
    exact ⟨a, by simpa using ha.symm⟩
  · obtain ⟨y, hy⟩ : ∃ y : n → E, ∀ q ∈ J, aeval y q = 0 := by
      by_contra! H
      apply w513829
      have h1 : (1 : MvPolynomial n E) ∈ vanishingIdeal E (zeroLocus E J) := fun y hy' => by
        obtain ⟨q, hq, w190203⟩ := H y
        exact absurd (hy' q hq) w190203
      rw [vanishingIdeal_zeroLocus_eq_radical] at h1
      exact Ideal.radical_eq_top.1 ((Ideal.eq_top_iff_one _).2 h1)
    obtain ⟨-, a, d, hd, e, -⟩ := hf y fun q hq => hy q ⟨0, by rw [hq, zero_mul, map_zero]⟩
    exact absurd (hy d ⟨a, by rw [mul_comm]; exact e⟩) hd

end Regular

variable (S : w192698) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

private theorem w543022 (c : S.G.v294081 S.E) : S.const S.E c = c := by
  have := S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E S.E) (v294081.w627354 c)
  simp only [IsScalarTower.toAlgHom_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact v294081.v753664.ext this (v294081.w627354 c)

private theorem w855205 (τ : K ≃ₐ[S.E] K) (D : Derivation S.E K K) :
    ∃ D' : Derivation S.E K K, ∀ t, D' (τ t) = τ (D t) := by
  refine ⟨Derivation.mk' (τ.toLinearMap.comp (D.toLinearMap.comp τ.symm.toLinearMap)) fun a b => ?_, fun t => ?_⟩
  · show τ (D (τ.symm (a * b))) = a • τ (D (τ.symm b)) + b • τ (D (τ.symm a))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]
  · show τ (D (τ.symm (τ t))) = τ (D t)
    rw [AlgEquiv.symm_apply_apply]

private theorem w090746 {P : S.G.v294081 K} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h : S.ω.w402805 o ξ)
    (w704338 : P.v753664 ξ) {b : S.G.v294081 S.E} (τ : K ≃ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b)
    (D D' : Derivation S.E K K) (hD : ∀ t, D' (τ t) = τ (D t)) (a : Fin S.ω.g) :
    S.ω.v080867 a o ξ D' = τ (S.ω.v080867 a o ξ D) := by
  have h1 := S.G.w096168 S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) a (D.restrictScalars S.k)
    (D'.restrictScalars S.k) (fun t => hD t) P
  have h2 := congrFun (S.w775851 D' b) a
  change S.G.v489398 S.homogeneous a (D'.restrictScalars S.k) (S.const K b) = 0 at h2
  have e1 := S.G.w326862 S.homogeneous a (D'.restrictScalars S.k) w704338 h
  have e2 := S.G.w326862 S.homogeneous a (D.restrictScalars S.k) w704338 h
  rw [hτ, map_add, h2, add_zero, e1, e2] at h1
  exact h1

private theorem w267258 {P : S.G.v294081 K} {b : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K}
    (w660186 : S.ω.w402805 b ξ) (w704338 : P.v753664 ξ) (hgen : IntermediateField.adjoin S.E (Set.range ξ) = ⊤)
    (D : Derivation S.E K K) (v : Fin S.ω.g → S.E) (hD : S.w911943 D P = fun a => algebraMap S.E K (v a))
    {c : S.G.v294081 S.E} (τ : K ≃ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K c) (w : K) :
    D (τ w) = τ (D w) := by
  obtain ⟨D', hD'⟩ := w855205 S τ D
  have w107972 : ∀ a, S.ω.v080867 a b ξ D' = S.ω.v080867 a b ξ D := by
    intro a
    have h1 : S.ω.v080867 a b ξ D = algebraMap S.E K (v a) := by
      rw [← congrFun hD a]
      exact (S.G.w326862 S.homogeneous a (D.restrictScalars S.k) w704338 w660186).symm
    rw [w090746 S w660186 w704338 τ hτ D D' hD' a, h1, AlgEquiv.commutes]
  have w579418 : ∀ m, (D' - D) (ξ m) = 0 := by
    intro m
    refine S.spanning K b ξ w660186 ((D' - D).restrictScalars S.k) (fun a => ?_) m
    have := w107972 a
    simp only [w473788.v080867, Derivation.coe_restrictScalars, Derivation.coe_sub, Pi.sub_apply, mul_sub,
      Finset.sum_sub_distrib] at this ⊢
    rw [this, sub_self]
  have w264725 : ∀ t, (D' - D) t = 0 := by
    intro t
    have ht : t ∈ IntermediateField.adjoin S.E (Set.range ξ) := hgen ▸ IntermediateField.mem_top
    exact w671996.w715105 (D' - D) (S := Set.range ξ)
      (by rintro _ ⟨m, rfl⟩; exact w579418 m)
      (isAlgebraic_algebraMap (⟨t, ht⟩ : IntermediateField.adjoin S.E (Set.range ξ)))
  have := w264725 (τ w)
  rw [Derivation.sub_apply, sub_eq_zero, hD'] at this
  exact this.symm

private theorem v950857 {P : S.G.v294081 K} {ξ : Fin (S.r + 1) → K} (w704338 : P.v753664 ξ) {b : Fin (S.r + 1)}
    (hb : S.ω.Λ b = ∅) (w529691 : ξ b = 1) {y : Fin (S.r + 1) → S.E}
    (hy : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → aeval y q = 0) :
    ∃ p : S.G.v294081 S.E, p.v753664 y ∧ y b = 1 ∧ p ∈ S.w213036 P := by
  have hyb : y b = 1 := by
    have h := hy (X b - 1) (by simp [w529691])
    simpa [sub_eq_zero] using h
  have hρ : ∀ i, aeval y (S.ρ i) = 0 := fun i => by
    have h := hy (map (algebraMap S.k S.E) (S.ρ i))
      (by rw [aeval_map_algebraMap]; exact w704338.v754373 S.homogeneous i)
    rwa [aeval_map_algebraMap] at h
  obtain ⟨p, hp⟩ := w473788.v294081.w345183 (ω := S.ω) S.homogeneous hρ ⟨b, hb, by rw [hyb]; exact one_ne_zero⟩
  exact ⟨p, hp, hyb, (w473788.v294081.w486827 w704338 hp w529691 hyb).2 hy⟩

private theorem w325410 {P : S.G.v294081 K} {ξ : Fin (S.r + 1) → K} (w704338 : P.v753664 ξ) {a : S.G.v294081 S.E}
    {α : Fin (S.r + 1) → S.E} (ha : a.v753664 α)
    (hα : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → aeval α q = 0) (c : S.G.v294081 S.E) :
    ∃ L : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
      (P + S.const K c).v753664 (fun m => aeval ξ (L m)) ∧ (a + c).v753664 fun m => aeval α (L m) := by
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨φ, hφ⟩ := w883088.w116598 (E := S.E) ξ α hα
  obtain ⟨J, w513829, hc⟩ := S.w255103 A.val Subtype.val_injective φ
  let w714578 : Fin (S.r + 1) → A := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have w564164 : (fun l => φ (w714578 l)) = α := funext hφ
  have hPa : (P, a) ∈ J := (w513829 P a).2 ⟨w714578, w704338, by rw [w564164]; exact ha⟩
  have hsum : (P + S.const K c, a + c) ∈ J := by
    have h := J.add_mem hPa (hc c)
    rwa [Prod.mk_add_mk, w543022] at h
  obtain ⟨z, w922698, hz2⟩ := (w513829 _ _).1 hsum
  choose L hL using fun m => (z m).2
  have w811480 : ∀ m, z m = aeval w714578 (L m) := fun m =>
    Subtype.ext (by rw [← hL m]; exact (comp_aeval_apply w714578 A.val (L m)).symm)
  refine ⟨L, ?_, ?_⟩
  · have e : (fun m => aeval ξ (L m)) = fun l => A.val (z l) := funext fun m => hL m
    rw [e]
    exact w922698
  · have e : (fun m => aeval α (L m)) = fun l => φ (z l) := funext fun m => by
      rw [w811480 m, comp_aeval_apply, w564164]
    rw [e]
    exact hz2

private theorem w081632 {P : S.G.v294081 K} (hP : S.v129616 P) (H : AddSubgroup (S.G.v294081 S.E))
    (hH : S.w213036 P = (H : Set (S.G.v294081 S.E))) (D : Derivation S.E K K) (v : Fin S.ω.g → S.E)
    (hD : S.w911943 D P = fun a => algebraMap S.E K (v a)) {b : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K}
    (w660186 : S.ω.w402805 b ξ) (w704338 : P.v753664 ξ) (hgen : IntermediateField.adjoin S.E (Set.range ξ) = ⊤)
    (l : Fin (S.r + 1)) {y : Fin (S.r + 1) → S.E}
    (hy : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → aeval y q = 0) :
    ∃ v', w317210 ξ y (D (ξ l)) v' := by
  classical
  obtain ⟨p, hp, hyb, w487474⟩ := v950857 S w704338 w660186.1 w660186.2.1 hy
  have hK : ∀ w : K, ∃ a d : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ d ≠ 0 ∧ w * aeval ξ d = aeval ξ a := by
    intro w
    have hw : w ∈ IntermediateField.adjoin S.E (Set.range ξ) := hgen ▸ IntermediateField.mem_top
    obtain ⟨a, d, rfl⟩ := (IntermediateField.mem_adjoin_range_iff S.E ξ w).1 hw
    by_cases hd : aeval ξ d = 0
    · exact ⟨0, 1, by simp, by simp [hd]⟩
    · exact ⟨a, d, hd, div_mul_cancel₀ _ hd⟩
  choose w173738 w015032 hda w020230 using fun m => hK (D (ξ m))
  obtain ⟨z, hz, w333658⟩ := v257294 (ξ := ξ) (h := ∏ m, w015032 m) (by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun m _ => hda m)
  rw [map_prod, Finset.prod_ne_zero_iff] at w333658
  obtain ⟨g, hg, hzb, w429106⟩ := v950857 S w704338 w660186.1 w660186.2.1 hz
  have hDz : ∀ m, ∃ v', w317210 ξ z (D (ξ m)) v' := fun m =>
    ⟨aeval z (w173738 m) / aeval z (w015032 m), w173738 m, w015032 m, w333658 m (Finset.mem_univ m), w020230 m,
      div_mul_cancel₀ _ (w333658 m (Finset.mem_univ m))⟩
  have hc : p - g ∈ S.w885065 P := by
    rw [S.w594019]
    intro q hq
    rw [hH] at hq w487474 w429106 ⊢
    exact H.add_mem hq (H.sub_mem w487474 w429106)
  obtain ⟨T, hT⟩ := w192698.v129616.w428862 S hP
  let c : S.w885065 P := ⟨p - g, hc⟩
  let τ := T (.ofAdd c)
  let σ := T (.ofAdd (-c))
  have hστ : ∀ w, σ (τ w) = w := by
    intro w
    have h1 : σ * τ = 1 := by rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
    rw [← AlgEquiv.mul_apply, h1, AlgEquiv.one_apply]
  have w737205 : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K (p - g) := hT c
  have w996284 : S.G.map S.homogeneous ((σ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K (-(p - g)) :=
    hT (-c)
  obtain ⟨L, w831488, hL2⟩ := w325410 S w704338 hg hz (p - g)
  rw [show g + (p - g) = p by abel] at hL2
  obtain ⟨u, hu, w161208⟩ := hp.w317189 hL2
  have w836084 : aeval z (L b) ≠ 0 := by
    have h := congrFun w161208 b
    simp only [Pi.smul_apply, smul_eq_mul, hyb, mul_one] at h
    rw [h]
    exact hu
  have w597884 : (P + S.const K (p - g)).v753664 fun m => τ (ξ m) := by
    rw [← w737205]
    exact S.G.w508735 S.homogeneous _ w704338
  obtain ⟨w, -, hwe⟩ := w831488.w317189 w597884
  have hwb : w * aeval ξ (L b) = 1 := by
    have h := congrFun hwe b
    simp only [Pi.smul_apply, smul_eq_mul, w660186.2.1, map_one] at h
    exact h.symm
  have w642605 : τ (ξ l) = aeval ξ (L l) * (aeval ξ (L b))⁻¹ := by
    have h := congrFun hwe l
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [h, eq_inv_of_mul_eq_one_left hwb, mul_comm]
  have w475834 : ∃ v', w317210 ξ z (τ (D (ξ l))) v' := by
    rw [← w267258 S w660186 w704338 hgen D v hD τ w737205, w642605, Derivation.leibniz, Derivation.leibniz_inv]
    obtain ⟨v₁, h₁⟩ := w461945 D hDz (L l)
    obtain ⟨v₂, h₂⟩ := w461945 D hDz (L b)
    have hi := (w151462 ξ z (L b)).v308409 hz w836084
    simp only [smul_eq_mul, pow_two]
    exact ⟨_, ((w151462 ξ z (L l)).mul ((hi.mul hi).v480196.mul h₂)).add (hi.mul h₁)⟩
  obtain ⟨M, hM1, hM2⟩ := w325410 S w704338 hp hy (-(p - g))
  rw [show p + -(p - g) = g by abel] at hM2
  obtain ⟨u', hu', w344452⟩ := hg.w317189 hM2
  have w975856 : ∀ m, aeval y (M m) = u' * z m := fun m => by
    have h := congrFun w344452 m
    simpa only [Pi.smul_apply, smul_eq_mul] using h
  have w786965 : (P + S.const K (-(p - g))).v753664 fun m => σ (ξ m) := by
    rw [← w996284]
    exact S.G.w508735 S.homogeneous _ w704338
  obtain ⟨w', -, w967355⟩ := hM1.w317189 w786965
  have w135824 : w' * aeval ξ (M b) = 1 := by
    have h := congrFun w967355 b
    simp only [Pi.smul_apply, smul_eq_mul, w660186.2.1, map_one] at h
    exact h.symm
  have w751958 : ∀ m, w317210 ξ y ((σ : K →ₐ[S.E] K) (ξ m)) (z m) := by
    intro m
    have h := congrFun w967355 m
    simp only [Pi.smul_apply, smul_eq_mul] at h
    have hMb : aeval y (M b) ≠ 0 := by rw [w975856, hzb, mul_one]; exact hu'
    have w694113 : z m = aeval y (M m) * (aeval y (M b))⁻¹ := by
      rw [w975856, w975856, hzb, mul_one, mul_comm u', mul_inv_cancel_right₀ hu']
    show w317210 ξ y (σ (ξ m)) (z m)
    rw [h, eq_inv_of_mul_eq_one_left w135824, mul_comm, w694113]
    exact (w151462 ξ y (M m)).mul ((w151462 ξ y (M b)).v308409 hy hMb)
  obtain ⟨v₀, h₀⟩ := w475834
  obtain ⟨v', h'⟩ := h₀.map hy hz (σ : K →ₐ[S.E] K) w751958
  exact ⟨v', by simpa only [AlgEquiv.coe_algHom, hστ] using h'⟩

theorem w757848 {P : S.G.v294081 K} (hP : S.v129616 P) (H : AddSubgroup (S.G.v294081 S.E))
    (hH : S.w213036 P = (H : Set (S.G.v294081 S.E))) (D : Derivation S.E K K) (v : Fin S.ω.g → S.E)
    (hD : S.w911943 D P = fun a => algebraMap S.E K (v a)) {x : Fin (S.r + 1) → K} (hx : P.v753664 x)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (hxb : x b ≠ 0) (l : Fin (S.r + 1)) :
    D (x l / x b) ∈ Algebra.adjoin S.E (Set.range fun j => x j / x b) := by
  set ξ : Fin (S.r + 1) → K := fun j => x j / x b
  have w704338 : P.v753664 ξ := by
    have h := hx.smul (inv_ne_zero hxb)
    convert h using 1
    funext j
    simp [ξ, div_eq_inv_mul]
  have w529691 : ξ b = 1 := div_self hxb
  have w660186 : S.ω.w402805 b ξ := ⟨hb, w529691, fun i => w704338.v754373 S.homogeneous i⟩
  have hgen := w192698.v129616.w477668 S hP w704338 w529691
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact w958703 fun y hy => w081632 S hP H hH D v hD w660186 w704338 hgen l hy

end w387988.w430892.w806713

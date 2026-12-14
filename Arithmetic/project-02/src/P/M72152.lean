import P.M84505

noncomputable section
namespace w439130.v240138.w692647
open w563048.V Module IntermediateField Polynomial WithZero w285463 w478512 w705092
open scoped Classical LaurentSeries

namespace w633274

theorem w990966 {k M : Type} [Field k] [Field M] [Algebra k M] (j : M →ₐ[k] k⸨X⸩) (a : k⸨X⸩) :
    a ∈ w801563 j ↔ ∃ f, Field.w096939 j f ∧ j f = a := by
  refine ⟨fun h => ?_, fun ⟨f, h, e⟩ => Algebra.subset_adjoin ⟨f, h, e⟩⟩
  replace h : a ∈ Algebra.adjoin k (j '' {f | Field.w096939 j f}) := h
  induction h using Algebra.adjoin_induction with
  | mem _ h => exact h
  | algebraMap c => exact ⟨_, fun _ h _ => h c, j.commutes c⟩
  | add _ _ _ _ h h' =>
    obtain ⟨f, h, rfl⟩ := h
    obtain ⟨g, h', rfl⟩ := h'
    exact ⟨f + g, fun W a b => add_mem (h W a b) (h' W a b), map_add _ _ _⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨f, h, rfl⟩ := h
    obtain ⟨g, h', rfl⟩ := h'
    exact ⟨f * g, fun W a b => mul_mem (h W a b) (h' W a b), map_mul _ _ _⟩

def v714144 (k : Type) [Field k] : k⸨X⸩ →*₀ k where
  toFun := HahnSeries.leadingCoeff
  map_zero' := HahnSeries.leadingCoeff_zero
  map_one' := HahnSeries.leadingCoeff_one
  map_mul' x y := HahnSeries.leadingCoeff_mul x y

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : v921748 K L} {J : L →ₐ[K] K⸨X⸩}

theorem v490586 (h : ∀ f, x.1 f ≤ 1 ↔ 0 ≤ (J f).order) {τ : L} (hτ : (J τ).order = 1) (z : L) :
    (J z).order = x.v121985 z := by
  have t0 : τ ≠ 0 := fun e => by simp [e] at hτ
  have ne : ∀ {z : L}, z ≠ 0 → J z ≠ 0 := fun e => (map_ne_zero J).2 e
  have w857491 : ∀ n : ℤ, (J (τ ^ n)).order = n := fun n => by
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · simp [HahnSeries.order_pow, hτ]
    · rw [zpow_neg, map_inv₀, w563771.w857460 (ne (zpow_ne_zero _ t0))]
      simp [HahnSeries.order_pow, hτ]
  have one : ∀ z ≠ 0, (J z).order = 0 → x.v121985 z = 0 := fun z z0 e => by
    have a := (x.w866371 z).2 ((h z).2 e.ge)
    have b := (x.w866371 z⁻¹).2 ((h _).2 (by rw [map_inv₀, w563771.w857460 (ne z0), e, neg_zero]))
    rw [← zpow_neg_one, x.w674486] at b
    omega
  have key : ∀ z ≠ 0, x.v121985 z = (J z).order * x.v121985 τ := fun z z0 => by
    have p := zpow_ne_zero (-(J z).order) t0
    have := one _ (mul_ne_zero z0 p) (by rw [map_mul, HahnSeries.order_mul (ne z0) (ne p), w857491, add_neg_cancel])
    rw [x.v232594 z0 p, x.w674486] at this
    linarith
  have e := key _ x.w622521.2.2
  rw [x.w622521.2.1] at e
  have e' := Int.eq_one_of_mul_eq_one_left ((x.w866371 τ).2 ((h τ).2 (by omega))) e.symm
  rcases eq_or_ne z 0 with rfl | z0
  · simp [v921748.v121985]
  · rw [key z z0, e', mul_one]

theorem w362701 (h : ∀ z, (J z).order = x.v121985 z) {z : L} (hz : x.v121985 z = 0) : x.ev z = v714144 K (J z) := by
  refine x.w362701 ?_
  set w := z - algebraMap K L (v714144 K (J z)) with hw
  rcases eq_or_ne w 0 with e | w579066
  · simp [e]
  rw [← x.v456744 w579066, ← h]
  by_contra! c
  refine w563771.w140173 ((map_ne_zero J).2 w579066) ?_
  generalize (J w).order = n at c
  rw [hw, map_sub, J.commutes, w563771.w355831 K K, HahnSeries.coeff_sub, HahnSeries.C_apply]
  rcases c.eq_or_lt with rfl | c
  · rw [HahnSeries.coeff_single_same, sub_eq_zero]
    change _ = (J z).leadingCoeff
    rw [HahnSeries.leadingCoeff_eq, h, hz]
  · rw [HahnSeries.coeff_single_of_ne c.ne, sub_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rwa [h, hz])

theorem w601290 : ∃ τ, x.v121985 τ = 1 ∧ v714144 K (J τ) = 1 := by
  have c : v714144 K (J x.u) ≠ 0 := (_root_.map_ne_zero _).2 ((map_ne_zero J).2 x.w622521.2.2)
  refine ⟨algebraMap K L (v714144 K (J x.u))⁻¹ * x.u, ?_, ?_⟩
  · rw [x.v232594 (by simpa using x.w622521.2.2) x.w622521.2.2, x.w621130, x.w622521.2.1, zero_add]
  · rw [map_mul, map_mul, J.commutes, w563771.w355831 K K]
    change HahnSeries.leadingCoeff _ * _ = _
    rw [HahnSeries.C_apply, HahnSeries.leadingCoeff_of_single]
    exact inv_mul_cancel₀ c

theorem w741378 [IsAlgClosed K] [w523590 K L] (h : ∀ z, (J z).order = x.v121985 z) (z : L) :
    Field.w096939 J z ↔ ∀ P ≠ x, P.1 z ≤ 1 := by
  refine ⟨fun H P hP => ?_, fun H W hW ⟨y, hy, hy'⟩ => ?_⟩
  · obtain ⟨w, a, b⟩ := w821339 hP.symm
    refine H P.1.valuationSubring (w425345 P) ⟨w, b.le, ?_⟩
    rw [h, ← not_le, x.w866371, not_le]
    exact a
  · rcases eq_or_ne W ⊤ with rfl | t
    · trivial
    obtain ⟨P, hP⟩ := w336342 W t hW
    refine (hP z).2 (H P ?_)
    rintro rfl
    rw [h, ← not_le, P.w866371] at hy'
    exact hy' ((hP y).1 hy)

theorem w405425 [IsAlgClosed K] [w523590 K L] {F : Type} [Field F] [Algebra F K] (A : Subalgebra F F⸨X⸩)
    [Algebra.FiniteType F A] (ψ : A →+* L) (h : ∀ z, (J z).order = x.v121985 z)
    (hψ : ∀ a, J (ψ a) = w563771.w873683 F K a) (hA : w801563 J = v973109 A K) :
    ∃ τ, w774392 A ψ x τ := by
  obtain ⟨τ, h1, h2⟩ := w601290 (x := x) (J := J)
  have t0 : τ ≠ 0 := fun e => by simp [e] at h2
  have hA' : w801563 J = (Algebra.adjoin K (Set.range ψ)).map J := by
    rw [hA, AlgHom.map_adjoin]
    change Algebra.adjoin K ((fun y : F⸨X⸩ => y.map (algebraMap F K)) '' A) = _
    congr 1
    ext s
    exact ⟨fun ⟨a, b, e⟩ => ⟨_, ⟨⟨a, b⟩, rfl⟩, (hψ _).trans e⟩, fun ⟨_, ⟨a, rfl⟩, e⟩ => ⟨a, a.2, (hψ a).symm.trans e⟩⟩
  have hm : ∀ z, z ∈ Algebra.adjoin K (Set.range ψ) ↔ ∀ P ≠ x, P.1 z ≤ 1 := fun z => by
    rw [← w741378 h]
    refine ⟨fun H => ?_, fun H => ?_⟩
    · obtain ⟨f, a, e⟩ := (w990966 J (J z)).1 (hA' ▸ ⟨z, H, rfl⟩)
      exact J.injective e ▸ a
    · obtain ⟨f, a, e⟩ : J z ∈ (Algebra.adjoin K (Set.range ψ)).map J := hA' ▸ (w990966 J (J z)).2 ⟨z, H, rfl⟩
      exact J.injective e ▸ a
  have o : ∀ a, x.v121985 (ψ a) = a.1.order := fun a => by rw [← h, hψ, w563771.w602074]
  refine ⟨τ, fun c => J.injective ?_, ‹_›, h1, fun a => ⟨o a, ?_⟩,
    fun a => (hm _).1 (Algebra.subset_adjoin ⟨a, rfl⟩), fun k z hz => ?_⟩
  · change J _ = J _
    rw [hψ, J.commutes, Subalgebra.coe_algebraMap, AlgHom.commutes, w563771.w355831 K K,
      w563771.w355831 F K]
    rfl
  · rw [w362701 h, map_div₀, map_div₀, map_zpow₀, map_zpow₀, h2, one_zpow, div_one, hψ]
    · change (w563771.w873683 F K a).leadingCoeff = _
      rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, w563771.w602074]
      rfl
    · rcases eq_or_ne (ψ a) 0 with e | e
      · simp [e, v921748.v121985]
      · rw [div_eq_mul_inv, ← zpow_neg, x.v232594 e (zpow_ne_zero _ t0), x.w674486, o, h1]
        ring
  · have : z ∈ (Algebra.adjoin K (Set.range ψ)).toSubmodule := (hm z).2 fun P hP => by
      simpa [hP] using w459524.1 hz P
    rw [Algebra.adjoin_eq_span] at this
    refine Submodule.span_mono ?_ this
    exact (Submonoid.closure_le (S := ψ.range.toSubmonoid)).2 subset_rfl

end w633274
open w633274

theorem w146990 (_h : w353821) : w692647.w105604 := by
  intro K L _ _ _ _ _ _ F _ _ _ _ P ι m x y j I G hj hI
  let _ : Algebra P.C.field L := ι.toAlgebra
  let _ : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F P.C.field L := .of_algebraMap_eq fun c => (G.const c).symm
  obtain ⟨J, h1, h2, h3⟩ := w563771 v480369 (w025514 v480369) F P.C.field K L
    (w519636.words' F P.C).1 ‹_› G.top j hj.1
  obtain ⟨hA, I', hI', -, -, hd⟩ := w519636.w307904 F P j hj
  choose g hg using fun a : w801563 j => ((w990966 j a).1 a.2).imp fun _ h => h.2
  have inj : Function.Injective j := j.injective
  let φ : w801563 j →+* P.C.field :=
    { toFun := g
      map_one' := inj (by simp [hg])
      map_mul' := fun a b => inj (by simp [hg])
      map_zero' := inj (by simp [hg])
      map_add' := fun a b => inj (by simp [hg]) }
  obtain ⟨t, ht⟩ := hj.1
  have ho := v490586 (x := x) (h3 x.1.valuationSubring fun f => (G.point f).trans (hj.2 f).symm) (τ := ι t)
    ((congrArg _ (h1 t)).trans ((w563771.w602074 F K _).trans ht))
  have := hA.1
  obtain ⟨τ, hτ⟩ := w405425 (w801563 j) (ι.comp φ) ho
    (fun a => (h1 (g a)).trans (congrArg (w563771.w873683 F K) (hg a))) h2
  obtain rfl : I = I' := Ideal.ext fun a => (hI _ a (hg a)).trans (hI' _ a (hg a)).symm
  exact ⟨_, τ, hτ, G.degree.trans hd.symm, fun a ha => G.divisor _ ((hI _ a (hg a)).1 ha)⟩

end w439130.v240138.w692647

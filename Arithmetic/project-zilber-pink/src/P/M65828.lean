import P.M63304
import P.M83979
import P.M58197

set_option autoImplicit false
noncomputable section
namespace w175273.G
open w581521 w581521.L w175273.L w892357 MvPolynomial Matrix
open w810138.F (v343061 v556251 w704162)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : w892357 g} {l : B.L r}

theorem w879393 (a : w481439) {𝔩 : w810138.Lie (g + r)} (p : ∀ A ∈ 𝔩, w228282.w155687 A) : ∃ 𝔮 : w810138.Lie (g + r), (∀ A ∈ 𝔮, w228282.w155687 A) ∧ 𝔩 ≤ 𝔮 ∧
    𝔮 ≤ 𝔩.normalizer ∧ ∀ T, w228282.w496948 𝔩 T ↔ w228282.w668408 𝔮 T := by
  obtain ⟨𝔭, p1, p2⟩ := (a.l.w556812 g r).2.1
  exact ⟨𝔭 ⊓ 𝔩.normalizer, fun A h => (p1 A).1 h.1, le_inf (fun A h => (p1 A).2 (p A h)) 𝔩.le_normalizer, inf_le_right, fun T =>
    ⟨fun h => (p2 T h.1).1.w682124 a.l h, fun h => (((a.l.w556812 g r).2.2 T h.1).2.2.2.1 _ p).2 ((h.w731507 a.l).trans inf_le_right)⟩⟩
theorem w270796 (a : w481439) (w318025 : w262357) {x x₁ : B.P r} (n : w496948 l x) (n₁ : w496948 l x₁) : w457948 l x = w457948 l x₁ := by
  obtain ⟨𝔮, -, w087246, w105579, w564880⟩ := w879393 a n.1.2.1
  obtain ⟨w271382, w200115, -, s, -⟩ := a.l.w862524 g r _ l.1 ⊥ _ ((w564880 _).1 n₁.1) w087246 w105579 (w163321 a _)
  obtain ⟨T, w247127, w187560, -⟩ := s.ex _ ((w564880 _).1 n.1)
  obtain ⟨T', w850106, w392929, -⟩ := s.ex _ ((w564880 _).1 n₁.1)
  have e2 := (a.l.w536013 g r _ _ _ ⊥ _ _ _ s (w163321 a _) ((w564880 _).1 n.1) w247127 w187560).2.1
  have w033666 := (a.l.w536013 g r _ _ _ ⊥ _ _ _ s (w163321 a _) ((w564880 _).1 n₁.1) w850106 w392929).2.1
  have w574061 := ((w564880 _).1 n.1).w796677 a.l ((w564880 _).1 n₁.1)
  have w727708 := w187560.w796677 a.l w392929
  obtain ⟨c1, c2, -⟩ := w015639 (B := B) a w318025 n.1
  obtain ⟨d1, d2, -⟩ := w015639 (B := B) a w318025 n₁.1
  have w915672 := w098722 c1 d1.1
  have w905775 := w098722 d1 c1.1
  have w383179 := w098722 (w997254 a w318025 n).1 n₁.2.1
  have w550517 := w098722 (w997254 a w318025 n₁).1 n.2.1
  rw [L.w796677 a n.1.2.1, L.w796677 a n.1.2.1]; omega
theorem w111110 {E E₂ : w063846} {f f' : Fin E.n → Fin E₂.n} (i : L.w529675 E₂ E f) (i' : L.w529675 E₂ E f') {U : w508236 E.n} (s : E.Sub U) :
    ∃ G, E₂.Sub G ∧ ∀ z, z ∈ w398963 G ↔ (∀ x ∈ U, ad E.L ℝ (z ∘ f) *ᵥ w729349 x ∈ w398963 U) ∧ z ∘ f' - z ∘ f ∈ w398963 U := by
  refine ⟨w601501 f (w225675 E U U) ⊓ U.comap (LinearMap.funLeft ℚ ℚ f' - LinearMap.funLeft ℚ ℚ f),
    fun a u b v => ⟨i.v121055 (w600698 le_rfl) a u.1 b v.1, ?_⟩, fun z => ?_⟩
  · have u1 : a ∘ f' - a ∘ f ∈ U := u.2
    have v1 : b ∘ f' - b ∘ f ∈ U := v.2
    show (ad E₂.L ℚ a *ᵥ b) ∘ f' - (ad E₂.L ℚ a *ᵥ b) ∘ f ∈ U
    rw [i, i']
    convert add_mem (s _ u1 _ v1) (sub_mem (u.1 _ v1) (v.1 _ u1)) using 1
    show _ = _ + (ad E.L ℚ (a ∘ f) *ᵥ _ - ad E.L ℚ (b ∘ f) *ᵥ _)
    rw [w605519 (b ∘ f)]
    simp only [w550753, sub_mulVec, mulVec_sub]; abel
  · rw [w442435, Submodule.mem_inf, w954870, w383994]
    simp only [w990276]
    refine and_congr_right fun _ => forall_congr' fun φ => Iff.of_eq (congrArg (· ∈ U) (funext fun k => ?_))
    simp [LinearMap.funLeft_apply]

theorem w152799 (a : w481439) (y₀ : w281848) (rel : w954978) : w294480 fun g r M _ _ B κ _ θ => ∀ c₀ (l : B.L r),
    ∃ 𝓡 : Finset (MvPolynomial ((w228282.w247873 g r M × κ) ⊕ w228282.w247873 g r M × κ) ℂ), ∀ p ∈ B.X r, ∀ q ∈ B.X r, w228768 (w228282.co M) θ p c₀ ≠ 0 →
      w228768 (w228282.co M) θ q c₀ ≠ 0 → ((∀ f ∈ 𝓡, eval (Sum.elim (v343061 (w228768 (w228282.co M) θ) c₀ p) (v343061 (w228768 (w228282.co M) θ) c₀ q)) f = 0) ↔
        ∃ y, w496948 l y ∧ p ∈ w059429 M {y} ∧ q ∈ w059429 M (v460018 l y)) := fun g =>
  w228282.w143928.mono (w228282.w143928.v873474 (rel g) (a.b.w866508 g)) fun M _ ⟨rel, mu⟩ r _ _ h3 B κ _ θ 𝒯 b c₀ l => by
  by_cases ex : ∃ y, w496948 l y
  swap
  · exact ⟨{1}, fun p _ q _ _ _ => ⟨fun h => (one_ne_zero ((map_one _).symm.trans (h 1 (Finset.mem_singleton_self _)))).elim,
      fun ⟨y, h, _⟩ => (ex ⟨y, h⟩).elim⟩⟩
  obtain ⟨x₁, n₁⟩ := ex
  obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
  obtain ⟨𝔮, q0, w087246, w105579, w564880⟩ := w879393 a n₁.1.2.1
  obtain ⟨𝔥, w707706⟩ := (a.l.w055765 g r g r).2.2.2 _ l.1 𝔮 q0 w087246 w105579 le_rfl
  obtain ⟨E₂, e₂, h₂⟩ := y₀.pd B.E B.E
  obtain ⟨G, g1, g2⟩ := w111110 (w578466 h₂) (w075962 h₂) n₁.2.2.1
  obtain ⟨T, t1, t2⟩ := rel h3 r _ _ 𝒟 𝒟 B B E₂ e₂ 𝔥 G _ _ _ _ _ _ ⊤ h₂ b b le_top (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    fun Y hY => by
      obtain ⟨T, T', e, a1, a2, a3⟩ := (w707706 Y).1 hY
      refine ⟨T, T', e, fun Z z Z' z' => (w707706 _).2 ⟨Z, Z', rfl, a1.w784722.1 (w228282.w208748 (w163321 a _) _ z),
        a2.w784722.1 (w228282.w208748 (w163321 a _) _ z'), z'.1, ?_⟩⟩
      simpa using sub_mem (add_mem (w228282.w819045 (w163321 a _) z'.2) a3.2) (w228282.w819045 (w163321 a _) z.2)
  have w731930 : ∀ z z', v033979 B B e₂ 𝔥 G z z' ↔ w496948 l z ∧ z' ∈ v460018 l z := fun z z' => by
    have w358612 := g2 (w234091.v780494 e₂ (B.v687841 z) (B.v687841 z'))
    rw [w578995, w349374] at w358612
    refine ⟨fun ⟨c1, c2, _, w915672⟩ => ?_, fun w => ⟨(w707706 _).2 ⟨_, _, rfl, (w564880 _).1 w.1.1,
      ((w564880 _).1 w.1.1).w784722.1 (w228282.w208748 w087246 _ w.2.1), w.2.1⟩, (h₂.2.1 _ _).2 ⟨w.1.2.1, w.2.2.1⟩, g1, w358612.2 ⟨w.1.2.2.2, w.2.2.2⟩⟩⟩
    obtain ⟨T, T', e, a1, -, a3⟩ := (w707706 _).1 c1
    obtain ⟨rfl, rfl⟩ := w857999 e
    obtain ⟨m1, w066881⟩ := (h₂.2.1 _ _).1 c2
    exact ⟨⟨(w564880 _).2 a1, m1, n₁.2.2.1, (w358612.1 w915672).1⟩, a3, w066881, (w358612.1 w915672).2⟩
  obtain ⟨d, hd⟩ : ∃ d, ∀ i, (𝒟.α i).degree = d := (isEmpty_or_nonempty _).elim (fun h => ⟨0, h.elim⟩) fun ⟨i⟩ => ⟨_, fun k => (𝒟.hom k i).1⟩
  let w044465 := fun i : Fin 𝒟.n × κ => rename (·, c₀.2) (monomial (𝒟.α i.1) (1 : ℂ)) * .X (c₀.1, i.2)
  have w337609 : ∀ p, w228768 (w228282.co M) θ p c₀ ≠ 0 → ∃ s, s ≠ 0 ∧ ∀ i, eval (v343061 (w228768 (w228282.co M) θ) c₀ p) (w044465 i) = s * w228768 𝒟.θ θ p i := fun p n =>
    have n := mul_ne_zero_iff.1 n
    ⟨_, mul_ne_zero (pow_ne_zero d (inv_ne_zero n.1)) (inv_ne_zero n.2), fun i => by
      rw [map_mul, eval_rename, eval_X, show v343061 (w228768 (w228282.co M) θ) c₀ p ∘ (·, c₀.2) = (w228282.co M p.1 c₀.1)⁻¹ • w228282.co M p.1 from
        funext fun k => (mul_div_mul_right _ _ n.2).trans (div_eq_inv_mul _ _), w581521.G.hom (isHomogeneous_monomial _ (hd _)), eval_monomial,
        one_mul, show v343061 (w228768 (w228282.co M) θ) c₀ p (c₀.1, i.2) = _ from (mul_div_mul_left _ _ n.1).trans (div_eq_inv_mul _ _),
        mul_mul_mul_comm]
      rfl⟩
  choose! k P hP using t1
  obtain ⟨𝓡, w307048⟩ := w581521.G.w466859 ((fun F => bind₁ (fun i => rename Sum.inl (w044465 i.1) * rename Sum.inr (w044465 i.2)) (@P F)) '' T)
  refine ⟨𝓡, fun p hp q hq p0 q0 => (w307048 _).trans (Iff.trans ?_ ((Set.ext_iff.1 t2 (p, q)).symm.trans ?_))⟩
  · obtain ⟨s, s0, e⟩ := w337609 p p0
    obtain ⟨s', s1, e'⟩ := w337609 q q0
    refine Set.forall_mem_image.trans ((forall₂_congr fun F u => ?_).trans (and_iff_right ⟨hp, hq⟩).symm)
    simp only [w228282.w979088, map_mul, w581521.G.w130823, w581521.G.w300128, e, e', mul_mul_mul_comm s]
    rw [congrFun (hP u).2.2 (p, q)]
    exact (iff_of_eq (congrArg (· = 0) (w581521.G.hom (hP u).1 (s * s') _))).trans (mul_eq_zero.trans
      (or_iff_right (pow_ne_zero _ (mul_ne_zero s0 s1))))
  · simp only [Set.mem_setOf_eq, w731930]
    refine ⟨fun ⟨_, z, c1, z', c2, w915672, w905775⟩ => ?_, fun ⟨y, c1, c2, w915672⟩ => ?_⟩
    · obtain ⟨_, rfl, d1, -⟩ := w568053 a (Set.singleton_subset_iff.2 hp) c1
      obtain ⟨_, rfl, d2, -⟩ := w568053 a (Set.singleton_subset_iff.2 hq) c2
      exact ⟨z, w915672, d1, w253176 (Set.singleton_subset_iff.2 w905775) d2⟩
    · obtain ⟨_, rfl, d1, -⟩ := w568053 a (Set.singleton_subset_iff.2 (w579889 c1.1.1 c1.2.1)) c2
      obtain ⟨z', d2, d3, -⟩ := w568053 a (fun z u => w579889 u.1.1 u.2.1) w915672
      exact ⟨⟨hp, hq⟩, _, d1, z', d3, c1, d2⟩
end w175273.G

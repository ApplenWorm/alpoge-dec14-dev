import P.M09193
import P.M81896
import P.M55608

noncomputable section
namespace w439130.w285463
open CategoryTheory AlgebraicGeometry IntermediateField v861911 w285463.v296206 w285463.v296206.v287062

namespace v174531
variable {E : Type} [Field E] [NumberField E]

theorem v412643 (b : w997902) {C : w285463 E} (g : C.w236986 = 0) {W} (w : w062003 (C := C) W) (y : Fin 3 → C.v294081)
    (hy : Function.Injective y) : ∃ v, Transcendental E v ∧ E⟮v⟯ = ⊤ ∧
      ∀ k, (W (y k).v903378).valuation (v395425 v k) < 1 := by
  obtain ⟨u, f, hu, pole, -⟩ : ∃ (u : C.field) (f : Polynomial E), E⟮u⟯ = ⊤ ∧ u ∉ w461946 (y 2).v903378 ∧ _ :=
    ((b.w430693 E).1 ⟨C, y 2, ∅, by simp, by simp⟩).1.1 g
  replace pole := mt (w.mem _ _).2 pole
  have ne : ∀ j k, W (y j).v903378 = W (y k).v903378 → j = k := fun j k e => hy (w.centre _ _ (w.inj e))
  have val : ∀ k ≠ 2, ∃ a, (W (y k).v903378).valuation (u - algebraMap E _ a) < 1 := fun k hk => by
    have m : u ∈ W (y k).v903378 := by_contra fun n =>
      hk (ne _ _ (v633342 (w660410 hu) (w.base _) (w.base _) (w688817 n) (w688817 pole)))
    obtain ⟨a, ha⟩ := w092835 (p := (y k).1) ((w.mem _ _).2 m)
    have m' := (w.mem _ _).2 (sub_mem m (w.base _ a))
    exact ⟨a, (w.v269580 m').2 fun h =>
      (((b.w546907 C.X).1 _).2.2 _ m').1 h (((b.w207791 E C).2.2 (y k) u a).1 ha)⟩
  obtain ⟨α, hα⟩ := val 0 (by decide)
  obtain ⟨β, hβ⟩ := val 1 (by decide)
  have n : β - α ≠ 0 := fun e => by
    obtain rfl := sub_eq_zero.1 e
    exact absurd (ne _ _ (v633342 (w623899 hu β) (w.base _) (w.base _) hα hβ)) (by decide)
  have n' : algebraMap E C.field (β - α) ≠ 0 := (map_ne_zero _).2 n
  obtain ⟨v, w573381⟩ : ∃ v, v = (u - algebraMap E _ α) / algebraMap E _ (β - α) := ⟨_, rfl⟩
  have e : u = algebraMap E _ (β - α) * v + algebraMap E _ α := by
    rw [w573381, mul_div_cancel₀ _ n', sub_add_cancel]
  have w962765 : v ∉ W (y 2).v903378 := fun h => pole (e ▸ add_mem (mul_mem (w.base _ _) h) (w.base _ _))
  refine ⟨v, fun h => ?_, ?_, fun k => ?_⟩
  · obtain ⟨c, rfl⟩ := b.w088202 E C v h
    exact w962765 (w.base _ _)
  · rw [eq_top_iff, ← hu, adjoin_simple_le_iff, e]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self E v))
      (IntermediateField.algebraMap_mem _ _)
  · fin_cases k
    · change (W (y 0).v903378).valuation v < 1
      rwa [w573381, map_div₀, w154774 (w.base _) n, div_one]
    · change (W (y 1).v903378).valuation (v - 1) < 1
      rwa [w573381, div_sub_one n', map_div₀, w154774 (w.base _) n, div_one, map_sub (algebraMap E _), sub_sub, add_sub_cancel]
    · exact w688817 w962765

theorem v831783 {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] {u : K} {v : L}
    (w753228 : Transcendental F u) (w514042 : Transcendental F v) (hu : F⟮u⟯ = ⊤) (w573381 : F⟮v⟯ = ⊤) :
    ∃ e : K ≃ₐ[F] L, e u = v := by
  let a := ((RatFunc.algEquivOfTranscendental u w753228).trans (equivOfEq hu)).trans topEquiv
  let c := ((RatFunc.algEquivOfTranscendental v w514042).trans (equivOfEq w573381)).trans topEquiv
  have ha : a RatFunc.X = u := RatFunc.algEquivOfTranscendental_X u w753228
  have hc : c RatFunc.X = v := RatFunc.algEquivOfTranscendental_X v w514042
  exact ⟨a.symm.trans c, by rw [← hc, AlgEquiv.trans_apply, (AlgEquiv.symm_apply_eq a).2 ha.symm]⟩

theorem v939934 (b : w997902) (c : v743419) {C C' : w285463 E} (g : C.w236986 = 0) (g' : C'.w236986 = 0)
    (y : Fin 3 → C.v294081) (y' : Fin 3 → C'.v294081) (hy : Function.Injective y) (hy' : Function.Injective y') :
    ∃ f : C.X ≅ C'.X, f.hom ≫ C'.hom = C.hom ∧ ∀ k, (y k).1 ≫ f.hom = (y' k).1 := by
  obtain ⟨W, w⟩ := v287062.v101491 b.tow037467 C
  obtain ⟨W', w'⟩ := v287062.v101491 b.tow037467 C'
  obtain ⟨v, t, top, h⟩ := v412643 b g w y hy
  obtain ⟨v', t', top', h'⟩ := v412643 b g' w' y' hy'
  obtain ⟨e, rfl⟩ := v831783 t' t top' top
  obtain ⟨f, h₁, h₂⟩ := c E C C' e
  refine ⟨f, h₁, fun k => h₂ _ _ fun a => ?_⟩
  have eq : e (v395425 v' k) = v395425 (e v') k := by fin_cases k <;> simp [v395425]
  have : (W (y k).v903378).comap (e : C'.field →+* C.field) = W' (y' k).v903378 := by
    refine v633342 (w863333 top' k) (fun a => ?_) (w'.base _) ?_ (h' k)
    · change e (algebraMap E _ a) ∈ W _
      rw [e.commutes]
      exact w.base _ _
    · rcases eq_or_ne (v395425 v' k) 0 with z | z
      · rw [z, map_zero]
        exact one_pos
      · rw [← inv_inv (v395425 v' k)]
        refine w688817 fun m => w893497 (u := e (v395425 v' k)⁻¹) (by simpa using z) m ?_
        rw [map_inv₀ e, inv_inv, eq]
        exact h k
  rw [w.mem, w'.mem, ← this]
  rfl

theorem change (b : w997902) (c : v743419) {F : Type} [Field F] [NumberField F] [Algebra F E] {C₀ : w285463 F}
    {C : w285463 E} (g₀ : C₀.w236986 = 0) (g : C.w236986 = 0) (y₀ : Fin 3 → C₀.v294081) (y : Fin 3 → C.v294081)
    (hy₀ : Function.Injective y₀) (hy : Function.Injective y) : ∃ p : C.X ⟶ C₀.X, v624124 p ∧
      p ⁻¹' (Set.range fun k => (y₀ k).v903378) = Set.range fun k => (y k).v903378 := by
  obtain ⟨⟨C', p, hp⟩, H⟩ := b.w842758 F E C₀
  obtain ⟨g', e, he, -⟩ := H C' p hp
  obtain ⟨W, w⟩ := v287062.v101491 b.tow037467 C₀
  have w156992 : ∀ x, p (e x).v903378 = x.v903378 := fun x => (he x).ge rfl
  obtain ⟨f, h₁, h₂⟩ := v939934 b c g (g'.trans g₀) y (e ∘ y₀) hy fun j k h =>
    hy₀ (w.centre _ _ (by rw [← w156992, ← w156992 (y₀ k)]; exact congrArg (fun x : C'.v294081 => p x.v903378) h))
  have h₃ : ∀ k, f.hom (y k).v903378 = (e (y₀ k)).v903378 := fun k =>
    congrArg (fun q : Spec (.of E) ⟶ C'.X => q (IsLocalRing.closedPoint E)) (h₂ k)
  refine ⟨f.hom ≫ p, ?_, Set.ext fun x => exists_congr fun k => ⟨fun h => ?_, ?_⟩⟩
  · have : IsPullback f.hom C.hom C'.hom (𝟙 _) := .of_horiz_isIso ⟨by rw [h₁, Category.comp_id]⟩
    simpa [v624124] using this.paste_horiz hp
  · refine f.hom.isOpenEmbedding.injective ((h₃ k).trans (Eq.symm ((he (y₀ k)).le ?_)))
    exact h.symm
  · rintro rfl
    exact ((congrArg p (h₃ k)).trans (w156992 _)).symm

end v174531

theorem w803592 (b : w997902) (c : v743419) (split : w665982) (w688782 : w591278) : w106897 := by
  classical
  obtain ⟨Φ, s, w649625, w265185, w063158, H⟩ := w688782
  obtain ⟨P₀, σ₀, t, i, g₀, hi, hz, -⟩ := H 2 (by norm_num) (by norm_num)
  have g₁ := (((b.w842758 _ _ P₀.C).2 _ _ σ₀.change).1).trans g₀
  have key : ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), ∃ w, P.C.w236986 = 0 → P.v838020 = 3 →
      Φ.w749004 s ![1] 1 3 P w := fun F _ _ P => by
    by_cases h : P.C.w236986 = 0 ∧ P.v838020 = 3
    swap
    · exact ⟨0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
    obtain ⟨E, _, _, _, -, -, hσ⟩ := (split F P F).2
    rw [h.2] at hσ
    obtain ⟨σ⟩ := hσ
    obtain ⟨p, hp, hy⟩ := v174531.change b c g₁ ((((b.w842758 _ _ P.C).2 _ _ σ.change).1).trans h.1) σ₀.y σ.y
      σ₀.injective σ.injective
    obtain ⟨u, h₁, h₂⟩ := w063158 ((σ.x.1 ≫ p ≫ i) (IsLocalRing.closedPoint E))
    obtain ⟨a, ha⟩ := (b.w373764 _ E _ _ _).1.2 ⟨_, h₁⟩
    obtain ⟨a', ha'⟩ := (b.w373764 _ E _ _ _).1.2 ⟨_, h₂⟩
    refine ⟨_, fun _ _ => ⟨E, _, inferInstance, _, σ, _, p ≫ i, a, a', hp.paste_horiz hi, ?_, ha, ha', rfl⟩⟩
    rw [σ.divisor, ← hy, ← σ₀.divisor, ← hz]
    rfl
  choose h hh using key
  exact ⟨h, Φ, _, _, s, ![1], 1, 0, w649625, w265185, one_pos, w063158, fun F _ _ P h₁ h₂ => ⟨_, hh F P h₁ h₂, by simp⟩⟩

theorem w527658 (b : w037467) (S : v861911.w836271) (split : w665982) : w106897 :=
  w803592 (w519636 S b) (w172067 (w519636 S b)) split (w757400 b S)

end w439130.w285463

import P.M76460
import P.M51342

noncomputable section

namespace w439130.w893729.v024315.w922525

open w902588 IntermediateField

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [Algebra L K]
  [IsScalarTower L Ω K]

def w587479 (D : Derivation ℤ K K) (h : ∀ c : L, D (algebraMap L K c) = 0) : Derivation L K K where
  toFun := D
  map_add' := D.map_add
  map_smul' c f := by simp [Algebra.smul_def, D.leibniz, h]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem w136863 (D : Derivation ℤ K K) (h : ∀ c : L, D (algebraMap L K c) = 0) (f : K) :
    w587479 D h f = D f := rfl

theorem w930086 {t : Ω} {x : K} (hL : v696127 L t) (w976298 : v696127 Ω x) :
    Algebra.IsAlgebraic L⟮algebraMap Ω K t, x⟯ K := by
  set E := L⟮algebraMap Ω K t, x⟯
  have hx : x ∈ E := subset_adjoin L _ (by simp)
  have w428092 : ∀ a : L⟮t⟯, algebraMap Ω K a ∈ E := by
    intro a
    have hle : (L⟮t⟯).map (IsScalarTower.toAlgHom L Ω K) ≤ E := by
      rw [adjoin_map, Set.image_singleton]
      exact adjoin.mono _ _ _ (by simp)
    exact hle ⟨a, a.2, rfl⟩
  let f : L⟮t⟯ →+* E := ((algebraMap Ω K).comp (L⟮t⟯).val.toRingHom).codRestrict E w428092
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext ((algebraMap Ω K).injective (congrArg Subtype.val hab))
  have w344667 : ∀ w : Ω, IsAlgebraic E (algebraMap Ω K w) := fun w =>
    (hL.alg.isAlgebraic w).ringHom_of_comp_eq f (algebraMap Ω K) hf (by ext; rfl)
  set E₂ := adjoin E (Set.range (algebraMap Ω K))
  have : Algebra.IsAlgebraic E E₂ := isAlgebraic_adjoin fun y ⟨w, hw⟩ => hw ▸ (w344667 w).isIntegral
  have hrange : ∀ w : Ω, algebraMap Ω K w ∈ E₂.toSubfield := fun w => subset_adjoin E _ ⟨w, rfl⟩
  have hle : Ω⟮x⟯ ≤ E₂.toSubfield.toIntermediateField hrange :=
    adjoin_le_iff.2 (by simpa using E₂.algebraMap_mem ⟨x, hx⟩)
  let f₂ : Ω⟮x⟯ →+* E₂ := (Ω⟮x⟯).val.toRingHom.codRestrict E₂ fun a => hle a.2
  have hf₂ : Function.Injective f₂ := fun a b hab => by
    have h := congrArg Subtype.val hab
    exact Subtype.ext h
  have : Algebra.IsAlgebraic E₂ K := ⟨fun z =>
    (w976298.alg.isAlgebraic z).ringHom_of_comp_eq f₂ (RingHom.id K) hf₂ (by ext; rfl)⟩
  exact Algebra.IsAlgebraic.trans E E₂ K

theorem v255836 {t : Ω} {x : K} (hL : v696127 L t) (w976298 : v696127 Ω x) :
    AlgebraicIndependent L fun o : Option Unit => o.elim x fun _ => algebraMap Ω K t := by
  rw [AlgebraicIndependent.option_iff, algebraicIndependent_unique_type_iff]
  refine ⟨hL.trans.ringHom_of_comp_eq (RingHom.id L) (algebraMap Ω K) Function.surjective_id
    (algebraMap Ω K).injective (by ext; simp [IsScalarTower.algebraMap_apply L Ω K]), ?_⟩
  let B := (IsScalarTower.toAlgHom L Ω K).range
  have hB : Transcendental B x :=
    w976298.trans.ringHom_of_comp_eq (IsScalarTower.toAlgHom L Ω K).rangeRestrict (RingHom.id K)
      (IsScalarTower.toAlgHom L Ω K).rangeRestrict_surjective Function.injective_id (by ext; rfl)
  refine hB.of_tower_top_of_subalgebra_le (Algebra.adjoin_le ?_)
  rintro _ ⟨_, rfl⟩
  exact ⟨t, rfl⟩

theorem w021975 (K₀ : IntermediateField L K) (a b : K₀) (h : Algebra.IsAlgebraic L⟮(a : K), (b : K)⟯ K) :
    Algebra.IsAlgebraic L⟮a, b⟯ K₀ := by
  have e : (L⟮a, b⟯).map K₀.val = L⟮(a : K), (b : K)⟯ := by
    rw [adjoin_map, Set.image_pair]; rfl
  let f := ((L⟮a, b⟯).equivMap K₀.val).trans (equivOfEq e)
  exact Algebra.IsAlgebraic.of_ringHom_of_comp_eq f K₀.val.toRingHom f.surjective Subtype.val_injective
    (by ext; rfl)

section w738162

variable {k K₀ : Type} [Field k] [Field K₀] [Algebra k K₀]

def w596710 (t₀ x₀ a : K₀) : K₀ × K₀ →ₗ[K₀] Ω[K₀⁄k] :=
  (LinearMap.fst K₀ K₀ K₀).smulRight (KaehlerDifferential.D k K₀ t₀) +
    (LinearMap.snd K₀ K₀ K₀).smulRight (KaehlerDifferential.D k K₀ x₀ - a • KaehlerDifferential.D k K₀ t₀)

theorem w984327 (t₀ x₀ a : K₀) (v : K₀ × K₀) : w596710 (k := k) t₀ x₀ a v =
    v.1 • KaehlerDifferential.D k K₀ t₀ + v.2 • (KaehlerDifferential.D k K₀ x₀ - a • KaehlerDifferential.D k K₀ t₀) :=
  rfl

end w738162

theorem v044035 (w401429 : w440473.w420940) (htf : w266270) (w361782 : w802385) {t : Ω} {x : K} (hL : v696127 L t)
    (w976298 : v696127 Ω x) {A A' : Derivation ℤ K K} (hA : w053146 L t x A A') (Ψ : Finset K) {ω : K × K} {m : ℕ}
    {s : K} (hω : ω ≠ 0) (hm : 0 < m) (hs : s ≠ 0)
    (h : ∀ V : ValuationSubring K, Over L Ω V → ∃ c : K, c ≠ 0 ∧ c⁻¹ • ω ∈ Submodule.span V (v231836 A A' '' Ψ) ∧
      s * c ^ m ∈ V ∧ s * c ^ m * algebraMap Ω K t ∈ V ∧ s * c ^ m * x ∈ V) : False := by
  classical
  have := hL.char
  have w970366 : ∀ c : L, A (algebraMap L K c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply L Ω K]; exact hA.const c
  have w179122 : ∀ c : L, A' (algebraMap L K c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply L Ω K]; exact hA.vert _
  let S : Finset K := Ψ ∪ Ψ.image A ∪ Ψ.image A' ∪ {algebraMap Ω K t, x, s, ω.1, ω.2, A x}
  let K₀ : IntermediateField L K := adjoin L (S : Set K)
  have mem : ∀ z ∈ S, z ∈ K₀ := fun z hz => subset_adjoin L _ hz
  let pt : K → K₀ := fun z => if hz : z ∈ K₀ then ⟨z, hz⟩ else 0
  have w167635 : ∀ z ∈ S, (pt z : K) = z := fun z hz => by simp [pt, mem z hz]
  have hΨ : ∀ f ∈ Ψ, f ∈ S ∧ A f ∈ S ∧ A' f ∈ S := fun f hf =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hf)),
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))),
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))⟩
  have hS : ∀ z ∈ ({algebraMap Ω K t, x, s, ω.1, ω.2, A x} : Finset K), (pt z : K) = z :=
    fun z hz => w167635 z (Finset.mem_union_right _ hz)
  have ht₀ : (pt (algebraMap Ω K t) : K) = algebraMap Ω K t := hS _ (by simp)
  have hx₀ : (pt x : K) = x := hS _ (by simp)
  have hs₀ : (pt s : K) = s := hS _ (by simp)
  have ha₀ : (pt (A x) : K) = A x := hS _ (by simp)
  have hω₁ : (pt ω.1 : K) = ω.1 := hS _ (by simp)
  have hω₂ : (pt ω.2 : K) = ω.2 := hS _ (by simp)
  set t₀ := pt (algebraMap Ω K t)
  set x₀ := pt x
  set a₀ := pt (A x)
  let dA : Derivation L K₀ K := (w587479 A w970366).compAlgebraMap K₀
  let w312707 : Derivation L K₀ K := (w587479 A' w179122).compAlgebraMap K₀
  have w143579 : ∀ y : K₀, dA.liftKaehlerDifferential (KaehlerDifferential.D L K₀ y) = A y := fun y => by
    rw [Derivation.liftKaehlerDifferential_comp_D]; rfl
  have w352995 : ∀ y : K₀, w312707.liftKaehlerDifferential (KaehlerDifferential.D L K₀ y) = A' y := fun y => by
    rw [Derivation.liftKaehlerDifferential_comp_D]; rfl
  have w513829 : ∀ v : K₀ × K₀, dA.liftKaehlerDifferential (w596710 t₀ x₀ a₀ v) = v.1 ∧
      w312707.liftKaehlerDifferential (w596710 t₀ x₀ a₀ v) = v.2 := by
    intro v
    simp only [w984327, map_add, map_sub, map_smul, w143579, w352995, ht₀, hx₀, ha₀, hA.w578634, hA.one, hA.vert,
      Algebra.smul_def, IntermediateField.algebraMap_apply]
    constructor <;> ring
  have w477261 := htf L K₀ t₀ x₀ (w021975 K₀ t₀ x₀ (by rw [ht₀, hx₀]; exact w930086 hL w976298))
  have hD : ∀ f ∈ Ψ, KaehlerDifferential.D L K₀ (pt f) = w596710 t₀ x₀ a₀ (pt (A f), pt (A' f)) := by
    intro f hf
    obtain ⟨h1, h2, h3⟩ := hΨ f hf
    have hmem : KaehlerDifferential.D L K₀ (pt f) ∈
        Submodule.span K₀ {KaehlerDifferential.D L K₀ t₀, KaehlerDifferential.D L K₀ x₀} := by
      rw [w477261]; exact Submodule.mem_top
    obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.1 hmem
    have e1 := congrArg dA.liftKaehlerDifferential hpq
    have e2 := congrArg w312707.liftKaehlerDifferential hpq
    simp only [map_add, map_smul, w143579, w352995, ht₀, hx₀, w167635 f h1, hA.w578634, hA.one, hA.vert,
      Algebra.smul_def, IntermediateField.algebraMap_apply] at e1 e2
    have hq : q = pt (A' f) := Subtype.ext (by rw [w167635 _ h3]; linear_combination e2)
    have hp : p = pt (A f) - pt (A' f) * a₀ := Subtype.ext (by
      push_cast
      rw [w167635 _ h2, ha₀, ← hq]
      linear_combination e1)
    rw [← hpq, hp, hq, w984327]
    simp only [smul_sub, sub_smul, mul_smul]
    abel
  let g : K → K₀ × K₀ := fun f => (pt (A f) / pt f, pt (A' f) / pt f)
  let w280407 : Finset (K₀ × K₀) := Ψ.image g
  have w605446 : ∀ f ∈ Ψ, w596710 t₀ x₀ a₀ (g f) = (pt f)⁻¹ • KaehlerDifferential.D L K₀ (pt f) := by
    intro f hf
    rw [hD f hf, w984327, w984327]
    simp only [g, div_eq_inv_mul, mul_smul, smul_add]
  have w859586 : ∀ V₀ : ValuationSubring K₀, ∀ v ∈ Submodule.span V₀ (w280407 : Set (K₀ × K₀)),
      w596710 t₀ x₀ a₀ v ∈ w440473.w435135 L V₀ := by
    intro V₀ v w573381
    induction w573381 using Submodule.span_induction with
    | mem v w573381 =>
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 w573381
      rw [w605446 f hf]
      exact Submodule.subset_span ⟨pt f, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add v w _ _ w573381 hw => rw [map_add]; exact add_mem w573381 hw
    | smul a v _ w573381 =>
      have e1 : a • v = (a : K₀) • v := rfl
      have e2 : a • w596710 (k := L) t₀ x₀ a₀ v = (a : K₀) • w596710 (k := L) t₀ x₀ a₀ v := (algebraMap_smul (A := K₀) a _).symm
      rw [e1, LinearMap.map_smul, ← e2]
      exact Submodule.smul_mem _ a w573381
  let w644953 : K₀ × K₀ := (pt ω.1, pt ω.2)
  have w621226 : Prod.map (algebraMap K₀ K) (algebraMap K₀ K) w644953 = ω := by
    ext <;> simp [w644953, hω₁, hω₂]
  have w969055 : Prod.map (algebraMap K₀ K) (algebraMap K₀ K) '' (w280407 : Set (K₀ × K₀)) = v231836 A A' '' (Ψ : Set K) := by
    rw [Finset.coe_image, Set.image_image]
    refine Set.image_congr fun f hf => ?_
    obtain ⟨h1, h2, h3⟩ := hΨ f hf
    simp [g, v231836, w167635 _ h1, w167635 _ h2, w167635 _ h3]
  have w829183 : w644953 ≠ 0 := fun h0 => hω (by rw [← w621226, h0]; ext <;> simp)
  have w994217 : pt s ≠ 0 := fun h0 => hs (by rw [← hs₀, h0]; simp)
  let y : Option Unit → K₀ := fun o => o.elim x₀ fun _ => t₀
  have w036682 : ∀ V₀ : ValuationSubring K₀, (∀ a, algebraMap L K₀ a ∈ V₀) → ∃ c : Unit → K₀,
      (∀ i, c i ≠ 0 ∧ (c i)⁻¹ • (fun _ : Unit => w596710 t₀ x₀ a₀ w644953) i ∈ w440473.w435135 L V₀) ∧
      pt s * ∏ i, c i ^ m ∈ V₀ ∧ ∀ j, (pt s * ∏ i, c i ^ m) * y j ∈ V₀ := by
    intro V₀ w846249
    obtain ⟨V, hV, hV'⟩ := w361782 K₀ K V₀
    have w264864 : ∀ z : K₀, z ∈ V₀ ↔ (z : K) ∈ V := fun z => by rw [← hV, ValuationSubring.mem_comap]; rfl
    have w257393 : Over L Ω V := fun c => by
      have hc := (w264864 _).1 (w846249 c)
      show algebraMap Ω K (algebraMap L Ω c) ∈ V
      rw [← IsScalarTower.algebraMap_apply]
      exact hc
    obtain ⟨c, hc, w826260, h1, h2, h3⟩ := h V w257393
    obtain ⟨c₀, hc₀, w904371, w217862⟩ := hV' w280407 w644953 c w829183 hc (by rw [w621226, w969055]; exact w826260)
    have hu : (c₀ : K) / c ∈ V := by simpa using w904371
    have e : s * (c₀ : K) ^ m = s * c ^ m * ((c₀ : K) / c) ^ m := by
      rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero m hc)]
    refine ⟨fun _ => c₀, fun _ => ⟨hc₀, ?_⟩, ?_, ?_⟩
    · show c₀⁻¹ • w596710 t₀ x₀ a₀ w644953 ∈ _
      rw [← map_smul]
      exact w859586 V₀ _ w217862
    · rw [w264864]
      simp only [Finset.univ_unique, Finset.prod_singleton]
      push_cast
      rw [hs₀, e]
      exact mul_mem h1 (pow_mem hu m)
    · intro j
      rw [w264864]
      simp only [Finset.univ_unique, Finset.prod_singleton]
      push_cast
      rw [hs₀, e]
      cases j with
      | none =>
        simp only [y, Option.elim, hx₀]
        rw [mul_right_comm]
        exact mul_mem h3 (pow_mem hu m)
      | some _ =>
        simp only [y, Option.elim, ht₀]
        rw [mul_right_comm]
        exact mul_mem h2 (pow_mem hu m)
  have hind : AlgebraicIndependent L y := by
    refine AlgebraicIndependent.of_comp K₀.val ?_
    convert v255836 hL w976298 using 1
    funext o
    cases o <;> simp [y, hx₀, ht₀]
  have hfg : (⊤ : IntermediateField L K₀).FG := fg_top_iff.2 (essFiniteType_iff.2 (fg_adjoin_finset S))
  have w745081 : LinearIndependent K₀ fun _ : Unit => w596710 (k := L) t₀ x₀ a₀ w644953 := by
    rw [linearIndependent_unique_iff]
    intro h0
    apply w829183
    have e1 := (w513829 w644953).1
    have e2 := (w513829 w644953).2
    rw [h0, map_zero] at e1 e2
    exact Prod.ext (Subtype.ext (by simpa using e1.symm)) (Subtype.ext (by simpa using e2.symm))
  exact w401429 L K₀ Unit (fun _ => w596710 t₀ x₀ a₀ w644953) m (pt s) y hfg w745081 hm w994217 w036682 hind

end w439130.w893729.v024315.w922525

namespace w439130.w893729.v024315

theorem w195060 : w395961 := by
  intro w401429 htf w361782 L Ω K _ _ _ _ _ t x hL w976298 A A' hA Ψ ω m s hω hm hs h
  let : Algebra L K := ((algebraMap Ω K).comp (algebraMap L Ω)).toAlgebra
  have : IsScalarTower L Ω K := IsScalarTower.of_algebraMap_eq' rfl
  exact w922525.v044035 w401429 htf w361782 hL w976298 hA Ψ hω hm hs h

end w439130.w893729.v024315

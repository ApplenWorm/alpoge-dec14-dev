import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w835971

section
variable {O B K : Type} [CommRing O] [CommRing B] [IsDomain B] [Algebra O B] [Field K] [Algebra B K]
  [IsFractionRing B K]

def v687809 (d : Derivation O B B) (b s : B) : K :=
  (algebraMap B K (d b) * algebraMap B K s - algebraMap B K b * algebraMap B K (d s)) /
    algebraMap B K s ^ 2

omit [IsDomain B] in
theorem w720259 (d : Derivation O B B) (b s b' s' : B) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (h : algebraMap B K b / algebraMap B K s = algebraMap B K b' / algebraMap B K s') :
    v687809 (K := K) d b s = v687809 d b' s' := by
  have i := IsFractionRing.injective B K
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hS' : algebraMap B K s' ≠ 0 := (map_ne_zero_iff _ i).2 hs'
  have e1 : algebraMap B K b * algebraMap B K s' = algebraMap B K b' * algebraMap B K s := by
    field_simp at h; linear_combination h
  have e0 : b * s' = b' * s := i (by simpa using e1)
  have e2 := congrArg (fun x => algebraMap B K (d x)) e0
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at e2
  unfold v687809
  field_simp
  linear_combination (algebraMap B K s * algebraMap B K s') * e2 -
    (algebraMap B K (d s) * algebraMap B K s' + algebraMap B K (d s') * algebraMap B K s) * e1

def ext (d : Derivation O B B) (x : K) : K :=
  v687809 d (IsFractionRing.div_surjective (A := B) x).choose
    (IsFractionRing.div_surjective (A := B) x).choose_spec.choose

theorem w967843 (d : Derivation O B B) (b s : B) (hs : s ≠ 0) :
    ext d (algebraMap B K b / algebraMap B K s) = v687809 d b s := by
  set x := algebraMap B K b / algebraMap B K s
  obtain ⟨h1, h2⟩ := (IsFractionRing.div_surjective (A := B) x).choose_spec.choose_spec
  exact w720259 d _ _ _ _ (nonZeroDivisors.ne_zero h1) hs h2

theorem w348245 (x : K) : ∃ b s : B, s ≠ 0 ∧ x = algebraMap B K b / algebraMap B K s := by
  obtain ⟨b, s, hs, h⟩ := IsFractionRing.div_surjective (A := B) x
  exact ⟨b, s, nonZeroDivisors.ne_zero hs, h.symm⟩

theorem w124465 (d : Derivation O B B) (x y : K) : ext d (x + y) = ext d x + ext d y := by
  have i := IsFractionRing.injective B K
  obtain ⟨b, s, hs, rfl⟩ := w348245 (B := B) x
  obtain ⟨c, t, ht, rfl⟩ := w348245 (B := B) y
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hT : algebraMap B K t ≠ 0 := (map_ne_zero_iff _ i).2 ht
  have e : algebraMap B K b / algebraMap B K s + algebraMap B K c / algebraMap B K t =
      algebraMap B K (b * t + c * s) / algebraMap B K (s * t) := by
    simp only [map_add, map_mul]; field_simp
  rw [e, w967843 d _ _ (mul_ne_zero hs ht), w967843 d _ _ hs, w967843 d _ _ ht]
  unfold v687809
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem w381147 (d : Derivation O B B) (x y : K) : ext d (x * y) = x * ext d y + y * ext d x := by
  have i := IsFractionRing.injective B K
  obtain ⟨b, s, hs, rfl⟩ := w348245 (B := B) x
  obtain ⟨c, t, ht, rfl⟩ := w348245 (B := B) y
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hT : algebraMap B K t ≠ 0 := (map_ne_zero_iff _ i).2 ht
  have e : algebraMap B K b / algebraMap B K s * (algebraMap B K c / algebraMap B K t) =
      algebraMap B K (b * c) / algebraMap B K (s * t) := by
    simp only [map_mul]; field_simp
  rw [e, w967843 d _ _ (mul_ne_zero hs ht), w967843 d _ _ hs, w967843 d _ _ ht]
  unfold v687809
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem w423441 (d : Derivation O B B) (b : B) :
    ext d (algebraMap B K b) = algebraMap B K (d b) := by
  have := w967843 (K := K) d b 1 one_ne_zero
  rw [map_one, div_one] at this
  rw [this]; unfold v687809; simp

end

end w835971

namespace w835971

theorem w794451 {F K : Type} [Field F] [Field K] [Algebra F K] (δ : Derivation F K K)
    (W : ValuationSubring K) (f s : K) (hf : f ∈ W) (hs : W.valuation s = 1) (h1 : δ s ∈ W)
    (h2 : δ (s * f) ∈ W) : δ f ∈ W := by
  have s0 : s ≠ 0 := by rintro rfl; simp at hs
  have w233073 : s⁻¹ ∈ W := by rw [← W.valuation_le_one_iff]; simp [hs]
  have e : δ f = s⁻¹ * (δ (s * f) - f * δ s) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
  rw [e]; exact mul_mem w233073 (sub_mem h2 (mul_mem hf h1))

theorem w053582 {L N : Type} [Field L] [AddCommGroup N] [Module L N] (w387423 : L → N)
    (hD : ∀ x y, w387423 (x * y) = x • w387423 y + y • w387423 x) (ω : N) (s f w398810 w309973 w655476 : L) (hs : s ≠ 0)
    (h1 : w387423 (s * f) = w655476 • ω) (h2 : w387423 s = w398810 • ω) (h3 : w655476 = s * w309973 + f * w398810) :
    w387423 f = w309973 • ω := by
  rw [hD, h2, h3, smul_smul, add_smul] at h1
  have h := add_right_cancel h1
  rw [← smul_smul] at h
  exact smul_right_injective N hs h

theorem w557265 (M : v827334) (B : Subalgebra M.O M.K) [IsFractionRing B M.K]
    (d : Derivation M.O B B) (a : M.F) : ext d (algebraMap M.F M.K a) = 0 := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := M.O) a
  have w190203 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have w713750 : algebraMap M.O B q ≠ 0 := by
    intro h
    have h' : algebraMap M.O M.K q = 0 := by
      rw [IsScalarTower.algebraMap_apply M.O B M.K, h, map_zero]
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K] at h'
    exact w190203 ((map_eq_zero_iff _ (IsFractionRing.injective M.O M.F)).1
      ((map_eq_zero_iff _ (algebraMap M.F M.K).injective).1 h'))
  have e : algebraMap M.F M.K (algebraMap M.O M.F p / algebraMap M.O M.F q) =
      algebraMap B M.K (algebraMap M.O B p) / algebraMap B M.K (algebraMap M.O B q) := by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rw [e, w967843 d _ _ w713750]; unfold v687809; simp

def w236950 (M : v827334) (B : Subalgebra M.O M.K) [IsFractionRing B M.K] (d : Derivation M.O B B) :
    Derivation M.F M.K M.K where
  toFun := ext d
  map_add' := w124465 d
  map_smul' a x := by
    simp only [RingHom.id_apply, Algebra.smul_def, w381147, w557265]; ring
  map_one_eq_zero' := by
    show ext d 1 = 0
    have h := w557265 M B d 1; rwa [map_one] at h
  leibniz' a b := by
    show ext d (a * b) = a • ext d b + b • ext d a
    rw [w381147]; rfl

theorem w836529 (M : v827334) (B : Subalgebra M.O M.K) [IsFractionRing B M.K]
    (d : Derivation M.O B B) (P : ValuationSubring M.K) (hP : Over M.F P)
    (w638418 : (B : Set M.K) ⊆ P) (x : M.K) (a : M.O) (ha : a ≠ 0) (hx : a • x ∈ B) :
    x ∈ P ∧ w236950 M B d x ∈ P := by
  set u := algebraMap M.F M.K (algebraMap M.O M.F a) with w428303
  have hu : u ≠ 0 :=
    (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)
  have hax : a • x = u * x := by rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K]
  have hui : u⁻¹ ∈ P := by rw [w428303, ← map_inv₀]; exact hP _
  have w347809 : w236950 M B d (a • x) ∈ P := by
    have h : w236950 M B d (a • x) = ((d ⟨_, hx⟩ : B) : M.K) := w423441 d ⟨_, hx⟩
    rw [h]; exact w638418 (d _).2
  refine ⟨?_, ?_⟩
  · have e1 : x = u⁻¹ * (a • x) := by rw [hax]; field_simp
    rw [e1]; exact mul_mem hui (w638418 hx)
  · have e2 : w236950 M B d x = u⁻¹ * w236950 M B d (a • x) := by
      have w525843 : w236950 M B d u = 0 := Derivation.map_algebraMap _ _
      rw [hax, Derivation.leibniz, smul_eq_mul, smul_eq_mul, w525843, mul_zero, add_zero]
      field_simp
    rw [e2]; exact mul_mem hui w347809

end w835971

theorem w835971 : w652880 := by
  intro w430579 hCF hComp hCA w319278 M Γ z c hc w093242 hz
  obtain ⟨w762077, w552476, het⟩ := M.atlas.w667821 c hc
  have := w762077
  obtain ⟨d, w110546, w811978⟩ := hCF M.O c.1 ⟨c.2, w552476⟩ het
  set δ := w835971.w236950 M c.1 d with w930953
  have w887109 : ∀ x (hx : x ∈ c.1), δ x = ((d ⟨x, hx⟩ : c.1) : M.K) := fun x hx =>
    w835971.w423441 d ⟨x, hx⟩
  have w991591 : ∀ x ∈ c.1, δ x ∈ c.1 := fun x hx => by rw [w887109 x hx]; exact (d _).2
  have w035517 : δ z.1 = 1 := by rw [hz, w887109 _ w552476, w110546]; rfl
  have w550570 : ∀ a : M.O, δ (algebraMap M.O M.K a) = 0 := fun a => by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]; exact δ.map_algebraMap _
  have w733795 : ∀ b : c.1, KaehlerDifferential.D M.F M.K (b : M.K) =
      δ b • KaehlerDifferential.D M.F M.K c.2 := by
    intro b
    have : SMulCommClass M.F c.1 M.K := ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩
    have h := congrArg (KaehlerDifferential.map M.O M.F c.1 M.K) (w811978 b)
    rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D,
      ← algebraMap_smul M.K] at h
    rw [w887109 b.1 b.2]; exact h
  have hK : ∀ f, KaehlerDifferential.D M.F M.K f = δ f • KaehlerDifferential.D M.F M.K z.1 := by
    intro f
    obtain ⟨b, s, hs, rfl⟩ := w835971.w348245 (B := c.1) (K := M.K) f
    have hs' : (s : M.K) ≠ 0 := fun h => hs (Subtype.ext h)
    have e : (s : M.K) * (algebraMap c.1 M.K b / algebraMap c.1 M.K s) = b := by
      change (s : M.K) * ((b : M.K) / s) = b
      field_simp
    rw [hz]
    refine w835971.w053582 (KaehlerDifferential.D M.F M.K)
      (fun x y => Derivation.leibniz _ x y) _ (s : M.K) _ (δ s) _ (δ b) hs' ?_ (w733795 s) ?_
    · rw [e]; exact w733795 b
    · rw [← e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h3 : ∀ P : ValuationSubring M.K, Over M.F P → (c.1 : Set M.K) ⊆ P → ∀ f ∈ P, δ f ∈ P := by
    intro P hP w638418 f hf
    have hA := (hCA M c hc).1
    have hmem := (hCA M c hc).2.2
    obtain ⟨-, -, hW⟩ := w430579 M.K (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring hA.w535623
      hA.fraction
    have w261986 : ((Algebra.adjoin M.F (c.1 : Set M.K)).toSubring : Set M.K) ⊆ P := fun x hx => by
      obtain ⟨a, ha, hax⟩ := (hmem x).1 hx
      exact (w835971.w836529 M c.1 d P hP w638418 x a ha hax).1
    obtain ⟨s, hs, w573381, w827350⟩ := (hW P w261986).1 f hf
    obtain ⟨a, ha, w994966⟩ := (hmem s).1 hs
    obtain ⟨a', ha', w895614⟩ := (hmem (s * f)).1 w827350
    exact w835971.w794451 δ P f s hf w573381 (w835971.w836529 M c.1 d P hP w638418 s a ha w994966).2
      (w835971.w836529 M c.1 d P hP w638418 _ a' ha' w895614).2
  have w568790 := ((w319278 M Γ).2.2.2.2 c hc w093242).1
  have w528567 : ∀ f ∈ Γ.V, δ f ∈ Γ.V := fun f hf => by
    obtain ⟨s, hs, w573381, w827350⟩ := w568790 f hf
    exact w835971.w794451 δ Γ.V f s hf w573381 (w093242 (w991591 s hs)) (w093242 (w991591 _ w827350))
  have w401770 := (hComp M.K Γ.L Γ.V Γ.ρ ⊤ Γ.w069986).1
  have hlt : ∀ x ∈ Γ.V, Γ.V.valuation x < 1 → Γ.V.valuation (δ x) < 1 := by
    intro x hx hx1
    by_cases x0 : x = 0
    · simp [x0]
    obtain ⟨a, ha⟩ := (w319278 M Γ).2.2.1 x
    have hvx : Γ.V.valuation x ≠ 0 := by simpa using x0
    have u0 : algebraMap M.F M.K a ≠ 0 := by
      intro h; rw [h, map_zero] at ha; exact hvx ha
    have hg : x / algebraMap M.F M.K a ∈ Γ.V := by
      rw [← Γ.V.valuation_le_one_iff, map_div₀, ← ha, div_self hvx]
    have e : δ x = algebraMap M.F M.K a * δ (x / algebraMap M.F M.K a) := by
      conv_lhs => rw [show x = algebraMap M.F M.K a * (x / algebraMap M.F M.K a) by field_simp]
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    rw [e, map_mul, ← ha]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((Γ.V.valuation_le_one_iff _).2 (w528567 _ hg))) hx1
  let w505287 : Γ.V → Γ.V := fun f => ⟨δ f.1, w528567 f.1 f.2⟩
  have w721472 : ∀ f g : Γ.V, Γ.ρ f = Γ.ρ g → Γ.ρ (w505287 f) = Γ.ρ (w505287 g) := by
    intro f g h
    rw [← sub_eq_zero, ← map_sub] at h ⊢
    have e : w505287 f - w505287 g = ⟨δ (f - g).1, w528567 _ (f - g).2⟩ := Subtype.ext (by simp [w505287, map_sub])
    rw [e, w401770]; exact hlt _ (f - g).2 ((w401770 _).1 h)
  let r : Γ.L → Γ.L := fun y => Γ.ρ (w505287 (Function.surjInv Γ.w069986 y))
  have hr : ∀ f, r (Γ.ρ f) = Γ.ρ (w505287 f) := fun f => w721472 _ _ (Function.surjInv_eq Γ.w069986 _)
  have w553097 : ∀ f g, w505287 (f + g) = w505287 f + w505287 g := fun f g => Subtype.ext (by simp [w505287])
  have w377639 : ∀ f g, w505287 (f * g) = f * w505287 g + g * w505287 f := fun f g =>
    Subtype.ext (by simp [w505287, Derivation.leibniz])
  have w375750 : w505287 1 = 0 := Subtype.ext (by simp [w505287])
  have w507563 : ∀ a : M.O, w505287 ⟨_, Γ.base a⟩ = 0 := fun a => Subtype.ext (by simp [w505287, w550570])
  let w444354 : Derivation M.v760515 Γ.L Γ.L :=
    { toFun := r
      map_add' := by
        intro x y
        obtain ⟨f, rfl⟩ := Γ.w069986 x
        obtain ⟨g, rfl⟩ := Γ.w069986 y
        rw [← map_add, hr, hr, hr, w553097, map_add]
      map_smul' := by
        intro a x
        obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective a
        obtain ⟨f, rfl⟩ := Γ.w069986 x
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [← Γ.const o, ← map_mul, hr, hr, w377639, w507563, map_add, map_mul, map_mul, map_zero]
        ring
      map_one_eq_zero' := by
        show r 1 = 0
        rw [← map_one Γ.ρ, hr, w375750, map_zero]
      leibniz' := by
        intro x y
        obtain ⟨f, rfl⟩ := Γ.w069986 x
        obtain ⟨g, rfl⟩ := Γ.w069986 y
        show r (Γ.ρ f * Γ.ρ g) = Γ.ρ f • r (Γ.ρ g) + Γ.ρ g • r (Γ.ρ f)
        rw [← map_mul, hr, hr, hr, w377639, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul] }
  have hz' : z = ⟨c.2, w093242 w552476⟩ := Subtype.ext hz
  have w929315 : w444354 (Γ.ρ z) = 1 := by
    show r (Γ.ρ z) = 1
    have e : w505287 z = 1 := Subtype.ext (by simp [w505287, w035517])
    rw [hr, e, map_one]
  have h4 : KaehlerDifferential.D M.v760515 Γ.L (Γ.ρ z) ≠ 0 := by
    intro h
    have e := w444354.liftKaehlerDifferential_comp_D (Γ.ρ z)
    rw [h, map_zero, w929315] at e
    exact one_ne_zero e.symm
  have w493937 : ∀ x (hx : x ∈ c.1), KaehlerDifferential.D M.v760515 Γ.L (Γ.ρ ⟨x, w093242 hx⟩) =
      Γ.ρ (w505287 ⟨x, w093242 hx⟩) • KaehlerDifferential.D M.v760515 Γ.L (Γ.ρ z) := by
    let j : c.1 →+* Γ.V :=
      { toFun := fun b => ⟨b.1, w093242 b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    let : Algebra c.1 Γ.L := (Γ.ρ.comp j).toAlgebra
    let : Algebra M.O Γ.L := ((algebraMap M.v760515 Γ.L).comp (algebraMap M.O M.v760515)).toAlgebra
    have : IsScalarTower M.O M.v760515 Γ.L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower M.O c.1 Γ.L := IsScalarTower.of_algebraMap_eq (fun a => (Γ.const a).symm)
    have : SMulCommClass M.v760515 c.1 Γ.L := ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩
    intro x hx
    have h := congrArg (KaehlerDifferential.map M.O M.v760515 c.1 Γ.L) (w811978 ⟨x, hx⟩)
    rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D,
      ← algebraMap_smul Γ.L] at h
    have e : Γ.ρ (w505287 ⟨x, w093242 hx⟩) = algebraMap c.1 Γ.L (d ⟨x, hx⟩) :=
      congrArg Γ.ρ (Subtype.ext (w887109 x hx))
    rw [hz', e]; exact h
  have h5 : ∀ f : Γ.V, ∃ f' : Γ.V, f'.1 = δ f.1 ∧
      KaehlerDifferential.D M.v760515 Γ.L (Γ.ρ f) = Γ.ρ f' • KaehlerDifferential.D M.v760515 Γ.L (Γ.ρ z) := by
    intro f
    refine ⟨w505287 f, rfl, ?_⟩
    obtain ⟨s, hs, w573381, w827350⟩ := w568790 f.1 f.2
    have hS : Γ.ρ ⟨s, w093242 hs⟩ ≠ 0 := by rw [Ne, w401770]; simp [w573381]
    refine w835971.w053582 (KaehlerDifferential.D M.v760515 Γ.L)
      (fun x y => Derivation.leibniz _ x y) _ (Γ.ρ ⟨s, w093242 hs⟩) (Γ.ρ f) (Γ.ρ (w505287 ⟨s, w093242 hs⟩))
      (Γ.ρ (w505287 f)) (Γ.ρ (w505287 ⟨s * f.1, w093242 w827350⟩)) hS ?_ (w493937 s hs) ?_
    · rw [← map_mul]; exact w493937 _ w827350
    · rw [← map_mul, ← map_mul, ← map_add, ← w377639]; rfl
  exact ⟨δ, w035517, hK, h3, h4, h5⟩

end w439130.w285463

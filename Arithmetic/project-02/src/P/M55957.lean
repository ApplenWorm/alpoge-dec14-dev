module
public import P.M45519
public import P.M36200
public import P.M09401
import P.M57073
import P.M92764

@[expose] public section

noncomputable section
namespace w387988.w430892.w642734
open MvPolynomial w439130.V.w618655

private theorem w975081 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) (b : τ → A)
    (H : MvPolynomial (Option τ) ℤ) :
    φ (aeval (fun o : Option τ => o.elim a b) H) = aeval (fun o : Option τ => o.elim (φ a) fun t => φ (b t)) H := by
  refine (MvPolynomial.comp_aeval_apply (f := fun o : Option τ => o.elim a b) φ.toIntAlgHom H).trans
    (congrArg (fun z => aeval z H) (funext fun o => ?_))
  cases o <;> rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem w894207 {E Ω n : Type} [Field E] [CharZero E] [Field Ω] [Algebra E Ω] {ξ η : n → Ω}
    {T : Finset n} (hT : AlgebraicIndependent E fun t : T => ξ t) {g : ℕ}
    (hη : ∀ l, w854558 g (fun t : T => ξ t) (η l)) (y : IntermediateField.adjoin E (Set.range ξ ∪ Set.range η)) :
    IsAlgebraic (IntermediateField.adjoin E (Set.range ξ)) (y : Ω) := by
  set F := IntermediateField.adjoin E (Set.range ξ)
  have hle : (IntermediateField.adjoin E (Set.range fun t : T => ξ t)).toSubalgebra ≤ F.toSubalgebra :=
    IntermediateField.toSubalgebra_le_toSubalgebra.mpr
      (IntermediateField.adjoin.mono E _ _ (Set.range_subset_iff.mpr fun t => Set.mem_range_self _))
  have hgen : ∀ z ∈ Set.range ξ ∪ Set.range η, IsAlgebraic F z := by
    rintro _ (⟨l, rfl⟩ | ⟨l, rfl⟩)
    · exact isAlgebraic_algebraMap (⟨ξ l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩ : F)
    · exact IsAlgebraic.tower_top_of_subalgebra_le hle (w651656.w592472 hT (hη l))
  have hadj := (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic (F := F)
    (S := Set.range ξ ∪ Set.range η)).mpr hgen
  have hmem : (y : Ω) ∈ IntermediateField.adjoin F (Set.range ξ ∪ Set.range η) :=
    (IntermediateField.adjoin_le_iff (T := (IntermediateField.adjoin F (Set.range ξ ∪ Set.range η)).restrictScalars E)).mpr
      (fun z hz => by
        rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
        exact IntermediateField.subset_adjoin F _ hz) y.2
  exact IntermediateField.isAlgebraic_iff.mp (hadj.isAlgebraic ⟨y, hmem⟩)

private theorem w005455 (S : w192698) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (K : IntermediateField S.E Ω) {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    (ho : S.ω.w402805 o ξ) (w860222 : ∀ l, ξ l ∈ K) : ∃ P : S.G.v294081 K, P.v753664 fun l => ⟨ξ l, w860222 l⟩ := by
  refine w473788.v294081.w345183 S.homogeneous (fun i => ?_) ⟨o, ho.1, fun h => ?_⟩
  · apply Subtype.val_injective
    have h := MvPolynomial.comp_aeval_apply (f := fun l => (⟨ξ l, w860222 l⟩ : K)) (K.val.restrictScalars S.k) (S.ρ i)
    exact h.trans ((ho.2.2 i).trans rfl)
  · have h' := congrArg Subtype.val h
    exact one_ne_zero ((ho.2.1.symm.trans h').trans rfl)

theorem w268156 {G : ℕ → ℕ} (hG : w767388 G) (hT : v483322 G) (w420806 : w660701 G) (S : w192698) (g : ℕ)
    {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.v294081 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (Ψ : S.w101886 g P o ξ T) {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [IsAlgClosed Ω₁] [Algebra S.k Ω₁]
    [Algebra S.E Ω₁] [IsScalarTower S.k S.E Ω₁] {ι : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι)
    (w698149 : ι → S.E) (m : ℕ) (hind : AlgebraicIndependent S.E fun t : T' => W t)
    (hsize : ∀ i, w854558 m (fun t : T' => W t) (W i)) (hspec : w309589 S.E W w698149)
    (w132038 : ∀ h : MvPolynomial ι ℤ, v992012 (G^[50] m) h → aeval W h ≠ 0 → aeval w698149 h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (hr : S.r + 1 ≤ m) (w399585 : Fin (S.r + 1) → ι) (w754155 : S.G.v294081 Ω₁)
    (w982001 : w754155.v753664 fun l => W (w399585 l)) (w250239 : S.ω.w402805 o fun l => W (w399585 l)) (x : S.G.v294081 S.E)
    (w : Fin (S.r + 1) → S.E) (hxw : x.v753664 w) (w755456 : ∀ l, w698149 (w399585 l) = w l) {e : ℕ} (he : G m ≤ e)
    (hgen : w206673 e ξ T w) :
    ∃ (w009972 : Fin (S.r + 1) → Ω₁) (Q₀ : S.G.v294081 Ω₁), Q₀.v753664 w009972 ∧ S.ω.w402805 o w009972 ∧ S.w213036 (w754155 - Q₀) = Ψ.H ∧
      (∀ D : Derivation S.E Ω₁ Ω₁, (∀ b, ∑ a, Ψ.lam b a • S.w911943 D w754155 a = 0) → ∀ l, D (w009972 l) = 0) ∧
      (∀ v : Fin S.ω.g → S.E, (∀ b, ∑ a, Ψ.lam b a * v a = 0) ↔
        ∃ D : Derivation S.E Ω₁ Ω₁, S.w911943 D w754155 = fun a => algebraMap S.E Ω₁ (v a)) ∧
      AlgebraicIndependent ℚ (fun t : T => W (w399585 t)) ∧ ∀ l, w854558 g (fun t : T => W (w399585 t)) (w009972 l) := by
  classical
  obtain ⟨w430147, w704338, w021095, w998198⟩ := Ψ.sized
  have w723505 : G m ≤ G^[50] m := by
    have h := hG.w324033 (i := 1) (j := 50) (b := m) (b' := m) (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have w921074 : w206673 (G m) W T' w698149 := w645572 hspec hind fun h hb => w132038 h (hb.mono w723505)
  have w909655 : W (w399585 o) = 1 := w250239.2.1
  have hwo : w o = 1 := by
    have h1 := hspec (X (w399585 o) - 1) (by simp [w909655])
    rw [← w755456 o]
    simpa [sub_eq_zero] using h1
  have hx : x ∈ S.w213036 P := (w473788.v294081.w486827 w704338 hxw w430147.2.1 hwo).2 hgen.1
  have hPs : P.w440010 S.E w754155 :=
    w420806 S m Ω Ω₁ P o ξ T hr (Ψ.sized.mono hgm) ι W T' w698149 hcard hind w921074 w754155 x (fun l => X (w399585 l))
      (fun l => W (w399585 l)) (by simpa using w982001) (by simpa [w755456] using hxw) w982001 (fun l => hsize (w399585 l)) hx
  have w068146 : w309589 S.E ξ fun l => W (w399585 l) :=
    (w473788.v294081.w486827 w704338 w982001 w430147.2.1 w909655).1 hPs
  have w647452 : AlgebraicIndependent ℚ fun t : T => W (w399585 t) := by
    by_contra w578199
    have w522993 : AlgebraicIndependent ℚ fun t : T' => W t := (S.w588566 _).1 hind
    have w887369 : w198150.w889322 { K := Ω₁, τ := T', y := fun t : T' => W t, indep := w522993 } m
        (fun t : T => W (w399585 t)) := by
      refine ⟨?_, ?_, fun t => hsize _⟩
      · exact (Fintype.card_subtype_le _).trans hcard
      · exact (Fintype.card_subtype_le _).trans ((Fintype.card_fin _).le.trans hr)
    obtain ⟨H, w152520, w954584, w387121⟩ := (hT.1.2.2.1 : v074912.v834387 G) _ m T _ w887369 w578199
    refine hgen.2 ⟨H, w152520, w954584.mono he, ?_⟩
    have h1 := hspec (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun t : T => w399585 t) H))
      (by rw [aeval_map_algebraMap, aeval_rename]; exact w387121)
    rw [aeval_map_algebraMap, aeval_rename] at h1
    simpa [Function.comp_def, w755456] using h1
  have w269058 : AlgebraicIndependent S.E fun t : T => W (w399585 t) := (S.w588566 _).2 w647452
  set K := IntermediateField.adjoin S.E (Set.range ξ ∪ Set.range Ψ.η)
  have w860222 : ∀ l, ξ l ∈ K := fun l => IntermediateField.subset_adjoin _ _ (Or.inl ⟨l, rfl⟩)
  have w705177 : ∀ l, Ψ.η l ∈ K := fun l => IntermediateField.subset_adjoin _ _ (Or.inr ⟨l, rfl⟩)
  have hK : ∀ y : K, IsAlgebraic (IntermediateField.adjoin S.E (Set.range ξ)) (y : Ω) :=
    w894207 w021095 Ψ.w994966.2.2
  obtain ⟨f, hf⟩ := w252295 ξ (fun l => W (w399585 l)) T
    (fun l => w651656.w592472 w021095 (w998198 l)) w068146 w269058 K w860222 hK
  obtain ⟨w642604, hPK⟩ := w005455 S K w430147 w860222
  obtain ⟨w374916, w375737⟩ := w005455 S K Ψ.w994966.1 w705177
  have w788995 : S.G.map S.homogeneous (K.val.restrictScalars S.k) w642604 = P :=
    (S.G.w508735 S.homogeneous _ hPK).ext w704338
  have w931161 : S.G.map S.homogeneous (K.val.restrictScalars S.k) w374916 = Ψ.Q :=
    (S.G.w508735 S.homogeneous _ w375737).ext Ψ.w994966.2.1
  have w436889 : w754155.v753664 fun l => f ⟨ξ l, w860222 l⟩ := by simpa only [hf] using w982001
  have w825483 : S.G.map S.homogeneous (f.restrictScalars S.k) w642604 = w754155 :=
    (S.G.w508735 S.homogeneous _ hPK).ext w436889
  obtain ⟨Q₀, w686030⟩ : ∃ Q₀, S.G.map S.homogeneous (f.restrictScalars S.k) w374916 = Q₀ := ⟨_, rfl⟩
  have w095886 : Q₀.v753664 fun l => f ⟨Ψ.η l, w705177 l⟩ := w686030 ▸ S.G.w508735 S.homogeneous _ w375737
  refine ⟨fun l => f ⟨Ψ.η l, w705177 l⟩, Q₀, w095886, ⟨Ψ.w994966.1.1, ?_, w473788.v294081.v753664.v754373 S.homogeneous w095886⟩,
    ?_, fun D hD l => ?_, fun v => ?_, w647452, fun l => ?_⟩
  · change f ⟨Ψ.η o, w705177 o⟩ = 1
    rw [show (⟨Ψ.η o, w705177 o⟩ : K) = 1 from Subtype.ext Ψ.w994966.1.2.1, map_one]
  · have h1 : P - Ψ.Q = S.G.map S.homogeneous (K.val.restrictScalars S.k) (w642604 - w374916) := by
      rw [map_sub, w788995, w931161]
    have h2 : w754155 - Q₀ = S.G.map S.homogeneous (f.restrictScalars S.k) (w642604 - w374916) := by
      rw [map_sub, w825483, w686030]
    rw [h2, S.w052213, ← Ψ.w535131, h1, S.w052213]
  · exact w307662 S K f w704338 w430147 w860222 Ψ.lam ⟨Ψ.η l, w705177 l⟩ (fun D' hD' => Ψ.w061424 D' hD' l) w436889 D hD
  · have e1 := S.w791428 K.val w642604 v
    rw [w788995] at e1
    have e2 := S.w791428 f w642604 v
    rw [w825483] at e2
    exact (Ψ.frame v).trans (e1.trans e2.symm)
  · obtain ⟨H, w152520, w954584, w387121⟩ := Ψ.w994966.2.2 l
    refine ⟨H, w152520, w954584, ?_⟩
    have hK0 : aeval (fun o : Option T => o.elim (⟨Ψ.η l, w705177 l⟩ : K) fun t => ⟨ξ t, w860222 t⟩) H = 0 :=
      Subtype.val_injective ((w975081 K.val.toRingHom _ _ H).trans w387121)
    have h := w975081 f.toRingHom (⟨Ψ.η l, w705177 l⟩ : K) (fun t : T => ⟨ξ t, w860222 t⟩) H
    rw [hK0, map_zero] at h
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hf] at h
    exact h.symm

end w387988.w430892.w642734

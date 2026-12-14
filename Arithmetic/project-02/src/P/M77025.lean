import P.M42263

noncomputable section

namespace w439130.w285463



section
open w705092 CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain
open scoped LaurentSeries

theorem w015522
    {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} (m : ℕ)
    (χ : Fin 0 → A →ₐ[F] F) (η : F⸨X⸩) : w939771 m χ η ↔ w183589 m A η := by
  unfold w939771 w183589
  refine and_congr Iff.rfl ⟨fun ⟨N, hN⟩ => ?_, fun h => ⟨0, fun c _ => ?_⟩⟩
  · simpa using hN 1 (fun i => i.elim0)
  · simpa using h

theorem w679489
    {F : Type} [Field F] [NumberField F] {A : Subalgebra F F⸨X⸩} (m : ℕ)
    (χ : Fin 0 → A →ₐ[F] F) (h : ℝ) : w375980 m χ h ↔ w630947 m A h := by
  unfold w375980 w630947
  simp only [w015522]

theorem w178871 {F : Type} [Field F] [NumberField F] {n m : ℕ}
    {A A' : Subalgebra F F⸨X⸩} (e : A = A') (χ : Fin n → A' →ₐ[F] F) (h : ℝ) :
    w375980 m (fun i => (χ i).comp (Subalgebra.equivOfEq A A' e).toAlgHom) h ↔
      w375980 m χ h := by
  subst e
  have : (fun i => (χ i).comp (Subalgebra.equivOfEq A A rfl).toAlgHom) = χ :=
    funext fun i => AlgHom.ext fun c => rfl
  rw [this]

theorem w108384 {F : Type} [Field F] [NumberField F] {P : Pair F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : P.w392824 S) : P.C.w392824 S :=
  fun l hl => by
    obtain ⟨𝒳, Z, t, i, z, hs, hp, hpb, -⟩ := hS l hl
    exact ⟨𝒳, t, i, hs, hp, hpb⟩

theorem w440818
    {F : Type} [Field F] [NumberField F] (l : HeightOneSpectrum (𝓞 F)) (a : F) :
    a ∈ (l.valuation F).valuationSubring ↔ FinitePlace.mk l a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  rw [NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff]
  exact HeightOneSpectrum.one_lt_absNorm_nnreal l

theorem w104634
    (G : w486896) {F : Type} [Field F] [NumberField F] (C : w285463 F) (x : C.v294081)
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : C.w392824 S) :
    (⟨C, x, ∅, by simp, by simp⟩ : Pair F).w392824 S := fun l hl => by
  have := ((G.w971740 F C x (FinitePlace.mk l) _ (w440818 l)).1).mp
    (hS l hl)
  simpa [Pair.w127933] using this

theorem w472867
    (w293067 : w885462) {E : Type} [Field E] {C' : w285463 E}
    {x' z : C'.v294081} (h : x'.v903378 = z.v903378) : x' = z :=
  (w293067 E ⟨C', x', ∅, by simp, by simp⟩ 0).1 h

theorem w286539
    {F E : Type} [Field F] [Field E] {C : w285463 F} {C' : w285463 E}
    {p : C'.X ⟶ C.X} {e : C.v294081 → C'.v294081} (hpe : ∀ x, p ⁻¹' {x.v903378} = {(e x).v903378})
    (x : C.v294081) : p (e x).v903378 = x.v903378 := by
  have h : (e x).v903378 ∈ p ⁻¹' {x.v903378} := by rw [hpe]; rfl
  simpa using h

theorem w848168
    {F E : Type} [Field F] [Field E] {C : w285463 F} {C' : w285463 E}
    {p : C'.X ⟶ C.X} {e : C.v294081 → C'.v294081} (hpe : ∀ x, p ⁻¹' {x.v903378} = {(e x).v903378})
    (x : C.v294081) {z : C'.X} (hz : p z = x.v903378) : z = (e x).v903378 := by
  have h : z ∈ p ⁻¹' {x.v903378} := hz
  rw [hpe] at h
  exact h

theorem w278264
    {F E : Type} [Field F] [Field E] {C : w285463 F} {C' : w285463 E}
    {p : C'.X ⟶ C.X} {e : C.v294081 → C'.v294081} (hpe : ∀ x, p ⁻¹' {x.v903378} = {(e x).v903378})
    {n : ℕ} (y : Fin n → C.v294081) :
    p ⁻¹' Set.range (fun i => (y i).v903378) = Set.range fun i => (e (y i)).v903378 := by
  rw [← Set.iUnion_singleton_eq_range, ← Set.iUnion_singleton_eq_range, Set.preimage_iUnion]
  simp only [hpe]

theorem w344532 {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {A : Subalgebra F F⸨X⸩} {A' : Subalgebra E E⸨X⸩} (hA : A' = v973109 A E)
    (χ : Fin n → A →ₐ[F] F) (w322584 : Fin n → A' →ₐ[E] E)
    (h : ∀ i (c : A) (c' : A'), c'.1 = c.1.map (algebraMap F E) →
      w322584 i c' = algebraMap F E (χ i c)) :
    w262729 χ (fun i => (w322584 i).comp (Subalgebra.equivOfEq _ _ hA.symm).toAlgHom) := by
  intro i a a' ha
  exact h i a _ ha

theorem w597608
    {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {A : Subalgebra F F⸨X⸩} {A' : Subalgebra E E⸨X⸩} (hA : A' = v973109 A E)
    (χ : Fin n → A →ₐ[F] F) (χ' : Fin n → v973109 A E →ₐ[E] E) (hs : w262729 χ χ') (i : Fin n)
    (c : A) (c' : A') (hc : c'.1 = c.1.map (algebraMap F E)) :
    (χ' i).comp (Subalgebra.equivOfEq _ _ hA).toAlgHom c' = algebraMap F E (χ i c) :=
  hs i c _ hc

theorem w471906
    (G : w486896) (w627547 : w885462) (w364621 : w125935)
    (w169351 : w405962) {g r : ℕ} {a b B : ℝ}
    (hc : w944474 g 0 r a b B) : w685212 g r a b B := by
  intro F E _ _ _ _ _ C x j S hr hg hj hS m hm
  obtain ⟨⟨C', p, hbc⟩, w220781⟩ := w364621 F E C
  obtain ⟨-, e, hpe, w354342⟩ := w220781 C' p hbc
  obtain ⟨j', hj', hreg, -⟩ := w354342 x j hj
  have key := hc F E ⟨C, x, ∅, by simp, by simp⟩ C' p (e x) S hr hg rfl
    (by simp [Pair.v838020]) hbc (w286539 hpe x)
      (w104634 G C x hS) m hm
  rw [← hreg, ← w679489 m (fun i => i.elim0)]
  refine (w169351 E C' (e x) j' 0 m (fun i => i.elim0) (fun i => i.elim0) _ hj' hm
    (fun i => i.elim0)).mp ?_
  have hT : p ⁻¹' ((∅ : Finset C.X) : Set C.X) =
      Set.range (fun i : Fin 0 => (i.elim0 : C'.v294081).v903378) := by
    simp
  rw [hT] at key
  exact key

theorem w415718
    (G : w486896) (w293067 : w885462) (w364621 : w125935) (w169351 : w405962)
    {g r : ℕ} {a b B : ℝ}
    (hw : w685212 g r a b B) : w944474 g 0 r a b B := by
  intro F E _ _ _ _ _ P C' p x' S hr hg hcard w795580 hbc hx hS m hm
  have hΔ : P.Δ = ∅ := Finset.card_eq_zero.mp hcard
  obtain ⟨j, hj⟩ := (G.w532696 F P.C).1 P.x
  obtain ⟨-, e, hpe, w354342⟩ := (w364621 F E P.C).2 C' p hbc
  obtain ⟨j', hj', hreg, -⟩ := w354342 P.x j hj
  obtain rfl : x' = e P.x := w472867 w293067
    (w848168 hpe P.x hx)
  have key := hw F E P.C P.x j S hr hg hj (w108384 hS) m hm
  rw [← hreg, ← w679489 m (fun i => i.elim0)] at key
  have := (w169351 E C' (e P.x) j' 0 m (fun i => i.elim0) (fun i => i.elim0) _ hj' hm
    (fun i => i.elim0)).mpr key
  have hT : p ⁻¹' (P.Δ : Set P.C.X) =
      Set.range (fun i : Fin 0 => (i.elim0 : C'.v294081).v903378) := by
    simp [hΔ]
  rw [hT]
  exact this

theorem w973218
    (G : w486896) (w293067 : w885462) (w364621 : w125935) (w169351 : w405962)
    {g r : ℕ} {n : ℕ} {a B : ℝ}
    (hc : w944474 g n r (1 + a) (1 + a) B) : w036227 g n r a B := by
  intro F E _ _ _ _ _ P j y χ S hr hg hj w259650 hΔ hχ hS
  obtain ⟨⟨C', p, hbc⟩, w220781⟩ := w364621 F E P.C
  obtain ⟨-, e, hpe, w354342⟩ := w220781 C' p hbc
  obtain ⟨j', hj', hreg, w107972⟩ := w354342 P.x j hj
  obtain ⟨ev, w000881⟩ := G.values E C' (e P.x) j' hj'
  have w713276 : ∀ i, e (y i) ≠ e P.x := by
    intro i h
    have h1 := w286539 hpe (y i)
    rw [h, w286539 hpe P.x] at h1
    apply P.off
    have h2 : P.x.v903378 ∈ (P.Δ : Set P.C.X) := by rw [hΔ, h1]; exact ⟨i, rfl⟩
    exact h2
  have hχ' : ∀ i, w078688 j' (e (y i)) (ev ⟨e (y i), w713276 i⟩) := fun i =>
    (w000881 ⟨e (y i), w713276 i⟩ _).mpr rfl
  refine ⟨fun i => (ev ⟨e (y i), w713276 i⟩).comp (Subalgebra.equivOfEq _ _ hreg.symm).toAlgHom,
    w344532 hreg χ _ fun i => (w107972 (y i) (χ i) _ (hχ i)).mp (hχ' i),
      fun m hm => ?_⟩
  rw [w178871]
  refine (w169351 E C' (e P.x) j' n m (fun i => e (y i)) _ _ hj' hm hχ').mp ?_
  have hcd := ((w293067 F P n).2).mpr ⟨y, w259650, hΔ⟩
  have key := hc F E P C' p (e P.x) S hr hg hcd.1 hcd.2 hbc
    (w286539 hpe P.x) hS m hm
  rw [hΔ, w278264 hpe] at key
  exact key

theorem w503940
    (G : w486896) (w293067 : w885462) (w364621 : w125935) (w169351 : w405962)
    {g r : ℕ} {n : ℕ} {a B : ℝ}
    (hp : w036227 g n r a B) : w944474 g n r (1 + a) (1 + a) B := by
  intro F E _ _ _ _ _ P C' p x' S hr hg hcard w795580 hbc hx hS m hm
  obtain ⟨y, w259650, hΔ⟩ := ((w293067 F P n).2).mp ⟨hcard, w795580⟩
  obtain ⟨j, hj⟩ := (G.w532696 F P.C).1 P.x
  obtain ⟨ev, w000881⟩ := G.values F P.C P.x j hj
  have w713276 : ∀ i, y i ≠ P.x := by
    intro i h
    apply P.off
    have h2 : P.x.v903378 ∈ (P.Δ : Set P.C.X) := by rw [hΔ, ← h]; exact ⟨i, rfl⟩
    exact h2
  have hχ : ∀ i, w078688 j (y i) (ev ⟨y i, w713276 i⟩) := fun i =>
    (w000881 ⟨y i, w713276 i⟩ _).mpr rfl
  obtain ⟨χ', w789555, hle⟩ := hp F E P j y _ S hr hg hj w259650 hΔ hχ hS
  obtain ⟨-, e, hpe, w354342⟩ := (w364621 F E P.C).2 C' p hbc
  obtain ⟨j', hj', hreg, w107972⟩ := w354342 P.x j hj
  obtain rfl : x' = e P.x := w472867 w293067
    (w848168 hpe P.x hx)
  have hχ' : ∀ i, w078688 j' (e (y i))
      ((χ' i).comp (Subalgebra.equivOfEq _ _ hreg).toAlgHom) := fun i =>
    (w107972 (y i) _ _ (hχ i)).mpr
      (w597608 hreg (fun i => ev ⟨y i, w713276 i⟩) χ' w789555 i)
  have := (w169351 E C' (e P.x) j' n m (fun i => e (y i)) _ _ hj' hm hχ').mpr
    ((w178871 hreg χ' _).mpr (hle m hm))
  rw [hΔ, w278264 hpe]
  exact this

end

theorem w320029 : w808455 := fun G w293067 w364621 w169351 _ _ _ _ _ =>
  ⟨⟨w471906 G w293067 w364621 w169351,
      w415718 G w293067 w364621 w169351⟩,
    fun _ => ⟨w973218 G w293067 w364621 w169351,
      w503940 G w293067 w364621 w169351⟩⟩

end w439130.w285463

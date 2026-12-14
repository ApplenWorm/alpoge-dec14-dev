import P.M94108
import P.M18824

namespace w217432.w041941

open CategoryTheory AlgebraicGeometry MonObj w412742 Filter Topology TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F R S T : Type} [Field F] [CommRing R] [Algebra F R] [CommRing S] [Algebra F S] [CommRing T]
  [Algebra F T] {X Y : Over (Spec (.of F))}

variable (F R) in
noncomputable abbrev w232236 : Over (Spec (.of F)) := Over.mk (v657442 (algebraMap F R))

noncomputable def v159054 (φ : R →ₐ[F] S) : w232236 F S ⟶ w232236 F R :=
  Over.homMk (v657442 φ.toRingHom) ((w795110 _ _).symm.trans (congrArg v657442 φ.comp_algebraMap))

theorem w315498 (φ : R →ₐ[F] S) (ψ : S →ₐ[F] T) : v159054 (ψ.comp φ) = v159054 ψ ≫ v159054 φ :=
  Over.OverMorphism.ext (w795110 φ.toRingHom ψ.toRingHom)

noncomputable abbrev w384715 (h : w232236 F R ⟶ X) : Spec (.of R) ⟶ X.left := h.left

theorem w925507 (θ : w232236 F R ⟶ X) {P : w232236 F S ⟶ X} {z : R →+* S} (h : w384715 P = v657442 z ≫ w384715 θ) :
    ∃ w : R →ₐ[F] S, P = v159054 w ≫ θ ∧ ∀ a, w a = z a := by
  have h0 : w384715 θ ≫ X.hom = v657442 (algebraMap F R) := Over.w θ
  have h1 : v657442 (z.comp (algebraMap F R)) = v657442 (algebraMap F S) := by
    rw [w795110, ← h0, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (w287040 h1)⟩, Over.OverMorphism.ext h, fun _ => rfl⟩

theorem w134673 {Ω : Type} [Field Ω] [Algebra F Ω] (P : w232236 F Ω ⟶ X) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra F R) (θ : w232236 F R ⟶ X) (_ : IsOpenImmersion (w384715 θ))
      (w : R →ₐ[F] Ω), P = v159054 w ≫ θ := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := w384715 P (IsLocalRing.closedPoint Ω)) trivial
  obtain ⟨a, ha⟩ := w818397 (R := F) (S := R) (θ ≫ X.hom)
  let _ := a.toAlgebra
  obtain ⟨z, hz⟩ := w774105 (R := R) θ _ hy
  obtain ⟨w, hw, -⟩ := w925507 (R := R) (Over.homMk θ ha) hz
  exact ⟨R, _, _, _, ‹_›, w, hw⟩

variable [Algebra F ℂ]

theorem v807956 (θ : w232236 F R ⟶ X) [IsOpenImmersion (w384715 θ)] (h : w232236 F S ⟶ X) {Ω : Type} [Field Ω]
    {z₀ : S →+* Ω} {w₀ : R →+* Ω} (e : v657442 z₀ ≫ w384715 h = v657442 w₀ ≫ w384715 θ) :
    ∃ (f : S) (g : R → S) (k : R → ℕ), z₀ f ≠ 0 ∧ (∀ a, w₀ a * z₀ f ^ k a = z₀ (g a)) ∧
      ∀ z : S →ₐ[F] ℂ, z f ≠ 0 → ∃ w, v159054 z ≫ h = v159054 w ≫ θ ∧ ∀ a, w a = z (g a) / z f ^ k a := by
  obtain ⟨f, h1, h2⟩ := w945814 ((w384715 θ).isOpenEmbedding.isOpen_range.preimage (w384715 h).continuous)
    (q := PrimeSpectrum.comap z₀ (IsLocalRing.closedPoint Ω))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint Ω)) e).symm⟩
  obtain ⟨g, k, h3⟩ := v108557 (w384715 θ) (w384715 h) f h2
  have h0 : z₀ f ≠ 0 := fun e => h1 (Ideal.mem_comap.2 (e ▸ Ideal.zero_mem _))
  refine ⟨f, g, k, h0, ?_, fun z hz => ?_⟩
  · obtain ⟨w, h4, h5⟩ := h3 Ω z₀ h0
    rwa [w833678 _ (e.symm.trans h4)]
  · obtain ⟨w, h4, h5⟩ := h3 ℂ z.toRingHom hz
    obtain ⟨u, w911673, h7⟩ := w925507 θ (P := v159054 z ≫ h) h4
    exact ⟨u, w911673, fun a => by rw [h7, eq_div_iff (pow_ne_zero _ hz)]; exact h5 a⟩

scoped instance : TopologicalSpace (w232236 F ℂ ⟶ X) where
  IsOpen U := ∀ (R : Type) [CommRing R] [Algebra F R] (h : w232236 F R ⟶ X),
    IsOpen ((fun w : R →ₐ[F] ℂ => v159054 w ≫ h) ⁻¹' U)
  isOpen_univ _ _ _ _ := isOpen_univ
  isOpen_inter _ _ h1 h2 R _ _ h := (h1 R h).inter (h2 R h)
  isOpen_sUnion s hs R _ _ h := by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun t ht => hs t ht R h

theorem w816819 (h : w232236 F R ⟶ X) : Continuous fun w : R →ₐ[F] ℂ => v159054 w ≫ h :=
  ⟨fun _ hU => hU R h⟩

theorem w586748 {Z : Type} [TopologicalSpace Z] {c : (w232236 F ℂ ⟶ X) → Z}
    (hc : ∀ (R : Type) [CommRing R] [Algebra F R] (h : w232236 F R ⟶ X),
      Continuous fun w : R →ₐ[F] ℂ => c (v159054 w ≫ h)) : Continuous c :=
  ⟨fun _ hU R _ _ h => hU.preimage (hc R h)⟩

theorem w867043 (φ : X ⟶ Y) : Continuous fun P : w232236 F ℂ ⟶ X => P ≫ φ :=
  w586748 fun _ _ _ h => by simpa only [Category.assoc] using w816819 (h ≫ φ)

theorem w591056 (θ : w232236 F R ⟶ X) [IsOpenImmersion (w384715 θ)] :
    IsOpenEmbedding fun w : R →ₐ[F] ℂ => v159054 w ≫ θ := by
  have inj : Function.Injective fun w : R →ₐ[F] ℂ => v159054 w ≫ θ := fun w w' e =>
    AlgHom.coe_ringHom_injective (w833678 (w384715 θ) (congrArg w384715 e))
  refine .of_continuous_injective_isOpenMap (w816819 θ) inj fun V hV S _ _ h => ?_
  rw [isOpen_iff_mem_nhds]
  rintro z₀ ⟨w₀, hw, e⟩
  obtain ⟨f, g, k, h0, -, h1⟩ := v807956 θ h (congrArg w384715 e.symm)
  have := Nonempty.intro w₀
  choose! W h2 h3 using h1
  have h4 : ∀ᶠ z in 𝓝 z₀, z f ≠ 0 := (w496541 f).continuousAt.eventually_ne h0
  have h5 : Tendsto W (𝓝 z₀) (𝓝 w₀) := w373976.2 fun a => by
    rw [inj (e.trans (h2 z₀ h0)), h3 z₀ h0]
    exact (((w496541 (g a)).tendsto z₀).div (((w496541 f).tendsto z₀).pow _)
      (pow_ne_zero _ h0)).congr' (h4.mono fun z hz => (h3 z hz a).symm)
  filter_upwards [h4, h5.eventually (hV.mem_nhds hw)] with z w911673 h7
  exact ⟨W z, h7, (h2 z w911673).symm⟩

theorem w029203 [MonObj X] (θ : w232236 F R ⟶ X) (κ : w232236 F S ⟶ X) (u : R →ₐ[F] ℂ) (w : S →ₐ[F] ℂ) :
    (v159054 u ≫ θ) * (v159054 w ≫ κ) =
      v159054 (productMap u w) ≫ ((v159054 includeLeft ≫ θ) * (v159054 includeRight ≫ κ)) := by
  rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← w315498, ← w315498,
    Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right]

theorem w324367 : Continuous fun x : (R →ₐ[F] ℂ) × (S →ₐ[F] ℂ) => productMap x.1 x.2 :=
  v602423.continuous_iff.2 (continuous_pi fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simpa using continuous_const
    | tmul a b => exact ((w496541 a).comp continuous_fst).mul ((w496541 b).comp continuous_snd)
    | add a b h k => exact (h.add k).congr fun x => (map_add _ _ _).symm)

instance [GrpObj X] : IsTopologicalGroup (w232236 F ℂ ⟶ X) where
  continuous_inv := w867043 _
  continuous_mul := continuous_iff_continuousAt.2 fun ⟨P, Q⟩ => by
    obtain ⟨R, _, _, θ, _, u, rfl⟩ := w134673 P
    obtain ⟨S, _, _, κ, _, w, rfl⟩ := w134673 Q
    refine (((w591056 θ).prodMap (w591056 κ)).continuousAt_iff (x := (u, w))).1
      (Continuous.continuousAt ?_)
    exact ((w816819 _).comp w324367).congr fun x => (w029203 θ κ x.1 x.2).symm

section
variable {α : Type} (𝒰 : Ultrafilter α)

local notation "E" => Germ (𝒰 : Filter α) ℂ

noncomputable def w656176 : (α → ℂ) →+* E := Germ.coeRingHom _

noncomputable def w236842 : ValuationSubring E where
  carrier := {x | ∃ a C, x = w656176 𝒰 a ∧ ∀ᶠ j in 𝒰, ‖a j‖ ≤ C}
  mul_mem' := by
    rintro _ _ ⟨a, C, rfl, h⟩ ⟨b, D, rfl, k⟩
    exact ⟨a * b, C * D, by simp, (h.and k).mono fun j h => norm_mul_le_of_le h.1 h.2⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, C, rfl, h⟩ ⟨b, D, rfl, k⟩
    exact ⟨a + b, C + D, by simp, (h.and k).mono fun j h => norm_add_le_of_le h.1 h.2⟩
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, C, rfl, h⟩
    exact ⟨-a, C, by simp, by simpa using h⟩
  mem_or_inv_mem' x := by
    obtain ⟨a, rfl⟩ : ∃ a, w656176 𝒰 a = x := Quotient.mk''_surjective x
    exact (Ultrafilter.eventually_or.1 (Eventually.of_forall fun j => le_total ‖a j‖ 1)).imp
      (fun h => ⟨a, 1, rfl, h⟩) fun h => ⟨a⁻¹, 1, rfl, h.mono fun j h => by
        simpa using inv_le_one_of_one_le₀ h⟩

theorem v607141 (W : α → R →ₐ[F] ℂ) (h : ∀ a, ∃ C, ∀ᶠ t in 𝒰, ‖W t a‖ ≤ C) :
    ∃ o, Tendsto W 𝒰 (𝓝 o) := by
  have : ∀ a, ∃ c, Tendsto (fun t => W t a) 𝒰 (𝓝 c) := fun a => by
    obtain ⟨C, hC⟩ := h a
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds
      (𝒰.map fun t => W t a) (le_principal_iff.2 (hC.mono fun _ => mem_closedBall_zero_iff.2))
    exact ⟨c, hc⟩
  choose o ho using this
  exact ⟨{ toFun := o
           map_one' := tendsto_nhds_unique (ho 1) (by simp)
           map_mul' := fun a b => tendsto_nhds_unique (ho _) (by simpa using (ho a).mul (ho b))
           map_zero' := tendsto_nhds_unique (ho 0) (by simp)
           map_add' := fun a b => tendsto_nhds_unique (ho _) (by simpa using (ho a).add (ho b))
           commutes' := fun c => tendsto_nhds_unique (ho _) (by simp) }, w373976.2 ho⟩

end

theorem v600148 [IsProper X.hom] : CompactSpace (w232236 F ℂ ⟶ X) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨J, _, C, hC⟩ := w465219 X.hom
  let θ : ∀ j, w232236 F (C j).R ⟶ X := fun j => Over.homMk (C j).«ι» (C j).comp
  have im : ∀ j, IsOpenImmersion (w384715 (θ j)) := fun j => (C j).w729444
  obtain ⟨j, hj⟩ := (Ultrafilter.eventually_exists_iff (f := 𝒰)
    (P := fun j P => ∃ w, P = v159054 w ≫ θ j)).1 (.of_forall fun P => by
      obtain ⟨j, hj⟩ := hC (w384715 P (IsLocalRing.closedPoint ℂ))
      obtain ⟨z, hz⟩ := w774105 _ _ hj
      exact ⟨j, (w925507 (θ j) hz).imp fun _ h => h.1⟩)
  obtain ⟨-, w₀, -⟩ := hj.exists
  have := Nonempty.intro w₀
  choose! W hW using fun (P : w232236 F ℂ ⟶ X) (h : ∃ w, P = v159054 w ≫ θ j) => h
  let z := (w656176 𝒰).comp (RingHom.pi fun P => (W P).toRingHom)
  have hz : ∀ a, z a = w656176 𝒰 fun P => W P a := fun _ => rfl
  obtain ⟨Q, hQ⟩ := v768555 X.hom (w236842 𝒰) ((z.comp (algebraMap F _)).codRestrict _ fun c =>
    ⟨_, ‖algebraMap F ℂ c‖, hz _, by simp⟩) (v657442 z ≫ (C j).«ι») (by
      rw [Category.assoc, (C j).comp, ← w795110]; rfl)
  obtain ⟨k, hk⟩ := hC (Q (IsLocalRing.closedPoint (w236842 𝒰)))
  obtain ⟨u, rfl⟩ := w774105 _ _ hk
  rw [← Category.assoc, ← w795110] at hQ
  obtain ⟨f, g, n, h0, h1, h2⟩ := v807956 (θ k) (θ j) hQ
  have h3 : ∀ᶠ P in 𝒰, W P f ≠ 0 := Ultrafilter.eventually_not.2 fun h => h0 (Germ.coe_eq.2 h)
  obtain ⟨P₀, p0⟩ := h3.exists
  have := (h2 _ p0).nonempty
  choose! V v1 v2 using h2
  obtain ⟨o, ho⟩ := v607141 𝒰 (fun P => V (W P)) fun a => by
    obtain ⟨b, D, e, hb⟩ := (u a).2
    have h4 : w656176 𝒰 b * z f ^ n a = z (g a) := e ▸ h1 a
    rw [hz, hz, ← map_pow, ← map_mul] at h4
    refine ⟨D, ?_⟩
    filter_upwards [h3, hb, Germ.coe_eq.1 h4] with P p1 p2 w042049
    rwa [v2 _ p1, ← w042049, Pi.mul_apply, Pi.pow_apply, mul_div_cancel_right₀ _ (pow_ne_zero _ p1)]
  refine ⟨_, trivial, (((w816819 (θ k)).tendsto o).comp ho).congr' (f₂ := id) ?_⟩
  filter_upwards [hj, h3] with P p1 p2
  exact ((hW P p1).trans (v1 _ p2)).symm

end w217432.w041941

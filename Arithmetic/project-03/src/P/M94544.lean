import P.M77149
import P.M94108
import P.M82970

namespace w217432.w412742

open CategoryTheory AlgebraicGeometry MonObj Filter w711555 Algebra.TensorProduct
open scoped TensorProduct
variable {M : w870640} {A : w589644 M} (C : w289150 A.X.hom)

def v208099 (P : A.w703009 (algebraMap M w340002)) (w : C.R →ₐ[M] w340002) : Prop :=
  P.left = v657442 (w : C.R →+* w340002) ≫ C.ι

variable {C} {P P' : A.w703009 (algebraMap M w340002)} {w w' : C.R →ₐ[M] w340002}

theorem w925507 {z : C.R →+* w340002} (h : P.left = v657442 z ≫ C.ι) :
    ∃ w, v208099 C P w ∧ ∀ a, w a = z a := by
  have h1 : v657442 (z.comp (algebraMap M C.R)) = v657442 (algebraMap M w340002) := by
    rw [w795110, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (w287040 h1)⟩, h, fun _ => rfl⟩

theorem v208099.v633342 (h : v208099 C P w) (h' : v208099 C P w') : w = w' :=
  AlgHom.coe_ringHom_injective (w833678 C.ι (h.symm.trans h'))

theorem v208099.eq (h : v208099 C P w) (h' : v208099 C P' w') (e : ∀ l, w (C.x l) = w' (C.x l)) : P = P' := by
  obtain rfl : w = w' := AlgHom.ext_of_adjoin_eq_top C.gen (by rintro _ ⟨l, rfl⟩; exact e l)
  exact Over.OverMorphism.ext (h.trans h'.symm)

theorem v208099.v089970 (h : v208099 C P w) (ψ : v050344 (Set.range (algebraMap M w340002))) :
    ∃ w', v208099 C (w007409.v089970 A ψ P) w' ∧ ∀ a, w' a = ψ.1 (w a) :=
  w925507 (P := w007409.v089970 A ψ P) (z := (ψ.1 : w340002 →+* w340002).comp (w : C.R →+* w340002)) (by
    rw [w795110, Category.assoc, ← show P.left = _ from h]
    rfl)

theorem w899793 {J : Type} (C : J → w289150 A.X.hom) (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) :
    ∃ (j : J) (ε : (C j).R →+* M), η[A.X].left = v657442 ε ≫ (C j).ι := by
  obtain ⟨j, hj⟩ := h (η[A.X].left (IsLocalRing.closedPoint M))
  exact ⟨j, w774105 (C j).ι _ hj⟩

theorem w487983 (C C₀ : w289150 A.X.hom) {ε : C₀.R →+* M} (hε : η[A.X].left = v657442 ε ≫ C₀.ι) :
    ∃ (f : C.R ⊗[M] C.R) (g : C₀.R → C.R ⊗[M] C.R) (k : C₀.R → ℕ),
      (∀ w : C.R →ₐ[M] w340002, productMap w w f = 1) ∧ ∀ P P' w w', v208099 C P w → v208099 C P' w' →
        productMap w w' f ≠ 0 → ∃ u, v208099 C₀ (P / P') u ∧
          ∀ a, u a * productMap w w' (f ^ k a) = productMap w w' (g a) := by
  let pt : ∀ {S : Type} [CommRing S] [Algebra M S], (C.R →ₐ[M] S) →
      (Over.mk (v657442 (algebraMap M S)) ⟶ A.X) := fun φ =>
    Over.homMk (v657442 φ.toRingHom ≫ C.ι) (by
      rw [Category.assoc, C.comp, ← w795110]
      exact congrArg v657442 φ.comp_algebraMap)
  let tr : ∀ {S T : Type} [CommRing S] [Algebra M S] [CommRing T] [Algebra M T], (S →ₐ[M] T) →
      (Over.mk (v657442 (algebraMap M T)) ⟶ Over.mk (v657442 (algebraMap M S))) := fun φ =>
    Over.homMk (v657442 φ.toRingHom) ((w795110 _ _).symm.trans (congrArg v657442 φ.comp_algebraMap))
  have e1 : ∀ {T : Type} [CommRing T] [Algebra M T] (φ : C.R ⊗[M] C.R →ₐ[M] T),
      v657442 φ.toRingHom ≫ (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left =
        (pt (φ.comp includeLeft) / pt (φ.comp includeRight)).left := fun φ => by
    have k : ∀ ρ : C.R →ₐ[M] C.R ⊗[M] C.R, tr φ ≫ pt ρ = pt (φ.comp ρ) := fun ρ =>
      Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ C.ι) (w795110 ρ.toRingHom φ.toRingHom).symm))
    rw [← k, ← k, ← GrpObj.comp_div]
    rfl
  generalize (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left = d at e1
  obtain ⟨f, h1, h2⟩ := w992329 (T := C.R) («μ» := (lmul' M (S := C.R)).toRingHom)
    (fun a => ⟨a ⊗ₜ 1, by simp⟩) (C₀.ι.isOpenEmbedding.isOpen_range.preimage d.continuous)
    fun q => by
      have := e1 (lmul' M)
      rw [lmul'_comp_includeLeft, lmul'_comp_includeRight, div_self', Hom.one_def, Over.comp_left,
        hε, ← Category.assoc] at this
      exact ⟨_, (congrArg (· q) this).symm⟩
  obtain ⟨g, k, h3⟩ := v108557 C₀.ι d f h2
  refine ⟨f, g, k, fun w => ?_, fun P P' w w' hw hw' h0 => ?_⟩
  · have : productMap w w = w.comp (lmul' M) := by ext <;> simp
    rw [this]
    exact (congrArg w h1).trans (map_one w)
  · obtain ⟨z, h4, h5⟩ := h3 w340002 (productMap w w').toRingHom h0
    rw [e1, productMap_left, productMap_right, show pt w = P from Over.OverMorphism.ext hw.symm,
      show pt w' = P' from Over.OverMorphism.ext hw'.symm] at h4
    obtain ⟨u, w911673, h7⟩ := w925507 h4
    exact ⟨u, w911673, fun a => by rw [h7, map_pow]; exact h5 a⟩

theorem w628979 {C₀ : w289150 A.X.hom} {ε : C₀.R →+* M} (hε : η[A.X].left = v657442 ε ≫ C₀.ι) :
    ∃ o, v208099 C₀ 1 o ∧ ∀ a, o a = algebraMap M w340002 (ε a) :=
  w925507 (P := 1) (C := C₀) (z := (algebraMap M w340002).comp ε) (by
    rw [w795110, Category.assoc, ← hε]
    rfl)

variable [NumberField M]

theorem w785473 {J : Type} [Finite J] (C : J → w289150 A.X.hom)
    (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) : w929107 fun _ _ e => ∀ P : A.w703009 (algebraMap M w340002),
      ∃ j w, v208099 (C j) P w ∧ ∀ l, ‖e (w ((C j).x l))‖ ≤ 1 := by
  by_contra H
  simp only [w929107, eventually_atTop, not_exists, not_forall] at H
  choose m hm p hp hmp e P hP using H
  choose i hi using fun n => h ((P n).left (IsLocalRing.closedPoint w340002))
  obtain ⟨i₀, h0⟩ : ∃ i₀, ∀ᶠ n in hyperfilter ℕ, i n = i₀ := by
    simpa [Filter.Eventually] using (Ultrafilter.finite_biUnion_mem_iff (f := hyperfilter ℕ) (is := Set.univ)
      (s := fun j => {n | i n = j}) Set.finite_univ).1 (univ_mem' fun n => by simp)
  obtain ⟨n₀, hn₀⟩ := h0.exists
  have h1 : ∀ n, ∃ w : (C i₀).R →ₐ[M] w340002, i n = i₀ → v208099 (C i₀) (P n) w := fun n => by
    by_cases k : i n = i₀
    · obtain ⟨z, hz⟩ := w774105 (C i₀).ι (P n).left (k ▸ hi n)
      exact (w925507 hz).imp fun w hw _ => hw.1
    · obtain ⟨z, hz⟩ := w774105 (C i₀).ι (P n₀).left (hn₀ ▸ hi n₀)
      exact (w925507 hz).imp fun w _ k' => (k k').elim
  choose w hw using h1
  let z : (C i₀).R →+* Germ (hyperfilter ℕ : Filter ℕ) w340002 :=
    (Germ.coeRingHom _).comp (RingHom.pi fun n => (w n : (C i₀).R →+* w340002))
  have hz : ∀ a, z a = ((fun n => w n a : ℕ → w340002) : Germ _ w340002) := fun _ => rfl
  let O : ValuationSubring (Germ (hyperfilter ℕ : Filter ℕ) w340002) :=
    { carrier := {y | ∃ v : ℕ → w340002, (v : Germ _ w340002) = y ∧ ∀ᶠ n in hyperfilter ℕ, ‖e n (v n)‖ ≤ 1}
      one_mem' := ⟨1, rfl, .of_forall fun n => by simp⟩
      zero_mem' := ⟨0, rfl, .of_forall fun n => by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a * b, rfl, (ha.and hb).mono fun n k => by simpa using mul_le' k.1 k.2⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a + b, rfl, (ha.and hb).mono fun n k => by simpa using v707039 k.1 k.2⟩
      neg_mem' := by
        rintro _ ⟨a, rfl, ha⟩
        exact ⟨-a, rfl, ha.mono fun n k => by simpa using k⟩
      mem_or_inv_mem' := fun y => by
        induction y using Germ.inductionOn with | h a => ?_
        refine (Ultrafilter.em (hyperfilter ℕ) fun n => ‖e n (a n)‖ ≤ 1).imp
          (fun k => ⟨a, rfl, k⟩) fun k => ⟨a⁻¹, rfl, k.mono fun n k => ?_⟩
        simpa using inv_le_one_of_one_le₀ (not_le.1 k).le }
  have h2 : ∀ c : M, (z.comp (algebraMap M _)) c ∈ O := fun c => by
    refine ⟨_, (hz _).symm, ?_⟩
    obtain ⟨b, hb⟩ := eventually_atTop.1 (w955605 c)
    refine ((eventually_ge_atTop b).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn => ?_
    rw [AlgHom.commutes]
    exact hb _ (hn.trans (hm n)) _ (hmp n) _
  obtain ⟨Q, hQ⟩ := v768555 A.X.hom O ((z.comp (algebraMap M _)).codRestrict O h2)
    (v657442 z ≫ (C i₀).ι) (by rw [Category.assoc, (C i₀).comp, ← w795110]; rfl)
  obtain ⟨j, hj⟩ := h (Q (IsLocalRing.closedPoint O))
  obtain ⟨v, w573381⟩ := w774105 (C j).ι Q hj
  rw [w573381, ← Category.assoc, ← w795110] at hQ
  obtain ⟨f, h3, h4⟩ := w945814
    ((C j).ι.isOpenEmbedding.isOpen_range.preimage (C i₀).ι.continuous)
    (q := PrimeSpectrum.comap z (IsLocalRing.closedPoint _))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint _)) hQ).symm⟩
  obtain ⟨g, k, h5⟩ := v108557 (C j).ι (C i₀).ι f h4
  have w911673 : z f ≠ 0 := fun k => h3 (by
    change z f ∈ IsLocalRing.maximalIdeal _
    rw [k]
    exact zero_mem _)
  obtain ⟨v', h7, w376869⟩ := h5 _ z w911673
  obtain rfl := w833678 _ (hQ.symm.trans h7)
  choose y w223984 y2 using fun l => (v ((C j).x l)).2
  have w004267 : ∀ l, ∀ᶠ n in hyperfilter ℕ, y l n * w n f ^ k ((C j).x l) = w n (g ((C j).x l)) :=
    fun l => Germ.coe_eq.1 ((congrArg (· * z f ^ k ((C j).x l)) (w223984 l)).trans (w376869 ((C j).x l)))
  have w754179 : ∀ᶠ n in hyperfilter ℕ, w n f ≠ 0 :=
    Ultrafilter.eventually_not.2 fun k => w911673 (Germ.coe_eq.2 k)
  obtain ⟨n, ⟨w456038, w475049⟩, w303567, w824431⟩ :=
    ((h0.and w754179).and ((eventually_all.2 w004267).and (eventually_all.2 y2))).exists
  obtain ⟨u, w353047, w629055⟩ := h5 w340002 (w n : (C i₀).R →+* w340002) w475049
  obtain ⟨u', w839076, w670006⟩ := w925507 ((hw n w456038).trans w353047)
  refine hP n j u' ⟨w839076, fun l => ?_⟩
  rw [w670006, mul_right_cancel₀ (pow_ne_zero _ w475049) ((w629055 _).trans (w303567 l).symm)]
  exact w824431 l

end w217432.w412742

import Mathlib.Order.Filter.FilterProduct
import P.M83666
import P.M05755
import P.M73002

section
open w403962.v227629
namespace w403962.w864268.Affine

open Filter Algebra.TensorProduct
open scoped TensorProduct

def w771242 (Φ : ∀ (p : ℕ) [Fact p.Prime], (w456366 →+* PadicAlgCl p) → Prop) : Prop :=
  ∀ᶠ m in atTop, ∀ (p : ℕ) [Fact p.Prime], m < p → ∀ e, Φ p e

variable {Φ Ψ : ∀ (p : ℕ) [Fact p.Prime], (w456366 →+* PadicAlgCl p) → Prop}

theorem w771242.mono (h : w771242 Φ) (k : ∀ p [Fact p.Prime] e, Φ p e → Ψ p e) :
    w771242 Ψ :=
  Eventually.mono h fun _ h p _ hp e => k p e (h p hp e)

theorem w771242.v873474 (h : w771242 Φ) (k : w771242 Ψ) :
    w771242 fun p _ e => Φ p e ∧ Ψ p e :=
  (Eventually.and h k).mono fun _ h p _ hp e => ⟨h.1 p hp e, h.2 p hp e⟩

theorem w771242.v586705 (k : ∀ p [Fact p.Prime] e, Ψ p e) : w771242 Ψ :=
  Filter.Eventually.of_forall fun _ p _ _ e => k p e

theorem w771242.w645425 {J : Type} [Finite J] {Φ : J → ∀ (p : ℕ) [Fact p.Prime],
    (w456366 →+* PadicAlgCl p) → Prop}
    (h : ∀ j, w771242 (Φ j)) : w771242 fun p _ e => ∀ j, Φ j p e :=
  (eventually_all.2 h).mono fun _ h p _ hp e j => h j p hp e

variable {M : w982096} [NumberField M]

theorem w449428 (z : M) :
    w771242 fun _ _ e => ‖e (algebraMap M w456366 z)‖ ≤ 1 :=
  (w804443 z).mono fun _ h p _ hp e =>
    h p hp (e.comp (algebraMap M w456366))

variable {R : Type} [CommRing R] [Algebra M R] {n : ℕ} (x : Fin n → R)

structure w712635 {p : ℕ} [Fact p.Prime] (e : w456366 →+* PadicAlgCl p) (r : ℝ)
    (w w' : R →ₐ[M] w456366) :
    Prop where
  left : ∀ l, ‖e (w (x l))‖ ≤ 1
  right : ∀ l, ‖e (w' (x l))‖ ≤ 1
  sub : ∀ l, ‖e (w (x l)) - e (w' (x l))‖ ≤ r

section
variable {x} {p : ℕ} [Fact p.Prime] {e : w456366 →+* PadicAlgCl p} {r : ℝ}
    {w w' w'' : R →ₐ[M] w456366}

omit [NumberField M] in
theorem w712635.symm (h : w712635 x e r w w') : w712635 x e r w' w :=
  ⟨h.right, h.left, fun l => (norm_sub_rev _ _).trans_le (h.sub l)⟩

omit [NumberField M] in
theorem w712635.trans (h : w712635 x e r w w')
    (k : w712635 x e r w' w'') : w712635 x e r w w'' :=
  ⟨h.left, k.right, fun l => by simpa using w877358.w673332 (h.sub l) (k.sub l)⟩

omit [NumberField M] in
theorem w712635.v419109 (h : w712635 x e r w w') (hr : 0 ≤ r) :
    w712635 x e r w w :=
  ⟨h.left, h.left, fun l => by simpa using hr⟩

theorem w116137 {a b : PadicAlgCl p} {s t : ℝ} (h : ‖a‖ ≤ s) (k : ‖b‖ ≤ t) :
    ‖a * b‖ ≤ s * t :=
  (norm_mul _ _).trans_le (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

theorem w783842 {a a' b b' : PadicAlgCl p} (h1 : ‖a‖ ≤ 1) (h2 : ‖b'‖ ≤ 1)
    (h3 : ‖a - a'‖ ≤ r)
    (h4 : ‖b - b'‖ ≤ r) : ‖a * b - a' * b'‖ ≤ r := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  exact w877358.w673332 (by simpa using w116137 h1 h4) (by
    simpa using w116137 h3 h2)

end

theorem w598040 (hx : Algebra.adjoin M (Set.range x) = ⊤) (a : R) :
    w771242 fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ w w' : R →ₐ[M] w456366, w712635 x e r w w' →
      ‖e (w a)‖ ≤ 1 ∧ ‖e (w a) - e (w' a)‖ ≤ r := by
  have ha : a ∈ Algebra.adjoin M (Set.range x) := hx ▸ trivial
  induction ha using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨l, rfl⟩ := h
    exact .v586705 fun _ _ _ _ _ _ _ h => ⟨h.left l, h.sub l⟩
  | algebraMap c =>
    exact (w449428 c).mono fun _ _ _ h r hr w w' _ => by simpa [hr] using h
  | add a b _ _ ha hb =>
    refine (ha.v873474 hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_add]
    exact ⟨w877358.w673332 (h.1 r hr w w' k).1 (h.2 r hr w w' k).1, by
      rw [add_sub_add_comm]
      exact w877358.w673332 (h.1 r hr w w' k).2 (h.2 r hr w w' k).2⟩
  | mul a b _ _ ha hb =>
    refine (ha.v873474 hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_mul]
    exact ⟨by simpa using w116137 (h.1 r hr w w' k).1 (h.2 r hr w w' k).1,
      w783842 (h.1 r hr w w' k).1 (h.2 r hr w' w k.symm).1 (h.1 r hr w w' k).2
        (h.2 r hr w w' k).2⟩

theorem w873594 (hx : Algebra.adjoin M (Set.range x) = ⊤)
    (s : R ⊗[M] R) : w771242 fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ u u' w w' : R →ₐ[M] w456366, w712635 x e r u u' →
      w712635 x e r w w' →
      ‖e (productMap u w s)‖ ≤ 1 ∧ ‖e (productMap u w s) - e (productMap u' w' s)‖ ≤ r ∧
      ‖e (productMap u w s) - e (productMap u' w s) -
        (e (productMap u w' s) - e (productMap u' w' s))‖ ≤ r * r := by
  induction s using TensorProduct.induction_on with
  | zero => exact .v586705 fun _ _ _ r hr _ _ _ _ _ _ => by simp [hr, mul_nonneg]
  | tmul a b =>
    refine ((w598040 x hx a).v873474
      (w598040 x hx b)).mono fun _ _ e h r hr u u' w w' k k' => ?_
    simp only [productMap_apply_tmul, map_mul]
    refine ⟨by simpa using w116137 (h.1 r hr _ _ k).1 (h.2 r hr _ _ k').1,
      w783842 (h.1 r hr _ _ k).1 (h.2 r hr _ _ k'.symm).1 (h.1 r hr _ _ k).2
        (h.2 r hr _ _ k').2, ?_⟩
    convert w116137 (h.1 r hr _ _ k).2 (h.2 r hr _ _ k').2 using 2
    ring
  | add a b ha hb =>
    refine (ha.v873474 hb).mono fun _ _ _ h r hr u u' w w' k k' => ?_
    obtain ⟨a1, a2, a3⟩ := h.1 r hr _ _ _ _ k k'
    obtain ⟨w747348, w583709, w462446⟩ := h.2 r hr _ _ _ _ k k'
    simp only [map_add]
    refine ⟨w877358.w673332 a1 w747348, ?_, ?_⟩
    · convert w877358.w673332 a2 w583709 using 2
      ring
    · convert w877358.w673332 a3 w462446 using 2
      ring

end w403962.w864268.Affine

end

section
open w403962.v227629
namespace w403962.w864268.Affine

open CategoryTheory AlgebraicGeometry MonObj Filter Algebra.TensorProduct
open scoped TensorProduct
variable {M : w982096} {A : w667230 M} (C : w872641 A.X.hom)

def v760179 (P : A.v819083 (algebraMap M w456366)) (w : C.R →ₐ[M] w456366) : Prop :=
  P.left = w155758 (w : C.R →+* w456366) ≫ C.ι

variable {C} {P P' : A.v819083 (algebraMap M w456366)} {w w' : C.R →ₐ[M] w456366}

theorem w703191 {z : C.R →+* w456366} (h : P.left = w155758 z ≫ C.ι) :
    ∃ w, v760179 C P w ∧ ∀ a, w a = z a := by
  have h1 : w155758 (z.comp (algebraMap M C.R)) = w155758 (algebraMap M w456366) := by
    rw [w777247, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (w529677 h1)⟩, h, fun _ => rfl⟩

theorem v760179.v633342 (h : v760179 C P w) (h' : v760179 C P w') : w = w' :=
  AlgHom.coe_ringHom_injective (w905585 C.ι (h.symm.trans h'))

theorem v760179.w668848 (h : v760179 C P w) (h' : v760179 C P' w') (e : ∀ l,
    w (C.x l) = w' (C.x l)) : P = P' := by
  obtain rfl : w = w' := AlgHom.ext_of_adjoin_eq_top C.gen (by rintro _ ⟨l, rfl⟩; exact e l)
  exact Over.OverMorphism.ext (h.trans h'.symm)

theorem v760179.w626581 (h : v760179 C P w)
    (ψ : w581640 (Set.range (algebraMap M w456366))) :
    ∃ w', v760179 C (w276347 A ψ P) w' ∧ ∀ a, w' a = ψ.1 (w a) :=
  w703191 (P := w276347 A ψ P) (z := (ψ.1 : w456366 →+* w456366).comp
    (w : C.R →+* w456366)) (by
    rw [w777247, Category.assoc, ← show P.left = _ from h]
    rfl)

theorem w966530 {J : Type} (C : J → w872641 A.X.hom) (h : ∀ y, ∃ j,
    y ∈ Set.range (C j).ι) :
    ∃ (j : J) (ε : (C j).R →+* M), η[A.X].left = w155758 ε ≫ (C j).ι := by
  obtain ⟨j, hj⟩ := h (η[A.X].left (IsLocalRing.closedPoint M))
  exact ⟨j, w513767 (C j).ι _ hj⟩

theorem w838717 (C C₀ : w872641 A.X.hom) {ε : C₀.R →+* M}
    (hε : η[A.X].left = w155758 ε ≫ C₀.ι) :
    ∃ (f : C.R ⊗[M] C.R) (g : C₀.R → C.R ⊗[M] C.R) (k : C₀.R → ℕ),
      (∀ w : C.R →ₐ[M] w456366, productMap w w f = 1) ∧ ∀ P P' w w', v760179 C P w →
        v760179 C P' w' →
        productMap w w' f ≠ 0 → ∃ u, v760179 C₀ (P / P') u ∧
          ∀ a, u a * productMap w w' (f ^ k a) = productMap w w' (g a) := by
  let pt : ∀ {S : Type} [CommRing S] [Algebra M S], (C.R →ₐ[M] S) →
      (Over.mk (w155758 (algebraMap M S)) ⟶ A.X) := fun φ =>
    Over.homMk (w155758 φ.toRingHom ≫ C.ι) (by
      rw [Category.assoc, C.comp, ← w777247]
      exact congrArg w155758 φ.comp_algebraMap)
  let tr : ∀ {S T : Type} [CommRing S] [Algebra M S] [CommRing T] [Algebra M T], (S →ₐ[M] T) →
      (Over.mk (w155758 (algebraMap M T)) ⟶ Over.mk (w155758 (algebraMap M S))) := fun φ =>
    Over.homMk (w155758 φ.toRingHom) ((w777247 _ _).symm.trans
      (congrArg w155758 φ.comp_algebraMap))
  have e1 : ∀ {T : Type} [CommRing T] [Algebra M T] (φ : C.R ⊗[M] C.R →ₐ[M] T),
      w155758 φ.toRingHom ≫ (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left =
        (pt (φ.comp includeLeft) / pt (φ.comp includeRight)).left := fun φ => by
    have k : ∀ ρ : C.R →ₐ[M] C.R ⊗[M] C.R, tr φ ≫ pt ρ = pt (φ.comp ρ) := fun ρ =>
      Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ C.ι) (w777247 ρ.toRingHom φ.toRingHom).symm))
    rw [← k, ← k, ← GrpObj.comp_div]
    rfl
  generalize (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left = d at e1
  obtain ⟨f, h1, h2⟩ := w489744 (T := C.R) («μ» :=
    (lmul' M (S := C.R)).toRingHom)
    (fun a => ⟨a ⊗ₜ 1, by simp⟩) (C₀.ι.isOpenEmbedding.isOpen_range.preimage d.continuous)
    fun q => by
      have := e1 (lmul' M)
      rw [lmul'_comp_includeLeft, lmul'_comp_includeRight, div_self', Hom.one_def, Over.comp_left,
        hε, ← Category.assoc] at this
      exact ⟨_, (congrArg (· q) this).symm⟩
  obtain ⟨g, k, h3⟩ := w486501 C₀.ι d f h2
  refine ⟨f, g, k, fun w => ?_, fun P P' w w' hw hw' h0 => ?_⟩
  · have : productMap w w = w.comp (lmul' M) := by ext <;> simp
    rw [this]
    exact (congrArg w h1).trans (map_one w)
  · obtain ⟨z, h4, h5⟩ := h3 w456366 (productMap w w').toRingHom h0
    rw [e1, productMap_left, productMap_right, show pt w = P from Over.OverMorphism.ext hw.symm,
      show pt w' = P' from Over.OverMorphism.ext hw'.symm] at h4
    obtain ⟨u, w911673, h7⟩ := w703191 h4
    exact ⟨u, w911673, fun a => by rw [h7, map_pow]; exact h5 a⟩

theorem w104532 {C₀ : w872641 A.X.hom} {ε : C₀.R →+* M}
    (hε : η[A.X].left = w155758 ε ≫ C₀.ι) :
    ∃ o, v760179 C₀ 1 o ∧ ∀ a, o a = algebraMap M w456366 (ε a) :=
  w703191 (P := 1) (C := C₀) (z := (algebraMap M w456366).comp ε) (by
    rw [w777247, Category.assoc, ← hε]
    rfl)

variable [NumberField M]

theorem w666517 {J : Type} [Finite J] (C : J → w872641 A.X.hom)
    (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) :
      w771242 fun _ _ e => ∀ P : A.v819083 (algebraMap M w456366),
      ∃ j w, v760179 (C j) P w ∧ ∀ l, ‖e (w ((C j).x l))‖ ≤ 1 := by
  by_contra H
  simp only [w771242, eventually_atTop, not_exists, not_forall] at H
  choose m hm p hp hmp e P hP using H
  choose i hi using fun n => h ((P n).left (IsLocalRing.closedPoint w456366))
  obtain ⟨i₀, h0⟩ : ∃ i₀, ∀ᶠ n in hyperfilter ℕ, i n = i₀ := by
    simpa [Filter.Eventually] using (Ultrafilter.finite_biUnion_mem_iff (f := hyperfilter ℕ)
      (is := Set.univ)
      (s := fun j => {n | i n = j}) Set.finite_univ).1 (univ_mem' fun n => by simp)
  obtain ⟨n₀, hn₀⟩ := h0.exists
  have h1 : ∀ n, ∃ w : (C i₀).R →ₐ[M] w456366, i n = i₀ → v760179 (C i₀) (P n) w :=
    fun n => by
    by_cases k : i n = i₀
    · obtain ⟨z, hz⟩ := w513767 (C i₀).ι (P n).left (k ▸ hi n)
      exact (w703191 hz).imp fun w hw _ => hw.1
    · obtain ⟨z, hz⟩ := w513767 (C i₀).ι (P n₀).left (hn₀ ▸ hi n₀)
      exact (w703191 hz).imp fun w _ k' => (k k').elim
  choose w hw using h1
  let z : (C i₀).R →+* Germ (hyperfilter ℕ : Filter ℕ) w456366 :=
    (Germ.coeRingHom _).comp (RingHom.pi fun n => (w n : (C i₀).R →+* w456366))
  have hz : ∀ a, z a = ((fun n => w n a : ℕ → w456366) : Germ _ w456366) := fun _ => rfl
  let O : ValuationSubring (Germ (hyperfilter ℕ : Filter ℕ) w456366) :=
    { carrier := {y | ∃ v : ℕ → w456366, (v : Germ _ w456366) = y ∧ ∀ᶠ n in hyperfilter ℕ,
      ‖e n (v n)‖ ≤ 1}
      one_mem' := ⟨1, rfl, .of_forall fun n => by simp⟩
      zero_mem' := ⟨0, rfl, .of_forall fun n => by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a * b, rfl, (ha.and hb).mono fun n k => by simpa using w116137 k.1 k.2⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a + b, rfl, (ha.and hb).mono fun n k => by
          simpa using w877358.w673332 k.1 k.2⟩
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
    obtain ⟨b, hb⟩ := eventually_atTop.1 (w449428 c)
    refine ((eventually_ge_atTop b).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn => ?_
    rw [AlgHom.commutes]
    exact hb _ (hn.trans (hm n)) _ (hmp n) _
  obtain ⟨Q, hQ⟩ :=
    w785114 A.X.hom O ((z.comp (algebraMap M _)).codRestrict O h2)
    (w155758 z ≫ (C i₀).ι) (by rw [Category.assoc, (C i₀).comp, ← w777247]; rfl)
  obtain ⟨j, hj⟩ := h (Q (IsLocalRing.closedPoint O))
  obtain ⟨v, w573381⟩ := w513767 (C j).ι Q hj
  rw [w573381, ← Category.assoc, ← w777247] at hQ
  obtain ⟨f, h3, h4⟩ := w475244
    ((C j).ι.isOpenEmbedding.isOpen_range.preimage (C i₀).ι.continuous)
    (q := PrimeSpectrum.comap z (IsLocalRing.closedPoint _))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint _)) hQ).symm⟩
  obtain ⟨g, k, h5⟩ := w486501 (C j).ι (C i₀).ι f h4
  have w911673 : z f ≠ 0 := fun k => h3 (by
    change z f ∈ IsLocalRing.maximalIdeal _
    rw [k]
    exact zero_mem _)
  obtain ⟨v', h7, w376869⟩ := h5 _ z w911673
  obtain rfl := w905585 _ (hQ.symm.trans h7)
  choose y w223984 y2 using fun l => (v ((C j).x l)).2
  have w004267 : ∀ l, ∀ᶠ n in hyperfilter ℕ, y l n * w n f ^ k ((C j).x l) = w n (g ((C j).x l)) :=
    fun l => Germ.coe_eq.1 ((congrArg (· * z f ^ k ((C j).x l)) (w223984 l)).trans (w376869 ((C j).x l)))
  have w754179 : ∀ᶠ n in hyperfilter ℕ, w n f ≠ 0 :=
    Ultrafilter.eventually_not.2 fun k => w911673 (Germ.coe_eq.2 k)
  obtain ⟨n, ⟨w456038, w475049⟩, w303567, w824431⟩ :=
    ((h0.and w754179).and ((eventually_all.2 w004267).and (eventually_all.2 y2))).exists
  obtain ⟨u, w353047, w629055⟩ := h5 w456366 (w n : (C i₀).R →+* w456366) w475049
  obtain ⟨u', w839076, w670006⟩ := w703191 ((hw n w456038).trans w353047)
  refine hP n j u' ⟨w839076, fun l => ?_⟩
  rw [w670006, mul_right_cancel₀ (pow_ne_zero _ w475049) ((w629055 _).trans (w303567 l).symm)]
  exact w824431 l

end w403962.w864268.Affine

end

section
open w403962.v227629
namespace w403962.w864268.Affine

open CategoryTheory AlgebraicGeometry MonObj Filter Algebra.TensorProduct
open scoped TensorProduct
variable {M : w982096} [NumberField M] {A : w667230 M} (C : w872641 A.X.hom)
    {C₀ : w872641 A.X.hom} {ε : C₀.R →+* M}
  (hε : η[A.X].left = w155758 ε ≫ C₀.ι) {o : C₀.R →ₐ[M] w456366} (h1 : v760179 C₀ 1 o)
  (h2 : ∀ a, o a = algebraMap M w456366 (ε a))
include hε h2

theorem w915493 :
    ∃ F H : Fin C₀.n → C.R ⊗[M] C.R, w771242 fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', v760179 C P w → v760179 C P' w' → w712635 C.x e r w w' → ∃ u,
      v760179 C₀ (P / P') u ∧ ∀ l,
      ‖e (productMap w w' (F l)) - 1‖ ≤ r ∧ (e (u (C₀.x l)) - e (o (C₀.x l))) *
        e (productMap w w' (F l)) = e (productMap w w' (H l)) := by
  obtain ⟨f, g, k, h3, h4⟩ := w838717 C C₀ hε
  refine ⟨fun l => f ^ k (C₀.x l),
    fun l => g (C₀.x l) - algebraMap M _ (ε (C₀.x l)) * f ^ k (C₀.x l),
    ((w873594 C.x C.gen f).v873474
      (w771242.w645425 fun l =>
      w873594 C.x C.gen (f ^ k (C₀.x l)))).mono
      fun p _ e h r w575353 r1 P P' w w' w456038 w475049 w303567 => ?_⟩
  have h5 := (h.1 r w575353 _ _ _ _ (w303567.v419109 w575353) w303567.symm).2.1
  obtain ⟨u, w911673, h7⟩ := h4 P P' w w' w456038 w475049 fun h0 => by
    rw [h0, h3, map_zero, map_one, zero_sub, norm_neg, norm_one] at h5
    exact h5.not_gt r1
  refine ⟨u, w911673, fun l => ⟨?_, ?_⟩⟩
  · have := (h.2 l r w575353 _ _ _ _ (w303567.v419109 w575353) w303567.symm).2.1
    rwa [map_pow (productMap w w), h3, one_pow, map_one] at this
  · rw [map_sub, map_mul, AlgHom.commutes, ← h2, ← h7, ← map_sub, ← map_mul, sub_mul]

include h1

theorem w424077 : w771242 fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', v760179 C P w → v760179 C P' w' →
    w712635 C.x e r w w' → ∃ u, v760179 C₀ (P / P') u ∧
      w712635 C₀.x e r u o := by
  obtain ⟨F, H, h3⟩ := w915493 C hε h2
  refine (h3.v873474 ((w771242.w645425 fun l =>
    w873594 C.x C.gen (H l)).v873474
    (w771242.w645425 fun l =>
      w449428 (ε (C₀.x l))))).mono fun p _ e h r w575353 r1 P P' w w' w456038 w475049 w303567 =>
        ?_
  obtain ⟨u, h4, h5⟩ := h.1 r w575353 r1 P P' w w' w456038 w475049 w303567
  obtain ⟨u', w911673, h7⟩ := h.1 r w575353 r1 P P w w w456038 w456038 (w303567.v419109 w575353)
  obtain rfl := h1.v633342 (div_self' P ▸ w911673)
  have w376869 : ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l))‖ ≤ r := fun l => by
    have w824431 := (h.2.1 l r w575353 _ _ _ _ (w303567.v419109 w575353) w303567.symm).2.1
    have w353047 : ‖e (productMap w w' (F l))‖ = 1 := by
      rw [w877358.w731530 (a := (1 : PadicAlgCl p))
        (by rw [norm_sub_rev, norm_one]; exact (h5 l).1.trans_lt r1), norm_one]
    rwa [← (h7 l).2, sub_self, zero_mul, sub_zero, ← (h5 l).2, norm_mul, w353047,
      _root_.mul_one] at w824431
  have w004267 : ∀ l, ‖e (o (C₀.x l))‖ ≤ 1 := fun l => (h2 _).symm ▸ h.2.2 l
  exact ⟨u, h4, fun l => by
    simpa using w877358.w673332 ((w376869 l).trans r1.le) (w004267 l), w004267, w376869⟩

omit C in
theorem w536658 : w771242 fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w' u, v760179 C₀ P w →
    v760179 C₀ P' w' → v760179 C₀ (P / P') u → w712635 C₀.x e r w o →
      w712635 C₀.x e r w' o →
    w712635 C₀.x e r u o → ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l)) -
      (e (w (C₀.x l)) - e (w' (C₀.x l)))‖ ≤ r * r := by
  obtain ⟨F, H, h3⟩ := w915493 C₀ hε h2
  refine (h3.v873474 (w771242.w645425 fun l =>
    w873594 C₀.x C₀.gen (H l))).mono
    fun p _ e h r w575353 r1 P P' w w' u w456038 w475049 w303567 w824431 w353047 w629055 l => ?_
  obtain ⟨_, a1, a2⟩ := h.1 r w575353 r1 P P' w w' w456038 w475049 (w824431.trans w353047.symm)
  obtain ⟨_, w747348, w583709⟩ := h.1 r w575353 r1 P 1 w o w456038 h1 w824431
  obtain ⟨_, c1, c2⟩ := h.1 r w575353 r1 P' 1 w' o w475049 h1 w353047
  obtain ⟨_, d1, d2⟩ := h.1 r w575353 r1 P' P' w' w' w475049 w475049 (w353047.v419109 w575353)
  obtain rfl := w303567.v633342 a1
  obtain rfl := w456038.v633342 (div_one P ▸ w747348)
  obtain rfl := w475049.v633342 (div_one P' ▸ c1)
  obtain rfl := h1.v633342 (div_self' P' ▸ d1)
  have s1 := (h.2 l r w575353 _ _ _ _ w824431 w353047).2.2
  have s2 := (h.2 l r w575353 _ _ _ _ w353047 w353047).2.2
  convert w877358.w131943 (w877358.w673332 (w877358.w131943
    (w877358.w131943 s1 s2) (w116137 (w629055.sub l) (a2 l).1))
    (w116137 (w824431.sub l) (w583709 l).1)) (w116137 (w353047.sub l) (c2 l).1) using 2
  linear_combination (a2 l).2 - (w583709 l).2 + (c2 l).2 - (d2 l).2

omit C in
theorem w509231 :
    w771242 fun p _ e => ∀ Q u, v760179 C₀ Q u → ∀ r < 1,
    w712635 C₀.x e r u o →
    ∀ N : ℕ, N.Coprime p → Q ^ N = 1 → Q = 1 := by
  refine ((w424077 C₀ hε h1 h2).v873474
    (w536658 hε h1 h2)).mono
    fun p hp e h Q u w456038 r₀ r1 w475049 N hN hQ => ?_
  obtain ⟨r, hr⟩ : ∃ r, r = ‖fun l => e (u (C₀.x l)) - e (o (C₀.x l))‖ := ⟨_, rfl⟩
  have w575353 : 0 ≤ r := hr ▸ norm_nonneg _
  have r2 : r < 1 := hr ▸ (pi_norm_lt_iff one_pos).2 fun l => (w475049.sub l).trans_lt r1
  have w303567 : w712635 C₀.x e r u o := ⟨w475049.left, w475049.right, fun l => hr ▸ norm_le_pi_norm
    (fun l => e (u (C₀.x l)) - e (o (C₀.x l))) l⟩
  have key : ∀ n : ℕ, ∃ v, v760179 C₀ (Q⁻¹ ^ n) v ∧ w712635 C₀.x e r v o ∧ ∀ l,
      ‖e (v (C₀.x l)) - e (o (C₀.x l)) + n * (e (u (C₀.x l)) - e (o (C₀.x l)))‖ ≤ r * r := by
    intro n
    induction n with
    | zero => exact ⟨o, h1, w303567.symm.v419109 w575353, fun l => by simpa using mul_nonneg w575353 w575353⟩
    | succ n ih =>
      obtain ⟨v, a1, a2, a3⟩ := ih
      obtain ⟨v', w747348, w583709⟩ := h.1 r w575353 r2 _ _ _ _ a1 w456038 (a2.trans w303567.symm)
      refine ⟨v', by rwa [pow_succ, ← div_eq_mul_inv], w583709, fun l => ?_⟩
      convert w877358.w673332 (h.2 r w575353 r2 _ _ _ _ _ a1 w456038 w747348 a2 w303567 w583709 l) (a3 l) using 2
      push_cast
      ring
  obtain ⟨v, a1, -, a3⟩ := key N
  rw [inv_pow, hQ, inv_one] at a1
  obtain rfl := h1.v633342 a1
  have hN' : ‖(N : PadicAlgCl p)‖ = 1 := (IsUltrametricDist.norm_natCast_le_one _ _).antisymm
    (not_lt.1 fun k =>
      hp.out.coprime_iff_not_dvd.1 hN.symm (v106995.w013709.1 k))
  have h3 : r ≤ r * r := hr.trans_le ((pi_norm_le_iff_of_nonneg (mul_nonneg w575353 w575353)).2 fun l => by
    simpa [hN'] using a3 l)
  have h4 : r = 0 := by nlinarith
  exact w456038.w668848 h1 fun l => e.injective (sub_eq_zero.1 (norm_le_zero_iff.1 (h4 ▸ w303567.sub l)))

omit C hε h1 h2 in
theorem w911322 : w986618 := by
  intro M _ A
  obtain ⟨J, _, C, hC⟩ := w949335 A.X.hom
  obtain ⟨j₀, ε, hε⟩ := w966530 C hC
  obtain ⟨o, h1, h2⟩ := w104532 hε
  obtain ⟨m, hm⟩ :=
    ((w666517 C hC).v873474 ((w771242.w645425 fun j =>
    w424077 (C j) hε h1 h2).v873474
    (w509231 hε h1 h2))).exists
  refine ⟨m, fun p _ e hp N hN ψ hψ hI P hP => ?_⟩
  obtain ⟨w456038, w475049, w303567⟩ := hm p hp e
  obtain ⟨j, w, a1, a2⟩ := w456038 P
  obtain ⟨w', w747348, w583709⟩ := a1.w626581 ⟨ψ, hψ⟩
  have c1 : ∀ l, ‖e (w' ((C j).x l)) - e (w ((C j).x l))‖ < 1 := fun l => by
    simpa [w583709] using hI _ (a2 l)
  have c2 := (pi_norm_lt_iff one_pos).2 c1
  obtain ⟨u, d1, d2⟩ := w475049 j _ (norm_nonneg _) c2 _ _ _ _ w747348 a1
    ⟨fun l => by simpa using w877358.w673332 (c1 l).le (a2 l), a2, norm_le_pi_norm
      fun l => e (w' ((C j).x l)) - e (w ((C j).x l))⟩
  exact (w016035 ⟨ψ, hψ⟩).2 (div_eq_one.1 (w303567 _ u d1 _ c2 d2 N hN
    (by rw [div_pow, ← map_pow, hP, map_one, div_one])))

end w403962.w864268.Affine

end

import P.M94713

set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace w675311
namespace w116900
open Module
variable {N : ℕ} {L : Type} [Field L]
theorem comp {l : v288669 N L} (hl : l.IsHomogeneous 1) (k : ℕ) (c : v288669 N L) : homogeneousComponent (k + 1) (l * c) = l * homogeneousComponent k c := by
  induction c using MvPolynomial.induction_on' with
  | monomial α a =>
    have h : (monomial α a : v288669 N L).IsHomogeneous α.degree := isHomogeneous_monomial a rfl
    rw [homogeneousComponent_of_mem (hl.mul h), homogeneousComponent_of_mem h]
    by_cases e : k = α.degree
    · rw [ite_eq_left e, ite_eq_left (by omega)]
    · rw [ite_eq_right e, ite_eq_right (by omega), mul_zero]
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]
theorem split {I : Ideal (v288669 N L)} (hI : ∀ f ∈ I, ∀ k, homogeneousComponent k f ∈ I) {l f : v288669 N L} (hl : l.IsHomogeneous 1) {k : ℕ} (hf : f.IsHomogeneous (k + 1)) (h : f ∈ I ⊔ Ideal.span {l}) :
    ∃ c : v288669 N L, c.IsHomogeneous k ∧ f - l * c ∈ I := by
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 h
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hb
  have := congrArg (homogeneousComponent (k + 1)) e
  rw [map_add, comp hl, homogeneousComponent_of_mem hf, ite_eq_left rfl] at this
  exact ⟨_, homogeneousComponent_isHomogeneous k c, (eq_sub_of_add_eq this) ▸ hI a ha _⟩
theorem dim {U : Type} [AddCommGroup U] [Module L U] (f : U →ₗ[L] U) (hf : Function.Injective f ∨ f = 0) (V W : Submodule L U) [FiniteDimensional L V] [FiniteDimensional L W] :
    finrank L ↥(W ⊔ V.map f) + finrank L ↥(V ⊓ W.comap f) = finrank L W + finrank L V := by
  rcases hf with hf | rfl
  · rw [(Submodule.equivMapOfInjective f hf (V ⊓ W.comap f)).finrank_eq, (Submodule.equivMapOfInjective f hf V).finrank_eq, ← Submodule.map_inf_eq_map_inf_comap, inf_comm,
      Submodule.finrank_sup_add_finrank_inf_eq]
  · rw [Submodule.map_zero, Submodule.comap_zero, sup_bot_eq, inf_top_eq]
theorem v460242 (I : Ideal (v288669 N L)) (k : ℕ) : FiniteDimensional L ↥(I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k) :=
  Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree (Fin N) L k) fun _ h => (mem_restrictTotalDegree _ _ _).2 (IsHomogeneous.totalDegree_le h.2)
theorem v233583 {I : Ideal (v288669 N L)} (hI : ∀ f ∈ I, ∀ k, homogeneousComponent k f ∈ I) {l : v288669 N L} (hl : l.IsHomogeneous 1) (k : ℕ) :
    (∀ f : v288669 N L, f.IsHomogeneous k → l * f ∈ I → f ∈ I) ↔ w754622 (I ⊔ Ideal.span {l}) (k + 1) + w754622 I k = w754622 I (k + 1) + w754622 (⊤ : Ideal (v288669 N L)) k := by
  have _i := v460242 I (k + 1)
  have _j := v460242 (⊤ : Ideal (v288669 N L)) k
  have hm : ∀ f : v288669 N L, f.IsHomogeneous k → (l * f).IsHomogeneous (k + 1) := fun f h => add_comm 1 k ▸ hl.mul h
  have h1 := dim (LinearMap.mulLeft L l) ((eq_or_ne l 0).symm.imp (fun h => mul_right_injective₀ h) fun h => by rw [h, LinearMap.mulLeft_zero_eq_zero])
    ((⊤ : Ideal (v288669 N L)).restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k) (I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L (k + 1))
  have h2 : (I ⊔ Ideal.span {l}).restrictScalars L ⊓ homogeneousSubmodule (Fin N) L (k + 1) = (I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L (k + 1)) ⊔
      ((⊤ : Ideal (v288669 N L)).restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k).map (LinearMap.mulLeft L l) := by
    refine le_antisymm (fun f h => ?_) (sup_le (fun f h => ⟨Ideal.mem_sup_left h.1, h.2⟩) ?_)
    · obtain ⟨c, hc, m⟩ := split hI hl h.2 h.1
      exact Submodule.mem_sup.2 ⟨f - l * c, ⟨m, IsHomogeneous.sub h.2 (hm c hc)⟩, l * c, ⟨c, ⟨trivial, hc⟩, rfl⟩, sub_add_cancel _ _⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨Ideal.mem_sup_right (Ideal.mem_span_singleton.2 ⟨c, rfl⟩), hm c hc.2⟩
  have le : I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k ≤ ((⊤ : Ideal (v288669 N L)).restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k) ⊓
      (I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L (k + 1)).comap (LinearMap.mulLeft L l) := fun f h => ⟨⟨trivial, h.2⟩, I.mul_mem_left l h.1, hm f h.2⟩
  unfold w754622
  rw [h2, ← h1, add_right_inj]
  refine ⟨fun h => by rw [le_antisymm le fun f p => ⟨h f p.1.2 p.2.1, p.1.2⟩], fun h f p q => ?_⟩
  exact ((Submodule.eq_of_le_of_finrank_eq le h).ge (show f ∈ _ from ⟨⟨trivial, p⟩, q, hm f p⟩)).1
def v957874 (R : Type) [CommRing R] (l : Fin N → ℤ) : v288669 N R := ∑ i, C (l i : R) * X i
theorem w591182 (R : Type) [CommRing R] (l : Fin N → ℤ) : (v957874 R l).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _
variable {A J : Type} [CommRing A]
theorem w088557 (φ : A →+* L) (G : J → v288669 N A) (l : Fin N → ℤ) : gen (w910061 φ fun o : Option J => o.elim (v957874 A l) G) = gen (w910061 φ G) ⊔ Ideal.span {v957874 L l} := by
  have : map φ (v957874 A l) = v957874 L l := by simp only [v957874, map_sum, map_mul, map_X, map_intCast]
  rw [gen, Option.range_eq, Ideal.span_insert, sup_comm, ← this]
  rfl
theorem w102415 (φ : A →+* L) : gen (w910061 φ fun _ : Unit => (1 : v288669 N A)) = ⊤ := (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨(), map_one _⟩)
theorem v122109 (gb : w274341) (fr : v810589) (al : w181039) [IsDomain A] [CharZero A] [Fintype J] (G : J → v288669 N A) (d : J → ℕ) (h : ∀ j, (G j).IsHomogeneous (d j)) :
    ∃ (l : Fin N → ℤ) (e : ℕ), w961044 A fun L _ φ => ∀ k ≥ e, ∀ f : v288669 N L, f.IsHomogeneous k → v957874 L l * f ∈ gen (w910061 φ G) → f ∈ gen (w910061 φ G) := by
  have _i : CharZero (FractionRing A) := charZero_of_injective_algebraMap (IsFractionRing.injective A _)
  obtain ⟨l, e, hl⟩ := al N (FractionRing A) J (w910061 (algebraMap A _) G) d fun j => (h j).map _
  obtain ⟨u, u0, hu⟩ := fr N A (FractionRing A) J G d h
  obtain ⟨v, v0, w573381⟩ := fr N A (FractionRing A) (Option J) (fun o => o.elim (v957874 A l) G) (fun o => o.elim 1 d) (by rintro (_ | j); exacts [w591182 A l, h j])
  obtain ⟨w, w579066, hw⟩ := fr N A (FractionRing A) Unit (fun _ => 1) (fun _ => 0) fun _ => isHomogeneous_one _ _
  refine ⟨l, e, u * v * w, mul_ne_zero (mul_ne_zero u0 v0) w579066, fun L _ φ n k hk => ?_⟩
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at n
  have p := hu L φ n.1.1
  have q := w573381 L φ n.1.2
  have r := hw L φ n.2
  simp only [w088557, w102415] at p q r
  rw [v233583 ((gb N L J (w910061 φ G)).2.1 d fun j => (h j).map φ).1 (w591182 L l), p, p, q, r]
  exact (v233583 ((gb N _ J (w910061 (algebraMap A (FractionRing A)) G)).2.1 d fun j => (h j).map _).1 (w591182 _ l) k).1 (hl k hk)
end w116900
open w116900 in
theorem w304814 : w274341 → v810589 → w181039 → w043279 → w799124 := by
  intro gb fr al w785338 N A J _ _ _ _ G d h
  obtain ⟨l, e, u, u0, hu⟩ := v122109 gb fr al G d h
  obtain ⟨l', e', v, v0, w573381⟩ := v122109 gb fr al (fun o : Option J => o.elim (v957874 A l) G) (fun o => o.elim 1 d) (by rintro (_ | j); exacts [w591182 A l, h j])
  refine ⟨max e e', u * v, mul_ne_zero u0 v0, fun L _ φ n => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at n
  have q := w573381 L φ n.2
  simp only [w088557] at q
  exact w785338 N _ L _ (v957874 L l) (v957874 L l') (w591182 L l) (w591182 L l') ((gb N L J (w910061 φ G)).2.1 d fun j => (h j).map φ).1 fun k hk f hf =>
    ⟨hu L φ n.1 k ((le_max_left _ _).trans hk) f hf, q k ((le_max_right _ _).trans hk) f hf⟩
end w675311

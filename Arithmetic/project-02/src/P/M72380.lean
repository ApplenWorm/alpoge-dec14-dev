import Mathlib

namespace w439130.w893729.w052580.w614923
open KaehlerDifferential

variable {R S T M : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T]
  [IsScalarTower R S T] [AddCommGroup M] [Module R M] [Module T M] [IsScalarTower R T M]

theorem w842595 [Algebra.FormallyUnramified R T] (D : Derivation R T M) : D = 0 := by
  ext t
  rw [← D.liftKaehlerDifferential_comp_D, Subsingleton.elim (KaehlerDifferential.D R T t) 0]
  simp

omit [Algebra R S] [IsScalarTower R S T] [IsScalarTower R T M] in
variable (S) in
theorem w836126 [Algebra.FormallyUnramified S T] (D : Derivation R T M) (h : ∀ s, D (algebraMap S T s) = 0) :
    D = 0 := by
  letI : Module S M := Module.compHom M (algebraMap S T)
  have e : ∀ (s : S) (m : M), s • m = algebraMap S T s • m := fun _ _ => rfl
  haveI : IsScalarTower S T M := ⟨fun s t m => by rw [e, Algebra.smul_def, mul_smul]⟩
  let D' : Derivation S T M := Derivation.mk'
    { toFun := D, map_add' := D.map_add
      map_smul' := fun s t => by rw [Algebra.smul_def, D.leibniz, h, e]; simp } D.leibniz
  ext t
  exact congr($(w842595 D') t)

variable (T) in
theorem w958936 [Algebra.FormallyEtale S T] [Module S M] [IsScalarTower S T M] [IsScalarTower R S M]
    (D : Derivation R S M) : ∃ D' : Derivation R T M, ∀ s, D' (algebraMap S T s) = D s := by
  refine ⟨((isBaseChange_of_formallyEtale R S T).lift D.liftKaehlerDifferential).compDer (KaehlerDifferential.D R T),
    fun s => ?_⟩
  change (isBaseChange_of_formallyEtale R S T).lift D.liftKaehlerDifferential (KaehlerDifferential.D R T _) = _
  rw [← KaehlerDifferential.map_D R R S T, IsBaseChange.lift_eq, D.liftKaehlerDifferential_comp_D]

variable (T) in
theorem w528411 [Algebra.FormallyEtale S T] (D : Derivation R S S) :
    ∃ D' : Derivation R T T, ∀ s, D' (algebraMap S T s) = algebraMap S T (D s) :=
  w958936 T ((Algebra.linearMap S T).compDer D)

omit [IsScalarTower R T M] in
theorem w660660 (hs : Function.Surjective (algebraMap S T)) [Module S M] [IsScalarTower S T M]
    (D : Derivation R S M) (h : ∀ s, algebraMap S T s = 0 → D s = 0) :
    ∃ D' : Derivation R T M, ∀ s, D' (algebraMap S T s) = D s := by
  have e : ∀ s, D (Function.surjInv hs (algebraMap S T s)) = D s := fun s => by
    rw [← sub_eq_zero, ← D.map_sub]
    exact h _ (by rw [map_sub, Function.surjInv_eq hs, sub_self])
  refine ⟨Derivation.mk'
    { toFun := fun t => D (Function.surjInv hs t), map_add' := ?_, map_smul' := ?_ } ?_, e⟩
  · intro a b
    obtain ⟨a, rfl⟩ := hs a
    obtain ⟨b, rfl⟩ := hs b
    rw [← map_add, e, e, e, D.map_add]
  · intro r a
    obtain ⟨a, rfl⟩ := hs a
    rw [← algebraMap.coe_smul, e, e, D.map_smul]; rfl
  · intro a b
    obtain ⟨a, rfl⟩ := hs a
    obtain ⟨b, rfl⟩ := hs b
    change D _ = _ • D _ + _ • D _
    rw [← map_mul, e, e, e, D.leibniz, algebraMap_smul, algebraMap_smul]

theorem w165437 (D : Derivation R T M) (G : Set T) (h : ∀ a ∈ G, D a = 0 ∧ ∀ m : M, a • m = 0) :
    ∀ a ∈ Ideal.span G, D a = 0 ∧ ∀ m : M, a • m = 0 := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => simp
  | add a b _ _ ha hb => simp [ha.1, hb.1, ha.2, hb.2, add_smul]
  | smul a b _ hb => simp [hb.1, hb.2, mul_smul]

theorem w163220 (G : Set T) [Algebra.FormallyUnramified R (T ⧸ Ideal.span G)] (D : Derivation R T M)
    (h : ∀ a ∈ G, D a = 0 ∧ ∀ m : M, a • m = 0) : D = 0 := by
  have ht : Module.IsTorsionBySet T M (Ideal.span G) := fun m a => (w165437 D G h a.1 a.2).2 m
  letI := ht.module
  haveI : IsScalarTower T (T ⧸ Ideal.span G) M := ht.isScalarTower
  haveI : IsScalarTower R (T ⧸ Ideal.span G) M := ht.isScalarTower
  obtain ⟨D', hD⟩ := w660660 (T := T ⧸ Ideal.span G) Ideal.Quotient.mk_surjective D
    fun s hs => (w165437 D G h s (Ideal.Quotient.eq_zero_iff_mem.mp hs)).1
  ext t
  rw [← hD, w842595 D']; rfl

omit [Algebra R S] [IsScalarTower R S T] in
variable (S) in
theorem w088531 [Algebra.FormallyUnramified S T] (D : Derivation R T T) (I : Ideal T)
    (h : ∀ s, D (algebraMap S T s) ∈ I) (t : T) : D t ∈ I := by
  have := w836126 S ((Algebra.linearMap T (T ⧸ I)).compDer D) fun s => Ideal.Quotient.eq_zero_iff_mem.mpr (h s)
  exact Ideal.Quotient.eq_zero_iff_mem.mp congr($this t)

theorem w430614 [Module.Flat S T] (I : Ideal S) (q : Ideal T) (a : S) (t : T) (ht : t ∉ q)
    (h : t * algebraMap S T a ∈ I.map (algebraMap S T)) : ∃ s, algebraMap S T s ∉ q ∧ s * a ∈ I := by
  obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.mp h
  choose r hr hr' using fun i => (g i).2
  obtain ⟨k, b, y, h1, h2⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := S) (M := T)
    (f := Fin.cons (-a) r) (x := (Fin.cons t c : Fin (n + 1) → T)) (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Algebra.smul_def, hr', map_neg] at hg ⊢
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at hg
      simp only [mul_comm _ (c _), hg]; ring)
  by_contra! H
  refine ht ?_
  have := h1 0
  rw [Fin.cons_zero] at this
  rw [this]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [Algebra.smul_def]
  refine Ideal.mul_mem_right _ _ ?_
  by_contra hj
  refine H _ hj ?_
  have := h2 j
  rw [Fin.sum_univ_succ] at this
  simp only [Fin.cons_zero, Fin.cons_succ] at this
  have e : b 0 j * a = ∑ i, r i * b i.succ j := by linear_combination -this
  rw [e]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hr i)

end w439130.w893729.w052580.w614923

module
public import P.M08993

@[expose] public section

namespace w439130.w611278.v160468.v668685

open Polynomial TrivSqZeroExt

variable {B R B' R' : Type} [CommRing B] [CommRing R] [CharP R 2] [CommRing B'] [CommRing R']
  [CharP R' 2]

noncomputable def w793970 (R : Type) [CommRing R] [CharP R 2] :
    Derivation R (DualNumber R) (DualNumber R) :=
  Derivation.mk' ((Algebra.linearMap R (DualNumber R)).comp (sndHom R R)) fun a b => by
    ext
    · simp [algebraMap_eq_inl, add_comm, mul_comm]
    · have h : (2 : R) = 0 := CharTwo.two_eq_zero
      simp only [LinearMap.comp_apply, Algebra.linearMap_apply, sndHom_apply, algebraMap_eq_inl,
        snd_inl, smul_eq_mul, snd_add, DualNumber.snd_mul, fst_inl, mul_zero, zero_add]
      linear_combination (-(a.snd * b.snd)) * h

theorem w858196 (z : DualNumber R) : w793970 R z = inl z.snd := rfl

noncomputable def w201878 (π : B →+* R) : B[X] →+* DualNumber R :=
  eval₂RingHom ((algebraMap R (DualNumber R)).comp π) DualNumber.eps

theorem w518037 (v : B[X]) :
    KaehlerDifferential.D B B[X] v = derivative' v • KaehlerDifferential.D B B[X] X := by
  simpa using (KaehlerDifferential.D B B[X]).map_aeval v X

noncomputable def w335355 (π : B →+* R) : w194980 1 0 1 Unit B B[X] R (DualNumber R) where
  base := π
  red := w201878 π
  w539188 b := by simp [w201878]
  injective := inl_injective
  w195292 := by
    refine top_unique fun z _ => ?_
    have hz : z = algebraMap R _ z.fst + z.snd • w201878 π X := by
      ext <;> simp [w201878, algebraMap_eq_inl]
    rw [hz]
    exact add_mem (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self X)) _)
  lt := one_pos
  w360106 _ := ⊤
  w667821 _ := ⊤
  overlap _ _ := ⊤
  pole _ := 1
  origin := ()
  w020495 _ := trivial
  w714603 := rfl
  w851562 _ _ _ := trivial
  w132310 _ _ := le_rfl
  w688714 _ _ := le_rfl
  exists_unit _ _ := ⟨1, trivial, isUnit_one, trivial⟩
  w732714 _ _ _ _ := ⟨1, trivial, trivial, 1, trivial, by simp⟩
  smooth _ := .of_equiv Subalgebra.topEquiv.symm
  w452204 _ := derivative'
  field _ := w793970 R
  w056959 _ v := by
    induction v using Polynomial.induction_on with
    | C a => simp [w201878, w858196, algebraMap_eq_inl]
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial m a h =>
      have hX : w793970 R (w201878 π X) = w201878 π (derivative' X) := by
        simp [w201878, w858196]
      rw [pow_succ, ← mul_assoc, map_mul, Derivation.leibniz, Derivation.leibniz, h, hX]
      simp
  w995902 _ _ _ _ := trivial
  coframe _ := KaehlerDifferential.D B B[X] X
  expand v := by simpa using w518037 v
  dual _ a := ⟨1, fun _ => 1, fun _ => X, fun _ => ⟨trivial, trivial⟩, fun b => by
    simp [Subsingleton.elim a b]⟩
  cech h _ := ⟨0, fun _ => trivial⟩

def v966233 {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') :
    DualNumber A →+* DualNumber A' where
  toFun z := inl (φ z.fst) + inr (φ z.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

noncomputable def w146535 (π : B →+* R) (π' : B' →+* R') (ψ : B →+* B') (φ : R →+* R')
    (h : ∀ b, π' (ψ b) = φ (π b)) : (w335355 π).w374186 (w335355 π') where
  onBase := ψ
  w582446 := mapRingHom ψ
  w830426 := φ
  onFun := v966233 φ
  matrix := 1
  w938420 b := by simp
  w333324 r := by ext <;> simp [algebraMap_eq_inl, v966233]
  w891717 v := by
    have : (w201878 π').comp (mapRingHom ψ) = (v966233 φ).comp (w201878 π) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;>
        ext <;> simp [w201878, v966233, algebraMap_eq_inl, h]
    exact DFunLike.congr_fun this v
  w321831 _ _ _ := trivial
  w934828 _ _ _ := trivial
  w560113 _ := map_one _
  w162249 b z := by
    obtain rfl : b = 0 := Subsingleton.elim b 0
    ext <;> simp [w335355, w858196, v966233]

theorem w328228 (v : B[X]) :
    v ∈ AddSubgroup.closure
      (⋃ d : ℤ, {w : B[X] | ∃ (m : ℕ) (b : B), d = m ∧ w = monomial m b}) := by
  induction v using Polynomial.induction_on' with
  | add a b ha hb => exact add_mem ha hb
  | monomial m b => exact AddSubgroup.subset_closure (Set.mem_iUnion.2 ⟨m, m, b, rfl, rfl⟩)

noncomputable def w290419 (π : B →+* R) : (w335355 π).v700250 where
  w187836 d := {_b | d = 0}
  degree d := {w | ∃ (m : ℕ) (b : B), d = m ∧ w = monomial m b}
  algebraMap_mem _ b hb := ⟨0, b, hb, rfl⟩
  w606037 := top_unique fun _ _ => AddSubgroup.subset_closure (Set.mem_iUnion.2 ⟨0, rfl⟩)
  w526588 := top_unique fun v _ => w328228 v
  w821762 _ v _ := by simpa [w335355] using w328228 v
  twist V _ ξ τ := ⟨eval₂RingHom (ξ.comp C) (τ * ξ X), by
    rintro _ _ ⟨m, b, rfl, rfl⟩
    rw [coe_eval₂RingHom, eval₂_monomial, ← C_mul_X_pow_eq_monomial]
    simp only [RingHom.comp_apply, map_mul, map_pow, zpow_natCast, Units.val_pow_eq_pow_val]
    ring⟩

noncomputable def w823243 (π : B →+* R) : (w335355 π).w428298 Unit Bool where
  func _ := ⟨DualNumber.eps, fun _ => trivial⟩
  form l := (cond l (fstHom R R R).toLinearMap (sndHom R R)) ∘ₗ
    (LinearMap.proj 0) ∘ₗ (w335355 π).w382262.subtype

theorem w078388 (π : B →+* R) : (w823243 π).v265048 := by
  refine ⟨fun l => ⟨fun _ => cond l 1 DualNumber.eps, fun _ _ _ => trivial⟩, fun η => ?_⟩
  ext a <;> simp [w823243, Subsingleton.elim a 0]

noncomputable def w802952 (O : Type) [CommRing O] :
    w114334 O (fun _ : Unit => (X : O[X])) 1 where
  part _ := derivative'
  w384447 _ _ := by simp
  expand b := by simpa using w518037 b

end w439130.w611278.v160468.v668685

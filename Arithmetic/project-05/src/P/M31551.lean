import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.Integral

namespace w403962.v227629

section Jacobian
variable {Ω : Type} [Field Ω]

def w581640 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end Jacobian

abbrev w456366 := AlgebraicClosure ℚ

abbrev w982096 := IntermediateField ℚ w456366

noncomputable abbrev w558530 (k : w982096) := w581640 (k : Set w456366)

def w171965 {p : ℕ} [Fact p.Prime] (e : w456366 →+* PadicAlgCl p) (q : ℕ)
    (g : RingAut w456366) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

def w027720 (m : ℕ) (g : RingAut w456366) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : w456366 →+* PadicAlgCl p), m < p ∧ w171965 e 1 g

def w984971 {k : w982096} (N : Subgroup (w558530 k)) : Prop :=
  ∃ S : Finset w456366, ∀ g : w558530 k, (∀ z ∈ S, g.1 z = z) → g ∈ N

end w403962.v227629

namespace w403962.v227629

section w262670
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

def w570657 : Prop :=
  ∀ (ι : k →+* PadicAlgCl p) (z : k), z ≠ 0 → ∃ m : ℤ, ‖ι z‖ = (p : ℝ) ^ m

end w262670

end w403962.v227629

namespace w403962.v227629

open Filter

theorem w728768 {F : Type*} [NormedField F] [IsUltrametricDist F] {x : F}
    (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  have := (Valuation.integer.integers (NormedField.valuation (K := F))).mem_of_integral
    (hx.tower_top)
  exact_mod_cast (Valuation.mem_integer_iff _ _).1 this

theorem w625013 (p : ℕ) [hp : Fact p.Prime] {d : ℤ} (h0 : d ≠ 0)
    (h : d.natAbs < p) :
    ‖(d : PadicAlgCl p)‖ = 1 := by
  rw [← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap',
    Padic.norm_intCast_eq_one_iff, Int.isCoprime_iff_gcd_eq_one]
  exact ((Nat.Prime.coprime_iff_not_dvd hp.out).2
    (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.2 h0) h)).symm

theorem w804443 {M : Type} [Field M] [NumberField M] (z : M) :
    ∀ᶠ m in atTop, ∀ (q : ℕ) [Fact q.Prime], m < q → ∀ ι : M →+* PadicAlgCl q, ‖ι z‖ ≤ 1 := by
  have hz : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ M).2 (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨d, hd, hi⟩ := hz.exists_integral_multiple
  filter_upwards [eventually_ge_atTop d.natAbs] with m hm q _ hq ι
  have := w728768 (hi.map ι.toIntAlgHom)
  rw [map_zsmul, zsmul_eq_mul, norm_mul, w625013 q hd (by
    omega), one_mul] at this
  exact this

end w403962.v227629

namespace w403962.v227629

variable {p : ℕ} [Fact p.Prime]

instance w898494 : IsAlgClosure ℚ w456366 := by
  convert AlgebraicClosure.instIsAlgClosure ℚ
  all_goals first | rfl | exact Subsingleton.elim _ _

instance w494127 : IsGalois ℚ w456366 := IsAlgClosure.isGalois ℚ w456366

noncomputable def w751985 : RingAut w456366 →* (w456366 ≃ₐ[ℚ] w456366) where
  toFun g := { g with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem w509774 (S : Finset w456366) :
    ∃ (L : w982096) (_ : FiniteDimensional ℚ L)
    (r : RingAut w456366 →* (L ≃ₐ[ℚ] L)), (∀ a ∈ S, a ∈ L) ∧ ∀ g (y : L),
      (r g y : w456366) = g y := by
  let L := FiniteGaloisIntermediateField.adjoin ℚ (S : Set w456366)
  have : Normal ℚ L.toIntermediateField := L.isGalois.to_normal
  exact ⟨L.toIntermediateField, inferInstance,
    (AlgEquiv.restrictNormalHom L).comp w751985,
    fun a ha => FiniteGaloisIntermediateField.subset_adjoin ℚ (S : Set w456366) ha,
    fun g y => AlgEquiv.restrictNormalHom_apply _ _ y⟩

theorem w510967 (S : Finset w456366) (g : RingAut w456366) :
    ∃ n ≠ 0, ∀ a ∈ S, (g ^ n) a = a := by
  obtain ⟨L, _, r, hS, hr⟩ := w509774 S
  refine ⟨Nat.card (L ≃ₐ[ℚ] L), Nat.card_pos.ne', fun a ha => ?_⟩
  have := hr (g ^ Nat.card (L ≃ₐ[ℚ] L)) ⟨a, hS a ha⟩
  rw [map_pow, pow_card_eq_one'] at this
  exact this.symm

end w403962.v227629

namespace w403962.v227629

open NumberField Module IntermediateField

noncomputable def w013927 (k : w982096) :
    w558530 k →* (w456366 ≃ₐ[ℚ] w456366) where
  toFun g := { g.1 with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem w697916 (k : w982096) :
    Function.Injective (w013927 k) := fun _ _ h =>
  Subtype.ext (RingEquiv.ext fun z => DFunLike.congr_fun h z)

theorem w107709 (k : w982096) :
    (w013927 k).range = k.fixingSubgroup := by
  ext f
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun ⟨g, hg⟩ x hx => hg ▸ g.2 x hx, fun h => ⟨⟨f.toRingEquiv, h⟩, rfl⟩⟩

theorem w063664 {k : w982096} [NumberField k]
    {N : Subgroup (w558530 k)} (hN : w984971 N) :
    (fixedField (N.map (w013927 k))).fixingSubgroup = N.map
      (w013927 k) := by
  have : IsAlgClosure ℚ w456366 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ w456366 := IsAlgClosure.isGalois ℚ w456366
  obtain ⟨S, hS⟩ := hN
  have : FiniteDimensional ℚ (adjoin ℚ (S : Set w456366)) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have h1 : (k ⊔ adjoin ℚ (S : Set w456366)).fixingSubgroup ≤ N.map (w013927 k) := by
    intro f hf
    rw [IntermediateField.mem_fixingSubgroup_iff] at hf
    exact ⟨⟨f.toRingEquiv, fun x hx => hf x (le_sup_left (a := k) hx)⟩,
      hS _ fun z hz => hf z (le_sup_right (a := k) (subset_adjoin ℚ _ hz)), rfl⟩
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨N.map (w013927 k),
    Subgroup.isClosed_of_isOpen _
    (Subgroup.isOpen_mono h1 (IntermediateField.fixingSubgroup_isOpen _))⟩

end w403962.v227629

namespace w403962.v227629

def w011342 : Prop :=
  ∀ (k : w982096) [NumberField k] (p : ℕ) [Fact p.Prime] (e : w456366 →+* PadicAlgCl p)
    (z : w456366),
    (∀ g : w558530 k, w171965 e 1 g.1 → g.1 z = z) → ∃ w : k, ‖e z‖ = ‖e w‖

end w403962.v227629

namespace w403962.v227629

open NumberField Module IntermediateField

theorem w057371 (k : Type) [Field k] [NumberField k] :
    finrank ℚ (normalClosure ℚ k w456366) ≤ finrank ℚ k ^ finrank ℚ k := by
  classical
  have key : ∀ s : Finset (k →ₐ[ℚ] w456366),
      finrank ℚ (⨆ f ∈ s, f.fieldRange : w982096) ≤ finrank ℚ k ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⨆ f ∈ (∅ : Finset (k →ₐ[ℚ] w456366)), f.fieldRange : w982096) = ⊥ by simp]
      simp
    | insert f s hf ih =>
      rw [Finset.iSup_insert, Finset.card_insert_of_notMem hf, pow_succ']
      refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) ih)
      exact (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq.symm
  have := key Finset.univ
  rw [Finset.card_univ, AlgHom.card] at this
  rwa [show normalClosure ℚ k w456366 = ⨆ f ∈ (Finset.univ : Finset (k →ₐ[ℚ] w456366)),
    f.fieldRange by
    simp [normalClosure_def]]

end w403962.v227629

namespace w403962.v227629

open Filter

theorem w309649 (k : w982096) {z : w456366} (h : ∀ g : w558530 k,
    g.1 z = z) : z ∈ k := by
  have : IsAlgClosure ℚ w456366 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ w456366 := IsAlgClosure.isGalois ℚ w456366
  rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
  intro f hf
  exact h ⟨f.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hf⟩

end w403962.v227629

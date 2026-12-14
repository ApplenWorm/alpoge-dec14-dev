import P.M00124
import P.M28249
import P.M10242

noncomputable section
namespace w439130.v240138.w491837
open w563048.V Polynomial IntermediateField IsLocalRing Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] (W : ValuationSubring K) (f : L)

def w116281 (n : ℕ) : Submodule W L where
  carrier := {x | x ∈ w169090 (n • (w269440 K f)⁻) ∧ ∀ V ∈ w037300 W f, x ∈ V.V}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun V hV => add_mem (ha.2 V hV) (hb.2 V hV)⟩
  zero_mem' := ⟨zero_mem _, fun V _ => zero_mem _⟩
  smul_mem' c x hx := ⟨(w169090 _).smul_mem (c : K) hx.1, fun V hV => by
    change (c : K) • x ∈ V.V
    rw [Algebra.smul_def]; exact mul_mem ((V.above c).2 c.2) (hx.2 V hV)⟩

theorem w314105 {n : ℕ} {x : L} : x ∈ w116281 W f n ↔ x ∈ w169090 (n • (w269440 K f)⁻) ∧ ∀ V ∈ w037300 W f, x ∈ V.V := Iff.rfl

theorem w631460 {x y : L} {p q : K[X]} (hp : w388255 f x p) (hq : w388255 f y q) : w388255 f (x + y) (p + q) := by
  rw [w388255, map_add, IntermediateField.coe_add, hp, hq, map_add]

theorem w135740 {x : L} {p : K[X]} (hp : w388255 f x p) (c : K) : w388255 f (c • x) (c • p) := by
  have e : c • x = (algebraMap K K⟮f⟯ c) • x := (algebraMap_smul K⟮f⟯ c x).symm
  rw [w388255, e, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, hp, map_smul, Algebra.smul_def]
  rfl

theorem w590490 {x : L} {p : K[X]} (hp : w388255 f x p) : w388255 f (f * x) (X * p) := by
  have e : f * x = (AdjoinSimple.gen K f) • x := rfl
  rw [w388255, e, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, hp, map_mul, aeval_X]
  rfl

theorem w854036 : w388255 f (0 : L) (0 : K[X]) := by simp [w388255]

theorem w749720 (hf : Transcendental K f) {x : L} {p q : K[X]} (hp : w388255 f x p) (hq : w388255 f x q) :
    p = q := by
  have : aeval f (p - q) = 0 := by rw [map_sub, ← hp, ← hq, sub_self]
  by_contra hpq
  exact hf ⟨p - q, sub_ne_zero.2 hpq, this⟩

variable {d : ℕ} (β : Basis (Fin d) K⟮f⟯ L)

def T (n : ℕ) : Submodule (ResidueField W) (Fin d → (ResidueField W)[X]) where
  carrier := {v | ∃ x ∈ w116281 W f n, ∃ P : Fin d → W[X], (∀ a, w388255 f (x * β a) ((P a).map (algebraMap W K))) ∧
    v = fun a => (P a).map (residue W)}
  add_mem' := by
    rintro _ _ ⟨x, hx, P, hP, rfl⟩ ⟨y, hy, Q, hQ, rfl⟩
    refine ⟨x + y, add_mem hx hy, P + Q, fun a => ?_, by funext a; simp⟩
    rw [add_mul, Pi.add_apply, Polynomial.map_add]; exact w631460 f (hP a) (hQ a)
  zero_mem' := ⟨0, zero_mem _, 0, fun a => by simpa using w854036 (K := K) f, by funext a; simp⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, P, hP, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective c
    refine ⟨c • x, Submodule.smul_mem _ c hx, c • P, fun a => ?_, by funext a; simp [Polynomial.map_smul]⟩
    have := w135740 f (hP a) (c : K)
    rw [Pi.smul_apply, Polynomial.map_smul]
    change w388255 f (((c : K) • x) * β a) _
    rwa [smul_mul_assoc]

variable [IsAlgClosed K] [w523590 K L]

theorem w783258 {n : ℕ} (hf : f ≠ 0) : w116281 W f n ≤ w116281 W f (n + 1) := fun x hx =>
  ⟨w916034 (fun P => by
    have := (w788797 (k := K) hf).v479103 P
    simp only [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_succ]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    nlinarith) hx.1, hx.2⟩

theorem w279072 (hf : f ≠ 0) : f ∈ w169090 ((w269440 K f)⁻) := w459524.2 fun P => by
  rw [w788797 hf P]; exact le_max_right _ _

theorem w043777 {n : ℕ} (hf : f ≠ 0) (hfc : ∀ V ∈ w037300 W f, f ∈ V.V) {x : L} (hx : x ∈ w116281 W f n) :
    f * x ∈ w116281 W f (n + 1) := by
  refine ⟨?_, fun V hV => mul_mem (hfc V hV) (hx.2 V hV)⟩
  have := w491780 (w279072 f hf) hx.1
  rwa [add_comm, ← succ_nsmul] at this

theorem w459084 {n : ℕ} (hf : f ≠ 0) : T W f β n ≤ T W f β (n + 1) := by
  rintro _ ⟨x, hx, P, hP, rfl⟩; exact ⟨x, w783258 W f hf hx, P, hP, rfl⟩

theorem w418638 {n : ℕ} (hf : f ≠ 0) (hfc : ∀ V ∈ w037300 W f, f ∈ V.V) {v} (w573381 : v ∈ T W f β n) :
    (X : (ResidueField W)[X]) • v ∈ T W f β (n + 1) := by
  obtain ⟨x, hx, P, hP, rfl⟩ := w573381
  refine ⟨f * x, w043777 W f hf hfc hx, fun a => X * P a, fun a => ?_, by funext a; simp⟩
  rw [Polynomial.map_mul, Polynomial.map_X, mul_assoc]; exact w590490 f (hP a)

theorem w073507 (hf : Transcendental K f)
    (w005232 : ∀ x, x ∈ w163803 (⊤ : Subring K) f⁻¹ ↔ ∀ Q : v921748 K L, Q.1 f⁻¹ ≤ 1 → Q.1 x ≤ 1)
    (w592256 : ∀ x ∈ w163803 (⊤ : Subring K) f⁻¹, ∃ q : K[X], w388255 f⁻¹ x q)
    {C : ℕ} (hC : ∀ a, β a ∈ w169090 (C • (w269440 K f)⁻)) {n : ℕ} {v} (w573381 : v ∈ T W f β n) (a : Fin d) :
    (v a).natDegree ≤ n + C := by
  obtain ⟨x, hx, P, hP, rfl⟩ := w573381
  have hm : x * β a ∈ w169090 ((n + C) • (w269440 K f)⁻) := by
    rw [add_smul]; exact w491780 hx.1 (hC a)
  refine (natDegree_map_le).trans ?_
  rw [← natDegree_map_eq_of_injective (f := algebraMap W K) Subtype.val_injective]
  exact w770613 hf w005232 w592256 hm (hP a)

end w439130.v240138.w491837

module
public import P.M97920
public import P.M14739
public import P.M03936

@[expose] public section

noncomputable section
namespace w387988.w430892.w366495
open MvPolynomial w473788
variable (S : w192698)

def w835904 (A : Set (S.G.v294081 S.E)) (d : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (W : S.G.v294081 L),
    S.w785189 A W → ∀ (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → L), W.v753664 y → S.ω.w402805 b y →
      Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y)) ≤ d

theorem w470683 (A : Set (S.G.v294081 S.E)) (hA : (0 : S.G.v294081 S.E) ∈ A) :
    ∃ (d : ℕ) (L : Type) (_ : Field L) (_ : Algebra S.k L) (_ : Algebra S.E L) (_ : IsScalarTower S.k S.E L)
      (W : S.G.v294081 L) (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → L), S.ω.w402805 b y ∧ W.v753664 y ∧ S.w785189 A W ∧
      (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y)) ∧ w835904 S A d := by
  classical
  let P : ℕ → Prop := fun n => ∃ (L : Type) (_ : Field L) (_ : Algebra S.k L) (_ : Algebra S.E L)
    (_ : IsScalarTower S.k S.E L) (W : S.G.v294081 L) (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → L),
      S.ω.w402805 b y ∧ W.v753664 y ∧ S.w785189 A W ∧ (n : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y))
  have hP0 : P 0 := by
    obtain ⟨b, y, hy, hW⟩ := v294081.w940428 S.homogeneous (0 : S.G.v294081 S.E)
    exact ⟨S.E, inferInstance, inferInstance, inferInstance, inferInstance, 0, b, y, hy, hW,
      fun q e hq h => h 0 hA, by simp⟩
  have w704251 : ∀ n, P n → n ≤ S.r + 1 := by
    rintro n ⟨L, _, _, _, _, W, b, y, -, -, -, hn⟩
    exact_mod_cast hn.trans (w736352.w687823 S.E y)
  have w513159 : P (Nat.findGreatest P (S.r + 1)) := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  obtain ⟨L, _, _, _, _, W, b, y, hy, hW, w712313, hd⟩ := w513159
  refine ⟨Nat.findGreatest P (S.r + 1), L, inferInstance, inferInstance, inferInstance, inferInstance, W, b, y, hy,
    hW, w712313, hd, ?_⟩
  intro L' _ _ _ _ W' w628636 b' y' hW' hc'
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1
    ((w736352.w687823 S.E y').trans_lt Cardinal.natCast_lt_aleph0)
  rw [hm] at hlt
  have hdm : Nat.findGreatest P (S.r + 1) < m := by exact_mod_cast hlt
  have hP1 : P (Nat.findGreatest P (S.r + 1) + 1) :=
    ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, W', b', y', hc', hW', w628636, by
      rw [hm]; exact_mod_cast hdm⟩
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (w704251 _ hP1) hP1

theorem w467183 {A : Set (S.G.v294081 S.E)} (hA : ∀ p : S.G.v294081 S.E, S.w785189 A p → p ∈ A) {K : Type}
    [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] {P : S.G.v294081 K} (hP : S.w785189 A P)
    {p : S.G.v294081 S.E} (hp : p ∈ S.w213036 P) : p ∈ A :=
  hA p fun q e hq h0 => hp q e hq (hP q e hq h0)

theorem w656253 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (p : S.G.v294081 S.E) : p.w440010 S.E (S.const L p) :=
  v294081.w068481 (AlgHom.id S.E S.E) Function.injective_id (Algebra.ofId S.E L) p.1.rep
    (v294081.w627354 p) (S.G.w508735 S.homogeneous _ (v294081.w627354 p))

theorem w161659 (H : AddSubgroup (S.G.v294081 S.E))
    (hH : ∀ p : S.G.v294081 S.E, S.w785189 (H : Set (S.G.v294081 S.E)) p → p ∈ H) {d : ℕ}
    (hd : w835904 S (H : Set (S.G.v294081 S.E)) d) {K K' : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] [Field K'] [Algebra S.k K'] [Algebra S.E K'] [IsScalarTower S.k S.E K']
    {Z : S.G.v294081 K} (w512847 : S.w785189 (H : Set (S.G.v294081 S.E)) Z) {b : Fin (S.r + 1)} {y : Fin (S.r + 1) → K}
    (hy : Z.v753664 y) (hb : S.ω.w402805 b y) (w522437 : (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y))) {η : S.G.v294081 K'}
    (hη : S.w785189 (H : Set (S.G.v294081 S.E)) η) {z w c : S.G.v294081 S.E} (hz : z ∈ S.w213036 Z)
    (hw : w ∈ S.w213036 η) (hc : c ∈ S.w213036 η) : z + w - c ∈ S.w213036 Z := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hwH : w ∈ H := w467183 S hH hη hw
  have w428092 : ∀ t : S.G.v294081 S.E, S.const S.E t = t := fun t => S.G.v999108 S.homogeneous t
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := w883088.w384627 S.k S.E K K'
  have hZ' : S.w785189 (H : Set (S.G.v294081 S.E)) (Z + S.const K w) := w929981 S H w512847 hwH
  have hX := w035122 S H i i' hi hZ' hη
  have hXZ : (S.G.map S.homogeneous (i.restrictScalars S.k) (Z + S.const K w) -
      S.G.map S.homogeneous (i'.restrictScalars S.k) η).w440010 S.E Z := by
    have h1 : (Z + S.const K w).w440010 S.E (Z + S.const K w) := fun _ _ _ h => h
    have h2 : η.w440010 S.E (S.const K w) := v294081.w440010.trans hw (w656253 S w)
    have := S.G.w897823 S.homogeneous i i' hi h1 h2
    rwa [add_sub_cancel_right] at this
  set X := S.G.map S.homogeneous (i.restrictScalars S.k) (Z + S.const K w) -
    S.G.map S.homogeneous (i'.restrictScalars S.k) η with w836095
  have w713276 : X.1.rep b ≠ 0 := hXZ.v915263 (v294081.w627354 X) hy (by rw [hb.2.1]; exact one_ne_zero)
  have w892647 : X.v753664 ((X.1.rep b)⁻¹ • X.1.rep) := (v294081.w627354 X).smul (inv_ne_zero w713276)
  have w529691 : ((X.1.rep b)⁻¹ • X.1.rep) b = 1 := by simp [inv_mul_cancel₀ w713276]
  have w554500 : S.ω.w402805 b ((X.1.rep b)⁻¹ • X.1.rep) :=
    ⟨hb.1, w529691, fun j => w892647.v754373 S.homogeneous j⟩
  have w437781 : Z.w440010 S.E X :=
    hXZ.w025440 w892647 hy w529691 hb.2.1 ((hd K₂ X hX b _ w892647 w554500).trans w522437)
  have h3 : (Z + S.const K w).w440010 S.E (z + w) := by
    have := w192698.w382609.w130611 S hz w
    rwa [w428092] at this
  have h4 := S.G.w897823 S.homogeneous i i' hi h3 hc
  exact w437781.trans h4

end w387988.w430892.w366495

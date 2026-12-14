module
public import P.M48901
@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w699014
open w903466 v767560

section State
variable {K : Type} [Field K] {M N P : w322504.{0} K}
def w883231 (M : w322504.{0} K) : w322504.w976979 M M where
  w779923 _ _ := OrderHom.id
  w554937 _ _ _ := rfl
  w572680 _ _ := rfl
  map_le _ _ := le_rfl
  le_comap _ _ := le_rfl
  w718561 _ _ := rfl
def w022267 (d : w322504.w976979 M N) (d' : w322504.w976979 N P) : w322504.w976979 M P where
  w779923 ι _ := (d'.w779923 ι).comp (d.w779923 ι)
  w554937 ι _ A := (d'.w554937 ι _).trans (d.w554937 ι A)
  w572680 ι _ := by simp [d.w572680, d'.w572680]
  map_le t A := (d'.map_le t _).trans ((d'.w779923 _).mono (d.map_le t A))
  le_comap t B := ((d'.w779923 _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  w718561 A B := by simp [d.w718561, d'.w718561]
theorem w924447 (d : w322504.w976979 M N) (d' : w322504.w976979 N P) (x) :
    (w022267 d d').w392085 x = d'.w392085 (d.w392085 x) := rfl
structure v750023 (𝒢 : Set (M.F × M.F)) : Type 1 where
  N : w322504.{0} K
  d : w322504.w976979 M N
  w224517 : ∀ g ∈ 𝒢, w560912.w880964 (d.w392085 g.1) (d.w392085 g.2)
variable {𝒢 : Set (M.F × M.F)}
@[reducible] def v750023.init (h : ∀ g ∈ 𝒢, w560912.w880964 g.1 g.2) : v750023 𝒢 := ⟨M, w883231 M, h⟩
theorem v750023.w288473 (h : ∀ g ∈ 𝒢, w560912.w880964 g.1 g.2) (x) : (v750023.init h).d.w392085 x = x := rfl
theorem v750023.w939713 (σ : v750023 𝒢) {n n' x : M.F} (h : (n, n') ∈ 𝒢) (hx : w560912.w746031 n n' x) :
    σ.d.w392085 (x ⊞₂ n) = σ.d.w392085 x ⊞₂ σ.d.w392085 n ∧ σ.d.w392085 (x ⊞₂ n') = σ.d.w392085 x ⊞₂ σ.d.w392085 n' := by
  have o : w560912.w880964 (σ.d.w392085 n) (σ.d.w392085 n') := σ.w224517 (n, n') h
  have := ((w350751 σ.d o).w584887 x).1 hx
  have := o.w572674 (σ.d.w392085 x)
  constructor <;> apply σ.d.w939713 <;> linarith [σ.d.w572674 x n, σ.d.w572674 x n']
theorem v750023.w358266 (σ : v750023 𝒢) {V : M.F} (hV : ∀ g ∈ 𝒢, w560912.w746031 g.1 g.2 V) :
    ∃ τ : v750023 𝒢, (∀ x y, w530770 (σ.d.w392085 x) (σ.d.w392085 y) ≤ w530770 (τ.d.w392085 x) (τ.d.w392085 y)) ∧
      (∀ z, w530770 (τ.d.w392085 z) (τ.d.w392085 V) = w530770 (σ.d.w392085 z) (σ.d.w392085 V)) ∧
      ∀ z x, w530770 (τ.d.w392085 z) (τ.d.w392085 x ⊞₂ τ.d.w392085 V) =
        w530770 (τ.d.w392085 z) (τ.d.w392085 x) + w530770 (τ.d.w392085 z) (τ.d.w392085 V) := by
  obtain ⟨N', d', V', -, hg, -, -, w339905, -⟩ :=
    w322504.w066405 σ.N (σ.d.w392085 V) (w322504.w696799.triv Unit σ.N) fun _ => rfl
  refine ⟨⟨N', w022267 σ.d d', fun g hg' => ?_⟩, fun x y => ?_, fun z => ?_, fun z x => ?_⟩ <;>
    simp only [w924447]
  · have o := σ.w224517 g hg'
    refine w339905 _ _ o ((o.w584887 _).2 (le_antisymm (o.w572674 _) ?_))
    linarith [σ.d.w572674 V g.1, σ.d.w572674 V g.2, ((w350751 σ.d o).w584887 V).1 (hV g hg')]
  exacts [d'.w572674 _ _, hg.w360990 _, hg.w224517.w828581 (hg.w990904 _) (hg.w990904 _)]
theorem w867545 {L : Type*} [w694147 L] {n n' x y : w560912 L} (h : w560912.w880964 n n')
    (hx : w560912.w746031 n n' x) (hy : w560912.w746031 n n' y) : w560912.w746031 n n' (x ⊞₂ y) := h.w867545 hx hy

end State

section Frames
variable {p : ℕ} [Fact p.Prime]
def w613539 : OnePoint (ZMod p) → v954643 p
  | OnePoint.infty => e p 0
  | (_ : ZMod p) => -e p 1
def w159300 : OnePoint (ZMod p) → w042895 p
  | OnePoint.infty => w864331 p 1
  | (_ : ZMod p) => w864331 p 0
theorem w760879 (s : OnePoint (ZMod p)) : w953457 s (w613539 s) = 1 := by
  induction s using OnePoint.rec <;> simp [w953457, w613539]
theorem w118373 (s : OnePoint (ZMod p)) : w953457 s (w613539 s) ≠ 0 := by
  simp [w760879]
theorem w507759 (s : OnePoint (ZMod p)) : w613539 s ≠ 0 := fun h =>
  w118373 s (by rw [h, map_zero])
theorem w281005 (s : OnePoint (ZMod p)) : w953457 s (w924615 s) = 0 := w559240.2 rfl
theorem w066559 : w924615 ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [w924615]
theorem w198162 (s : OnePoint (ZMod p)) :
    ∃ g : w921064 p, g.1 (e p 0) = w924615 s ∧ g.1 (e p 1) = w613539 s ∧
      w246182 g (w864331 p 1) = w953457 s := by
  obtain ⟨g, hg⟩ := w921064.w911203 ![w924615 s, w613539 s] ![w159300 s, w953457 s]
    (by induction s using OnePoint.rec <;>
      simp [Fin.forall_fin_two, w159300, w689043, w155416])
    (by induction s using OnePoint.rec <;>
      simp [Fin.forall_fin_two, w159300, w924615, w613539, w953457])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
def w164690 (s : OnePoint (ZMod p)) : w921064 p := (w198162 s).choose
theorem w971043 (s : OnePoint (ZMod p)) : (w164690 s).1 (e p 0) = w924615 s :=
  (w198162 s).choose_spec.1
theorem w037964 (s : OnePoint (ZMod p)) : (w164690 s).1 (e p 1) = w613539 s :=
  (w198162 s).choose_spec.2.1
theorem w308675 (s : OnePoint (ZMod p)) : w246182 (w164690 s) (w864331 p 1) = w953457 s :=
  (w198162 s).choose_spec.2.2
theorem w694229 (s : OnePoint (ZMod p)) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {w924615 s, w613539 s} := by
  induction s using OnePoint.rec with
  | infty => simp only [w924615, w613539]; rw [Set.pair_comm]
  | coe s =>
    simp only [w924615, w613539]
    apply le_antisymm <;>
      simp only [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff,
        SetLike.mem_coe, Submodule.mem_span_pair] <;>
      exact ⟨⟨1, s, by module⟩, ⟨0, -1, by module⟩⟩
theorem w386242 : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  refine LinearIndependent.pair_iff.2 fun s t h =>
    ⟨by simpa using congrArg (w864331 p 0) h, by simpa using congrArg (w864331 p 1) h⟩

variable {K : Type} [Field K] {M : w322504.{0} K} {a : w696799 (w921064 p) M}
open v287062
theorem w475575 (X : v287062 a) (s : OnePoint (ZMod p)) : X.V = X.F (w924615 s) ⊞₂ X.F (w613539 s) :=
  X.w463282 w386242 (w694229 s)
theorem w736312 {X Y : v287062 a} (h : Eqv X Y) : X.V = Y.V :=
  congrArg₂ (· ⊞₂ ·) h.1 (h.F (v107074 1))
theorem w849428 (t : ℝ≥0) (X : v287062 a) : (t • X).V = t • X.V := (w658576 t _ _).symm
theorem w626925 {X Y Z : v287062 a} (h : w499469 X Y Z) : Z.V = X.V ⊞₂ Y.V := by
  have o (U : v287062 a) (i : ℕ) : w560912.w880964 (U.f i) (U.h i) := U.w066619 (w689043 i) (by simp)
  have k {U W : v287062 a} (hc : v874542 U W) (i j : ℕ) : W.w628572 j (U.f i) :=
    hc.w381038 (w689043 j) (by simp) (v107074 i) (by
      rcases eq_or_ne j i with rfl | hji
      exacts [Or.inr ⟨1, (one_smul _ _).symm⟩, Or.inl (by simp [hji])])
  show Z.F (e p 0) ⊞₂ Z.F (e p 1) = (X.f 0 ⊞₂ X.f 1) ⊞₂ (Y.f 0 ⊞₂ Y.f 1)
  rw [h.F (v107074 0), h.F (v107074 1),
    ← (o Y 1).w184614 ((o Y 1).w867545 (k h.1 0 1) (k Y.w863753 0 1)) (k h.1 1 1),
    (o X 1).w184614 (k X.w863753 0 1) (k h.1.symm 0 1), w661912 (Y.f 0) (X.f 1),
    ← (o Y 0).w184614 (k h.1 0 0) (k h.1 1 0),
    (o Y 1).w184614 ((o Y 1).w867545 (k h.1 0 1) (k h.1 1 1)) (k Y.w863753 0 1)]
theorem w220261 {X Y : v287062 a} (h : v874542 X Y) : dist X.V Y.V ≤ 2 * dist (X.f 0) (Y.f 0) := by
  have hs : dist (X.F (e p 1)) (Y.F (e p 1)) = dist (X.f 0) (Y.f 0) := by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [v758105, v758105, X.w211348 (v107074 1), Y.w211348 (v107074 1), h.w418773 (v107074 1)]
  exact (w933315 _ _ _ _).trans_eq (by rw [hs]; ring)
open Classical in
theorem w220196 (X : v287062 a) (s : OnePoint (ZMod p)) :
    w225675 (X.w803705 s) ^ 2 = w225675 (X.f 0) ^ 2 / 2 := by
  rw [← w206583, ← w206583, X.w863753.w320822 s s]; simp [w087324]

end Frames

end w357961.w080701.w699014

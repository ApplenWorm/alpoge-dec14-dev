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
    σ.d.w392085 (x ⊞₂ n) = σ.d.w392085 x ⊞₂ σ.d.w392085 n ∧ σ.d.w392085 (x ⊞₂ n') = σ.d.w392085 x ⊞₂ σ.d.w392085 n' :=
  have h₁ := w033369 σ.d (σ.w224517 _ h) hx
  ⟨w739792 σ.d h₁.2.1.le, w739792 σ.d h₁.2.2.le⟩

theorem v750023.w358266 (σ : v750023 𝒢) {V : M.F} (hV : ∀ g ∈ 𝒢, w560912.w746031 g.1 g.2 V) :
    ∃ τ : v750023 𝒢, (∀ x y, w530770 (σ.d.w392085 x) (σ.d.w392085 y) ≤ w530770 (τ.d.w392085 x) (τ.d.w392085 y)) ∧
      (∀ z, w530770 (τ.d.w392085 z) (τ.d.w392085 V) = w530770 (σ.d.w392085 z) (σ.d.w392085 V)) ∧
      ∀ z x, w530770 (τ.d.w392085 z) (τ.d.w392085 x ⊞₂ τ.d.w392085 V) =
        w530770 (τ.d.w392085 z) (τ.d.w392085 x) + w530770 (τ.d.w392085 z) (τ.d.w392085 V) := by
  obtain ⟨N, c, V', hc⟩ := w322504.w528901 σ.N (σ.d.w392085 V)
  have w224517 : ∀ g ∈ 𝒢, w560912.w880964 ((w022267 σ.d c).w392085 g.1) ((w022267 σ.d c).w392085 g.2) := fun g hg => by
    rw [w924447, w924447]
    exact (w871867 hc (σ.w224517 g hg) (w033369 σ.d (σ.w224517 g hg) (hV g hg)).1).1
  refine ⟨⟨N, w022267 σ.d c, w224517⟩, fun x y => ?_, fun z => ?_, fun z x => ?_⟩ <;> simp only [w924447]
  · exact w501434 c _ _
  · exact hc.w360990 _
  · exact w478944.w828581 hc.w224517 ((hc.w224517.w584887 _).1 (hc.w990904 (σ.d.w392085 x)))
      ((hc.w224517.w584887 _).1 (hc.w990904 (σ.d.w392085 z)))

theorem w867545 {L : Type*} [w694147 L] {n n' x y : w560912 L} (h : w560912.w880964 n n') (hx : w560912.w746031 n n' x)
    (hy : w560912.w746031 n n' y) : w560912.w746031 n n' (x ⊞₂ y) :=
  (h.w584887 _).2 (w478944.box h ((h.w584887 _).1 hx) ((h.w584887 _).1 hy))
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
  rw [w760879]; exact one_ne_zero
theorem w507759 (s : OnePoint (ZMod p)) : w613539 s ≠ 0 := fun h => w118373 s (by rw [h, map_zero])
theorem w281005 (s : OnePoint (ZMod p)) : w953457 s (w924615 s) = 0 := w559240.2 rfl
theorem w066559 : w924615 ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [w924615]

theorem w198162 (s : OnePoint (ZMod p)) :
    ∃ g : w921064 p, g.1 (e p 0) = w924615 s ∧ g.1 (e p 1) = w613539 s ∧ w246182 g (w864331 p 1) = w953457 s := by
  have hf : w736061 p (w159300 s) := by induction s using OnePoint.rec <;> exact w689043 _
  obtain ⟨g, hg⟩ := w921064.w911203 ![w924615 s, w613539 s] ![w159300 s, w953457 s]
    (fun i => by fin_cases i; exacts [hf, w155416 s]) (fun i j => by
      induction s using OnePoint.rec <;> fin_cases i <;> fin_cases j <;> simp [w159300, w953457, w924615, w613539])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
def w164690 (s : OnePoint (ZMod p)) : w921064 p := (w198162 s).choose
theorem w971043 (s : OnePoint (ZMod p)) : (w164690 s).1 (e p 0) = w924615 s := (w198162 s).choose_spec.1
theorem w037964 (s : OnePoint (ZMod p)) : (w164690 s).1 (e p 1) = w613539 s := (w198162 s).choose_spec.2.1
theorem w308675 (s : OnePoint (ZMod p)) : w246182 (w164690 s) (w864331 p 1) = w953457 s :=
  (w198162 s).choose_spec.2.2

theorem w694229 (s : OnePoint (ZMod p)) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {w924615 s, w613539 s} := by
  induction s using OnePoint.rec with
  | infty => rw [Set.pair_comm]; rfl
  | coe s =>
    change _ = Submodule.span (ZMod p) {e p 0 + s • e p 1, -e p 1}
    refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      simp only [SetLike.mem_coe, Submodule.mem_span_pair]
    · exact ⟨⟨1, s, by simp⟩, ⟨0, -1, by simp⟩⟩
    · exact ⟨⟨1, s, by simp⟩, ⟨0, -1, by simp⟩⟩
theorem w386242 : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  exact ⟨by simpa using congrArg (w864331 p 0) h, by simpa using congrArg (w864331 p 1) h⟩

variable {K : Type} [Field K] {M : w322504.{0} K} {a : w696799 (w921064 p) M}
open v287062
theorem w475575 (X : v287062 a) (s : OnePoint (ZMod p)) : X.V = X.F (w924615 s) ⊞₂ X.F (w613539 s) :=
  X.w463282 w386242 (w694229 s)
theorem w736312 {X Y : v287062 a} (h : Eqv X Y) : X.V = Y.V := by
  rw [V, V, f, f, h.F (v107074 0), h.F (v107074 1)]
theorem w849428 (t : ℝ≥0) (X : v287062 a) : (t • X).V = t • X.V := (w658576 t _ _).symm
theorem w626925 {X Y Z : v287062 a} (h : w499469 X Y Z) : Z.V = X.V ⊞₂ Y.V := by
  have w224517 : ∀ i, w560912.w880964 (Y.f i) (Y.h i) := fun i => Y.w066619 (w689043 i) (by simp)
  have par : ∀ {W : v287062 a}, v874542 W Y → ∀ i j, w478944 (Y.f i) (Y.h i) (W.f j) := fun hW i j =>
    ((w224517 i).w584887 _).1 (hW.w381038 (w689043 i) (by simp) (v107074 j) (by
      rcases eq_or_ne i j with rfl | hij
      · exact .inr ⟨1, by simp⟩
      · exact .inl (by simp [hij])))
  have w090455 : ∀ i, w478944 (Y.f i) (Y.h i) (X.f 0 ⊞₂ X.f 1) := fun i => w478944.box (w224517 i) (par h.1 i 0) (par h.1 i 1)
  rw [V, V, V, f, f, h.F (v107074 0), h.F (v107074 1),
    ← w478944.v084743 (w224517 1) (w478944.box (w224517 1) (par h.1 1 0) (par Y.w863753 1 0)) (par h.1 1 1),
    ← w478944.v084743 (w224517 1) (w090455 1) (par Y.w863753 1 0), w661912 (X.f 0 ⊞₂ Y.f 0) (X.f 1),
    ← w478944.v084743 (w224517 0) (par h.1 0 1) (par h.1 0 0), w661912 (X.f 1)]
theorem w220261 {X Y : v287062 a} (h : v874542 X Y) : dist X.V Y.V ≤ 2 * dist (X.f 0) (Y.f 0) := by
  have h₁ : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, v758105, v758105, X.w211348 (v107074 1), Y.w211348 (v107074 1),
      h.w418773 (v107074 1)]
  rw [V, V]
  linarith [w933315 (X.f 0) (X.f 1) (Y.f 0) (Y.f 1)]
open Classical in
theorem w220196 (X : v287062 a) (s : OnePoint (ZMod p)) : w225675 (X.w803705 s) ^ 2 = w225675 (X.f 0) ^ 2 / 2 := by
  rw [← w206583, X.w863753.w320822, ite_eq_left rfl, w087324, w206583]
end Frames

end w357961.w080701.w699014

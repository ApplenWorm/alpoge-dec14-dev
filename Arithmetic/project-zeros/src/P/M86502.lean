module

public import P.M96269
public import P.M42488
public import P.M00948
public import P.M99580

@[expose] public section

open Matrix
open scoped ENNReal
noncomputable section
namespace w357961.w573529

variable {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : w911336 R T) {ι κ : Type}
  [Fintype ι] [Fintype κ]

def w294455.v725453 (w : w294455 R T ι) : ℝ := r.N w.a (fromRows w.k w.p) - r.N w.a w.k

theorem w294455.w251532 {w w' : w294455 R T ι} (h : w.val (w614450 R) ≤ w'.val (w614450 R)) :
    w.v725453 r ≤ w'.v725453 r := by
  obtain ⟨y, hy⟩ := w278811 (R := R) w.a w.k
  have hmem : v089970 (v893965 R T) w.p y ∈ w'.val (w614450 R) :=
    h (w477601.2 ⟨y, hy.mem, hy.ker, rfl⟩)
  obtain ⟨z, hz, w881811, hpz⟩ := w477601.1 hmem
  obtain ⟨θ, hθ, hlift⟩ := hy.lift w'.a z hz
  obtain ⟨l, hl⟩ := hlift w'.k 0 (by rw [w881811, w237600])
  obtain ⟨l', hl'⟩ := hlift w'.p w.p hpz
  exact r.w315646 hθ (l := l) (l' := l') (by rw [hl, zero_add]) hl'

variable (R T) in
@[reducible] def v956908 : v747052.{0} R :=
  v747052.v376620 (v893965 R T) (fun ι => Set.range (w294455.val (w614450 R) : w294455 R T ι → _)) (w043458 w166692)

def v725453 (A : (v956908 R T).Sub ι) : ℝ := A.2.choose.v725453 r

theorem w765717 (A : (v956908 R T).Sub ι) (w : w294455 R T ι) (h : w.val (w614450 R) = A.1) :
    v725453 r A = w.v725453 r :=
  le_antisymm (w294455.w251532 r (A.2.choose_spec.trans h.symm).le)
    (w294455.w251532 r (h.trans A.2.choose_spec.symm).le)

theorem w624376 : v307400 (M := v956908 R T) (v725453 r) where
  mono {ι} _ A B hAB := w294455.w251532 r (by rwa [A.2.choose_spec, B.2.choose_spec])
  w937532 {ι κ} _ _ t A := by
    obtain ⟨w, hw⟩ := A.2
    rw [w765717 r A w hw, w765717 r (A.map t) ⟨w.a, w.k, t * w.p⟩ (by
        rw [v747052.Sub.v279948, ← hw]; exact (w128290 _ _ _ _).symm),
      w765717 r _ ⟨w.a, fromRows w.k (t * w.p), w.p⟩ (by
        rw [v747052.Sub.v105341, v747052.Sub.w790898, v747052.Sub.v254729, ← hw]
        exact (w135696 _ _ _ _).symm)]
    simp only [w294455.v725453, r.w239179]
    ring

variable (R) in
def v079104 (t : T) : (v956908 R T).Sub Unit :=
  ⟨_, ⟨fun _ : Unit => t, (0 : Matrix Empty Unit R), (1 : Matrix Unit Unit R)⟩, rfl⟩

theorem w687204 {t : T} {x : Unit → v893965 R T} : x ∈ (v079104 R t).1 ↔ x () ∈ w614450 R t := by
  change x ∈ w333840 _ _ _ _ ↔ _
  simpa [w477601] using ⟨fun h => h (), fun h _ => h⟩

theorem w619211 : Monotone (v079104 R : T → _) := fun _ _ h =>
  v747052.Sub.v186788.2 fun _ hx => w687204.2 (w454267 h (w687204.1 hx))

theorem w116674 : v079104 R (⊤ : T) = ⊤ :=
  v747052.Sub.ext fun x => by simp [w687204, w166692]

theorem w642665 (a : ι → T) (t : Matrix κ ι R) :
    v725453 r (Finset.univ.sup fun i => v747052.Sub.v345744 (fun k => t k i) (v079104 R (a i))) = r.N a t := by
  rw [w765717 r _ ⟨a, (0 : Matrix Empty ι R), t⟩ ?_]
  · simp only [w294455.v725453, r.v470245, r.zero, sub_zero]
  · change w333840 _ _ _ _ = _
    rw [w627984, v747052.Sub.w797022, Finset.sup_univ_eq_iSup]
    refine iSup_congr fun i => Submodule.ext fun y => ?_
    simp [v747052.Sub.v345744, w687204, funext_iff, w830422]
    exact ⟨fun ⟨w, hw, e⟩ => ⟨fun _ => w, hw, e⟩, fun ⟨x, hx, e⟩ => ⟨x (), hx, e⟩⟩

theorem w612648 {M : w322504.{0} R} (A : ι → M.Sub κ) :
    w322504.w553964 (⨆ i, A i) = (M.rel (Finset.univ.sup A) ⊥).toReal := by
  rw [w322504.w553964, Finset.sup_univ_eq_iSup]

theorem w911336.w188710 : ∃ (M : w322504.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
      w322504.w553964 (M := M) (⨆ i, v747052.Sub.v345744 (fun k => t k i) (U (a i))) = r.N a t := by
  have hx := w624376 r
  obtain ⟨N, φ, hφ⟩ := w924590.w149056 (w924590.v376620 (v956908 R T) _ hx.w066950)
  have key : ∀ {ι : Type} [Fintype ι] (A : (v956908 R T).Sub ι),
      N.rel (φ.app ι A) ⊥ = ENNReal.ofReal (v725453 r A) := fun A => by
    rw [← φ.w696044, hφ]
    change ENNReal.ofReal (_ - v725453 r (A ⊓ ⊥)) = _
    simp [hx.v906890]
  refine ⟨⟨N, ?_⟩, fun s => φ.app Unit (v079104 R s), fun _ _ h => φ.mono (w619211 h),
    by simp only [w116674, φ.w922136], ?_⟩
  · rw [← φ.w922136, key]; exact ENNReal.ofReal_ne_top
  intro ι κ _ _ a t
  rw [w612648]
  change (N.rel _ ⊥).toReal = _
  simp only [← v747052.Hom.w294839, ← v747052.Hom.w710231]
  rw [key, ENNReal.toReal_ofReal (hx.v906890.symm.le.trans (hx.mono bot_le)), w642665]

end w357961.w573529

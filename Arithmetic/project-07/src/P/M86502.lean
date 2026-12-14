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

variable {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : w911336 R T) {ι κ : Type} [Fintype ι] [Fintype κ]

def w294455.v725453 (w : w294455 R T ι) : ℝ := r.N w.a (fromRows w.k w.p) - r.N w.a w.k

theorem w294455.w251532 {w w' : w294455 R T ι} (h : w.val (w614450 R) ≤ w'.val (w614450 R)) : w.v725453 r ≤ w'.v725453 r := by
  obtain ⟨y, hy⟩ := w278811 w.a w.k
  obtain ⟨z, hz, hk, hp⟩ := w477601.1 (h (w477601.2 ⟨y, hy.mem, hy.ker, rfl⟩))
  obtain ⟨θ, hθ, lift⟩ := hy.lift w'.a z hz
  obtain ⟨l, hl⟩ := lift w'.k 0 (hk.trans (w237600 y).symm)
  obtain ⟨l', hl'⟩ := lift w'.p w.p hp
  exact r.w315646 hθ (hl.trans (zero_add _)) hl'

variable (R T) in
@[reducible] def v956908 : v747052.{0} R :=
  v747052.v376620 (v893965 R T) (fun ι => Set.range (w294455.val (w614450 R) : w294455 R T ι → _)) (w043458 w166692)

def v725453 (A : (v956908 R T).Sub ι) : ℝ := A.2.choose.v725453 r

theorem w765717 (A : (v956908 R T).Sub ι) (w : w294455 R T ι) (h : w.val (w614450 R) = A.1) : v725453 r A = w.v725453 r :=
  le_antisymm (w294455.w251532 r (A.2.choose_spec.trans h.symm).le) (w294455.w251532 r (A.2.choose_spec.trans h.symm).ge)

theorem w624376 : v307400 (M := v956908 R T) (v725453 r) where
  mono {_ _ A B} h := w294455.w251532 r (A.2.choose_spec.le.trans (le_trans h B.2.choose_spec.ge))
  w937532 t A := by
    obtain ⟨w, hw⟩ := A.2
    have w441061 : w294455.val (w614450 R) ⟨w.a, fromRows w.k (t * w.p), w.p⟩ = (A ⊓ v747052.Sub.v663963 t ⊥).1 := by
      rw [v747052.Sub.v105341, v747052.Sub.w790898, v747052.Sub.v254729, ← hw]
      exact (w135696 w.a w.k w.p t).symm
    have w588651 : w294455.val (w614450 R) ⟨w.a, w.k, t * w.p⟩ = (A.map t).1 := by
      rw [v747052.Sub.v279948, ← hw]
      exact (w128290 w.a w.k w.p t).symm
    rw [w765717 r A w hw, w765717 r _ _ w441061, w765717 r _ _ w588651]
    simp only [w294455.v725453, r.w239179]
    ring

variable (R) in
def v079104 (t : T) : (v956908 R T).Sub Unit :=
  ⟨_, ⟨fun _ : Unit => t, (0 : Matrix Empty Unit R), (1 : Matrix Unit Unit R)⟩, rfl⟩

theorem w687204 {t : T} {x : Unit → v893965 R T} : x ∈ (v079104 R t).1 ↔ x () ∈ w614450 R t := by
  refine w477601.trans ⟨?_, fun h => ⟨x, fun _ => h, w237600 _, v834731 _⟩⟩
  rintro ⟨y, hy, -, rfl⟩
  rw [v834731]
  exact hy ()

theorem w619211 : Monotone (v079104 R : T → _) := fun _ _ h _ hx => w687204.2 (w454267 h (w687204.1 hx))

theorem w116674 : v079104 R (⊤ : T) = ⊤ := top_unique fun _ _ => w687204.2 (w166692 (R := R) (T := T) ▸ trivial)

theorem w642665 (a : ι → T) (t : Matrix κ ι R) :
    v725453 r (Finset.univ.sup fun i => v747052.Sub.v345744 (fun k => t k i) (v079104 R (a i))) = r.N a t := by
  rw [w765717 r _ ⟨a, (0 : Matrix Empty ι R), t⟩]
  · simp only [w294455.v725453, r.v470245, r.zero, sub_zero]
  · rw [v747052.Sub.w797022, Finset.sup_univ_eq_iSup]
    refine (w627984 a t).trans (iSup_congr fun i => Submodule.ext fun x => ?_)
    simp only [v747052.Sub.w972515, w687204, Submodule.mem_map, eq_comm (a := x)]
    rfl

theorem w612648 {M : w322504.{0} R} (A : ι → M.Sub κ) :
    w322504.w553964 (⨆ i, A i) = (M.rel (Finset.univ.sup A) ⊥).toReal := by
  rw [← Finset.sup_univ_eq_iSup]
  rfl

theorem w911336.w188710 : ∃ (M : w322504.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
      w322504.w553964 (M := M) (⨆ i, v747052.Sub.v345744 (fun k => t k i) (U (a i))) = r.N a t := by
  have h := w624376 r
  obtain ⟨N, φ, hφ⟩ := (w924590.v376620 (v956908 R T) _ h.w066950).w149056
  have hlen : ∀ (ι : Type) [Fintype ι] (A : (v956908 R T).Sub ι), N.rel (φ.app ι A) ⊥ = ENNReal.ofReal (v725453 r A) := by
    intro ι _ A
    rw [← φ.w696044, hφ]
    simp only [inf_bot_eq, h.v906890, sub_zero]
  have hfin : N.rel (⊤ : N.tov747052.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.w922136, hlen]
    exact ENNReal.ofReal_ne_top
  refine ⟨⟨N, hfin⟩, fun t => φ.app Unit (v079104 R t), fun _ _ e => φ.mono (w619211 e), ?_, fun a t => ?_⟩
  · simp only [w116674, φ.w922136]
  · rw [w612648, ← w642665, ← ENNReal.toReal_ofReal (r := v725453 r _) (h.v906890.ge.trans (h.mono bot_le)), ← hlen,
      φ.w710231]
    simp only [φ.w294839]

end w357961.w573529

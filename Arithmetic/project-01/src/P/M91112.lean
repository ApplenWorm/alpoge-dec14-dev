import P.M87876
import P.M89480

set_option autoImplicit false
noncomputable section
namespace w259781
open IntermediateField E291425 w803620 GT Set
def w176375 : Prop := w046856 fun k Ω _ _ _ => ∀ q (t : Fin q → Ω) C, AlgebraicIndependent k t → ∀ c ∈ adjoin k (range t),
  (∀ i, ∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : Algebra F E) (s : Ω →+* E), Transcendental F (s (t i)) ∧ FiniteDimensional F⟮s (t i)⟯ E ∧
    (∀ a ∈ adjoin k (t '' {i}ᶜ), s a ∈ range (algebraMap F E)) ∧ v957260 F (s c) ≤ C) →
  ∃ A B : MvPolynomial (Fin q) k, A.totalDegree ≤ q * C ∧ B.totalDegree ≤ q * C ∧ c = MvPolynomial.aeval t A / MvPolynomial.aeval t B
def v542217 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (U : Submodule k Ω) (w : Ω) : Prop := ∃ a ∈ U, ∃ b ∈ U, w = a / b
def w675701 : Prop := w988133 fun k Ω R _ _ _ _ _ _ => v021549 k Ω → w909576 Ω R → ∀ Y : Finset R, ∃ (G : Finset R) (U : Submodule k Ω), U.FG ∧
  ∀ p : R → Ω, w300491 Ω G p → ∀ y ∈ Y, v542217 U (p y)
def w109268 : Prop := w988133 fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → ∀ (Y : Finset R) (U : Submodule k Ω) (p : Finset R → R → Ω), adjoin Ω (Y : Set R) = ⊤ → U.FG →
  (∀ G, w300491 Ω G (p G) ∧ ∀ y ∈ Y, v542217 U (p G y)) → ∃ (T L : Type) (_ : Field T) (_ : Field L) (_ : Algebra k T) (_ : Algebra Ω L) (_ : Algebra k L) (_ : IsScalarTower k Ω L)
    (j : T →ₐ[k] L) (α : R →ₐ[Ω] L), v021549 k T ∧ v810589 Ω j ∧ ∀ a, α a ∈ range j → ∃ G, p G a ∈ range (algebraMap k Ω)
def w121271 : Prop := w988133 fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → v021549 k Ω → w909576 Ω R → ∀ K K' : IntermediateField k R, K.FG → K'.FG →
  v810589 Ω K.val → v810589 Ω K'.val → K = K'
def w679312 : Prop := w357598 → w456900 → w825979 → w854589 → w675701 → w109268 → w121271 → w610358
theorem w847207 (w676138 : w846000) (sub : w456900) (w401430 : w357598) (w807418 : w825979) (w002935 : w128749) (w609940 : w854589) (w802162 : w339021) (vj : w003348) (hy : w758318) (w229253 : w418981) (gen : w802107) (w375114 : w675701) (w710044 : w109268) (w520274 : w121271)
    (a : w867095) (u : w460411) (c : w942839) (b : w679312) : v690086 :=
  ⟨(a w802162).1 vj, (a w802162).2 hy, u sub w002935 w229253 hy, c w676138 ((a w802162).1 vj), b w401430 sub w807418 w609940 w375114 w710044 w520274, gen, fun Ω R ι _ _ _ _ _ _ x => w229253 Ω R ι x⟩
end w259781

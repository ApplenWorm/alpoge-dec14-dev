module
public import P.M17540
public import P.M68380

@[expose] public section

namespace w439130.V.w052580
def w944609 : ℕ → ℕ := w618655.w126701 w056610.w685127
end w439130.V.w052580

noncomputable section
namespace w439130.V.w052580
open NumberField Module MvPolynomial w439130.V.w618655

def w223371 {k : Type} [Field k] (V : w475708 k) (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    Option (Fin (V.M + 1)) → V.v777681 := fun o => o.elim (algebraMap k _ θ) fun i =>
  ⟨V.v724479 i / V.v724479 b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩

def w007897 {k K : Type} [Field k] [Field K] [Algebra k K] (Y : v827334 k K) (m : ℕ) {n : ℕ} (t : Fin n → K)
    (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → w187923 k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => w172914 k n t : w187923 k K n m)
  w816067 k n m ω ∧ ∀ i c (q : PrimeSpectrum (Y.w667821 c)), w818004 k n m (Y.w461946 c q) (ω i)

def w523984 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : w475708 k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (Y : v827334 k V.v777681) (f : Fin (n + 1) → V.v777681),
    let w := w223371 V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + Y.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, w854558 g t (w o)) →
      (∀ j, w913216 g w (Y.x j)) → (∀ i, w913216 g w (f i)) → w007897 Y m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.w884527 x → x b ≠ 0 →
        (w536890 (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w196949 : Prop := w930427 → w394570 → w892421 → w520654 →
  ∀ G G', Lift G G' → v074912.v602443 G → Field.w659887 G → w332159 G → w056610.w513902 G →
    w523984 G'
def w218008 : Prop := ∀ G, w523984 G → w342689

def w384139 : Prop := Computable w944609 ∧ w523984 w944609

end w439130.V.w052580

import P.M19956

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

def w571845 : Prop := ∀ c : Fin 4 → ℤ, (∀ i, c i ≠ 0) →
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ ∑ i, c i * y i ^ 8 = 0 ∧ (∀ i, y i ≠ 0) ∧
    ∀ i j, i ≠ j → c i * y i ^ 8 + c j * y j ^ 8 ≠ 0}.Finite

def v783589 (P : ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) → K → Prop) :
    Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (la : K), ‖(2 : K)‖ = 1 / 2 → P K F D a la

def w325710 : Prop := v783589 fun K F _ _ _ D a _ => v078632 D → w030724 K F → w386538 D → w376741.w897359 D a → w619517 (w982453 a)
def w759762 : Prop := v113175 fun p _ F _ _ D => p = 2 → v078632 D ∧ w030724 (PadicAlgCl p) F ∧ w386538 D
def v589840 : Prop := ∀ (R : Type) [Field R] [CharZero R],
  {u : Fin 4 → ℚ | u 0 = 1 ∧ (∀ i, u i ≠ 0) ∧ w619517 fun i => (u i : R)}.Finite

def v816579 : Prop := v783589 fun K F _ _ _ _ a _ => w030724 K F → Transcendental K (a 1) → Spec K (a 1)
def w231924 : Prop := Over fun p _ F _ _ D => p = 2 → ∀ l (A : v420879 l D), A.w514595 → v078632 D →
  w030724 (PadicAlgCl p) F → w386538 D
def v941921 : Prop := v783589 fun _ _ _ _ _ D a la => w386538 D → v232698 D a la → v501792 D a la
def w748991 : Prop := v783589 fun K F _ _ _ D a ζ => ζ ^ 8 = -1 → v078632 D → w030724 K F → w386538 D → w376741.w897359 D a →
  ∃ i la, let b := w376741.w002935 (algebraMap K F ζ) i a; let b' := fun j => b j / b 3
    v232698 D b' la ∧ (w597018 K b' ∨ v810778 K b' ∧ w518530 K b')
def One : Prop := v783589 fun K _ _ _ _ D a la => w131981 D a la → w597018 K a ∨ v810778 K a → ¬ w262278 K a → w836705 K a
def w983617 : Prop := v783589 fun K F _ _ _ D a la => w131981 D a la → ∀ (v j k k' : K) (m : ℝ), 0 < m → ‖v‖ < 1 → ‖j‖ ≤ ‖v‖ →
  v574918 K (a 1) (w233073 a ^ 2 + algebraMap K F j * w233073 a - (algebraMap K F v * (1 + a 1)) ^ 2) (‖v‖ ^ 2) →
  v574918 K (a 1) (w776876 a ^ 2 + algebraMap K F j * w776876 a * a 1 - (algebraMap K F v * (1 + a 1)) ^ 2) (‖v‖ ^ 2) →
  Le K (a 1) (w837989 D a la 0 1 - algebraMap K F k * a 0 * a 1) m → Le K (a 1) (w837989 D a la 2 3 - algebraMap K F k' * a 2) m →
  v ≠ 0 → ∃ c : K, Le K (a 1) (w837989 D a la 0 2 - algebraMap K F c * a 0 * a 2) (m / ‖v‖)
def v033979 : Prop := v783589 fun K _ _ _ _ D a la => w131981 D a la → w836705 K a →
  w728443 D a la ∧ w483981 K (a 1) (a 0) (a 1) (a 2) (v836415 (1 / 2))
def v599322 : Prop := v783589 fun K _ _ _ _ D a la => w131981 D a la → w518530 K a → ¬ w262278 K a
def w960669 : Prop := v783589 fun K _ _ _ _ D a la => w131981 D a la → w728443 D a la → w623087 K a (v836415 (1 / 2)) →
  ∃ r < v836415 (1 / 2), w623087 K a r
def v849713 : Prop := v783589 fun K _ _ _ _ D a la => w131981 D a la → w728443 D a la → ∀ r < v836415 (1 / 2), w623087 K a r →
  w623087 K a (v836415 (7 / 4))
def w260015 : Prop := v783589 fun K _ _ _ _ D a la => w131981 D a la → w728443 D a la → w623087 K a (v836415 (7 / 4)) → w619517 (w982453 a)

def w683536 : Prop := v816579 → w790453 → w559789.w514921 → w231924
def w142418 : Prop := w553869 → v827334 → w209990 → w807461 → w786986 → w231924 → w759762
def w627190 : Prop := w376741.v667774 → w376741.Choice → w376741.v108580 → w376741.w208598 → w376741.w784141 → w376741.v039129 → w748991
def w064404 : Prop := w983617 → v033979
def w365633 : Prop := w983617 → v599322
def w306862 : Prop := v816579 → v941921 → w748991 → One → v033979 → v599322 → w960669 → v849713 → w260015 → w325710
def w748038 : Prop := w569116 → w759762 → w376741.w208598 → w376741.w216856 → w325710 → v589840 → w571845

theorem w687539 (r : w376741.v667774) (c : w376741.Choice) (t : w376741.v108580) (w : w376741.w208598) (p : w376741.w784141)
    (y : w376741.v039129) (h1 : v816579) (h2 : v941921) (h3 : w627190) (h4 : One) (h5 : w983617) (w911673 : w064404)
    (h7 : w365633) (w376869 : w960669) (w004267 : v849713) (w754179 : w260015) (w206190 : w306862) : w325710 :=
  w206190 h1 h2 (h3 r c t w p y) h4 (w911673 h5) (h7 h5) w376869 w004267 w754179

end w439130.w208215

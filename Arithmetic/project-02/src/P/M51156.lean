import P.M87404
import P.M71186
import P.M70657

noncomputable section
namespace w439130.w777336
open w351061 NumberField MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w121505 w439130.w056610 w439130.w534333 Real

def w127987 (a b : ℕ) : ℕ := (b + 2) ^ 2 ^ (10 ^ 5 * (a + 1))
def depth (g : ℕ) : ℕ := w719260 2 (10 ^ 24 * (g + 2) ^ 2)
def w554587 (g : ℕ) : ℕ := size (depth g + w353121 (g + 1) 2)
def v655071 (g : ℕ) : ℕ := 2 ^ (w554587 g + 1)
def w381047 (g : ℕ) : ℕ+ := w630835 1 (size (v655071 g + w353121 (v655071 g) 4))
def w524489 (g : ℕ) : ℕ := w719260 3 (10 ^ 15 * (w333433 (v817492.w522146 0)^[9] (g + 1) (w554587 g) + 1) ^ 5)

def w654010 : Prop := v074912.w353828 fun g => (g + 2) ^ 200
def w763271 : Prop := ∀ (a : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K),
  IsTranscendenceBasis ℚ z → n ≤ a → w945843 a (w127987 a) z
def w535275 : Prop := ∀ a i, 0 < i → w733139 a (w127987 a)^[i]
def w260776 : Prop := ∀ g, let G := (w127987 (g + 1))^[99 ^ 9 * (2 * (g + 1) + 1)]
  G^[(2 * G (G g) + 1) * G g] g ≤ size (depth g)
def w057605 : Prop := ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [CharZero F] (x : ι → K) (y : ι → F),
  gen x = ⊤ → w440010 x y → ∃ z : v294081 K F, (∀ b, x b ∈ z.A) ∧ z.val ∘ x = y ∧ w214750.v547350 z ∧
    Subfield.closure (z.A : Set K) = ⊤
def w327795 : Prop := ∀ e err, w637914 e err → w798252 (fun g => size (depth g)) w381047
  (fun g d => e (g + 1) (w554587 g) d + size (v655071 g + 1)) fun g => err (g + 1) (w554587 g)
def w980052 : Prop := ∀ g d, let c := size (depth g) * (size (v655071 g + 1) + Nat.log 2 (w381047 g) + 3)
  c * w524489 g ≤ w502590 g ∧ c * w160121 (g + 1 + d) (w554587 g) ≤ w502590 (g + d) ∧
    4 * g + 2 ≤ size (depth g) ∧ w502590 ((g + 2) ^ 2) ≤ w452489 g

def w377592 : Prop := v074912.w358923 → v074912.w774416 → v074912.w373506 → v074912.w466299 →
  v074912.w517305 → w654010
def w198152 : Prop := w395949 → w763271
def w655598 : Prop := v817492.w575420 → w654010 → w763271 → w805659.w210951 (v817492.w522146 0)^[9] →
  w332159 (v817492.w522146 0)^[9] → w535275
def w085908 : Prop := v817492.w575420 → w980052
def w263985 : Prop := w311652 → w882758 → w121505.w819699 → w777336.w242247 → w057605 →
  w327795
def w029703 : Prop := w980052 →
  let e := fun g _ : ℕ => w524489 g + size (v655071 g + 1)
  let err := fun (g d : ℕ) (L : ℝ) => w524489 g * (d * (1 + log d) ^ w524489 g + L) + d
  ((w487073 e fun g m d L => m * err g d L / d + (4 * g + 2) * log (w381047 g : ℕ) + 1) → w989021) ∧
    ((w375652 (fun _ P m f => ∀ i, w287141 P m 0 (f i)) (fun g => size (depth g)) e
      fun g d L => size (depth g) * (err g d L / d + log (w381047 g : ℕ) + 1)) → w822014) ∧
    ((w670783 (fun g _ => w502590 ((g + 2) ^ 2)) fun g d L => w386415 (w502590 ((g + 2) ^ 2)) d L) →
      w564861)
def w651577 : Prop := w980052 →
  let e := fun g d : ℕ => w160121 (g + 1 + d) (w554587 g) + size (v655071 g + 1)
  let err := fun (g d : ℕ) (L : ℝ) => L + w160121 (g + 1 + d) (w554587 g)
  ((w487073 e fun g m d L => m * err g d L / d + (4 * g + 2) * log (w381047 g : ℕ) + 1) → w762330) ∧
    ((w375652 (fun _ P m f => ∀ i, w287141 P m 0 (f i)) (fun g => size (depth g)) e
      fun g d L => size (depth g) * (err g d L / d + log (w381047 g : ℕ) + 1)) → w579327) ∧
    ((w670783 (fun g => w300917 w502590 ((g + 2) ^ 2)) fun g d L =>
      w502590 ((g + 2) ^ 2) * (L / d) + w502590 ((g + 2) ^ 2 + d)) → w074428)

end w439130.w777336

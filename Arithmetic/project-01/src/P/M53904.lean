import P.M82031
import P.M18430
import P.M34780
import Q.M49862
import Q.M15210
import Q.M54411

namespace w439130.w286904
def w671148 (l : ℕ) : ℕ := 2 ^ (l - 3)
def w649828 (l : ℕ) : ℕ := (16 * l + 34) * (w671148 l + 1) ^ 2
def w995894 (l : ℕ) : ℕ := w846084.w858573 2 (w671148 l) (w649828 l)
end w439130.w286904

open MvPolynomial
noncomputable section
namespace w439130.w286904
open w357961.w560388.w846893

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)
def w586601 (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) : v129527 K (w158898 2 (m + 1)) →ₐ[K] v129527 K (w158898 2 (m + 1)) :=
  ev K _ (w548559.v089970 B' (w317477 p (w158898 2 (m + 1)) K))
def w667821 (e : ℕ) : v129527 K (w158898 2 (m + 1)) →ₐ[K] v129527 K (w158898 2 (m + 1)) :=
  ev K _ ![WittVector.teichmuller p ((w317477 p (w158898 2 (m + 1)) K 0).coeff 0) *
      w548559.w261492 p (w317477 p (w158898 2 (m + 1)) K 0).coeff ^ e, w317477 p (w158898 2 (m + 1)) K 1]
def w213036 (e : ℕ) : w300491 p (Fin 2) (v129527 K (w158898 3 (m + 1))) :=
  ![w317477 p (w158898 3 (m + 1)) K 1 ^ e * w317477 p (w158898 3 (m + 1)) K 2, w317477 p (w158898 3 (m + 1)) K 0]
def w311122 (e g : ℕ) (Q : v129527 K (w158898 2 (m + 1))) : Prop :=
  ∀ a ∈ (w667821 p K m e Q).support, g + w731930 p a 0 ≤ (e + 1) * a ⟨(0, 0), Nat.succ_pos m⟩
end Defs

def w287677 (p m : ℕ) (a : v174850 (w158898 2 (m + 1))) : ℕ :=
  Finsupp.weight (fun v : v973332 (w158898 2 (m + 1)) => v.1.2 * p ^ v.1.2) a

def w380513 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
  (a : v174850 (w158898 2 (m + 1))), ∀ b ∈ (w586601 p K m B' (monomial a 1)).support,
    w731930 p b 0 + w731930 p b 1 = w731930 p a 0 + w731930 p a 1 ∧ w287677 p m b ≤ w287677 p m a

def w362693 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (e : ℕ) (a : v174850 (w158898 2 (m + 1))),
  (∀ b ∈ (w667821 p K m e (monomial a 1)).support, b ⟨(0, 0), Nat.succ_pos m⟩ = w731930 p a 0 ∧ w731930 p b 1 = w731930 p a 1 ∧
    w287677 p m b ≤ w287677 p m a) ∧ w311122 p K m 1 0 (monomial a 1)

def w811957 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (q D i N : ℕ) (T : ℝ)
  (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K)), 2 ≤ q → 0 < T → 1 ≤ m → 1 ≤ i → w111917 q m D i N T →
  ∃ P : v129527 K (w158898 2 (m + 1)), P ≠ 0 ∧ P ∈ w548977 p _ K 1 N ∧ ∀ v, w586601 p K m (B' v) P ∈ w360719 p _ K (w502878 {0}) (D + i) ∧
    ∀ e, 1 ≤ e → w311122 p K m e ((e - 1) * (D * p ^ m)) (w586601 p K m (B' v) P)

def w441839 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (e g : ℕ) (Q : v129527 K (w158898 2 (m + 1))),
  ¬ p ∣ e → w311122 p K m e g Q → X (v514491 m) ^ g ∣ ev K _ (w213036 p K m e) Q

def w397761 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
  (e g : ℕ) (P : v129527 K (w158898 2 (m + 1))) (I : v174850 (w158898 2 (m + 1))), B' * B = 1 →
  X (v514491 m) ^ g ∣ ev K _ (w548559.v089970 B' (w213036 p K m e)) P →
  X (v514491 m) ^ g ∣ X (v514491 m) ^ ((e + m) * (w731930 p I 0 + w731930 p I 1)) * ev K _ (w548559.v089970 B' (w213036 p K m e)) (D p K I P)

def w506519 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m →
  1 ≤ i → w111917 3 m D i N T → ∃ P : v129527 K (w158898 2 (m + 1)), P ≠ 0 ∧ P ∈ w548977 p _ K 1 N ∧
    (∀ j : Fin 2, P ∈ w271546 p _ K (w502878 {j}) (N - D - i)) ∧
    ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ w530030 p K m v e ((e - 1) * D)

def w387725 : Prop := w430389 → w380513 → w362693 → w811957
def w260038 : Prop := w811957 → w441839 → w397761 → w506519
def w917105 : Prop := w576128 → w506519 → w846084.w711835 → w616844 4 w671148 w995894

theorem w278427 (mean : w930770) (tail : w888298) (pole : w305050) (count : w251090)
    (w654594 : w576128) (frame : w380513) (w667821 : w362693) (ex : w387725) (w213036 : w441839)
    (deriv : w397761) (aux : w260038) (cert : w917105) :
    w506519 ∧ (w846084.w711835 → w616844 4 w671148 w995894) :=
  have h := aux (ex (count mean (pole tail)) frame w667821) w213036 deriv
  ⟨h, cert w654594 h⟩

end w439130.w286904

import P.M55346
import P.M70091
import P.M40306
section

noncomputable section
namespace w403962.w560503
open w439130
section Constants
variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}

theorem w334524 (hN : Computable N) (ht : Computable t) : Computable fun a => w780044 (N a) (t
    a) :=
  (w040872 (w040872 (w040872 (w004186 24) hN) (w947723 hN (w004186 1))) (w947723 ht (w004186 1))).of_eq fun _ => rfl

theorem w908738 (hN : Computable N) (ht : Computable t) : Computable fun a => w818331 (N
    a) (t a) :=
  (v100079 (w334524 hN ht) (w004186 2)).of_eq fun _ => rfl

theorem w143015 (hN : Computable N) (hq : Computable q) : Computable fun a => w051587 (N a) (q
    a) :=
  (w947723 (w926509.w987042.comp (w040872 (w040872 (w004186 8) (w947723 hq (w004186 1))) hN)) (w004186
      1)).of_eq
    fun _ => rfl

theorem w556030 (hN : Computable N) (hq : Computable q) : Computable fun a => w530183 (N
    a) (q a) :=
  have hb := w143015 hN hq
  (w947723 (w947723 hN (w040872 (w947723 hb (w004186 1)) hN)) hb).of_eq fun _ => rfl

theorem w049595 (hN : Computable N) (hq : Computable q) : Computable fun a => w786239 (N
    a) (q a) :=
  (w947723 (w947723 (w143015 hN hq) (w040872 (w004186 2) (w556030 hN hq))) (w004186
      4)).of_eq fun _ => rfl

theorem w356128 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => w852908 (N a) (q a) (t a) :=
  (w040872 (w040872 (w040872 (w004186 16) hN) (w049595 hN hq)) (w947723 ht (w004186 1))).of_eq fun _ => rfl

theorem w980718 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => w907265 (N a) (q a) (t a) :=
  (v425271 (v100079 (w004186 4) (v852821 (w947723 (w947723 (w947723 (w356128 hN hq ht) (w004186 3))
    (w143015 hN hq)) (w004186 1)) (w004186 2))) (w004186 1)).of_eq fun _ => rfl

theorem w175637 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => w493496 (N a) (q a) (d a) (t a) :=
  (w947723 (w040872 (w040872 (w040872 (w004186 2) hd) (v100079 hN (w004186 2)))
    (w947723 (w356128 hN hq ht) (w049595 hN hq))) (w004186 1)).of_eq fun _ => rfl

theorem w707780 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => w391680 (N a) (q a) (d a) (t a) :=
  have hm := w980718 hN hq ht
  (w947723 (w947723 (w040872 (w040872 (w947723 (w040872 (w004186 4) hm) (w004186 4)) (w947723 hm (w004186 1)))
    (w947723 (w908738 hN ht) (w004186 1))) (w040872 (w004186 8) (w175637 hN hq hd ht))) (w004186
        5)).of_eq
    fun _ => rfl

theorem w475384 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => w851471 (N a) (q a) (d a) (t a) :=
  (w040872 hd (w947723 (w040872 (w040872 (w947723 (w980718 hN hq ht) (w004186 1)) hN)
    (w947723 (w356128 hN hq ht) (w049595 hN hq))) (w004186 1))).of_eq fun _ => rfl

theorem w503626 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => w376178 (N a) (q a) (d a) (t a) :=
  (w040872 (w040872 hN (w947723 (w356128 hN hq ht) (w049595 hN hq))) (w707780 hN hq
      hd ht)).of_eq
    fun _ => rfl

theorem w736593 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => w710829 (N a) (q a) (t a) :=
  (w040872 (w040872 (w356128 hN hq ht) hN) (w908738 hN ht)).of_eq fun _ => rfl

theorem w957640 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => w457337 (N a) (q a) (d a) (t a) :=
  have hm := w980718 hN hq ht
  have hD := w503626 hN hq hd ht
  (w947723 (v100079 (w947723 (w947723 hD (w040872 (w004186 2) hm)) (w004186 4)) (w947723 (w040872 (w004186 4) hm) (w004186 2)))
    (w040872 (w947723 hm (w004186 1)) hD)).of_eq
    fun _ => rfl

theorem w669217 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) : Computable fun a => w540520 (N a) (q a) (d a) (t a) (u a) :=
  have hT := w707780 hN hq hd ht
  have hA := w175637 hN hq hd ht
  (w040872 (w040872 (w040872 hd hN) (w947723 hu (w004186 1)))
    (w947723 (w947723 (w040872 (w040872 (w004186 2) hT) (w947723 (w040872 (w040872 (w004186 2) hA) (w475384 hN hq hd
        ht))
      (w040872 (w004186 2) hA))) hT) (w040872 (w040872 (w004186 2) (w957640 hN hq hd ht))
          hN))).of_eq fun _ => rfl

theorem w027230 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => w823957 (N a) (q a) (t a) :=
  (w040872 hq (v100079 (w947723 (w908738 hN ht) (w004186 1)) hN)).of_eq fun _ => rfl

theorem w032148 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => w951485 (N a) (q a) (d a) (t a) :=
  have hA := w175637 hN hq hd ht
  (w947723 (w947723 (w947723 (w947723 (w040872 (w040872 (w004186 4) hA) (w475384 hN hq hd ht)) (w040872 (w004186 4) hA))
    (w040872 (w040872 (w736593 hN hq ht) (w027230 hN hq ht))
      (w947723 (w040872 (w040872 (w004186 8) hd) hN) (w004186 8)))) (w040872 (w004186 4) hN)) (w004186
          4)).of_eq fun _ => rfl

end Constants

theorem w440762 (N q d t u j : ℕ) : w494067 N q d t u (j + 1) =
    Nat.rec (motive := fun _ => ℕ) (d * w457337 N q d t)
      (fun _ x => x + w457337 N q d t + (d - 1) * (4 * (x + w457337 N q d t) + 2 + w540520 N q d t
          u)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show w494067 N q d t u (j + 1 + 1) = w494067 N q d t u (j + 1) + w457337 N q d t +
      (d - 1) * (4 * (w494067 N q d t u (j + 1) + w457337 N q d t) + 2 + w540520 N q d t u) from rfl, ih]

section Degrees
variable {α : Type} [Primcodable α] {N q d t u j : α → ℕ}

theorem w590058 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => w494067 (N a) (q a) (d a) (t a) (u a) (j a) := by
  have hK := w957640 hN hq hd ht
  have hC := w669217 hN hq hd ht hu
  have w424931 : Computable fun x : (α × ℕ) × ℕ × ℕ =>
      x.2.2 + w457337 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) +
        (d x.1.1 - 1) * (4 * (x.2.2 + w457337 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1)) + 2 +
          w540520 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) (u x.1.1)) :=
    have f1 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.1.1 := Computable.fst.comp Computable.fst
    have e2 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    w947723 (w947723 e2 (hK.comp f1)) (w040872 (v425271 (hd.comp f1) (w004186 1))
      (w947723 (w947723 (w040872 (w004186 4) (w947723 e2 (hK.comp f1))) (w004186 2)) (hC.comp f1)))
  have hrec := Computable.nat_rec (σ := ℕ) Computable.snd
    (w040872 (hd.comp Computable.fst) (hK.comp Computable.fst)) w424931.to₂
  refine (Computable.nat_casesOn hj (w004186 0) hrec.to₂).of_eq fun a => ?_
  generalize j a = n
  cases n with
  | zero => rfl
  | succ n => exact (w440762 (N a) (q a) (d a) (t a) (u a) n).symm

theorem w567556 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => w970884 (N a) (q a) (d a) (t a) (u a) (j a) :=
  (w947723 (w947723 (w040872 (w004186 4) (w947723 (w590058 hN hq hd ht hu (v425271 hj (w004186 1)))
    (w957640 hN hq hd ht))) (w004186 2)) (w669217 hN hq hd ht hu)).of_eq fun _ => rfl

theorem w955571 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) : Computable fun a => w898457 (N a) (q a) (d a) (t a) (u a) :=
  (v100079 (w947723 (w947723 (w947723 (w947723 (w947723 (w947723 (w947723 (w947723 (w947723 (w947723 (w947723 (w947723 (w947723 (w947723 (w947723
      (w947723
    (w947723 (w947723 hN hq) hd) ht) hu) (w980718 hN hq ht)) (w908738 hN ht))
    (w175637 hN hq hd ht)) (w707780 hN hq hd ht)) (w475384 hN hq hd ht))
    (w736593 hN hq ht)) (w503626 hN hq hd ht)) (w957640 hN hq hd ht))
    (w669217 hN hq hd ht hu)) (w590058 hN hq hd ht hu (w947723 hd (w004186 1))))
    (w567556 hN hq hd ht hu (w947723 hd (w004186 1)))) (w032148 hN hq hd ht))
    (w027230 hN hq ht)) (w004186 10)) (w004186 8)).of_eq fun _ => rfl

end Degrees

theorem w842471 : w100282 := by
  intro B cF hB hcF
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hk := w955571 hN hq hd ht hu
  exact (w947723 (w947723 (w040872 (w947723 (hB.comp (w040872 (w004186 5) (v100079 hk (w004186 2)))) (w004186 1)) (w947723 hcF
      (w004186 1)))
    (w947723 hu (w004186 1))) (w040872 (w040872 (w004186 6) (v100079 hd (w004186 2))) (v100079 hN (w004186
        2)))).of_eq fun _ => rfl

end w403962.w560503

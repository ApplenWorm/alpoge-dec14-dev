import P.M10391
import P.M19983
import P.M74725

section

noncomputable section
namespace w403962.w926509
open w439130 w439130.v447140

def w548495 : Prop := ∀ B : ℕ → ℕ, Computable B →
  Computable (fun a : ℕ × ℕ × ℕ => w716925 B a.1 a.2.1 a.2.2) ∧
    Computable (fun a : ℕ × ℕ => w246411 (w716925 B) a.1 a.2)

theorem w216461 (m : ℕ) : Nat.log 2 (m + 1) =
    if 2 ^ (Nat.log 2 m + 1) ≤ m + 1 then Nat.log 2 m + 1 else Nat.log 2 m := by
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hle : 2 ^ Nat.log 2 m ≤ m + 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact (Nat.pow_log_le_self 2 hm.ne').trans (Nat.le_succ m)
  split_ifs with h
  · refine Nat.log_eq_of_pow_le_of_lt_pow h ?_
    have e : m + 1 = 2 ^ (Nat.log 2 m + 1) := le_antisymm (by omega) h
    rw [e, pow_succ 2 (Nat.log 2 m + 1)]
    have : 0 < 2 ^ (Nat.log 2 m + 1) := by positivity
    omega
  · exact Nat.log_eq_of_pow_le_of_lt_pow hle (by omega)

theorem w553206 : Primrec (Nat.log 2) := by
  have w462571 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hs : Primrec₂ fun (m acc : ℕ) => if 2 ^ (acc + 1) ≤ m + 1 then acc + 1 else acc :=
    Primrec.ite (Primrec.nat_le.comp
        (w462571.comp (Primrec.const 2) (Primrec.succ.comp Primrec.snd))
        (Primrec.succ.comp Primrec.fst))
      (Primrec.succ.comp Primrec.snd) Primrec.snd
  refine Primrec.of_eq (Primrec.nat_rec₁ 0 hs) fun m => ?_
  induction m with
  | zero => simp
  | succ m ih =>
    rw [w216461, ← ih]

theorem w149688 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

theorem w519757 {α : Type} [Primcodable α] {n d t : α → ℕ} (hn : Computable n)
    (hd : Computable d) (ht : Computable t) : Computable fun a => w002529 (n a) (d a) (t a) := by
  have he : Computable fun a => w886195 (n a) (d a) (t a) :=
    w040872 (w040872 (w040872 (w004186 32) hn) (v100079 hd (w004186 2))) (w947723 ht (w004186 1))
  have hK : Computable fun a => w356611 (n a) (d a) (t a) :=
    w040872 (w040872 (w149688 hd (w004186 1)) (w947723 hn (w004186 2))) (w947723 he (w004186 1))
  have hE : Computable fun a => w909624 (2 * (n a - 1)) (w886195 (n a) (d a) (t a)) :=
    have hS := w040872 (w004186 2) (w149688 hn (w004186 1))
    v100079 (w947723 (w947723 he hS) (w004186 4)) (w947723 (w040872 (w004186 2) hS) (w004186 2))
  have hh : Computable fun a => w885794 (n a) (d a) (t a) :=
    w947723 (w947723 hE hK) (w040872 (w004186 4) hn)
  exact w947723 (w947723 (w040872 (w004186 6) hh) he) (w040872 (w004186 8) (w947723 hd (w004186 2)))

theorem w693146 {α : Type} [Primcodable α] {B : ℕ → ℕ} (w010438 : Computable B)
    {n d t : α → ℕ} (hn : Computable n) (hd : Computable d) (ht : Computable t) :
    Computable fun a => w716925 B (n a) (d a) (t a) := by
  have hk := w519757 hn hd ht
  have hB : Computable fun a => B (w002529 (n a) (d a) (t a)) := w010438.comp hk
  have hL : Computable fun a =>
      w283155 (B (w002529 (n a) (d a) (t a))) (B (w002529 (n a) (d a) (t a))) (w002529 (n a) (d a)
          (t a)) :=
    w040872 (w947723 (w947723 hB hB) (w004186 1)) (v100079 (w947723 hk (w004186 1)) (w004186 2))
  exact w040872 (w947723 hL (w004186 1)) (v100079 (w947723 hd (w004186 2)) (w004186 2))

theorem w741881 : w548495 := by
  intro B w010438
  have h1 : Computable fun a : ℕ × ℕ × ℕ => a.1 := Computable.fst
  have h2 : Computable fun a : ℕ × ℕ × ℕ => a.2.1 := Computable.fst.comp Computable.snd
  have h3 : Computable fun a : ℕ × ℕ × ℕ => a.2.2 := Computable.snd.comp Computable.snd
  refine ⟨w693146 w010438 h1 h2 h3, ?_⟩
  have hd : Computable fun a : ℕ × ℕ => a.1 := Computable.fst
  have ht : Computable fun a : ℕ × ℕ => a.2 := Computable.snd
  have hN : Computable fun a : ℕ × ℕ => w591814 a.1 a.2 :=
    w947723 (w040872 (w040872 (w004186 12) (w947723 (w553206.to_comp.comp hd) (w004186 1)))
      (v100079 (w947723 ht (w004186 1)) (w004186 2))) (w004186 2)
  have hT : Computable fun a : ℕ × ℕ => w149115 a.2 := w947723 (w040872 (w004186 12) ht) (w004186 11)
  exact w040872 (w947723 hd (w004186 4)) (w947723 (w693146 w010438 hN hd hT)
    (w040872 (w040872 (w004186 8) (w947723 hd (w004186 2))) (w947723 ht (w004186 1))))

end w403962.w926509

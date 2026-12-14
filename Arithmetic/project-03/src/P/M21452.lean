module
public import P.M82179
import Mathlib.Computability.RE
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace w439130.v447140.v804606

open Encodable

section Integers

variable {α : Type} [Primcodable α]

private theorem w188443 (m : ℕ) : encode (Int.ofNat m) = 2 * m := rfl

private theorem w642455 (m : ℕ) : encode (Int.negSucc m) = 2 * m + 1 := rfl

private theorem w900404 (z : ℤ) :
    z.toNat = if encode z % 2 = 0 then encode z / 2 else 0 := by
  rcases z with m | m
  · show m = if 2 * m % 2 = 0 then 2 * m / 2 else 0
    split_ifs <;> omega
  · show 0 = if (2 * m + 1) % 2 = 0 then (2 * m + 1) / 2 else 0
    split_ifs <;> omega

private theorem w258589 (z : ℤ) : z.natAbs = (encode z + 1) / 2 := by
  rcases z with m | m
  · show m = (2 * m + 1) / 2
    omega
  · show m + 1 = (2 * m + 1 + 1) / 2
    omega

private theorem w656113 (a b : ℕ) :
    encode ((a : ℤ) - b) = if b ≤ a then 2 * (a - b) else 2 * (b - a) - 1 := by
  split_ifs with h
  · have e : (a : ℤ) - b = Int.ofNat (a - b) := by rw [Int.ofNat_eq_natCast]; omega
    rw [e, w188443]
  · have e : (a : ℤ) - b = Int.negSucc (b - a - 1) := by rw [Int.negSucc_eq]; omega
    rw [e, w642455]
    omega

private theorem w662965 {f : α → ℤ} (hf : Primrec f) : Primrec fun a => (f a).toNat :=
  ((Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)) (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)).comp (Primrec.encode.comp hf)).of_eq fun a =>
    (w900404 (f a)).symm

private theorem w588433 {f : α → ℤ} (hf : Primrec f) : Primrec fun a => (f a).natAbs :=
  ((Primrec.nat_div.comp (Primrec.succ.comp Primrec.id) (Primrec.const 2)).comp
      (Primrec.encode.comp hf)).of_eq fun a => (w258589 (f a)).symm

private theorem w300392 {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a : ℤ) - g a :=
  Primrec.encode_iff.1 ((Primrec.ite (Primrec.nat_le.comp hg hf)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hf hg))
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hg hf))
      (Primrec.const 1))).of_eq fun _ => (w656113 _ _).symm)

private theorem w587407 (z : ℤ) : z = (z.toNat : ℤ) - ((z.natAbs - z.toNat : ℕ) : ℤ) := by
  omega

private theorem w051496 {f : α → ℕ} (hf : Primrec f) : Primrec fun a => (f a : ℤ) :=
  (w300392 hf (Primrec.const 0)).of_eq fun a => by simp

private theorem w749711 {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a + g a := by
  refine (w300392
    (Primrec.nat_add.comp (w662965 hf) (w662965 hg))
    (Primrec.nat_add.comp (Primrec.nat_sub.comp (w588433 hf) (w662965 hf))
      (Primrec.nat_sub.comp (w588433 hg) (w662965 hg)))).of_eq fun a => ?_
  conv_rhs => rw [w587407 (f a), w587407 (g a)]
  push_cast
  ring

private theorem w204281 {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a * g a := by
  have hpf := w662965 hf
  have hpg := w662965 hg
  have w581550 := Primrec.nat_sub.comp (w588433 hf) hpf
  have hng := Primrec.nat_sub.comp (w588433 hg) hpg
  refine (w300392
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hpf hpg) (Primrec.nat_mul.comp w581550 hng))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hpf hng) (Primrec.nat_mul.comp w581550 hpg))).of_eq
    fun a => ?_
  conv_rhs => rw [w587407 (f a), w587407 (g a)]
  push_cast
  ring

end Integers

section Search

variable {α : Type} [Primcodable α]

private theorem w216281 {M : Type} [AddCommMonoid M] [Primcodable M]
    (w081924 : Primrec fun p : M × M => p.1 + p.2) :
    ∀ {n : ℕ} {f : α → Fin n → M}, (∀ i, Primrec fun a => f a i) → Primrec fun a => ∑ i, f a i
  | 0, f, _ => by simpa using (Primrec.const (0 : M) : Primrec fun _ : α => (0 : M))
  | n + 1, f, hf => by
    simp only [Fin.sum_univ_succ]
    exact w081924.comp ((hf 0).pair (w216281 w081924 fun i => hf i.succ))

private theorem w334749 :
    ∀ {n : ℕ} {P : α → Fin n → Prop}, (∀ i, PrimrecPred fun a => P a i) →
      PrimrecPred fun a => ∀ i, P a i
  | 0, P, _ => (Primrec.primrecPred (p := fun _ : α => True) (by simpa using
      (Primrec.const true : Primrec fun _ : α => true))).of_eq fun a => by simp
  | n + 1, P, hP => ((hP 0).and (w334749 fun i => hP i.succ)).of_eq fun _ =>
      Fin.forall_fin_succ.symm

private theorem w939671 {σ : Type} [Primcodable σ] {n : ℕ} {f : α → Fin n → σ}
    (hf : Primrec f) (i : Fin n) : Primrec fun a => f a i :=
  Primrec.fin_app.comp hf (Primrec.const i)

private theorem w279691 : PrimrecPred Nat.Prime := by
  have h : PrimrecRel fun m p : ℕ => ¬ p % m = 0 ∨ m = 1 :=
    ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)).not).or
      (Primrec.eq.comp Primrec.fst (Primrec.const 1))
  refine ((Primrec.nat_le.comp (Primrec.const 2) Primrec.id).and
    (h.forall_lt.comp Primrec.id Primrec.id)).of_eq fun p => ?_
  rw [Nat.prime_def_lt]
  exact and_congr_right fun _ => forall₂_congr fun m _ => by
    rw [Nat.dvd_iff_mod_eq_zero, imp_iff_not_or]
    exact Iff.rfl

private abbrev w792264 (s L D : ℕ) :=
  (Fin s → ℕ) × (Fin L → Fin s → ℤ) × (Fin L → Fin D → ℤ) × (Fin L → ℤ)

variable {s L D : ℕ}

private def w078205 (x : w792264 s L D) : ℕ :=
  ∑ i, x.1 i + ∑ r, ∑ i, (x.2.1 r i).natAbs + ∑ r, ∑ d, (x.2.2.1 r d).natAbs +
    ∑ r, (x.2.2.2 r).natAbs

private def w837871 (N k : ℕ) : Fin s → ℕ := fun i => k / (N + 1) ^ (i : ℕ) % (N + 1)

private def w046083 (N k : ℕ) : Fin D → ℤ :=
  fun d => ((k / (2 * N + 1) ^ (d : ℕ) % (2 * N + 1) : ℕ) : ℤ) - N

private def w134013 (y : w792264 s L D × ℕ) : Prop :=
  (∀ i, (y.1.1 i).Prime) ∧ ∃ k ∈ List.range ((y.2 + 1) ^ s),
    ∃ k' ∈ List.range ((2 * y.2 + 1) ^ D),
      w714771 y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 (w837871 y.2 k) (w046083 y.2 k')

private theorem w380581 : Primrec (w078205 (s := s) (L := L) (D := D)) := by
  have hn : Primrec fun p : ℕ × ℕ => p.1 + p.2 := Primrec.nat_add
  have h1 : Primrec fun x : w792264 s L D => x.1 := Primrec.fst
  have h2 : Primrec fun x : w792264 s L D => x.2.1 := Primrec.fst.comp Primrec.snd
  have h3 : Primrec fun x : w792264 s L D => x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have h4 : Primrec fun x : w792264 s L D => x.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (w216281 hn fun i => w939671 h1 i)
    (w216281 hn fun r => w216281 hn fun i =>
      w588433 (w939671 (w939671 h2 r) i)))
    (w216281 hn fun r => w216281 hn fun d =>
      w588433 (w939671 (w939671 h3 r) d)))
    (w216281 hn fun r => w588433 (w939671 h4 r))

private theorem w931642 :
    PrimrecRel fun (k' : ℕ) (y : (w792264 s L D × ℕ) × ℕ) =>
      w714771 y.1.1.1 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2 (w837871 y.1.2 y.2)
        (w046083 y.1.2 k') := by
  have hz : Primrec fun p : ℤ × ℤ => p.1 + p.2 := w749711 Primrec.fst Primrec.snd
  have hx : Primrec fun p : ℕ × ((w792264 s L D × ℕ) × ℕ) => p.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hN : Primrec fun p : ℕ × ((w792264 s L D × ℕ) × ℕ) => p.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hk : Primrec fun p : ℕ × ((w792264 s L D × ℕ) × ℕ) => p.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hq : Primrec fun p : ℕ × ((w792264 s L D × ℕ) × ℕ) => p.2.1.1.1 :=
    Primrec.fst.comp hx
  have hC : Primrec fun p : ℕ × ((w792264 s L D × ℕ) × ℕ) => p.2.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp hx)
  have hC' : Primrec fun p : ℕ × ((w792264 s L D × ℕ) × ℕ) => p.2.1.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hx))
  have hb : Primrec fun p : ℕ × ((w792264 s L D × ℕ) × ℕ) => p.2.1.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hx))
  have w462571 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hbase : Primrec fun p : ℕ × ((w792264 s L D × ℕ) × ℕ) => p.2.1.2 + 1 :=
    Primrec.nat_add.comp hN (Primrec.const 1)
  have w083895 : Primrec fun p : ℕ × ((w792264 s L D × ℕ) × ℕ) => 2 * p.2.1.2 + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hN) (Primrec.const 1)
  have he : ∀ i : Fin s, Primrec fun p : ℕ × ((w792264 s L D × ℕ) × ℕ) =>
      w837871 (s := s) p.2.1.2 p.2.2 i := fun i =>
    Primrec.nat_mod.comp (Primrec.nat_div.comp hk (w462571.comp hbase (Primrec.const (i : ℕ))))
      hbase
  have hw : ∀ d : Fin D, Primrec fun p : ℕ × ((w792264 s L D × ℕ) × ℕ) =>
      w046083 (D := D) p.2.1.2 p.1 d := fun d =>
    w300392 (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
      (w462571.comp w083895 (Primrec.const (d : ℕ)))) w083895) hN
  have ht : ∀ (r : Fin L) (i : Fin s), Primrec fun p : ℕ × ((w792264 s L D × ℕ) × ℕ) =>
      p.2.1.1.2.1 r i * (p.2.1.1.1 i : ℤ) ^ w837871 (s := s) p.2.1.2 p.2.2 i := fun r i =>
    (w204281 (w939671 (w939671 hC r) i)
      (w051496 (w462571.comp (w939671 hq i) (he i)))).of_eq fun _ => by
        rw [Nat.cast_pow]
  have ht' : ∀ (r : Fin L) (d : Fin D), Primrec fun p : ℕ × ((w792264 s L D × ℕ) × ℕ) =>
      p.2.1.1.2.2.1 r d * w046083 (D := D) p.2.1.2 p.1 d := fun r d =>
    w204281 (w939671 (w939671 hC' r) d) (hw d)
  have w908846 : ∀ r : Fin L, PrimrecPred fun p : ℕ × ((w792264 s L D × ℕ) × ℕ) =>
      ∑ i, p.2.1.1.2.1 r i * (p.2.1.1.1 i : ℤ) ^ w837871 (s := s) p.2.1.2 p.2.2 i +
        ∑ d, p.2.1.1.2.2.1 r d * w046083 (D := D) p.2.1.2 p.1 d = p.2.1.1.2.2.2 r := fun r =>
    Primrec.eq.comp (w749711 (w216281 hz (ht r)) (w216281 hz (ht' r)))
      (w939671 hb r)
  exact (w334749 w908846).of_eq fun _ => Iff.rfl

private theorem w772254 :
    PrimrecPred (w134013 (s := s) (L := L) (D := D)) := by
  have w462571 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h1 : PrimrecPred fun y : (w792264 s L D × ℕ) × ℕ =>
      ∃ k' ∈ List.range ((2 * y.1.2 + 1) ^ D),
        w714771 y.1.1.1 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2 (w837871 y.1.2 y.2)
          (w046083 y.1.2 k') :=
    w931642.exists_mem_list.comp (Primrec.list_range.comp (w462571.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.snd.comp Primrec.fst)) (Primrec.const 1)) (Primrec.const D))) Primrec.id
  have h2 : PrimrecRel fun (k : ℕ) (y : w792264 s L D × ℕ) =>
      ∃ k' ∈ List.range ((2 * y.2 + 1) ^ D),
        w714771 y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 (w837871 y.2 k) (w046083 y.2 k') :=
    h1.comp (Primrec.snd.pair Primrec.fst)
  have h3 := h2.exists_mem_list.comp (Primrec.list_range.comp (w462571.comp
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) (Primrec.const s))) Primrec.id
  have h4 : PrimrecPred fun y : w792264 s L D × ℕ => ∀ i, (y.1.1 i).Prime :=
    w334749 fun i =>
      w279691.comp (w939671 (Primrec.fst.comp Primrec.fst) i)
  exact (h4.and h3).of_eq fun _ => Iff.rfl


private theorem w354823 (x : w792264 s L D) :
    (∀ i, x.1 i ≤ w078205 x) ∧ (∀ r i, |x.2.1 r i| ≤ w078205 x) ∧
      (∀ r d, |x.2.2.1 r d| ≤ w078205 x) ∧ ∀ r, |x.2.2.2 r| ≤ w078205 x := by
  have h1 : ∀ i, x.1 i ≤ ∑ i, x.1 i := fun i =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : ∀ r i, (x.2.1 r i).natAbs ≤ ∑ r, ∑ i, (x.2.1 r i).natAbs := fun r i =>
    (Finset.single_le_sum (f := fun i => (x.2.1 r i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun r => ∑ i, (x.2.1 r i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
  have h3 : ∀ r d, (x.2.2.1 r d).natAbs ≤ ∑ r, ∑ d, (x.2.2.1 r d).natAbs := fun r d =>
    (Finset.single_le_sum (f := fun d => (x.2.2.1 r d).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ d)).trans (Finset.single_le_sum (f := fun r => ∑ d, (x.2.2.1 r d).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
  have h4 : ∀ r, (x.2.2.2 r).natAbs ≤ ∑ r, (x.2.2.2 r).natAbs := fun r =>
    Finset.single_le_sum (f := fun r => (x.2.2.2 r).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ r)
  unfold w078205
  refine ⟨fun i => ?_, fun r i => ?_, fun r d => ?_, fun r => ?_⟩
  · have := h1 i
    omega
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast (h2 r i).trans (by omega)
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast (h3 r d).trans (by omega)
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast (h4 r).trans (by omega)

private theorem w468161 {B : ℕ → ℕ → ℕ → ℕ → ℕ} (hB : w904656 B)
    (x : w792264 s L D) :
    w134013 (x, B s L D (w078205 x)) ↔ (∀ i, (x.1 i).Prime) ∧
      ∃ (n : Fin s → ℕ) (z : Fin D → ℤ), w714771 x.1 x.2.1 x.2.2.1 x.2.2.2 n z := by
  refine and_congr_right fun hq => ⟨?_, ?_⟩
  · rintro ⟨k, -, k', -, h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨n, z, h⟩
    obtain ⟨hs1, w344415, w874173, w122819⟩ := w354823 x
    obtain ⟨n', z', h', hn', hz'⟩ := hB s L D (w078205 x) x.1 x.2.1 x.2.2.1 x.2.2.2 hq hs1 w344415
      w874173 w122819 n z h
    set N := B s L D (w078205 x)
    let f : Fin s → Fin (N + 1) := fun i => ⟨n' i, Nat.lt_succ_of_le (hn' i)⟩
    let g : Fin D → Fin (2 * N + 1) := fun d => ⟨(z' d + N).toNat, by
      have := abs_le.1 (hz' d)
      omega⟩
    refine ⟨finFunctionFinEquiv f, List.mem_range.2 (finFunctionFinEquiv f).isLt,
      finFunctionFinEquiv g, List.mem_range.2 (finFunctionFinEquiv g).isLt, ?_⟩
    have e1 : w837871 N (finFunctionFinEquiv f) = n' := funext fun i => by
      rw [w837871, ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]
    have e2 : w046083 N (finFunctionFinEquiv g) = z' := funext fun d => by
      rw [w046083, ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]
      have := abs_le.1 (hz' d)
      show (((z' d + N).toNat : ℕ) : ℤ) - N = z' d
      omega
    rw [e1, e2]
    exact h'

theorem w386431 : w433304 := by
  intro B hB w740289 s L D
  have hN : Computable fun x : w792264 s L D => B (s, L, D, w078205 x) :=
    hB.comp ((Computable.const s).pair ((Computable.const L).pair
      ((Computable.const D).pair w380581.to_comp)))
  have hcomp : ComputablePred fun x : w792264 s L D =>
      w134013 (x, B (s, L, D, w078205 x)) := by
    obtain ⟨inst, w554030⟩ := w772254 (s := s) (L := L) (D := D)
    exact ⟨fun x => inst _, w554030.to_comp.comp (Computable.id.pair hN)⟩
  exact hcomp.of_eq fun x => w468161 (B := fun s L D H => B (s, L, D, H)) w740289 x

end Search

end w439130.v447140.v804606

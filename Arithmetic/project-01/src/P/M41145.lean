import Mathlib

namespace w823596.w682678

open Encodable

variable {α : Type*} [Primcodable α]

theorem v515118 (n : ℕ) : encode (n : ℤ) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = _
  simp only [Equiv.intEquivNat, Equiv.intEquivNatSumNat, Equiv.trans_apply,
    Equiv.natSumNatEquivNat_apply, Equiv.coe_fn_mk, Sum.elim_inl]

theorem w891227 (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = _
  simp [Equiv.intEquivNat, Equiv.intEquivNatSumNat]

theorem natCast : Primrec (fun n : ℕ => (n : ℤ)) :=
  Primrec.encode_iff.1 (Primrec.nat_double.of_eq fun n => (v515118 n).symm)

theorem v959409 : Primrec Int.negSucc :=
  Primrec.encode_iff.1 (Primrec.nat_double_succ.of_eq fun n => (w891227 n).symm)

theorem v585129 : Primrec (fun z : ℤ => z.toNat) := by
  have h : Primrec (fun e : ℕ => if e % 2 = 0 then e / 2 else 0) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)) (Primrec.nat_div.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
  refine (h.comp Primrec.encode).of_eq fun z => ?_
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast, v515118]; split_ifs <;> omega
  | negSucc n => rw [w891227]; split_ifs <;> omega

theorem neg' : Primrec (fun z : ℤ => (-z).toNat) := by
  have h : Primrec (fun e : ℕ => if e % 2 = 0 then 0 else e / 2 + 1) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)) (Primrec.const 0)
      (Primrec.succ.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))
  refine (h.comp Primrec.encode).of_eq fun z => ?_
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast, v515118]; split_ifs <;> omega
  | negSucc n => rw [w891227]; split_ifs <;> omega

theorem w360941 {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a : ℤ) - (g a : ℤ)) := by
  have h : Primrec (fun a => if g a ≤ f a then ((f a - g a : ℕ) : ℤ)
      else Int.negSucc (g a - f a - 1)) :=
    Primrec.ite (Primrec.nat_le.comp hg hf) (natCast.comp (Primrec.nat_sub.comp hf hg))
      (v959409.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hg hf) (Primrec.const 1)))
  refine h.of_eq fun a => ?_
  split_ifs <;> omega

theorem add {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => f a + g a) :=
  (w360941 (Primrec.nat_add.comp (v585129.comp hf) (v585129.comp hg))
    (Primrec.nat_add.comp (neg'.comp hf) (neg'.comp hg))).of_eq fun a => by
      push_cast; omega

theorem v480196 {f : α → ℤ} (hf : Primrec f) : Primrec (fun a => - f a) :=
  (w360941 (neg'.comp hf) (v585129.comp hf)).of_eq fun a => by omega

theorem v121055 {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => f a - g a) :=
  (add hf (v480196 hg)).of_eq fun a => by ring

theorem v813651 {f : α → ℤ} (hf : Primrec f) : Primrec (fun a => (f a).natAbs) :=
  (Primrec.nat_add.comp (v585129.comp hf) (neg'.comp hf)).of_eq fun a => by omega

theorem mul {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => f a * g a) :=
  (w360941
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (v585129.comp hf) (v585129.comp hg))
      (Primrec.nat_mul.comp (neg'.comp hf) (neg'.comp hg)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (v585129.comp hf) (neg'.comp hg))
      (Primrec.nat_mul.comp (neg'.comp hf) (v585129.comp hg)))).of_eq fun a => by
      push_cast
      have h1 := Int.toNat_sub_toNat_neg (f a)
      have h2 := Int.toNat_sub_toNat_neg (g a)
      generalize ((f a).toNat : ℤ) = p at *
      generalize ((g a).toNat : ℤ) = q at *
      generalize ((-f a).toNat : ℤ) = r at *
      generalize ((-g a).toNat : ℤ) = s at *
      rw [← h1, ← h2]; ring

theorem pow {f : α → ℤ} {g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a ^ g a) := by
  have h := Primrec.nat_rec' (h := fun a (p : ℕ × ℤ) => p.2 * f a) hg (Primrec.const (1 : ℤ))
    (Primrec₂.mk (mul (Primrec.snd.comp Primrec.snd) (hf.comp Primrec.fst)))
  refine h.of_eq fun a => ?_
  induction g a with
  | zero => simp
  | succ n ih => simp only [pow_succ, ← ih]

theorem w289770 {f : α → ℕ} {g : α → ℕ → ℤ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => ∑ i ∈ Finset.range (f a), g a i) := by
  have h := Primrec.nat_rec' (h := fun a (p : ℕ × ℤ) => p.2 + g a p.1) hf (Primrec.const (0 : ℤ))
    (Primrec₂.mk (add (Primrec.snd.comp Primrec.snd)
      (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))))
  refine h.of_eq fun a => ?_
  induction f a with
  | zero => simp
  | succ n ih => simp only [Finset.sum_range_succ, ← ih]

theorem w821752 {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => Nat.gcd (f a) (g a)) := by
  have h := Primrec.nat_findGreatest (f := fun a => f a + g a)
    (p := fun a d => f a % d = 0 ∧ g a % d = 0) (Primrec.nat_add.comp hf hg)
    (PrimrecPred.and
      (Primrec.eq.comp (Primrec.nat_mod.comp (hf.comp Primrec.fst) Primrec.snd) (Primrec.const 0))
      (Primrec.eq.comp (Primrec.nat_mod.comp (hg.comp Primrec.fst) Primrec.snd) (Primrec.const 0)))
  refine h.of_eq fun a => ?_
  generalize f a = m
  generalize g a = n
  rcases Nat.eq_zero_or_pos (m + n) with h0 | h0
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    simp
  have hp : 0 < Nat.gcd m n := Nat.gcd_pos_iff.2 (by omega)
  rw [Nat.findGreatest_eq_iff]
  refine ⟨Nat.le_of_dvd h0 (dvd_add (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n)), fun _ =>
    ⟨Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left m n),
      Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right m n)⟩, ?_⟩
  rintro d hd - ⟨h1, h2⟩
  exact absurd (Nat.le_of_dvd hp
    (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2))) (by omega)

theorem v510439 {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => GCDMonoid.gcd (f a) (g a)) :=
  (natCast.comp (w821752 (v813651 hf) (v813651 hg))).of_eq fun a => by
    rw [← Int.coe_gcd]; rfl

def w399788 (b : ℕ) : List ℤ := (List.range (2 * b + 1)).map fun n : ℕ => (n : ℤ) - (b : ℤ)

theorem w267813 {b : ℕ} {z : ℤ} : z ∈ w399788 b ↔ z.natAbs ≤ b := by
  simp only [w399788, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨n, h, rfl⟩; omega
  · intro h; exact ⟨(z + b).toNat, by omega, by omega⟩

theorem w576539 : Primrec w399788 :=
  Primrec.list_map (Primrec.list_range.comp Primrec.nat_double_succ)
    (Primrec₂.mk (w360941 Primrec.snd Primrec.fst))

theorem v987712 {β : Type*} [Primcodable β] {n : ℕ} {f : α → Fin n → β} (hf : Primrec f) (j : Fin n) :
    Primrec fun a => f a j :=
  Primrec.fin_app.comp hf (Primrec.const j)

theorem v189870 {β : Type*} [Primcodable β] {n : ℕ} {f : α → β} {g : α → Fin n → β}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (Fin.cons (f a) (g a) : Fin (n + 1) → β) := by
  refine Primrec.fin_curry.2 (Primrec₂.swap (f := fun (j : Fin (n + 1)) a =>
    (Fin.cons (f a) (g a) : Fin (n + 1) → β) j) (Primrec.fin_curry₁.2 fun j => ?_))
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa using hf
  · simpa using v987712 hg i

theorem w220709 (n : ℕ) : ∃ C : ℕ → List (Fin n → ℤ), Primrec C ∧
    ∀ b x, x ∈ C b ↔ ∀ j, (x j).natAbs ≤ b := by
  induction n with
  | zero => exact ⟨fun _ => [default], Primrec.const _, fun b x => by simp [Subsingleton.elim x default]⟩
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨fun b => (w399788 b).flatMap fun z => (C b).map fun y => Fin.cons z y, ?_, ?_⟩
    · exact Primrec.list_flatMap w576539 (Primrec₂.mk
        (Primrec.list_map (hC.comp Primrec.fst)
          (Primrec₂.mk (v189870 (Primrec.snd.comp Primrec.fst) Primrec.snd))))
    · intro b x
      simp only [List.mem_flatMap, List.mem_map, w267813, h, Fin.forall_fin_succ]
      constructor
      · rintro ⟨z, hz, y, hy, rfl⟩
        exact ⟨by simpa using hz, by simpa using hy⟩
      · rintro ⟨h0, h1⟩
        exact ⟨x 0, h0, Fin.tail x, h1, Fin.cons_self_tail x⟩

end w823596.w682678

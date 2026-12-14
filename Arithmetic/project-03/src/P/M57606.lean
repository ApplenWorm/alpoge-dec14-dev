module
public import Mathlib

@[expose] public section

namespace w439130.w611278.w557926.v785893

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

theorem v200066 : Primrec (fun z : ℤ => z.toNat) := by
  have h : Primrec (fun e : ℕ => if e % 2 = 0 then e / 2 else 0) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)) (Primrec.nat_div.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
  refine (h.comp Primrec.encode).of_eq fun z => ?_
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast, v515118]; split_ifs <;> omega
  | negSucc n => rw [w891227]; split_ifs <;> omega

theorem w627113 : Primrec (fun z : ℤ => (-z).toNat) := by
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
  (w360941 (Primrec.nat_add.comp (v200066.comp hf) (v200066.comp hg))
    (Primrec.nat_add.comp (w627113.comp hf) (w627113.comp hg))).of_eq fun a => by
      push_cast; omega

theorem v480196 {f : α → ℤ} (hf : Primrec f) : Primrec (fun a => - f a) :=
  (w360941 (w627113.comp hf) (v200066.comp hf)).of_eq fun a => by omega

theorem v813651 {f : α → ℤ} (hf : Primrec f) : Primrec (fun a => (f a).natAbs) :=
  (Primrec.nat_add.comp (v200066.comp hf) (w627113.comp hf)).of_eq fun a => by omega

theorem mul {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => f a * g a) :=
  (w360941
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (v200066.comp hf) (v200066.comp hg))
      (Primrec.nat_mul.comp (w627113.comp hf) (w627113.comp hg)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (v200066.comp hf) (w627113.comp hg))
      (Primrec.nat_mul.comp (w627113.comp hf) (v200066.comp hg)))).of_eq fun a => by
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

end w439130.w611278.w557926.v785893

namespace w439130.w611278.w557926

attribute [fun_prop] Computable

variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

@[fun_prop] theorem id' : Computable fun a : α => a := Computable.id

@[fun_prop] theorem const (s : σ) : Computable fun _ : α => s := Computable.const s

@[fun_prop] theorem comp {f : β → σ} {g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f (g a) := hf.comp hg

@[fun_prop] theorem v908891 {f : α → β} {g : α → γ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => (f a, g a) := hf.pair hg

@[fun_prop] theorem v206528 {f : α → β × γ} (hf : Computable f) : Computable fun a => (f a).1 :=
  Computable.fst.comp hf

@[fun_prop] theorem snd {f : α → β × γ} (hf : Computable f) : Computable fun a => (f a).2 :=
  Computable.snd.comp hf

theorem comp₂ {f : β → γ → σ} (h : Primrec₂ f) {g : α → β} {k : α → γ} (hg : Computable g)
    (hk : Computable k) : Computable fun a => f (g a) (k a) := h.to_comp.comp hg hk

section Nat
variable {f g : α → ℕ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem v639272 : Computable fun a => (f a).succ := Computable.succ.comp hf
@[fun_prop] theorem v377363 : Computable fun a => List.range (f a) :=
  Primrec.list_range.to_comp.comp hf
@[fun_prop] theorem natCast : Computable fun a => (f a : ℤ) := v785893.natCast.to_comp.comp hf

include hg
@[fun_prop] theorem add : Computable fun a => f a + g a := comp₂ Primrec.nat_add hf hg
@[fun_prop] theorem v121055 : Computable fun a => f a - g a := comp₂ Primrec.nat_sub hf hg
@[fun_prop] theorem mul : Computable fun a => f a * g a := comp₂ Primrec.nat_mul hf hg
@[fun_prop] theorem v144078 : Computable fun a => f a % g a := comp₂ Primrec.nat_mod hf hg
@[fun_prop] theorem max : Computable fun a => max (f a) (g a) := comp₂ Primrec.nat_max hf hg
@[fun_prop] theorem min : Computable fun a => min (f a) (g a) := comp₂ Primrec.nat_min hf hg

end Nat

section Int
variable {f g : α → ℤ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem w360408 : Computable fun a => -f a := (v785893.v480196 Primrec.id).to_comp.comp hf
@[fun_prop] theorem v813651 : Computable fun a => (f a).natAbs :=
  (v785893.v813651 Primrec.id).to_comp.comp hf
@[fun_prop] theorem w785158 {n : α → ℕ} (hn : Computable n) : Computable fun a => f a ^ n a :=
  (v785893.pow Primrec.fst Primrec.snd).to_comp.comp (hf.pair hn)

include hg
@[fun_prop] theorem w111500 : Computable fun a => f a + g a :=
  (v785893.add Primrec.fst Primrec.snd).to_comp.comp (hf.pair hg)
@[fun_prop] theorem w516744 : Computable fun a => f a * g a :=
  (v785893.mul Primrec.fst Primrec.snd).to_comp.comp (hf.pair hg)

end Int

@[fun_prop] theorem v966035 {c : α → Bool} {f g : α → σ} (hc : Computable c) (hf : Computable f)
    (hg : Computable g) : Computable fun a => cond (c a) (f a) (g a) := hc.cond hf hg

theorem v947633 {c : α → Prop} [DecidablePred c] {f g : α → σ} (hc : ComputablePred c)
    (hf : Computable f) (hg : Computable g) : Computable fun a => if c a then f a else g a := by
  simpa [Bool.cond_decide] using hc.decide.cond hf hg

@[fun_prop] theorem iterate {h : α → σ → σ} {n : α → ℕ} {g : α → σ}
    (hh : Computable fun x : α × σ => h x.1 x.2) (hn : Computable n) (hg : Computable g) :
    Computable fun a => (h a)^[n a] (g a) :=
  (Computable.nat_rec hn hg (h := fun a x => h a x.2)
    (hh.comp (Computable.fst.pair (snd Computable.snd)))).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ← ih]

section List
variable {f g : α → List β} (hf : Computable f)
include hf

@[fun_prop] theorem v189870 {x : α → β} (hx : Computable x) : Computable fun a => x a :: f a :=
  Computable.list_cons.comp hx hf
@[fun_prop] theorem v508423 (hg : Computable g) : Computable fun a => f a ++ g a :=
  Computable.list_append.comp hf hg
@[fun_prop] theorem v563674 : Computable fun a => (f a).length := Computable.list_length.comp hf
@[fun_prop] theorem v699857 : Computable fun a => (f a).reverse :=
  Computable.list_reverse.comp hf

@[fun_prop] theorem v456483 {n : α → ℕ} {d : α → β} (hn : Computable n) (hd : Computable d) :
    Computable fun a => (f a).getD (n a) (d a) :=
  (Computable.option_getD (Computable.list_getElem?.comp hf hn) hd).of_eq fun a => by simp

@[fun_prop] theorem foldl {h : α → σ → β → σ} {s : α → σ}
    (hh : Computable fun x : α × σ × β => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldl (h a) (s a) := by
  have h1 : Computable₂ fun (a : α) (x : ℕ × σ) =>
      (Option.casesOn (f a)[x.1]? x.2 (h a x.2) : σ) :=
    Computable.option_casesOn (o := fun y : α × ℕ × σ => (f y.1)[y.2.1]?)
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (v206528 Computable.snd))
      (snd Computable.snd)
      (hh.comp ((v206528 Computable.fst).pair ((snd (snd Computable.fst)).pair Computable.snd)))
  refine (Computable.nat_rec (v563674 hf) hs h1).of_eq fun a => ?_
  suffices ∀ n, Nat.rec (motive := fun _ => σ) (s a)
      (fun y IH => (Option.casesOn (f a)[y]? IH (h a IH) : σ)) n =
      ((f a).take n).foldl (h a) (s a) by simpa using this (f a).length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append, ← ih]
    cases h2 : (f a)[n]? <;> simp [h2]

@[fun_prop] theorem foldr {h : α → β → σ → σ} {s : α → σ}
    (hh : Computable fun x : α × β × σ => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldr (h a) (s a) :=
  (foldl (v699857 hf) (h := fun a x y => h a y x)
    (hh.comp (Computable.fst.pair ((snd Computable.snd).pair (v206528 Computable.snd)))) hs).of_eq
    fun a => by simp [List.foldl_reverse]

@[fun_prop] theorem map {h : α → β → σ} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).map (h a) :=
  (foldr hf (h := fun a b l => h a b :: l) (s := fun _ => [])
    (v189870 (snd Computable.snd) (hh.comp (Computable.fst.pair (v206528 Computable.snd))))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] theorem v622743 {h : α → β → List σ} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).flatMap (h a) :=
  (foldr hf (h := fun a b l => h a b ++ l) (s := fun _ => [])
    (v508423 (hh.comp (Computable.fst.pair (v206528 Computable.snd))) (snd Computable.snd))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] theorem v753035 {h : α → β → Bool} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).filter (h a) :=
  (foldr hf (h := fun a b l => bif h a b then b :: l else l) (s := fun _ => [])
    (v966035 (hh.comp (Computable.fst.pair (v206528 Computable.snd)))
      (v189870 (snd Computable.snd) (v206528 Computable.snd)) (snd Computable.snd))
    (Computable.const _)).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons b l ih => cases h2 : h a b <;> simp [h2, ← ih]

end List

@[fun_prop] theorem w980339 {f : α → List ℕ} (hf : Computable f) :
    Computable fun a => (f a).sum :=
  (foldr hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

@[fun_prop] theorem w911550 {f : α → List ℤ} (hf : Computable f) :
    Computable fun a => (f a).sum :=
  (foldr hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

@[fun_prop] theorem v104630 {n : α → ℕ} {x : α → β} (hn : Computable n) (hx : Computable x) :
    Computable fun a => List.replicate (n a) (x a) :=
  (map (v377363 hn) (h := fun a _ => x a) (by fun_prop)).of_eq fun a => by simp

section Pred
variable {p q : α → Prop}

theorem w536098 {p : β → Prop} (hp : ComputablePred p) {g : α → β} (hg : Computable g) :
    ComputablePred fun a => p (g a) := by
  classical
  exact (hp.decide.comp hg).computablePred

theorem w912576 (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a => p a ∧ q a := by
  classical
  exact Computable.computablePred ((comp₂ Primrec.and hp.decide hq.decide).of_eq fun a => by simp)

theorem w639121 (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a => p a ∨ q a :=
  (w912576 hp.not hq.not).not.of_eq fun _ => by tauto

theorem w432057 {f g : α → β} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a = g a :=
  w536098 (PrimrecPred.computablePred (Primrec.eq (α := β))) (hf.pair hg)

theorem w487574 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a ≤ g a :=
  w536098 (PrimrecPred.computablePred Primrec.nat_le) (hf.pair hg)

theorem w919419 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a < g a := w487574 (v639272 hf) hg

theorem w754871 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a ∣ g a :=
  (w432057 (v144078 hg hf) (const 0)).of_eq fun _ => (Nat.dvd_iff_mod_eq_zero ..).symm

theorem w409585 {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2)
    {l : α → List β} (hl : Computable l) : ComputablePred fun a => ∀ b ∈ l a, r a b := by
  classical
  exact (w432057 (v753035 hl (h := fun a b => decide (r a b)) hr.decide) hl).of_eq fun a => by simp

theorem w288997 {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2)
    {l : α → List β} (hl : Computable l) : ComputablePred fun a => ∃ b ∈ l a, r a b :=
  (w409585 (r := fun a b => ¬ r a b) hr.not hl).not.of_eq fun _ => by simp

end Pred

section w154300

open Nat.Partrec

variable {A B : Type} [Primcodable A] [Primcodable B]

theorem w502051 {p : A → Prop} (hp : REPred p) :
    ∃ q : A × ℕ → Prop, ComputablePred q ∧ (∀ a n n', n ≤ n' → q (a, n) → q (a, n')) ∧
      ∀ a, p a ↔ ∃ n, q (a, n) := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 hp
  have hd : ∀ a, (c.eval (Encodable.encode a)).Dom ↔ p a := by
    intro a
    rw [hc]
    simp [Part.dom_iff_mem, Part.mem_assert_iff]
  refine ⟨fun x => (Code.evaln x.2 c (Encodable.encode x.1)).isSome = true, ?_, ?_, ?_⟩
  · exact ComputablePred.computable_iff.2 ⟨_, Primrec.to_comp (Primrec.option_isSome.comp
      (Code.primrec_evaln.comp ((Primrec.snd.pair (Primrec.const c)).pair
        (Primrec.encode.comp Primrec.fst)))), rfl⟩
  · intro a n n' h h'
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h'
    exact Option.isSome_iff_exists.2 ⟨y, Code.evaln_mono h hy⟩
  · intro a
    rw [← hd, Part.dom_iff_mem]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨t, ht⟩ := Code.evaln_complete.1 hy
      exact ⟨t, Option.isSome_iff_exists.2 ⟨y, ht⟩⟩
    · rintro ⟨t, ht⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ht
      exact ⟨y, Code.evaln_sound hy⟩

theorem w934944 {q : A × ℕ → Prop} (hq : ComputablePred q) : REPred fun a => ∃ n, q (a, n) := by
  classical
  have h : Partrec fun a => Nat.rfind fun n => Part.some (decide (q (a, n))) :=
    Partrec.rfind hq.decide.partrec
  refine h.dom_re.of_eq fun a => Nat.rfind_dom.trans ?_
  simp

theorem w751590 {q : A × B → Prop} (hq : ComputablePred q) : REPred fun a => ∃ b, q (a, b) := by
  have hP : ComputablePred fun x : A × ℕ =>
      ∃ b ∈ (Encodable.decode x.2 : Option B).toList, q (x.1, b) :=
    w288997 (r := fun (x : A × ℕ) b => q (x.1, b))
      (w536098 hq (g := fun y : (A × ℕ) × B => (y.1.1, y.2)) (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  refine (w934944 hP).of_eq fun a => ⟨fun ⟨_, b, _, h⟩ => ⟨b, h⟩, fun ⟨b, h⟩ => ?_⟩
  exact ⟨Encodable.encode b, b, by simp, h⟩

theorem w535605 {p q : A → Prop} (hp : REPred p) (hq : REPred q) : REPred fun a => p a ∨ q a := by
  obtain ⟨P, h1, -, h3⟩ := w502051 hp
  obtain ⟨Q, w456038, -, w303567⟩ := w502051 hq
  refine (w934944 (w639121 h1 w456038)).of_eq fun a => ?_
  rw [h3, w303567, exists_or]

theorem w813258 {p : A → Prop} (hp : REPred p) {g : B → A} (hg : Computable g) :
    REPred fun b => p (g b) :=
  Partrec.comp hp hg

theorem w658861 {r : A × B → Prop} (hr : REPred r) (h : ∀ a, ∃ b, r (a, b)) :
    ∃ f : A → B, Computable f ∧ ∀ a, r (a, f a) := by
  classical
  obtain ⟨P, h1, -, h3⟩ := w502051 hr
  let Q : A → ℕ → Prop := fun a n =>
    ∃ b ∈ (Encodable.decode n : Option (B × ℕ)).toList, P ((a, b.1), b.2)
  have hQ : ComputablePred fun x : A × ℕ => Q x.1 x.2 :=
    w288997 (r := fun (x : A × ℕ) (b : B × ℕ) => P ((x.1, b.1), b.2))
      (w536098 h1 (g := fun y : (A × ℕ) × B × ℕ => ((y.1.1, y.2.1), y.2.2)) (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  have ex : ∀ a, ∃ n, Q a n := fun a => by
    obtain ⟨b, hb⟩ := h a
    obtain ⟨n, hn⟩ := (h3 _).1 hb
    exact ⟨Encodable.encode (b, n), (b, n), by simp, hn⟩
  choose f w456038 w475049 using fun a => Nat.find_spec (ex a)
  have hf : Computable f := Computable.option_some_iff.1
    ((Computable.decode.comp (Computable.find hQ ex)).of_eq fun a => by simpa using w456038 a)
  exact ⟨fun a => (f a).1, by fun_prop, fun a => (h3 _).2 ⟨_, w475049 a⟩⟩

end w154300

end w439130.w611278.w557926

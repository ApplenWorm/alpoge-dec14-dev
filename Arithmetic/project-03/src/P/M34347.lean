import P.M16422
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Encodable

section Integers

variable {α : Type} [Primcodable α]

private theorem w188443 (m : ℕ) : encode (Int.ofNat m) = 2 * m := rfl

private theorem w642455 (m : ℕ) : encode (Int.negSucc m) = 2 * m + 1 := rfl

private theorem w900404 (z : ℤ) :
    z.toNat = if encode z % 2 = 0 then encode z / 2 else 0 := by
  rcases z with m | m
  · change m = if 2 * m % 2 = 0 then 2 * m / 2 else 0
    split_ifs <;> omega
  · change 0 = if (2 * m + 1) % 2 = 0 then (2 * m + 1) / 2 else 0
    split_ifs <;> omega

private theorem w258589 (z : ℤ) : z.natAbs = (encode z + 1) / 2 := by
  rcases z with m | m
  · change m = (2 * m + 1) / 2
    omega
  · change m + 1 = (2 * m + 1 + 1) / 2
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

private theorem w830149 {f : α → ℤ} (hf : Primrec f) :
    Primrec fun a => decide (0 ≤ f a) :=
  (Primrec.eq.decide.comp (w588433 hf) (w662965 hf)).of_eq fun a =>
    decide_eq_decide.mpr (by constructor <;> intro h <;> omega)

end Integers

section Lists

private theorem w839256 : Primrec (List.sum : List ℤ → ℤ) :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (w749711 (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun l => by induction l <;> simp_all

private theorem w699494 (a w : List ℤ) : (List.zipWith (· * ·) a w).sum =
    ((List.range a.length).map fun i => a.getI i * w.getI i).sum := by
  induction a generalizing w with
  | nil => simp
  | cons x a ih =>
    cases w with
    | nil => simp [List.range_succ_eq_map, Function.comp_def]
    | cons y w => simp [List.range_succ_eq_map, ih w, Function.comp_def]

private theorem w738153 :
    Primrec fun y : List ℤ × List ℤ => (List.zipWith (· * ·) y.1 y.2).sum :=
  (w839256.comp (Primrec.list_map
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    (w204281 (Primrec.list_getI.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.list_getI.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂)).of_eq
    fun y => (w699494 y.1 y.2).symm

private theorem w506462 :
    Primrec fun y : List ℤ × List ℤ => w867768 y.1 y.2 :=
  (Primrec.list_append.comp (Primrec.list_tail.comp Primrec.snd)
    (Primrec.list_cons.comp w738153 (Primrec.const []))).of_eq fun _ => rfl

private theorem w369886 (l : List ℤ) : l.headI = l.headD 0 := by
  cases l <;> rfl

theorem w193951 :
    Primrec fun x : (List ℤ × List ℤ) × ℕ => w875853 x.1.1 x.1.2 x.2 :=
  (Primrec.list_headI.comp (Primrec.nat_iterate Primrec.snd (Primrec.snd.comp Primrec.fst)
    (w506462.comp
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)).to₂)).of_eq
    fun _ => w369886 _

theorem w669483 :
    Primrec fun p : List ℤ × List ℤ => w029831 p.1 p.2 :=
  (Primrec.list_foldr (Primrec.list_map (Primrec.list_append.comp Primrec.fst Primrec.snd)
    (w588433 Primrec.snd).to₂) (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun _ => rfl

def w533708 (p : List ℤ × List ℤ) (lo hi : ℕ) : Bool :=
  (List.range (hi + 1)).foldr
    (fun m b => (decide (m < lo) || decide (0 ≤ w875853 p.1 p.2 m)) && b) true

theorem w999393 :
    Primrec fun x : (List ℤ × List ℤ) × (ℕ × ℕ) => w533708 x.1 x.2.1 x.2.2 :=
  (Primrec.list_foldr
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.const true)
    (Primrec.and.comp
      (Primrec.or.comp
        (Primrec.nat_lt.decide.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (w830149 (w193951.comp
          ((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd)))))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun _ => rfl

theorem w422625 (p : List ℤ × List ℤ) (lo hi : ℕ) :
    w533708 p lo hi = true ↔ ∀ m, lo ≤ m → m ≤ hi → 0 ≤ w875853 p.1 p.2 m := by
  have key : ∀ l : List ℕ, l.foldr
      (fun m b => (decide (m < lo) || decide (0 ≤ w875853 p.1 p.2 m)) && b) true =
      true ↔ ∀ m ∈ l, lo ≤ m → 0 ≤ w875853 p.1 p.2 m := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      rw [List.foldr_cons, Bool.and_eq_true, ih, List.forall_mem_cons, Bool.or_eq_true,
        decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact ⟨fun h'' => absurd h'' (by omega), h'⟩
        · exact ⟨fun _ => h, h'⟩
      · rintro ⟨h, h'⟩
        refine ⟨?_, h'⟩
        by_cases hy : y < lo
        · exact Or.inl hy
        · exact Or.inr (h (by omega))
  rw [w533708, key]
  simp only [List.mem_range]
  exact ⟨fun h m h1 h2 => h m (by omega) h1, fun h m h1 h2 => h m h2 (by omega)⟩

end Lists

section Window

variable (a init : List ℤ)

private theorem w824339 (hk : 0 < init.length) (m : ℕ) :
    ((w867768 a)^[m] init).length = init.length := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', w867768, List.length_append, List.length_tail, ih,
      List.length_singleton]
    omega

private theorem w378649 (hk : 0 < init.length) :
    ∀ i m, i < init.length →
      ((w867768 a)^[m] init).getI i = w875853 a init (m + i) := by
  intro i
  induction i with
  | zero =>
    intro m _
    rw [add_zero, w875853, ← w369886]
    cases (w867768 a)^[m] init <;> rfl
  | succ i ih =>
    intro m hi
    have hlen := w824339 a init hk m
    rw [show m + (i + 1) = m + 1 + i by omega, ← ih (m + 1) (by omega),
      Function.iterate_succ_apply', w867768]
    generalize (w867768 a)^[m] init = w at hlen ⊢
    cases w with
    | nil => simp at hlen; omega
    | cons x w =>
      simp only [List.length_cons] at hlen
      rw [List.tail_cons, List.getI_cons_succ, List.getI_append _ _ _ (by omega)]

private theorem w065976 (d : ℤ) :
    ∀ l : List ℤ, (l ++ [d]).getI l.length = d := by
  intro l
  induction l <;> simp_all

private theorem w894966 (g : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem w361109 (hlen : init.length = a.length) (hk : 0 < a.length) :
    w806292 (fun i : Fin a.length => a.get i) (w875853 a init) := by
  intro m
  have hk' : 0 < init.length := hlen ▸ hk
  have hw := w824339 a init hk' m
  rw [show m + a.length = m + 1 + (init.length - 1) by omega,
    ← w378649 a init hk' _ _ (by omega), Function.iterate_succ_apply',
    w867768]
  have ht : ((w867768 a)^[m] init).tail.length = init.length - 1 := by
    rw [List.length_tail, hw]
  rw [← ht, w065976, w699494, w894966, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getI_eq_getElem _ i.2, w378649 a init hk' _ _ (by omega)]
  rfl

private theorem w164352 (m : ℕ) : w875853 [] [] m = 0 := by
  have key : ∀ m, (w867768 [])^[m] [] = [] ∨ (w867768 [])^[m] [] = [0] := by
    intro m
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h <;> simp [h, w867768]
  rcases key m with h | h <;> simp [w875853, h]

private theorem w292086 {z : ℤ} (hz : z ∈ a ++ init) :
    |z| ≤ (w029831 a init : ℤ) := by
  have key : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      intro x hx
      rw [List.foldr_cons]
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih x hx)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast key _ _ (List.mem_map_of_mem hz)

end Window

theorem w419998 : w707474 := by
  intro a init hs
  refine ⟨?_, hs.2, fun i => ?_, fun i hi => ?_⟩
  · rcases Nat.eq_zero_or_pos a.length with h | h
    · have ha : a = [] := List.length_eq_zero_iff.1 h
      have hi : init = [] := List.length_eq_zero_iff.1 (hs.1.trans h)
      subst ha hi
      intro m
      simp [w164352]
    · exact w361109 a init hs.1 h
  · exact w292086 a init (List.mem_append_left _ (List.get_mem a i))
  · have hk : 0 < init.length := by have := hs.1; omega
    have hi' : i < init.length := by have := hs.1; omega
    have e := w378649                a init hk i 0 hi'
    rw [Function.iterate_zero_apply, zero_add, List.getI_eq_getElem _ hi'] at e
    rw [← e]
    exact w292086 a init             (List.mem_append_right _ (List.getElem_mem hi'))

end w439130.v447140.v204334

module
public import P.M75280
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List

@[expose] public section

namespace w439130.v447140.v804606

open Encodable

private theorem w258589 (z : ℤ) : z.natAbs = (encode z + 1) / 2 := by
  rcases z with m | m
  · change m = (2 * m + 1) / 2
    omega
  · change m + 1 = (2 * m + 1 + 1) / 2
    omega

private theorem w588433 {α : Type} [Primcodable α] {f : α → ℤ} (hf : Primrec f) :
    Primrec fun a => (f a).natAbs :=
  ((Primrec.nat_div.comp (Primrec.succ.comp Primrec.id) (Primrec.const 2)).comp
      (Primrec.encode.comp hf)).of_eq fun a => (w258589 (f a)).symm

private def w015514 (p : List ℤ × List ℤ) : ℕ :=
  ((p.1 ++ p.2).map Int.natAbs).foldr max 0

private theorem w724026 : Primrec w015514 :=
  (Primrec.list_foldr (Primrec.list_map (Primrec.list_append.comp Primrec.fst Primrec.snd)
    (w588433 Primrec.snd).to₂) (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun _ => rfl

private theorem w959293 {l : List ℤ} {z : ℤ} (hz : z ∈ l) :
    z.natAbs ≤ (l.map Int.natAbs).foldr max 0 := by
  induction l with
  | nil => simp at hz
  | cons a l ih =>
    rw [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 hz with rfl | hz
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hz)

private theorem w502072 {p : List ℤ × List ℤ} {z : ℤ} (hz : z ∈ p.1 ++ p.2) :
    |z| ≤ (w015514 p : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast w959293 hz

private theorem w744323 (p : List ℤ × List ℤ) (i : Fin p.1.length) :
    |p.1.get i| ≤ (w015514 p : ℤ) :=
  w502072 (List.mem_append_left _ (List.get_mem _ _))

private theorem w344494 (p : List ℤ × List ℤ) (i : ℕ) :
    |p.2.getD i 0| ≤ (w015514 p : ℤ) := by
  by_cases hi : i < p.2.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact w502072 (List.mem_append_right _ (List.getElem_mem hi))
  · rw [List.getD_eq_default _ _ (by omega), abs_zero]
    exact Int.natCast_nonneg _

private def w473443 (p : List ℤ × List ℤ) : ℕ → Bool
  | 0 => decide (w242764 p.1 p.2 0 = 0)
  | n + 1 => w473443 p n || decide (w242764 p.1 p.2 (n + 1) = 0)

private theorem w999818 (p : List ℤ × List ℤ) (n : ℕ) :
    w473443 p n = true ↔ ∃ k ≤ n, w242764 p.1 p.2 k = 0 := by
  induction n with
  | zero =>
    rw [w473443, decide_eq_true_iff]
    exact ⟨fun h => ⟨0, le_rfl, h⟩, fun ⟨k, hk, h⟩ => by rwa [Nat.le_zero.1 hk] at h⟩
  | succ n ih =>
    rw [w473443, Bool.or_eq_true, ih, decide_eq_true_iff]
    constructor
    · rintro (⟨k, hk, h⟩ | h)
      · exact ⟨k, by omega, h⟩
      · exact ⟨n + 1, le_rfl, h⟩
    · rintro ⟨k, hk, h⟩
      rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · exact Or.inl ⟨k, by omega, h⟩
      · exact Or.inr h

private theorem w618116 {α : Type} [Primcodable α] {f : α → ℤ}
    (hf : Computable f) : Computable fun a => decide (f a = 0) :=
  ((Primrec.eq.decide : Primrec₂ fun a b : ℤ => decide (a = b)).to_comp.comp hf
    (Computable.const 0)).of_eq fun _ => decide_eq_decide.2 Iff.rfl

private theorem w319552 (hu : w092997) :
    Computable fun x : (List ℤ × List ℤ) × ℕ => w473443 x.1 x.2 := by
  have hu' : Computable fun q : (List ℤ × List ℤ) × ℕ => w242764 q.1.1 q.1.2 q.2 := hu
  have hd := w618116 hu'
  have h0 : Computable fun x : (List ℤ × List ℤ) × ℕ => decide (w242764 x.1.1 x.1.2 0 = 0) :=
    (hd.comp (Computable.fst.pair (Computable.const 0))).of_eq fun _ => rfl
  have hz : Computable fun y : ((List ℤ × List ℤ) × ℕ) × (ℕ × Bool) =>
      decide (w242764 y.1.1.1 y.1.1.2 (y.2.1 + 1) = 0) :=
    (hd.comp ((Computable.fst.comp Computable.fst).pair
      (Computable.succ.comp (Computable.fst.comp Computable.snd)))).of_eq fun _ => rfl
  have hs : Computable₂ fun (x : (List ℤ × List ℤ) × ℕ) (y : ℕ × Bool) =>
      (y.2 || decide (w242764 x.1.1 x.1.2 (y.1 + 1) = 0)) :=
    ((Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd) hz).of_eq fun _ => rfl).to₂
  refine (Computable.nat_rec Computable.snd h0 hs).of_eq ?_
  rintro ⟨p, n⟩
  induction n with
  | zero => exact (w473443.eq_1 p).symm
  | succ n ih =>
    rw [w473443.eq_2, ← ih]

theorem w569129 : w376756 := by
  intro hu B hB hbound
  unfold w903774
  rw [ComputablePred.computable_iff]
  have w700477 : Computable fun p : List ℤ × List ℤ => B p.1.length (w015514 p) :=
    (hB.comp (Computable.list_length.comp Computable.fst) w724026.to_comp).of_eq
      fun _ => rfl
  refine ⟨fun p => w473443 p (B p.1.length (w015514 p)),
    ((w319552 hu).comp (Computable.id.pair w700477)).of_eq fun _ => rfl, ?_⟩
  funext p
  refine propext ⟨fun h => (w999818 p _).2 ?_, fun h => ?_⟩
  · exact hbound p.1.length (w015514 p) (fun i => p.1.get i) (fun i => p.2.getD i 0)
      (w744323 p) (fun i => w344494 p i) h
  · obtain ⟨k, -, hk⟩ := (w999818 p _).1 h
    exact ⟨k, hk⟩

end w439130.v447140.v804606

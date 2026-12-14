import Mathlib

set_option autoImplicit false
namespace w419881.w814175
open Encodable

def v989340 (j : ℕ) : List ℕ := (decode (α := List ℕ) j).getD []
theorem w321670 (l : List ℕ) : v989340 (encode l) = l := by rw [v989340, encodek, Option.getD_some]
theorem w269501 : Primrec v989340 := Primrec.option_getD.comp Primrec.decode (Primrec.const [])
theorem w793917 : Primrec (Denumerable.ofNat (List ℤ)) := Primrec.ofNat _
def top (b n : ℕ) : ℕ := (fun x => (b.pair x).succ)^[n] 0
theorem w652316 : Primrec₂ top :=
  Primrec.nat_iterate Primrec.snd (Primrec.const 0) (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂
theorem w639659 {x y b c : ℕ} (h : x < b) (h' : y ≤ c) : x.pair y < b.pair c :=
  h'.eq_or_lt.elim (fun e => e ▸ Nat.pair_lt_pair_left _ h) fun l => (Nat.pair_lt_pair_left _ h).trans (Nat.pair_lt_pair_right _ l)
theorem w836838 (b : ℕ) : ∀ l : List ℕ, (∀ x ∈ l, x < b) → encode l ≤ top b l.length
  | [], _ => le_rfl
  | x :: l, h => by
    rw [encode_list_cons, List.length_cons, top, Function.iterate_succ_apply']
    exact Nat.succ_le_succ (w639659 (h x List.mem_cons_self) (w836838 b l fun y m => h y (List.mem_cons_of_mem _ m))).le
theorem w801106 {m : ℕ → ℕ → Prop} {g : ℕ → ℕ} (hm : PrimrecRel m) (hg : Primrec g) :
    PrimrecRel fun k j => encode (v989340 j) = j ∧ (v989340 j).length = g k ∧ ∀ x ∈ v989340 j, m k x :=
  (Primrec.eq.comp (Primrec.encode.comp (w269501.comp Primrec.snd)) Primrec.snd).and
    ((Primrec.eq.comp (Primrec.list_length.comp (w269501.comp Primrec.snd)) (hg.comp Primrec.fst)).and
      ((PrimrecRel.forall_mem_list (R := fun x k => m k x) (hm.comp Primrec.snd Primrec.fst)).comp (w269501.comp Primrec.snd) Primrec.fst))
theorem w566256 {T : Type} (c : T → ℕ) (n j : ℕ) :
    (encode (v989340 j) = j ∧ (v989340 j).length = n ∧ ∀ x ∈ v989340 j, ∃ i, c i = x) ↔ ∃ w : Fin n → T, encode (List.ofFn (c ∘ w)) = j := by
  constructor
  · rintro ⟨e, rfl, h⟩
    choose f hf using fun i : Fin (v989340 j).length => h _ (List.get_mem _ i)
    exact ⟨f, by rw [show c ∘ f = (v989340 j).get from funext hf, List.ofFn_get, e]⟩
  · rintro ⟨w, rfl⟩
    rw [w321670]
    exact ⟨rfl, List.length_ofFn, fun x h => let ⟨i, e⟩ := List.mem_ofFn.1 h; ⟨w i, e⟩⟩
theorem w881303 {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : (v989340 (encode (List.ofFn f))).getD i 0 = f i := by
  simp [w321670]
theorem w041350 {m : ℕ → ℕ → Prop} (hm : PrimrecRel m) : PrimrecRel fun k j => j = 0 ∨ m k j.pred :=
  (Primrec.eq.comp Primrec.snd (Primrec.const 0)).or (hm.comp Primrec.fst (Primrec.pred.comp Primrec.snd))
theorem w309258 {m m' : ℕ → ℕ → Prop} (hm : PrimrecRel m) (hm' : PrimrecRel m') : PrimrecRel fun k j : ℕ => m k j.unpair.1 ∧ m' k j.unpair.2 :=
  (hm.comp Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).and (hm'.comp Primrec.fst (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
theorem w905628 {m m' : ℕ → ℕ → Prop} (hm : PrimrecRel m) (hm' : PrimrecRel m') :
    PrimrecRel fun k j : ℕ => j % 2 = 0 ∧ m k (j / 2) ∨ j % 2 = 1 ∧ m' k (j / 2) :=
  have a : Primrec fun p : ℕ × ℕ => p.2 % 2 := Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)
  have b : Primrec fun p : ℕ × ℕ => p.2 / 2 := Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
  ((Primrec.eq.comp a (Primrec.const 0)).and (hm.comp Primrec.fst b)).or ((Primrec.eq.comp a (Primrec.const 1)).and (hm'.comp Primrec.fst b))
theorem w193430 {g g' : ℕ → ℕ} (h : Primrec g) (h' : Primrec g') : Primrec fun k => encode ((Denumerable.ofNat (List ℤ) (g k)).getD (g' k) 0) :=
  Primrec.encode.comp ((Primrec.list_getD 0).comp (w793917.comp h) h')
end w419881.w814175

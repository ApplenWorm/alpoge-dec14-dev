import P.M13872
import P.M32893
import P.M33318

set_option autoImplicit false
namespace w419881.w814175
open w419881.w688233 w419881.w688233.w707904

theorem w907512 (b : ℕ) : ∀ l : List ℤ, (∀ x ∈ l, cd x < b) → Encodable.encode l ≤ w814175.top b l.length
  | [], _ => le_rfl
  | x :: l, h => by
    rw [Encodable.encode_list_cons, List.length_cons, w814175.top, Function.iterate_succ_apply']
    exact Nat.succ_le_succ (w639659 (h x List.mem_cons_self) (w907512 b l fun y m => h y (List.mem_cons_of_mem _ m))).le
theorem w222813 {Γ : w632472} {N : Γ.α → ℕ} (hN : w417231 Γ N) (P : Γ.α → ℕ → Prop) (h : w418122 (Γ.w899098 fun _ => ℕ) fun z => P z.1 z.2) : w418122 Γ fun a => ∃ n ≤ N a, P a n := by
  obtain ⟨g, hg, e⟩ := hN
  obtain ⟨R, r, q⟩ := h
  refine ⟨_, Γ.L.not _ (Γ.L.w375114 _ _ (Γ.L.not _ r) (Primrec.succ.comp hg)), fun a => ⟨fun ⟨n, l, p⟩ H => H n (Nat.lt_succ_of_le (l.trans_eq (e a))) ((q ⟨a, n⟩).1 p),
    fun H => not_not.1 fun c => H fun n l p => c ⟨n, (Nat.le_of_lt_succ l).trans_eq (e a).symm, (q ⟨a, n⟩).2 p⟩⟩⟩

theorem v832321 : w419881.w688233.w028297 := by
  intro Γ ι _ _ T N hN
  refine ⟨w222813 hN, fun P h => ?_⟩
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨g, hg, e⟩ := hN
  have u1 : ∀ x y : ℕ, (x.pair y).unpair.1 = x := fun x y => congrArg Prod.fst (Nat.unpair_pair x y)
  have w780697 : ∀ x y : ℕ, (x.pair y).unpair.2 = y := fun x y => congrArg Prod.snd (Nat.unpair_pair x y)
  have w126692 : ∀ x y z : ℕ, x = ((x.pair y).pair z).unpair.1.unpair.1 := fun x y z => by rw [u1, u1]
  have w832179 : ∀ x y z : ℕ, y = ((x.pair y).pair z).unpair.1.unpair.2 := fun x y z => by rw [u1, w780697]
  have T' : w568236 (Γ.w899098 fun _ => ℕ) fun z => ι z.1 := ⟨fun k => b k.unpair.1, fun k => m k.unpair.1, hb.comp w646311, hm.comp (w646311.comp Primrec.fst) Primrec.snd, fun z => by
    have := H z.1
    rw [← u1 (Γ.enc z.1) z.2] at this
    exact this⟩
  have n1 : w063846 ((Γ.w899098 fun _ => ℕ).w899098 fun z => ι z.1) fun w => w833574 w.1.2 w.2 := ⟨_, w193430 (w065627.comp w646311) w065627, fun w =>
    congrArg₂ (fun x y => Encodable.encode ((Denumerable.ofNat (List ℤ) x).getD y 0)) (w832179 _ _ _) (w780697 _ _).symm⟩
  have w570428 : w417231 ((Γ.w899098 fun _ => ℕ).w899098 fun z => ι z.1) fun w => N w.1.1 := ⟨_, hg.comp (w646311.comp w646311), fun w => (e _).trans (congrArg g (w126692 _ _ _))⟩
  have w074350 := w375961 (w979738 n1) w570428 (· ≤ ·) Primrec.nat_le
  obtain ⟨q, hq, s⟩ := w129159 T' (fun z i => (w833574 z.2 i).natAbs ≤ N z.1) w074350
  refine w469891 (w222813 (N := fun a => w814175.top (2 * g (Γ.enc a) + 1) (b (Γ.enc a))) ⟨_, w652316.comp (w865387 hg) hb, fun _ => rfl⟩
    (fun a A => (∀ i : ι a, (w833574 A i).natAbs ≤ N a) ∧ P a (w833574 A)) (w593184 ⟨_, Γ.L.nat q hq, s⟩ h)) fun a => ⟨fun ⟨c, l, p⟩ => ?_, fun ⟨A, _, p⟩ => ⟨_, p⟩⟩
  have d : w833574 (Encodable.encode ((List.range (b (Γ.enc a))).map (Function.extend cd c 0))) = c := funext fun i => by
    have z : ∀ l : List ℤ, Denumerable.ofNat (List ℤ) (Encodable.encode l) = l := fun l => Denumerable.ofNat_encode l
    rw [w833574, z, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ((H a).1 i), Option.map_some, Option.getD_some, inj.extend_apply]
  refine ⟨_, (w907512 (2 * g (Γ.enc a) + 1) ((List.range (b (Γ.enc a))).map (Function.extend cd c 0)) fun x hx => ?_).trans_eq
    (congrArg _ ((List.length_map _).trans List.length_range)), (congrArg (fun c : ι a → ℤ => (∀ i, (c i).natAbs ≤ N a) ∧ P a c) d).mpr ⟨l, p⟩⟩
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
  have : (Function.extend cd c 0 n).natAbs ≤ g (Γ.enc a) := by
    by_cases z : ∃ i : ι a, cd i = n
    · obtain ⟨i, rfl⟩ := z
      rw [inj.extend_apply]
      exact (l i).trans_eq (e a)
    · rw [Function.extend_apply' _ _ _ z]
      exact Nat.zero_le _
  rw [w521383] at this
  omega
end w419881.w814175

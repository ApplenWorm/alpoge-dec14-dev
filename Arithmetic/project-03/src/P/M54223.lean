module
public import P.M32888

@[expose] public section

namespace w439130.V.w618655.w767388
variable {G : ℕ → ℕ} (h : w767388 G) {i k l n b x : ℕ}
include h

theorem w775925 (hx : x ≤ w618655.w126701^[k] G b) (w794563 : k ≤ l) : x ≤ w618655.w126701^[l] G b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le w794563
  exact hx.trans (h.w375972 k j b)

theorem w970934 (w794563 : k ≤ l) (hx : x ≤ w618655.w126701^[k] G ((w618655.w126701^[l] G)^[i] b)) : x ≤ (w618655.w126701^[l] G)^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.w775925 hx w794563

theorem w033403 (hn : n ≤ 10 ^ 9) (hx : x ≤ G^[n] b) : x ≤ w618655.w126701 G b :=
  hx.trans (h.w519721 (hn.trans (h.up (h.w001703 b) (by norm_num))))

theorem w219179 (hn : n ≤ 10 ^ 9) (hx : x ≤ (w618655.w126701^[k] G)^[n] b) : x ≤ w618655.w126701^[k + 1] G b := by
  rw [Function.iterate_succ_apply']
  exact (h.w812168 k).w033403 hn hx

theorem w150563 (k : ℕ) (hx : x ≤ b) : x ≤ w618655.w126701^[k] G b := hx.trans ((h.w812168 k).v269580 b).le

end w439130.V.w618655.w767388

namespace w439130.w250134
open w439130.V.w618655

theorem w801985 {G : ℕ → ℕ} (hG : Computable G) : Computable (w126701 G) := by
  have w571671 : ∀ {n x : ℕ → ℕ}, Computable n → Computable x → Computable fun b => G^[n b] (x b) := by
    intro n x hn hx
    refine (Computable.nat_rec hn hx (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b => ?_
    induction n b with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ← ih]
  exact w571671 (w571671 (Computable.const 99) Computable.id) Computable.id

theorem w329724 {G : ℕ → ℕ} (hG : Computable G) (k : ℕ) : Computable (w126701^[k] G) := by
  induction k with
  | zero => exact hG
  | succ k ih => rw [Function.iterate_succ_apply']; exact w801985 ih

end w439130.w250134

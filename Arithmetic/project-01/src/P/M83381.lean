import P.M77920
import P.M69859

namespace w595962

open w807688 NumberField

def w207489 : Prop := ∀ (K : w870640) [NumberField K] (X : w589644 K),
  (∃ n, ∀ (w : w793557 K) (E : v200799 w), n < E.p → w966096 X w) ∧ ∃ S : Finset (w793557 K), ∀ w ∉ S, w966096 X w

theorem w093269 {K : w870640} {w : w793557 K} (E : v200799 w) (n : ℕ) : w385141 w n ↔ E.p ∣ n := by
  rw [w385141, E.above, show ((((n : ℤ) : 𝓞 K) : K) : w340002) = (n : ℤ) from map_intCast (algebraMap (𝓞 K) w340002) n,
    map_intCast, w217432.w711555.w268076, Padic.norm_intCast_lt_one_iff, Int.natCast_dvd_natCast]

theorem w143598 : w207489 := by
  intro K _ X
  obtain ⟨m, hm⟩ := w217432.w658526 K ⟨X.X, X.grp, X.proper, X.integral⟩
  have key : ∀ w : w793557 K, ¬ w385141 w m.factorial → w966096 X w := fun w hw g ⟨E, hg⟩ n P hn hP =>
    w300491.ext (hm E.p E.e (not_le.1 fun le => hw ((w093269 E _).2 (Nat.dvd_factorial E.prime.1.pos le))) n
      (E.prime.1.coprime_iff_not_dvd.2 (mt (w093269 E n).2 hn)).symm g.1
      (by rintro _ ⟨z, rfl⟩; exact g.2 z z.2) hg P.hom hP)
  have fin := Ideal.finite_factors (I := Ideal.span {((m.factorial : ℤ) : 𝓞 K)}) (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast m.factorial_ne_zero)
  exact ⟨⟨m, fun w E lt => key w fun d => (E.prime.1.dvd_factorial.1 ((w093269 E _).1 d)).not_gt lt⟩,
    fin.toFinset, fun w hw => key w fun d => hw (fin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 d))⟩

end w595962

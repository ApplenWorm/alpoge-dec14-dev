import P.M92971
import P.M99259
import P.M41350
set_option autoImplicit false
open MvPolynomial E291425 w930540
noncomputable section

namespace w756626.K
namespace w864303
variable {g : ℕ} {c : w687479}
theorem w637391 (h : w399838.w123946 g c) : w536022 (g + 2) c :=
  w495262.w324344 (h.imp fun _ a => ⟨a.1, a.2.1, fun i => by have := a.2.2.1 i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this, a.2.2.2⟩)
theorem w661304 (h : w536022 g c) : w399838.w123946 (U 1 g) c := by
  obtain ⟨p, a, b, l, e⟩ := w495262.w095416.1 h
  have u : 2 ^ g ≤ U 1 g := ((w399838.w419881.v150566 le_rfl).trans (ack_le_ack (by omega) le_rfl : ack 4 g ≤ ack 6 g)).trans (w452356 (k := 1) (v253444 g).ge)
  refine ⟨p, a, b.trans (w187501 1 g), fun i => ?_, e⟩
  have : (p.coeff i).natAbs ≤ w495262.v596482 p := by
    by_cases m : i ∈ p.support
    · exact Finset.single_le_sum (f := fun i => (p.coeff i).natAbs) (fun _ _ => Nat.zero_le _) m
    · simp [Polynomial.notMem_support_iff.1 m]
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this.trans (l.trans u)
theorem w236842 (g : ℕ) : ack 4 (g + 18) + 2 ≤ U 2 g := by
  have := ack_strictMono_right 4 (show g + 18 < g + 19 by omega)
  have := ack_strictMono_right 4 (show g + 19 < g + 20 by omega)
  have : ack 4 (g + 20) ≤ U 2 g := (ack_le_ack (by omega) (le_trans (by omega) (w648175 0 g)) : ack 4 (g + 20) ≤ ack 6 (U 1 g)).trans
    (w452356 (k := 1) (c := 1) le_rfl)
  omega
end w864303
open w864303
theorem w384329 : w864303 := fun K σ _ _ _ _ _ g _ _ => by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap w687479 K).injective
  have b := w648175 0 g
  have u : U 1 (g + 1) ≤ U 2 g := w018871 (b := 0 + 1) (by omega)
  refine ⟨w399838.w419881.w444515 (T := w611093 K) (fun _ => w399838.w419881.w647967) fun _ _ => w399838.w419881.w340283,
    w399838.w419881.w444515 (T := w574559 K) (fun w : {O : ValuationSubring K // O ≠ ⊤} => w399838.w503246.w072722 (v := w.1.valuation))
      fun w w' : {O : ValuationSubring K // O ≠ ⊤} => w399838.w503246.v537254 (w399838.w503246.w408590 w.2) (w399838.w503246.w408590 w'.2),
    fun _ => w399838.w419881.w745361 (T := w611093 K) (fun _ => w399838.w419881.w647967) (fun _ _ => w399838.w419881.w340283) fun _ => w690790, fun c h => ?_,
    fun c h => w174985.2 (w661304 h), fun S => ⟨fun h _ z _ z' e => h z z' fun P p => ?_, fun h z z' e => h () z () z' fun P Q p q => ?_⟩⟩
  · obtain ⟨c, rfl⟩ := v485831 (k := w687479) h
    exact ⟨c, w637391 (w174985.1 h), rfl⟩
  · have t : ∀ P : MvPolynomial σ w687479, v071449 (g + 1) P → w399838.v071449 (U 2 g) (map (algebraMap w687479 K) (rename (co K σ).symm P)) := fun P p =>
      have p := p.w876644 (by omega) (co K σ).symm.injective
      w888700.2 ⟨p.1.trans ((w187501 1 _).trans u), fun m => w399838.w060607.w758391 (w661304 (p.2 m)) u⟩
    have : w399838.ev z _ = w399838.ev z _ ↔ w399838.ev z' _ = w399838.ev z' _ := e _ _ (t P (p.mono g.le_succ)) (t 0 (w542446 (by omega)))
    rw [w201548, w201548, w201548, w201548] at this
    simpa [rename_rename] using this
  · have s := w789778 p q
    obtain ⟨D, d⟩ := v467982 (k := w687479) s
    rw [← d, w888700] at s
    have := w236842 g
    have := e _ (v071449.w876644 (P := D) ⟨s.1.trans (by omega), fun m => (w637391 (s.2 m)).mono this⟩ (by omega) (co K σ).injective)
    rw [← w201548, ← w201548, d, w399838.ev, w399838.ev, map_sub, map_sub, sub_eq_zero, sub_eq_zero] at this
    exact this
end w756626.K

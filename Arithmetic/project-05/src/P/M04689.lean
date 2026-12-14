module
public import P.M28414

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial

namespace w019064

theorem v463423 {f : ℤ[X]} {p : ℕ} (hlc : ((f.leadingCoeff : ℤ) : ZMod p) ≠ 0) :
    f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  apply hlc
  have := congrArg (fun g : (ZMod p)[X] => g.coeff f.natDegree) h
  simp only [coeff_map, coeff_zero, eq_intCast] at this
  exact this

theorem w005311 {f : ℤ[X]} {p : ℕ} {x : ℤ} (hx : (p : ℤ) ∣ f.eval x) :
    (f.map (Int.castRingHom (ZMod p))).IsRoot (x : ZMod p) := by
  rw [IsRoot, eval_intCast_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hx

theorem w778202 (p : ℕ) : Set.InjOn (fun x : ℕ => (x : ZMod p)) (Finset.range p : Set ℕ) := by
  intro x hx y hy hxy
  simp only [Finset.coe_range, Set.mem_Iio] at hx hy
  have := (ZMod.natCast_eq_natCast_iff' x y p).1 hxy
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

end w019064

open w019064 in
theorem w931739 : w019064 := by
  intro f p hp hlead
  have := Fact.mk hp
  classical
  have hlc : ((f.leadingCoeff : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  set g := f.map (Int.castRingHom (ZMod p))
  have hg0 : g ≠ 0 := v463423 hlc
  have w795580 : g.natDegree = f.natDegree := natDegree_map_of_leadingCoeff_ne_zero _ hlc
  unfold w576438
  calc _ ≤ g.roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun x : ℕ => (x : ZMod p)) ?_ ?_
        · intro x hx
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
          simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hg0]
          have := w005311 (f := f) (p := p) hx.2
          simpa only [Int.cast_natCast] using this
        · exact (w778202 p).mono (by intro x hx; simp only [Finset.coe_filter] at hx; simpa using hx.1)
    _ ≤ g.roots.card := Multiset.toFinset_card_le _
    _ ≤ g.natDegree := card_roots' _
    _ = f.natDegree := w795580

end w439130.w859866

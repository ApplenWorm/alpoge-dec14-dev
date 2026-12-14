module
public import P.M56690
public import Q.M31110

@[expose] public section

noncomputable section
namespace w439130.w966260.w279396
open w357961.w560388.w846893 w439130.w966260.v542217 w439130.w966260.Core

def w846009 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (ω : ι → ℝ) (u : ℝ) :
    w548559.w560912 (w007973 K n ι) where
  F x := (w271546 p _ K ω (x * u)).toAddSubgroup
  one := by
    show (1 : w007973 K n ι) ∈ w271546 p _ K ω (((0 : ℤ) : ℝ) * u)
    simpa using w539713 (Submodule.zero_mem (w271546 p (fun _ : ι => n) K ω 0)) 0
  mul := fun {x y a b} ha hb => by
    show a * b ∈ w271546 p _ K ω (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact w294710 ha hb

theorem w701792 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : w548559.w560912 S} {m : ℕ} (n : ℕ)
    {D : WittVector p S} (hD : w548559.w265716 Φ 1 m D) : w548559.w265716 Φ ((n : ℤ) - 1) m (w588920 n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : w548559.w265716 Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := w548559.w265716.w742607 h0
  have hs : w548559.w265716 Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hD.add ht.v480196
  have hneg : w548559.w265716 Φ 0 m (-1 : WittVector p S) := (w548559.w265716.v122109 (Φ := Φ) (m := m)).v480196
  refine w548559.w265716.v078602 fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).v712382 (by omega)

theorem w914084 : w347211 := by
  intro p _ K _ _ n ι ω γ D hD j hj
  have hn : 1 ≤ n := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have key : ∀ (x : ℤ) (i : ℕ), ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
    intro x i
    have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpn, pow_succ, mul_div_mul_right _ _ hp.ne']
    push_cast
    ring
  have w468990 : w548559.w265716 (w846009 p K n ω (γ / (p : ℝ) ^ (n - 1))) 1 (n - 1) D := fun i hi => by
    show D.coeff i ∈ w271546 p _ K ω (((1 * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)))
    rw [key 1 i, Int.cast_one, one_mul]
    exact hD i (by omega)
  have hI := w701792 n w468990
  have hc : ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      ((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    rw [key _ j, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  refine ⟨?_, ?_⟩
  · have h := hI j (by omega)
    change (w588920 n D).coeff j ∈
      w271546 p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h
  · have h := hI.v480196 j (by omega)
    change (-w588920 n D).coeff j ∈
      w271546 p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h

end w439130.w966260.w279396

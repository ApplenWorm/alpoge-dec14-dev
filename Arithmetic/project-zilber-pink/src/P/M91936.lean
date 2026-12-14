module
public import P.M47972
public import P.M30227
public import P.M45441
import P.M88122
import P.M65838
import P.M11882

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w357961.w903466

section Arith
variable {A : v746865} (d : v622112 A)

theorem w662189 (ν : v746865.v001272 A) (y : A.M.F) : d.w664959 ν y = d.D y - w228578 ν y := rfl

theorem w145007 (y : A.M.F) : d.D y.w219048 = d.D y := by
  have h := d.w179796 1 (-y.v463997) y
  rw [one_smul, NNReal.coe_one, one_mul] at h
  rw [w560912.w219048]
  exact h

theorem w941473 (ν : v746865.v001272 A) (y : A.M.F) : w228578 ν y.w219048 = w228578 ν y := by
  unfold w228578
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h := (A.pl ℓ).w110835 1 (-y.v463997) y (ν.n ℓ)
  rw [one_smul, NNReal.coe_one, one_mul] at h
  rw [w560912.w219048, h]

theorem w969120 (ν : v746865.v001272 A) (y : A.M.F) : d.w664959 ν y.w219048 = d.w664959 ν y := by
  rw [w662189, w662189, w145007, w941473]

theorem w874321 (ν : v746865.v001272 A) : 0 ≤ w606687 ν :=
  Finset.sum_nonneg fun ℓ _ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) dist_nonneg

theorem w799140 (ν : v746865.v001272 A) (y y' : A.M.F) :
    |w228578 ν y - w228578 ν y'| ≤ dist y y' * w606687 ν := by
  unfold w228578 w606687
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  have w463900 : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have key := ((A.pl ℓ).w453492 y y').2.2.2.2 (ν.n ℓ) v887503.o (ν.w907786 ℓ) (A.pl ℓ).w464316
  simp only [(A.pl ℓ).w206923, sub_zero] at key
  have hc : dist y.w219048 y'.w219048 ≤ dist y y' := w560912.w473092 (w280452 A) y y'
  calc |Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) - Real.log ℓ * (A.pl ℓ).b y' (ν.n ℓ)|
      = Real.log ℓ * |(A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b y' (ν.n ℓ)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg w463900]
    _ ≤ Real.log ℓ * (dist y y' * dist (ν.n ℓ) v887503.o) :=
        mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)) w463900
    _ = dist y y' * (Real.log ℓ * dist (ν.n ℓ) v887503.o) := by ring

theorem w986819 (y : A.M.F) : dist y.w219048 y = |y.v463997| := by
  rw [dist_comm]
  exact w075803.w352097.w979750 (w280452 A) y

theorem w766844 (y : A.M.F) : y.w219048.v463997 = 0 := w560912.w432460 (w280452 A) y

theorem w586851 {σ : Type} (s : Finset σ) (p : σ → A.M.F) : (w381257 s p).v463997 = ∑ i ∈ s, (p i).v463997 := by
  have key : ∀ l : List A.M.F, (l.foldr (· ⊞₂ ·) 0).v463997 = (l.map w560912.v463997).sum := by
    intro l
    induction l with
    | nil => simpa using w560912.w745794
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, w560912.w115079, ih]
  unfold w381257
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem w384365 (ℓ : Nat.Primes) (n : A.X ℓ) : (A.pl ℓ).b 0 n = 0 := by
  have h := (A.pl ℓ).w110835 0 0 (0 : A.M.F) n
  rw [w903466.v171606, w560912.w352774, NNReal.coe_zero, zero_mul] at h
  exact h

theorem w713359 (ν : v746865.v001272 A) : d.w664959 ν 0 = 0 := by
  rw [w662189, d.w379477]
  simp [w228578, w384365]

end Arith

theorem w510657.mono' {L : Type} [w694147 L] {y : w560912 L} {δ R R' : ℝ} (h : w510657 y δ R) (hR : R ≤ R') :
    w510657 y δ R' := by
  have h' : w032032 y R' := w032032.mono ⟨h.2.1, h.2.2⟩ hR
  exact ⟨h.1, h'.1, h'.2⟩

variable (w : w178017)

theorem w230864 {x : w.A.M.F} {R B e δ : ℝ} (hx : w.v090508 x R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ q : w.A.M.F, w.A.w152852 q ∧ w510657 q δ (R + 2) ∧ w.d.D q ≤ B ∧ dist q x ≤ e + 2 * δ ∧ |q.v463997| ≤ 2 * δ := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨q, hq, hm, hD, hd, w850081⟩ := hy.v189190 w.w727006 hδ (by linarith : R + 2 * δ ≤ R + 2)
  exact ⟨q, hq, ⟨hm.1, hm.2.1, hm.2.2⟩, hD, by linarith [dist_triangle q y x], w850081⟩

theorem w145776 {R δ S : ℝ} {N : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) :
    ∀ l : List w.A.M.F, l.length ≤ N → (∀ q ∈ l, w.A.w152852 q ∧ w510657 q δ (R + 2)) →
      w.A.w152852 (l.foldr (· ⊞₂ ·) 0) ∧ (l ≠ [] → w510657 (l.foldr (· ⊞₂ ·) 0) δ (l.length * (R + 2))) ∧
      ∀ ν : v746865.v001272 w.A, w.d.w664959 ν (l.foldr (· ⊞₂ ·) 0) ≤
        (l.map (w.d.w664959 ν)).sum + l.length * (2000 * S * Real.log (2 * S / δ)) := by
  intro l
  induction l with
  | nil =>
    intro _ _
    refine ⟨v746865.w152852.v665726, fun h => absurd rfl h, fun ν => ?_⟩
    simp [w713359]
  | cons x l ih =>
    intro hlen hq
    have hx := hq x (List.mem_cons_self ..)
    have hlen' : l.length + 1 ≤ N := by simpa using hlen
    have hl := ih (by omega) fun q hq' => hq q (List.mem_cons_of_mem _ hq')
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have w578794 : R + 2 ≤ S := by rw [hS]; nlinarith
    have hK : 0 ≤ 2000 * S * Real.log (2 * S / δ) := by
      refine mul_nonneg (by linarith) (Real.log_nonneg ?_)
      rw [le_div_iff₀ hδ]
      linarith
    by_cases hnil : l = []
    · subst hnil
      refine ⟨by simpa using hx.1, fun _ => by simpa using hx.2, fun ν => ?_⟩
      simp only [List.foldr_cons, List.foldr_nil, w360789, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, List.length_cons, List.length_nil]
      push_cast
      linarith
    · have hm := hl.2.1 hnil
      have w861575 : (l.length : ℝ) * (R + 2) ≤ S := by
        rw [hS]
        have : (l.length : ℝ) ≤ N := by exact_mod_cast (by omega : l.length ≤ N)
        nlinarith
      refine ⟨hx.1.box hl.1, fun _ => ?_, fun ν => ?_⟩
      · have h := w510657.box hδ hx.2 hm
        simp only [List.foldr_cons, List.length_cons]
        push_cast
        convert h using 2
        ring
      · have h := w.d.w659418 ν w.w727006.box hδ (by linarith) hx.1 hl.1 (w510657.mono' hx.2 w578794) (w510657.mono' hm w861575)
        have h2 := hl.2.2 ν
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, List.length_cons]
        push_cast
        linarith

end w883580

module

public import P.M33708
import P.M65373
import P.M14080
import P.M92760
import P.M63947
import P.M61303

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w647763
variable {V X I G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [Group G] [MulAction G I] [MulAction.IsPretransitive G I]
variable (F : Flat) {T : (V → X) → ℚ} {u : V} {c : X → I} {y : V → v297605} {a p b : v297605}

theorem w430656 (hG : w492574 G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p) (hp : p ∈ segment ℝ (y u) b)
    (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) {R : ℕ} (hR : Fintype.card I < 2 ^ R) :
    (F.g (w935739 p y) - F.g (w935739 a y)) * Real.log (Fintype.card I) -
        (F.g (w935739 p y) * Real.log 2 + 2 * F.g (w935739 p y) * Real.log R) ≤
      F.val (w156992 (w128327 T u c) (w935739 b y)) - F.val (w156992 (w128327 T u c) (w935739 p y)) := by
  obtain ⟨m, w, A, hm, hm', hA, hinj⟩ := w462241 G I
  have hN : 0 < Fintype.card I := Fintype.card_pos
  have m0 : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, m0⟩⟩
  have start := (w066829 F.tov412880 w T u c y a p).trans (add_le_add_left (v847862 T u c F ha) _)
  have stop := (w880274 F.tov412880 w T u c y b p hG).trans
    (add_le_add_left ((w292087 T u c F.tov412880 y b p).trans (v847862 T u c F hp)) _)
  have middle := w402220 F.tov412880 w u c y p A hinj fun j => w721868 F.tov412880 u c hG h0 (hA j) hR (w935739 p y)
  have conv := (w150191 F (v224228 w T u c) (w935739 p y)).2 (Set.mem_univ a) (Set.mem_univ b)
    one_half_pos.le one_half_pos.le (add_halves 1)
  simp only [← mid, smul_eq_mul] at conv
  rw [Fintype.card_fin] at start stop middle
  have m0' : (0 : ℝ) < m := by exact_mod_cast m0
  have up : Real.log m ≤ Real.log (Fintype.card I) := Real.log_le_log m0' (by exact_mod_cast hm')
  have down : Real.log (Fintype.card I) ≤ Real.log 2 + Real.log m := by
    rw [← Real.log_mul two_ne_zero m0'.ne']
    exact Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hm)
  have h₁ := mul_le_mul_of_nonneg_left up (F.v881741 (w935739 a y))
  have h₂ := mul_le_mul_of_nonneg_left down (F.v881741 (w935739 p y))
  simp only [w166104] at start stop middle
  linarith

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem w211165 (k : ℕ) : MulAction.IsPretransitive (Fin k → G) (Fin k → I) := ⟨fun i z => by
  choose g hg using fun n => MulAction.exists_smul_eq G (i n) (z n)
  exact ⟨g, funext hg⟩⟩

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [MulAction.IsPretransitive G I] in
theorem w492574.w857491 (hG : w492574 G T u c) (k : ℕ) : w492574 (Fin k → G) (w857491 k T) u fun (x : Fin k → X) n => c (x n) := by
  choose r hT hc using hG
  refine fun g => ⟨fun v x n => r (g n) v (x n), fun x => ?_, fun x => funext fun n => hc ..⟩
  exact prod_congr rfl fun n _ => hT (g n) fun v => x v n

omit [Nonempty I] in
theorem w166628 (T : (V → X) → ℚ) (u : V) (c : X → I) (y' : Option V → v297605) (k : ℕ) :
    F.val (w156992 (w128327 (w857491 k T) u fun (x : Fin k → X) n => c (x n)) y') =
      k * F.val (w156992 (w128327 T u c) y') := by
  rw [← F.pow]
  refine F.congr (w280625.v230986 (fun _ => (Equiv.arrowProdEquivProdArrow ..).symm) fun z => ?_) y'
  simp [w128327, w357961.w857491, prod_ite_zero, funext_iff]

theorem v791119 (hG : w492574 G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p) (hp : p ∈ segment ℝ (y u) b)
    (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) :
    (F.g (w935739 p y) - F.g (w935739 a y)) * Real.log (Fintype.card I) ≤
      F.val (w156992 (w128327 T u c) (w935739 b y)) - F.val (w156992 (w128327 T u c) (w935739 p y)) := by
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [← sub_nonpos]
  refine w193392 (C := F.g (w935739 p y) * Real.log 2 + 2 * F.g (w935739 p y) * Real.log (Fintype.card I))
    (D := 2 * F.g (w935739 p y)) fun k hk => ?_
  have hR : Fintype.card (Fin k → I) < 2 ^ (Fintype.card I * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  have := w211165 (G := G) (I := I) k
  have h := w430656 F (hG.w857491 k) (w825182 h0 k) ha hp mid hR
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [w166628, w166628, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
    Nat.cast_mul, Real.log_mul hN.ne' hk'] at h
  linarith

end w357961.v174784.w647763

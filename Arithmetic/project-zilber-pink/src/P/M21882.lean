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
variable {V X I G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
  [Nonempty I] [Group G] [MulAction G I] [MulAction.IsPretransitive G I]
variable (F : Flat) {T : (V → X) → ℚ} {u : V} {c : X → I} {y : V → v297605} {a p b : v297605}

theorem w430656 (hG : w492574 G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p)
    (hp : p ∈ segment ℝ (y u) b) (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) {R : ℕ}
    (hR : Fintype.card I < 2 ^ R) :
    (F.g (w935739 p y) - F.g (w935739 a y)) * Real.log (Fintype.card I) -
        (F.g (w935739 p y) * Real.log 2 + 2 * F.g (w935739 p y) * Real.log R) ≤
      F.val (w156992 (w128327 T u c) (w935739 b y)) -
        F.val (w156992 (w128327 T u c) (w935739 p y)) := by
  obtain ⟨m, w, A, w271595, w438260, hA, hinj⟩ := w462241 G I
  have hm : 0 < m := by have := Fintype.card_pos (α := I); omega
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have w144612 := (w150191 F (v224228 w T u c) (w935739 p y)).2 (Set.mem_univ a)
    (Set.mem_univ b) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [← mid, smul_eq_mul] at w144612
  have hmid := w402220 F.tov412880 w u c y p A hinj fun j =>
    w721868 F.tov412880 u c hG h0 (hA j) hR (w935739 p y)
  have h1 := w066829 F.tov412880 w T u c y a p
  have h2 := w880274 F.tov412880 w T u c y b p hG
  have h3 := v847862 T u c F ha
  have h4 := w292087 T u c F.tov412880 y b p
  have h5 := v847862 T u c F hp
  rw [Fintype.card_fin] at h1 h2 hmid
  have l1 : Real.log m ≤ Real.log (Fintype.card I) :=
    Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast w438260)
  have w079641 : Real.log (Fintype.card I) ≤ Real.log 2 + Real.log m := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast w271595)
  nlinarith [mul_le_mul_of_nonneg_left l1 (F.v881741 (w935739 a y)),
    mul_le_mul_of_nonneg_left w079641 (F.v881741 (w935739 p y))]

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [MulAction.IsPretransitive G I] in
theorem w492574.w857491 (hG : w492574 G T u c) (k : ℕ) :
    w492574 (Fin k → G) (w857491 k T) u fun (x : Fin k → X) n => c (x n) := by
  intro g
  choose r hr hc using fun n => hG (g n)
  exact ⟨fun v x n => r n v (x n), fun x => Fintype.prod_congr _ _ fun n => hr n _,
    fun x => funext fun n => hc n (x n)⟩

omit [Nonempty I] in
theorem w166628 (T : (V → X) → ℚ) (u : V) (c : X → I) (y' : Option V → v297605) (k : ℕ) :
    F.val (w156992 (w128327 (w857491 k T) u fun (x : Fin k → X) n => c (x n)) y') =
      k * F.val (w156992 (w128327 T u c) y') := by
  rw [← F.pow]
  refine (F.congr (w280625.v230986 (fun _ => Equiv.arrowProdEquivProdArrow _ _ _)
    fun x => ?_) y').symm
  simp [w857491, w128327, Finset.prod_ite_zero, funext_iff]

theorem v791119 (hG : w492574 G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p)
    (hp : p ∈ segment ℝ (y u) b) (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) :
    (F.g (w935739 p y) - F.g (w935739 a y)) * Real.log (Fintype.card I) ≤
      F.val (w156992 (w128327 T u c) (w935739 b y)) -
        F.val (w156992 (w128327 T u c) (w935739 p y)) := by
  have gp := F.v881741 (w935739 p y)
  suffices h : (F.g (w935739 p y) - F.g (w935739 a y)) * Real.log (Fintype.card I) -
      (F.val (w156992 (w128327 T u c) (w935739 b y)) -
        F.val (w156992 (w128327 T u c) (w935739 p y))) ≤ 0 by linarith
  refine w193392 (C := F.g (w935739 p y) * (Real.log 2 + 2 * Real.log (Fintype.card I)))
    (D := 2 * F.g (w935739 p y)) fun k hk => ?_
  have : MulAction.IsPretransitive (Fin k → G) (Fin k → I) :=
    ⟨fun x z => ⟨fun n => (MulAction.exists_smul_eq G (x n) (z n)).choose,
      funext fun n => (MulAction.exists_smul_eq G (x n) (z n)).choose_spec⟩⟩
  have hR : Fintype.card (Fin k → I) < 2 ^ (Fintype.card I * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  have := w430656 F (hG.w857491 k) (w825182 h0 k) ha hp mid hR
  rw [w166628, w166628, Fintype.card_fun, Fintype.card_fin] at this
  push_cast at this
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at this
  nlinarith

end w357961.v174784.w647763

module

public import P.M87576
public import P.M11702

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w415458.w587482
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section w921928

private theorem w385444 (E : w541013 L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    (w381257 s u).v463997 = ∑ i ∈ s, (u i).v463997 := by
  have key : ∀ l : List E.w.W.M.F, (l.foldr (· ⊞₂ ·) 0).v463997 = (l.map w560912.v463997).sum := by
    intro l
    induction l with
    | nil => simpa using w560912.w745794
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, w560912.w115079, ih]
  unfold w381257
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

private theorem w173094 (E : w541013 L) {m q : ℕ} [NeZero q] {a : w354910 L} {X : w131897 → w778835 E.w.D q}
    (h1 : 1 ≤ m) (hn : m ≤ E.sc.n) (ha : w354910.w662836 E.g m a) (hq : w668408 E.w E.sc m q) (hX : w369767 X) :
    (E.ℛ.w293067 a q X).v463997 = 0 :=
  (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

private theorem w409047 (E : w541013 L) : 0 ≤ E.sc.Y := by
  obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := E.sc.ω.w654244
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  exact (Nat.cast_nonneg _).trans (E.sc.w694196 P hP).2

private theorem w010326 (E : w541013 L) (F : E.w958371) : w668408 E.w E.sc F.m F.q₁ := by
  obtain ⟨hA1, hA2⟩ := F.adm
  obtain ⟨hS1, -, -⟩ := F.side
  have w266877 : (1 : ℝ) ≤ F.q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have w161946 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  refine ⟨?_, ?_⟩
  · have w747623 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    rcases Nat.lt_or_ge E.Υ 2 with w053036 | w053036
    · have h1 : E.Υ = 1 := by omega
      rw [F.q₁_eq, h1, Nat.div_one]
      exact hA1
    · have w907708 : (2 : ℝ) ≤ E.Υ := by exact_mod_cast w053036
      have ht : 0 ≤ E.sc.Y ^ F.m := pow_nonneg (w409047 E) _
      have hlo : E.sc.lo ≤ (E.Υ : ℝ) :=   by
        rcases le_or_gt E.sc.lo 1 with    h | h
        · exact h.trans (by linarith)
        · have h2 : E.sc.lo ≤ E.sc.lo     ^ 2 := by nlinarith
          refine h2.trans (le_of_eq_of_le rfl ?_)
          have h3 := E.w512968
          have h4 : (E.Υ : ℝ) = ((E.p.1.P : ℕ) :     ℝ) ^ E.υ := by
            simp only [w541013.Υ, w541013.P,         Nat.cast_pow]
          rw [h4]
          exact h3
      have w157548 : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by
        have h1 := Nat.lt_div_mul_add     (a := F.q) (b := E.Υ) (by omega)
        rw [← F.q₁_eq] at h1
        have h2 : ((F.q : ℕ) : ℝ) < ((F.q₁ * E.Υ + E.Υ : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h2
        linarith
      have w137697 : E.sc.Y ^ F.m * (E.Υ  : ℝ) ≤ F.q₁ := by
        rcases le_or_gt (E.sc.Y ^ F.m     * (E.Υ : ℝ)) 1 with h | h
        · exact h.trans w266877
        · have h4 : E.sc.Y ^ F.m * (E.Υ   : ℝ) ^ 4 =
              (E.sc.Y ^ F.m * (E.Υ : ℝ))  * (E.Υ : ℝ) ^ 2 * (E.Υ : ℝ) := by ring
          have h5 : (E.sc.Y ^ F.m * (E.Υ  : ℝ)) * (E.Υ : ℝ) ^ 2 < (F.q₁ : ℝ) + 1 := by
            have w911673 : (E.sc.Y ^ F.m * (E.Υ : ℝ)) * (E.Υ : ℝ) ^ 2 * (E.Υ : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by
              rw [← h4]
              exact lt_of_le_of_lt hS1    w157548
            exact lt_of_mul_lt_mul_right  w911673 (by linarith)
          nlinarith
      calc E.sc.Y ^ F.m * E.sc.lo ≤ E.sc.Y ^ F.m * (E.Υ : ℝ) := mul_le_mul_of_nonneg_left hlo ht
        _ ≤ F.q₁ := w137697
  · refine le_trans ?_ hA2
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by exact_mod_cast w161946)) (Nat.cast_nonneg _)

end w921928

theorem w106310 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, F.w660904.v463997 = 0 := by
  refine ⟨0, fun E _ F => ?_⟩
  have hon : w354910.w662836 E.g F.m F.y := by
    refine w481474.w680212 E fun τ j => ?_
    unfold w637528
    split_ifs
    · exact F.w079639.trans F.r_le
    · exact Nat.zero_le _
  have hXs : ∀ k, w369767 (F.w220291 k) :=
    (w834876.1 (w063112.w949131 F.w405995)).1
  show (w381257 Finset.univ fun k => E.ℛ.w293067 F.y F.q₁ (F.w220291 k)).v463997 = 0
  rw [w385444 E]
  exact Finset.sum_eq_zero fun k _ => w173094 E F.w562341 F.m_le_n hon (w010326 E F) (hXs k)

end w920300.w541013.w415458.w587482

end

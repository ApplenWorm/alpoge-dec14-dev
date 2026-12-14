module
public import P.M26121
public import P.M52950

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606

open NumberField

private theorem w243799 {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) : Height.logHeight x ≤ ∑ i, Height.logHeight₁ (x i) := by
  classical
  set z : (a : Fin n) → Fin 2 → K := fun a => ![x a, 1]
  have w333658 : ∀ a, z a ≠ 0 := fun a h => by
    have := congrFun h 1
    simp [z] at this
  have w434411 := Height.mulHeight_fun_prod_eq w333658
  set g : Fin n → ((a : Fin n) → Fin 2) := fun i a => if a = i then 0 else 1
  have hx : x = (fun I : (a : Fin n) → Fin 2 => ∏ a, z a (I a)) ∘ g := by
    funext i
    simp only [Function.comp, g, z]
    rw [Finset.prod_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have hle : Height.mulHeight x ≤ ∏ a, Height.mulHeight₁ (x a) := by
    calc Height.mulHeight x
        ≤ Height.mulHeight (fun I : (a : Fin n) → Fin 2 => ∏ a, z a (I a)) := by
          conv_lhs => rw [hx]
          exact Height.mulHeight_comp_le _ _
      _ = ∏ a, Height.mulHeight (z a) := w434411
      _ = ∏ a, Height.mulHeight₁ (x a) := by simp [z, Height.mulHeight₁_eq_mulHeight]
  rw [Height.logHeight_eq_log_mulHeight]
  simp_rw [Height.logHeight₁_eq_log_mulHeight₁]
  rw [← Real.log_prod (fun a _ => Height.mulHeight₁_ne_zero _)]
  exact Real.log_le_log (Height.mulHeight_pos _) hle

private theorem w481767 {K : Type} [Field K] {n : ℕ} (x : Fin n → K) :
    (Fin.cons 1 x : Fin (n + 1) → K) ≠ 0 := fun h => by
  simpa using congrFun h 0

private theorem w355536 {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K) :
    0 ≤ w819823 x := by
  unfold w819823
  rw [w070094.2 K _ _ (w481767 x)]
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

private theorem w404086 {K : Type} [Field K] [NumberField K] {n : ℕ} :
    v818239 (0 : Fin n → K) = 0 := by
  have hinf : ∀ w : InfinitePlace K, w467041 w (0 : Fin n → K) = 0 := fun w => by
    simp [w467041, Real.iSup_const_zero]
  have w728137 : ∏ w : InfinitePlace K, w467041 w (0 : Fin n → K) ^ w.mult = 0 := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by rw [hinf w]; exact zero_pow w.mult_ne_zero)
  simp [v818239, w126728, w728137]

theorem w196871 : w498912 := by
  intro K _ _ n x
  constructor
  · unfold w819823
    rw [w070094.2 K _ _ (w481767 x)]
    simp_rw [w070094.1 K]
    rw [← Finset.sum_div]
    gcongr
    refine (w243799 _).trans ?_
    rw [Fin.sum_univ_succ]
    simp [Height.logHeight₁_one]
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [w404086]
      exact w355536 _
    · unfold w819823
      rw [w070094.2 K _ _ hx, w070094.2 K _ _ (w481767 x)]
      gcongr
      have hcomp : x = (Fin.cons 1 x : Fin (n + 1) → K) ∘ Fin.succ := by
        funext i
        simp
      conv_lhs => rw [hcomp]
      exact Height.logHeight_comp_le _ _

end w439130.v447140.v804606

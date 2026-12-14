module
public import P.M82179

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem w188399 {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    v818239 x = Height.logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [v818239, w126728, Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rfl

private theorem w494831 {n : ℕ} (l : Fin n → K) :
    w819823 l = Height.logHeight (Fin.cons 1 l : Fin (n + 1) → K) / (Module.finrank ℚ K : ℝ) :=
  w188399 _ fun h => one_ne_zero (congrFun h 0)

private theorem w355536 {n : ℕ} (l : Fin n → K) : 0 ≤ w819823 l := by
  rw [w494831]
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

private theorem w401255 (t : K) :
    w819823 ![t] = Height.logHeight₁ t / (Module.finrank ℚ K : ℝ) := by
  have h : (Fin.cons 1 ![t] : Fin 2 → K) = ![1, t] := rfl
  rw [w494831, h, Height.logHeight_swap, ← Height.logHeight₁_eq_logHeight]

private theorem w283454 {m : ℕ} (x : Fin m → K) (i : Fin m) :
    w819823 ![x i] ≤ w819823 x := by
  rw [w494831, w494831]
  have h : (Fin.cons 1 ![x i] : Fin 2 → K) =
      (Fin.cons 1 x : Fin (m + 1) → K) ∘ ![0, i.succ] := by
    funext p
    fin_cases p <;> rfl
  rw [h]
  gcongr
  exact Height.logHeight_comp_le _ _

private theorem w099877 {m : ℕ} (t : Fin m → K) : w819823 t ≤ ∑ i, w819823 ![t i] := by
  simp only [w494831]
  rw [← Finset.sum_div]
  gcongr
  let y : Fin m → Fin 2 → K := fun i => ![1, t i]
  have hy : ∀ i, y i ≠ 0 := fun i h => one_ne_zero (congrFun h 0)
  have key := Height.logHeight_fun_prod_eq hy
  let g : Fin (m + 1) → Fin m → Fin 2 :=
    Fin.cons (fun _ => 0) fun i k => if k = i then 1 else 0
  have hcomp : (Fin.cons 1 t : Fin (m + 1) → K) =
      (fun I : Fin m → Fin 2 => ∏ a, y a (I a)) ∘ g := by
    funext p
    refine Fin.cases ?_ (fun i => ?_) p
    · simp [g, y]
    · simp only [Function.comp_apply, g, Fin.cons_succ]
      rw [Finset.prod_eq_single i (fun k _ hk => by simp [y, hk]) (by simp)]
      simp [y]
  have hsum : ∑ i, Height.logHeight (Fin.cons 1 ![t i] : Fin 2 → K) =
      ∑ a, Height.logHeight (y a) := rfl
  rw [hsum, ← key, hcomp]
  exact Height.logHeight_comp_le _ _

private theorem w441119 : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

private theorem w997145 (T : Finset (FinitePlace K)) : 0 ≤ Real.log (w285502 T) := by
  unfold w285502
  rw [← Nat.cast_prod]
  exact Real.log_natCast_nonneg _

theorem w909330 (A : ℕ → ℕ → ℕ) : w328538 A := by
  intro hA K _ _ d hd T r a x I j₀ w095346 hx₀ hunit w159613 j hj
  obtain ⟨-, w713276, hsum, hsub⟩ := w159613
  have ha₀ : a j₀ ≠ 0 := left_ne_zero_of_mul (w713276 j₀ w095346)
  have w831488 : 0 ≤ Real.log |(discr K : ℝ)| := w441119
  have hL2 : 0 ≤ Real.log (w285502 T) := w997145 T
  have hS : 0 ≤ ∑ j' ∈ I, w819823 ![a j' / a j₀] :=
    Finset.sum_nonneg fun _ _ => w355536 _
  have w671926 : (0 : ℝ) ≤ (A (I.card - 1) d : ℝ) := Nat.cast_nonneg _
  by_cases w610183 : j = j₀
  · subst w610183
    rw [hx₀, w401255, Height.logHeight₁_one, zero_div]
    exact mul_nonneg w671926 (by linarith)
  have hjm : j ∈ I.erase j₀ := Finset.mem_erase.2 ⟨w610183, hj⟩
  set m := I.card - 1
  have w672386 : (I.erase j₀).card = m := Finset.card_erase_of_mem w095346
  let e : Fin m ≃ ↥(I.erase j₀) := ((I.erase j₀).equivFinOfCardEq w672386).symm
  have w795422 : ∀ {M : Type} [AddCommMonoid M] (g : Fin r → M),
      ∑ i, g (e i) = ∑ j ∈ I.erase j₀, g j := fun g => by
    rw [← Finset.sum_coe_sort (I.erase j₀)]
    exact e.sum_comp (fun j => g j)
  let a' : Fin m → K := fun i => -(a (e i) / a j₀)
  let x' : Fin m → K := fun i => x (e i)
  have w454381 : ∀ i, w610528 T (x' i) :=
    fun i => hunit _ (Finset.mem_of_mem_erase (e i).2)
  have w553790 : ∑ j ∈ I.erase j₀, a j * x j = -a j₀ := by
    have h := Finset.add_sum_erase I (fun j => a j * x j) w095346
    rw [hsum, hx₀, mul_one] at h
    linear_combination h
  have heq : ∑ i, a' i * x' i = 1 := by
    calc ∑ i, a' i * x' i = ∑ j ∈ I.erase j₀, -(a j / a j₀) * x j :=
          w795422 fun j => -(a j / a j₀) * x j
      _ = -(∑ j ∈ I.erase j₀, a j * x j) / a j₀ := by
          rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 1 := by rw [w553790, neg_neg, div_self ha₀]
  have w867565 : ∀ J : Finset (Fin m), J.Nonempty → ∑ i ∈ J, a' i * x' i ≠ 0 := by
    intro J w513829
    let f : Fin m ↪ Fin r := e.toEmbedding.trans (Function.Embedding.subtype _)
    have w255330 : J.map f ⊆ I.erase j₀ := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hy
      exact (e i).2
    have hne' := hsub _ (w255330.trans_ssubset (Finset.erase_ssubset w095346)) (w513829.map)
    rw [Finset.sum_map] at hne'
    have h : ∑ i ∈ J, a' i * x' i = -(∑ i ∈ J, a (f i) * x (f i)) / a j₀ := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by simp only [a', x', f]; simp; ring
    rw [h]
    exact div_ne_zero (neg_ne_zero.2 hne') ha₀
  have hB := hA m d K hd T a' x' w454381 heq w867565
  have ha' : w819823 a' ≤ ∑ j' ∈ I, w819823 ![a j' / a j₀] := by
    calc w819823 a' ≤ ∑ i, w819823 ![a' i] := w099877 a'
      _ = ∑ i, w819823 ![a (e i) / a j₀] := Finset.sum_congr rfl fun i _ => by
          simp only [a', w401255, Height.logHeight₁_neg]
      _ = ∑ j ∈ I.erase j₀, w819823 ![a j / a j₀] := w795422 fun j => w819823 ![a j / a j₀]
      _ ≤ ∑ j' ∈ I, w819823 ![a j' / a j₀] :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => w355536 _
  have hxj : x' (e.symm ⟨j, hjm⟩) = x j := by simp [x']
  calc w819823 ![x j] ≤ w819823 x' := hxj ▸ w283454 x' (e.symm ⟨j, hjm⟩)
    _ ≤ (A m d : ℝ) * (1 + w819823 a' + Real.log |(discr K : ℝ)| + Real.log (w285502 T)) := hB
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) w671926

end w439130.v447140.v804606

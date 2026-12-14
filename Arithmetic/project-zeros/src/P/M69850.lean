module

public import P.M13121
public import P.M13521
public import P.M52599
public import P.M94378
public import P.M54249
public import P.M64071
public import P.M91596

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w894803

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w502244.w151795

theorem w185167 {w : w883580.w178017} {Γ ι : Type} {Z : w131897 → Γ} (s : Finset ι) (u : ι → w.A.M.F)
    (hu : ∀ i ∈ s, v050344 Z (u i)) : v050344 Z (w381257 s u) := by
  unfold w381257
  have key : ∀ l : List ι, (∀ i ∈ l, v050344 Z (u i)) → v050344 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; exact w920300.w648824.w662499.w918122 Z
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (w140289 Z).1.box _ (h a (by simp)) _ (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem w331098 {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype w776805] (e : w561867 Pl w776805 σ) {q' : σ → ℕ} :
    Function.Injective fun X : Box q' => (e.w011110 X, e.w130215 X) := by
  intro X Y h
  simp only [Prod.mk.injEq] at h
  funext α
  by_cases hα : e.w417928 α
  · simpa [w561867.w130215, hα] using congrFun h.2 α
  · simpa [w561867.w011110, hα] using congrFun h.1 α

theorem w047480 {w : w883580.w178017} {sc : w816080} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype w776805] {e : w561867 Pl w776805 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.w342685 a q α)] [∀ α, NeZero (e.w342685 a Q α)] (ha : e.w077896 a q) (w468052 : e.w077896 a Q) (w158765 : a ≤ 2)
    (hT : w648824.w841544 sc) (hlo : 3 ≤ sc.lo) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (w691000 : 1 ≤ Hn) (w328243 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (w513829 : 4 ≤ J)
    (w476212 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (w869645 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.w514595 sc (e.w342685 a Q α) (st' α)) (w757713 : ∀ π, w.w514595 sc (Q (e.lo π)) (st' (e.lo π))) :
    w623087 (w062687 1 e.w011110 (w655110 e w468052 (fun α => (J' α).tow223076.tow889322) (fun π => (w757713 π).tow223076.tow889322)))
      (w062687 1 e.w011110 (w889322.v361912 fun α => (J' α).tow223076.tow889322))
      (w648824.v670591 sc 2 * Real.sqrt (Fintype.card σ)) := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w365465 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast (show Fintype.card Pl ≤ Fintype.card σ by omega)
  have hσ1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card σ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have w032394 : (Fintype.card Pl : ℝ) * w648824.v670591 sc 1 ≤ w648824.v670591 sc 2 := by
    have e1 : w648824.v670591 sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold w648824.v670591; norm_num
    have e2 : w648824.v670591 sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold w648824.v670591; norm_num
    rw [e1, e2]
    calc (Fintype.card Pl : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right (w365465.trans hσ) (Real.rpow_nonneg w404670.le _)
      _ = sc.T ^ ((1 / 1000 : ℝ) + -(1 / 3)) := (Real.rpow_add w404670 _ _).symm
      _ ≤ sc.T ^ (-(1 / 9 : ℝ)) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w801486 : 0 ≤ w648824.v670591 sc 2 := Real.rpow_nonneg w404670.le _
  have hfin : (Fintype.card Pl : ℝ) * w648824.v670591 sc 1 ≤ w648824.v670591 sc 2 * Real.sqrt (Fintype.card σ) :=
    w032394.trans (le_mul_of_one_le_right w801486 hσ1)
  have hP := w329015.w799345 w468052 (fun α => (J' α).tow223076.tow889322) (fun π => (w757713 π).tow223076.tow889322)
    (e₁ := w648824.v670591 sc 1) (Real.rpow_nonneg w404670.le _)
    (fun X hX π => w772507.w390293 ha w468052 w158765 hT hlo hσ hw hwH w691000 w328243 w513829 w476212 hQ w869645 J' w757713 X hX π)
  intro X hX
  exact (hP X hX).trans hfin

theorem w408991 {w : w883580.w178017} {sc : w816080} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype w776805] {e : w561867 Pl w776805 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.w342685 a q α)] [∀ α, NeZero (e.w342685 a Q α)] (ha : e.w077896 a q) (w468052 : e.w077896 a Q) (w158765 : a ≤ 2)
    (hT : w648824.w841544 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (w691000 : 1 ≤ Hn) (w328243 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (w513829 : 4 ≤ J)
    (w476212 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (w869645 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.w514595 sc (e.w342685 a Q α) (st' α)) (w757713 : ∀ π, w.w514595 sc (Q (e.lo π)) (st' (e.lo π))) :
    w623087 (v815277 1 e.w011110 e.w130215 (w889322.v361912 fun α => (J' α).tow223076.tow889322))
      (w889322.v361912 fun α => (J' α).tow223076.tow889322)
      (w648824.v670591 sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  intro X hX
  have w327966 : ∀ α, w369767 fun o => X o α := (w834876.1 hX).1
  have hXI : w380137 fun α o => X o α := (w834876.1 hX).2
  set u : σ → w.A.M.F := fun α => (J' α).tow223076.tow889322.Y fun o => X o α with hu
  have w186282 : ∀ α, v050344 (fun o => X o α) (u α) := fun α => (J' α).tow223076.tow889322.fix _ (w327966 α)
  have w506213 : ∀ α, w521195 (u α) := fun α => w755866 w.A.prod ((J' α).tow223076.tow889322.mean _ (w327966 α))
  obtain ⟨K, hK, w494513, hKN⟩ := w525773 hXI (x := u) fun α => ⟨w506213 α, w186282 α⟩
  have hy : (w889322.v361912 fun α => (J' α).tow223076.tow889322).Y X =
      w381257 (Finset.univ.filter fun α => ¬ e.w417928 α) u ⊞₂ w381257 (Finset.univ.filter fun α => e.w417928 α) u := by
    have hU : (Finset.univ : Finset σ) =
        (Finset.univ.filter fun α => ¬ e.w417928 α) ∪ Finset.univ.filter fun α => e.w417928 α := by
      ext α; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]; tauto
    show w381257 Finset.univ u = _
    rw [← hK.w300962 (Finset.disjoint_filter.2 fun _ _ h h' => h h') fun i _ => w494513 i]
    exact congrArg (w381257 · u) hU
  have hm : ∀ T : Finset σ, (w381257 T u).v463997 = 0 := fun T => w521195.v463997 (hKN _ (hK.w298875 fun i _ => w494513 i))
  have hsplit : w369767 (v908891 (fun o (i : {α // ¬ e.w417928 α}) => X o i) (fun o (i : {α // ¬¬ e.w417928 α}) => X o i)) :=
    w063112.w523873 hX (Equiv.piEquivPiSubtypeProd (fun α => ¬ e.w417928 α) fun α => ZMod (e.w342685 a Q α))
  have hI : Indep (fun o => e.w011110 (X o)) (fun o => e.w130215 (X o)) := by
    refine (w250976.1 hsplit).2.2.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · funext α; by_cases hα : e.w417928 α
      · simp [w561867.w011110, hα]
      · simpa [w561867.w011110, hα] using congrFun h ⟨α, hα⟩
    · funext α; by_cases hα : e.w417928 α
      · simpa [w561867.w130215, hα] using congrFun h ⟨α, not_not.2 hα⟩
      · simp [w561867.w130215, hα]
  have hx : v050344 (fun o => e.w011110 (X o)) (w381257 (Finset.univ.filter fun α => ¬ e.w417928 α) u) :=
    w185167 _ u fun α hα => (w186282 α).mono fun ω ω' h => by
      have hα' : ¬ e.w417928 α := (Finset.mem_filter.1 hα).2
      simpa [w561867.w011110, hα'] using congrFun h α
  have hx' : v050344 (fun o => e.w130215 (X o)) (w381257 (Finset.univ.filter fun α => e.w417928 α) u) :=
    w185167 _ u fun α hα => (w186282 α).mono fun ω ω' h => by
      have hα' : e.w417928 α := (Finset.mem_filter.1 hα).2
      simpa [w561867.w130215, hα'] using congrFun h α
  rw [w725601 1 (w331098 e) _ X hX hI hx hx' (hm _) (hm _) hy, dist_self]
  exact mul_nonneg (Real.rpow_nonneg (le_trans (by positivity) hT.1) _)
    (Real.sqrt_nonneg _)

end w920300.w502244.w894803

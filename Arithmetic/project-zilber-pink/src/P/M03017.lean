module
public import P.M19182
public import P.M30483
public import P.M60849
public import P.M16394
public import P.M50030

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w960760
open w357961 w357961.w080701 w903466 w883580.Field w883580 w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w516531 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type} [DecidableEq ι] (u : ι → X) {a b : ι}
    (hab : a ≠ b) : ∀ l : List ι, l.Nodup → (∀ i ∈ l, i ≠ a → i ≠ b → u i = 0) →
      (l.map u).foldr (· ⊞₂ ·) 0 = (if a ∈ l then u a else 0) ⊞₂ (if b ∈ l then u b else 0) := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons i l ih =>
    intro hnd hz
    have hni : i ∉ l := (List.nodup_cons.1 hnd).1
    rw [List.map_cons, List.foldr_cons, ih (List.nodup_cons.1 hnd).2 fun j hj => hz j (List.mem_cons_of_mem _ hj)]
    by_cases hia : i = a
    · subst hia
      simp [hni, hab, Ne.symm hab]
    · by_cases hib : i = b
      · subst hib
        simp only [hni, if_false, w360789, List.mem_cons, true_or, if_true]
        by_cases ha' : a ∈ l
        · simp only [ha', or_true, if_true]
          exact w661912 _ _
        · simp only [ha', hab, or_false, if_false]
          exact w661912 _ _
      · rw [hz i List.mem_cons_self hia hib, w305512]
        simp [List.mem_cons, Ne.symm hia, Ne.symm hib]

theorem w285650 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → X)
    {a b : ι} (hab : a ≠ b) (hz : ∀ i, i ≠ a → i ≠ b → u i = 0) : w381257 Finset.univ u = u a ⊞₂ u b := by
  unfold w381257
  rw [w516531 u hab _ (Finset.nodup_toList _) fun i _ => hz i]
  simp [Finset.mem_toList]

theorem w006037 (W : w883580.w178017) (P : Nat.Primes) (n : ℕ) {E : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) :
    W.v439092 P n 0 E = 0 := by
  have h0 : (0 : ℕ → ℝ → ℝ≥0) = fun m μ =>
      ∑ i ∈ (∅ : Finset Unit), (fun _ => (1 : ℝ≥0)) i * (fun _ => (0 : ℕ → ℝ → ℝ≥0)) i m μ := by
    funext m μ
    simp
  rw [h0, W.w143406 P ∅ _ _ (by simp) hE]
  simp [w381257]

theorem w938637 {g : w566519} (σ : L ≃ₐ[ℚ] L) (A B : v088177 g) {τ : L ≃ₐ[ℚ] L} (h1 : τ ≠ 1)
    (hσ : τ ≠ σ) : (w148808 σ A B τ).w321324 = 0 := by
  funext m μ
  simp [v088177.w321324, w148808, h1, hσ]

theorem w721256 (g : w566519) {Lp : ℕ} (w785716 : v298554 g Lp) (iA w563421 : ℕ) :
    (w148808 (1 : L ≃ₐ[ℚ] L) (g.w368565 iA w563421) (w785716.w924992 iA) 1).w321324 =
      (g.w368565 iA w563421).w321324 + (w785716.w924992 iA).w321324 := by
  funext m μ
  simp only [v088177.w321324, w148808, w566519.w368565, v298554.w924992, if_true, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i < iA
  · have hn : ¬ (iA ≤ i ∧ i < w563421) := fun h' => absurd h'.1 (not_le.2 h)
    simp [h, hn]
  · simp [h]

theorem w180171 (P : Nat.Primes) (n : ℕ) (g : w566519) (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (w785716 : v298554 g Lp)
    (iA w563421 : ℕ) (w050955 : iA ≤ w563421) (htA : w563421 ≤ g.K) (hA : w849085 n (g.w771401 iA w563421))
    (hB : w849085 n (w785716.w114037 iA)) (E : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n))
    (hE : ∀ i, w369767 (E i)) :
    (w381257 Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) =>
        w.v886128.v439092 P n (w148808 σ (g.w368565 iA w563421) (w785716.w924992 iA) i.2).w321324 (E i)) =
      w.v886128.v439092 P n (g.w771401 iA w563421) (E ((), 1)) ⊞₂ w.v886128.v439092 P n (w785716.w114037 iA) (E ((), σ)) := by
  classical
  have w838541 : iA ≤ g.K := w050955.trans htA
  by_cases hσ : σ = 1
  · subst hσ
    rw [w352282.w191323 (a := ((), 1)) (Finset.mem_univ _) fun i _ hi => ?_]
    · show w.v886128.v439092 P n (w148808 1 (g.w368565 iA w563421) (w785716.w924992 iA) 1).w321324 (E ((), 1)) = _
      rw [w721256, w566519.w858808 g htA, v298554.w469412 w785716 w838541]
      have hsum : g.w771401 iA w563421 + w785716.w114037 iA = fun m μ =>
          ∑ i ∈ (Finset.univ : Finset (Fin 2)), (fun _ => (1 : ℝ≥0)) i *
            (![g.w771401 iA w563421, w785716.w114037 iA] : Fin 2 → ℕ → ℝ → ℝ≥0) i m μ := by
        funext m μ
        simp [Fin.sum_univ_two]
      rw [hsum, w.v886128.w143406 P Finset.univ _ _ (fun i _ => by fin_cases i <;> simpa) (hE _),
        w352282.w540025]
      simp
    · have h1 : i.2 ≠ 1 := fun h => hi (Prod.ext rfl h)
      show w.v886128.v439092 P n (w148808 1 (g.w368565 iA w563421) (w785716.w924992 iA) i.2).w321324 (E i) = 0
      rw [w938637 _ _ _ h1 h1]
      exact w006037 _ P n (hE i)
  · have hab : ((), (1 : L ≃ₐ[ℚ] L)) ≠ ((), σ) := fun h => hσ (congrArg Prod.snd h).symm
    rw [w285650 _ hab fun i h1 h2 => ?_]
    · have e1 : (w148808 σ (g.w368565 iA w563421) (w785716.w924992 iA) 1).w321324 = (g.w368565 iA w563421).w321324 := by
        funext m μ
        simp [v088177.w321324, w148808, w566519.w368565, Ne.symm hσ]
      have e2 : (w148808 σ (g.w368565 iA w563421) (w785716.w924992 iA) σ).w321324 = (w785716.w924992 iA).w321324 := by
        funext m μ
        simp [v088177.w321324, w148808, v298554.w924992, hσ]
      show w.v886128.v439092 P n (w148808 σ (g.w368565 iA w563421) (w785716.w924992 iA) 1).w321324 (E ((), 1)) ⊞₂
          w.v886128.v439092 P n (w148808 σ (g.w368565 iA w563421) (w785716.w924992 iA) σ).w321324 (E ((), σ)) = _
      rw [e1, e2, w566519.w858808 g htA, v298554.w469412 w785716 w838541]
    · have ha : i.2 ≠ 1 := fun h => h1 (Prod.ext rfl h)
      have hb : i.2 ≠ σ := fun h => h2 (Prod.ext rfl h)
      show w.v886128.v439092 P n (w148808 σ (g.w368565 iA w563421) (w785716.w924992 iA) i.2).w321324 (E i) = 0
      rw [w938637 _ _ _ ha hb]
      exact w006037 _ P n (hE i)

end w883580.Field.v690086.w960760

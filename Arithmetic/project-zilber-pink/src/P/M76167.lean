module
public import P.M87281

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

theorem w660159 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type} (s : Finset σ) {u u' : σ → X}
    (h : ∀ i ∈ s, u i = u' i) : w381257 s u = w381257 s u' := by
  unfold w381257
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

namespace w169977
variable (L : w169977)

def w072609 (v : ℕ → w131897 → ℤ) (h j : ℕ) : w131897 → ℤ := if j < h then w136914 (L.X j) else v j

def w356836 (v : ℕ → w131897 → ℤ) (r : ℕ) (x : w131897 → ℤ) : Option (Fin r ⊕ Fin (L.n - r)) → w131897 → ℤ :=
  fun α => α.elim x fun β => L.w072609 v r (L.w023968 r (some β))

theorem w313476 (v : ℕ → w131897 → ℤ) {r : ℕ} (hr : r < L.n) {h : ℕ} (h1 : r ≤ h) (h2 : h ≤ r + 1) {j : ℕ}
    (hj : j ≤ L.n) : L.w356836 v r (L.w072609 v h r) (L.v558972 r hr j) = L.w072609 v h j := by
  unfold v558972
  split_ifs with a1 a2 a3
  · simp only [w356836, Option.elim, w023968, w072609, a1, if_true, show j < h by omega]
  · subst a2
    rfl
  · show L.w072609 v r (r + 1 + (j - r - 1)) = L.w072609 v h j
    rw [show r + 1 + (j - r - 1) = j by omega]
    unfold w072609
    rw [if_neg (by omega), if_neg (by omega)]
  · omega

theorem w253970 (w : w178017) {sc : w816080} {g : w566519} {Lp : ℕ} (t : v298554 g Lp) {c : ℕ} {G₀ e₀ ε₀ : ℝ}
    (hF : L.w077896 c sc g t G₀ e₀ ε₀) (v : ℕ → w131897 → ℤ) (w827376 : ℕ → ℕ) [∀ j, NeZero (w827376 j)]
    (w611616 : ∀ r k, w.w223076 sc.ω (L.w990750 k) sc.n (t.trunc r).w321324 G₀ G₀ e₀ sc.τ ε₀)
    (w990159 : ∀ r k, w.w223076 sc.ω (w827376 k) sc.n (t.trunc r).w321324 G₀ G₀ e₀ sc.τ ε₀)
    (hu : ∀ j < L.n, w369767 (w398963 (w827376 j) (v j))) (hiv : ∀ j < L.n, w136914 (w398963 (w827376 j) (v j)) = v j)
    (w267844 : ∀ k < L.n, ∀ x x' : w.A.M.F, w.w937997 sc (L.w504901 t k) (L.w356836 v k (w136914 (L.X k))) x →
      w.w937997 sc (L.w504901 t k) (L.w356836 v k (v k)) x' →
      dist ((w.A.pl L.q₀).v885041 (g.β.toNNReal • x')) ((w.A.pl L.q₀).v885041 (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist ((w.A.pl L.q₀).v885041 (g.β.toNNReal • w381257 (Finset.range L.n) fun k => (w990159 (L.n - k) k).Y (w398963 (w827376 k) (v k))))
        ((w.A.pl L.q₀).v885041 (g.β.toNNReal • L.w612997 w (fun r => (t.trunc r).w321324) w611616)) ≤ L.n * g.β / sc.T := by
  classical
  have hN : (L.n : ℝ) + 1 ≤ Real.exp sc.T := by
    have := hF.card_le
    have := Real.add_one_le_exp sc.T
    linarith
  rcases Nat.eq_zero_or_pos L.n with w143865 | hnpos
  · simp [w612997, w143865, w381257]
  let q : ℕ ⊕ ℕ → ℕ := Sum.elim L.w990750 w827376
  haveI : ∀ i, NeZero (q i) := fun i => by cases i <;> simp only [q, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let w119405 : ∀ i, w.w223076 sc.ω (q i) sc.n (t.trunc (L.n - Sum.elim id id i)).w321324 G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    match i with
    | .inl j => w611616 (L.n - j) j
    | .inr j => w990159 (L.n - j) j
  let w603599 : ∀ i, w131897 → ZMod (q i) := fun i =>
    match i with
    | .inl j => L.X j
    | .inr j => w398963 (w827376 j) (v j)
  let Q : ℕ → w.A.M.F := fun h =>
    w381257 ((Finset.range h).disjSum (Finset.Ico h L.n)) fun i => (w119405 i).Y (w603599 i)
  have w982632 : ∀ r (hr : r < L.n) h, r ≤ h → h ≤ r + 1 →
      w.w937997 sc (L.w504901 t r) (L.w356836 v r (L.w072609 v h r)) (Q h) := by
    intro r hr h h1 h2
    refine L.w947066 w t hr hF.w804391 _ (Sum.elim id id) ?_ ?_ ?_ q w119405 w603599 ?_ _ ?_ hF.w694187 hF.share
      hF.w880505 hF.w001496 hF.w198360 hN hF.w137594
    · rintro (j | j) hi <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi ⊢ <;> omega
    · rintro (i | i) hi (j | j) hj hij <;>
        simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi hj hij ⊢ <;> omega
    · intro j hj
      by_cases w937123 : j < h
      · exact ⟨.inl j, by simp [Finset.inl_mem_disjSum, w937123], rfl⟩
      · exact ⟨.inr j, by simp [Finset.inr_mem_disjSum]; omega, rfl⟩
    · rintro (j | j) hi <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · exact L.w522353 (by omega)
      · exact hu j (by omega)
    · rintro (j | j) hi <;> simp [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · rw [show Sum.elim id id (Sum.inl j : ℕ ⊕ ℕ) = j from rfl, L.w313476 v hr h1 h2 (by omega)]
        simp only [w072609, if_pos (show j < h by omega)]
        rfl
      · rw [show Sum.elim id id (Sum.inr j : ℕ ⊕ ℕ) = j from rfl, L.w313476 v hr h1 h2 (by omega)]
        simp only [w072609, if_neg (show ¬ j < h by omega)]
        exact (hiv j (by omega)).symm
  have w329783 : w.w937997 sc (L.w504901 t (L.n - 1)) (L.w356836 v (L.n - 1) (L.w072609 v L.n (L.n - 1)))
      (L.w612997 w (fun r => (t.trunc r).w321324) w611616) := by
    have hr : L.n - 1 < L.n := by omega
    exact L.w947066 w t hr hF.w804391 (Finset.range L.n) id (fun i hi => Finset.mem_range.1 hi)
      (fun i _ j _ h => h) (fun j hj => ⟨j, Finset.mem_range.2 hj, rfl⟩) L.w990750 (fun j => w611616 (L.n - j) j) L.X
      (fun j hj => L.w522353 (Finset.mem_range.1 hj)) (L.w356836 v (L.n - 1) (L.w072609 v L.n (L.n - 1)))
      (fun j hj => by
        rw [show id j = j from rfl, L.w313476 v hr (by omega) (by omega) (Finset.mem_range.1 hj).le]
        simp only [w072609, if_pos (Finset.mem_range.1 hj)])
      hF.w694187 hF.share hF.w880505 hF.w001496 hF.w198360 hN hF.w137594
  let B : w.A.M.F := w381257 (Finset.range L.n) fun k => (w990159 (L.n - k) k).Y (w398963 (w827376 k) (v k))
  have w518844 : w.w937997 sc (L.w504901 t 0) (L.w356836 v 0 (L.w072609 v 0 0)) B := by
    have hr : 0 < L.n := hnpos
    exact L.w947066 w t hr hF.w804391 (Finset.range L.n) id (fun i hi => Finset.mem_range.1 hi)
      (fun i _ j _ h => h) (fun j hj => ⟨j, Finset.mem_range.2 hj, rfl⟩) w827376 (fun j => w990159 (L.n - j) j)
      (fun j => w398963 (w827376 j) (v j)) (fun j hj => hu j (Finset.mem_range.1 hj)) (L.w356836 v 0 (L.w072609 v 0 0))
      (fun j hj => by
        rw [show id j = j from rfl, L.w313476 v hr le_rfl (by omega) (Finset.mem_range.1 hj).le]
        simp only [w072609, if_neg (Nat.not_lt_zero j)]
        exact (hiv j (Finset.mem_range.1 hj)).symm)
      hF.w694187 hF.share hF.w880505 hF.w001496 hF.w198360 hN hF.w137594
  let P : ℕ → w.A.M.F := fun h =>
    if h = 0 then B else if h = L.n then L.w612997 w (fun r => (t.trunc r).w321324) w611616 else Q h
  let f : ℕ → (w.A.X L.q₀) := fun h => (w.A.pl L.q₀).v885041 (g.β.toNNReal • P h)
  have step : ∀ k < L.n, dist (f k) (f (k + 1)) ≤ g.β / sc.T := by
    intro k hk
    have hx : w.w937997 sc (L.w504901 t k) (L.w356836 v k (w136914 (L.X k))) (P (k + 1)) := by
      have e1 : w136914 (L.X k) = L.w072609 v (k + 1) k := by simp [w072609]
      rw [e1]
      by_cases w999132 : k + 1 = L.n
      · have hP : P (k + 1) = L.w612997 w (fun r => (t.trunc r).w321324) w611616 := by
          simp [P, w999132, show L.n ≠ 0 by omega]
        rw [hP]
        have hk' : k = L.n - 1 := by omega
        subst hk'
        rw [w999132]
        exact w329783
      · have hP : P (k + 1) = Q (k + 1) := by simp [P, w999132]
        rw [hP]
        exact w982632 k hk (k + 1) (by omega) le_rfl
    have hx' : w.w937997 sc (L.w504901 t k) (L.w356836 v k (v k)) (P k) := by
      have e1 : v k = L.w072609 v k k := by simp [w072609]
      rw [e1]
      by_cases w532320 : k = 0
      · subst w532320
        have hP : P 0 = B := by simp [P]
        rw [hP]
        exact w518844
      · have hP : P k = Q k := by simp [P, w532320, show k ≠ L.n by omega]
        rw [hP]
        exact w982632 k hk k le_rfl (by omega)
    exact w267844 k hk (P (k + 1)) (P k) hx hx'
  have w033192 := dist_le_range_sum_dist f L.n
  have hsum : ∑ i ∈ Finset.range L.n, dist (f i) (f (i + 1)) ≤ L.n * (g.β / sc.T) := by
    calc _ ≤ ∑ _i ∈ Finset.range L.n, g.β / sc.T := Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
      _ = L.n * (g.β / sc.T) := by simp
  have h0 : f 0 = (w.A.pl L.q₀).v885041 (g.β.toNNReal • B) := by simp [f, P]
  have hn : f L.n = (w.A.pl L.q₀).v885041 (g.β.toNNReal • L.w612997 w (fun r => (t.trunc r).w321324) w611616) := by
    simp [f, P, show L.n ≠ 0 by omega]
  show dist ((w.A.pl L.q₀).v885041 (g.β.toNNReal • B)) _ ≤ _
  rw [← h0, ← hn, mul_div_assoc]
  exact w033192.trans hsum

end w169977
end w883580

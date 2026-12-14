module

public import P.M53389
public import P.M01786
public import P.M00286

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492

theorem w737853 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type} (c : ℝ≥0) (s : Finset ι)
    (u : ι → X) : c • w381257 s u = w381257 s fun i => c • u i := by
  unfold w381257
  induction s.toList with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, w658576, ih]

namespace w178017
variable (w : w178017)

theorem w721937 {ι : Type} (s : Finset ι) (u : ι → w.A.M.F) :
    (w381257 s u).v463997 = ∑ i ∈ s, (u i).v463997 := by
  have key : ∀ l : List w.A.M.F, (l.foldr (· ⊞₂ ·) 0).v463997 = (l.map w560912.v463997).sum := by
    intro l
    induction l with
    | nil => simpa using w560912.w745794
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, w560912.w115079, ih]
  unfold w381257
  rw [key, List.map_map, Finset.sum_map_toList]
  rfl

theorem w501392 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (c : ℝ≥0)
    {E : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) :
    w.v439092 P n (fun m μ => c * a m μ) E = c • w.v439092 P n a E := by
  unfold w178017.v439092
  split_ifs with h7
  · rw [show (fun m μ => c * a m μ) = c • a from rfl, Cone.w524991 (w.sys P h7) ha c hE, Core.w460046]
  · exact (w903466.v171606 c).symm

theorem w062698.smul {σ : Type} [Fintype σ] [DecidableEq σ] {ω : v052466} {n : ℕ} {ε e τ : ℝ}
    {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, w849085 n (a α)) {V : σ → w131897 → ℤ} {x : w.A.M.F}
    (h : w.w062698 ω n ε e τ a V x) (c : ℝ≥0) :
    w.w062698 ω n ε (c * e) τ (fun α m μ => c * a α m μ) V (c • x) := by
  unfold w178017.w062698 at h ⊢
  refine v052466.w953472.mono _ h le_rfl fun P _ hP E hE hτ => ?_
  have hP' := hP E hE hτ
  have w413653 : ∀ α, w369767 (E α) := (w834876.1 hE).1
  unfold w178017.v896483 at hP' ⊢
  have w046396 : (w381257 Finset.univ fun α => w.v439092 P n (fun m μ => c * a α m μ) (E α)) =
      c • w381257 Finset.univ fun α => w.v439092 P n (a α) (E α) := by
    rw [w737853]
    congr 1
    funext α
    exact w.w501392 P (ha α) c (w413653 α)
  rw [v746865.w817772, w046396, w903466.v039638]
  exact mul_le_mul_of_nonneg_left hP' c.2

theorem w501088 {σ : Type} [Fintype σ] [DecidableEq σ] {ω : v052466} {n : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ} (J : ∀ α, w.w223076 ω (q α) n (a α) R B e τ ε) (ha : ∀ α, w849085 n (a α))
    (U : ∀ α, w131897 → ZMod (q α)) (hU : ∀ α, w369767 (U α)) (c : σ → ℝ≥0) (hc : ∀ α, c α ≤ 1) {N : ℕ} (hN : Fintype.card σ ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hΛ : 8 * (N * (R + 2)) * N ^ 3 * (N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) /
      δ ^ 3 ≤ ω.Λ) :
    (w381257 Finset.univ fun α => c α • (J α).Y (U α)).v463997 = 0 ∧
    (∃ y, IsRat w.d y (2 * (N * (R + 2))) (N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (w381257 Finset.univ fun α => c α • (J α).Y (U α)) ≤ 20 * N * e ∧
      w.w062698 ω n (N * ε + δ) (41 * N * e + δ) τ (fun α m μ => c α * a α m μ) (fun α => w136914 (U α)) y) ∧
    w.w062698 ω n (N * ε + δ) (21 * N * e + δ) τ (fun α m μ => c α * a α m μ) (fun α => w136914 (U α)) (w381257 Finset.univ fun α => c α • (J α).Y (U α)) := by
  have hs : (Finset.univ : Finset σ).card ≤ N := by rw [Finset.card_univ]; exact hN
  obtain ⟨happ, hcomm⟩ := w.w250156 Finset.univ hs hN1 (fun α => (J α).Y (U α)) c ω
    (fun α _ => (J α).mean (U α) (hU α)) (fun α _ => (J α).approx (U α) (hU α)) (fun α _ => hc α)
    hR hB he he1 hδ rfl hΛ
  have hcard : (Fintype.card σ : ℝ) ≤ N := by exact_mod_cast hN
  have w850081 : (w381257 Finset.univ fun α => c α • (J α).Y (U α)).v463997 = 0 := by
    rw [w.w721937]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [w560912.w064075, (J α).mean (U α) (hU α), mul_zero]
  have w599502 := ω.w600634 Finset.univ (fun _ => ε)
    (fun α P => ∀ E : w131897 → ZMod ((P : ℕ) ^ n), w239044 τ E (w136914 (U α)) →
      dist (w.A.w420401 P ((J α).Y (U α))) (w.v439092 P n (a α) E) ≤ e)
    (fun α _ => (J α).names (U α) (hU α))
  have w531659 : ∑ _α : σ, ε + δ ≤ N * ε + δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hcard hε
    linarith
  have w318454 : w.w062698 ω n (N * ε + δ) (21 * N * e + δ) τ (fun α m μ => c α * a α m μ) (fun α => w136914 (U α))
      (w381257 Finset.univ fun α => c α • (J α).Y (U α)) := by
    unfold w178017.w062698
    refine v052466.w953472.mono _ (v052466.w953472.v873474 _ w599502 hcomm) w531659 fun P _ hP E hE hτ => ?_
    obtain ⟨hn, hc'⟩ := hP
    have w413653 : ∀ α, w369767 (E α) := (w834876.1 hE).1
    unfold w178017.v896483
    have w220495 : ∀ α, dist (c α • w.A.w420401 P ((J α).Y (U α)))
        (w.v439092 P n (fun m μ => c α * a α m μ) (E α)) ≤ e := by
      intro α
      rw [w.w501392 P (ha α) (c α) (w413653 α), w903466.v039638]
      have h1 := hn α (Finset.mem_univ α) (E α) ⟨w413653 α, hτ α⟩
      have h2 : (c α : ℝ) ≤ 1 := by exact_mod_cast hc α
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans (by linarith)
    have hsum : ∑ α, dist (c α • w.A.w420401 P ((J α).Y (U α)))
        (w.v439092 P n (fun m μ => c α * a α m μ) (E α)) ≤ N * e := by
      calc _ ≤ ∑ _α : σ, e := Finset.sum_le_sum fun α _ => w220495 α
        _ = Fintype.card σ * e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * e := mul_le_mul_of_nonneg_right hcard he.le
    calc dist (w.A.w420401 P (w381257 Finset.univ fun α => c α • (J α).Y (U α)))
          (w381257 Finset.univ fun α => w.v439092 P n (fun m μ => c α * a α m μ) (E α))
        ≤ dist (w.A.w420401 P (w381257 Finset.univ fun α => c α • (J α).Y (U α)))
            (w381257 Finset.univ fun α => c α • w.A.w420401 P ((J α).Y (U α))) +
          dist (w381257 Finset.univ fun α => c α • w.A.w420401 P ((J α).Y (U α)))
            (w381257 Finset.univ fun α => w.v439092 P n (fun m μ => c α * a α m μ) (E α)) := dist_triangle _ _ _
      _ ≤ (20 * N * e + δ) + N * e := add_le_add hc' ((w121177 _ _ _).trans hsum)
      _ = 21 * N * e + δ := by ring
  refine ⟨w850081, ?_, w318454⟩
  obtain ⟨y, hy, w590547⟩ := happ
  refine ⟨y, hy, w590547, ?_⟩
  unfold w178017.w062698 at w318454 ⊢
  refine v052466.w953472.mono _ w318454 le_rfl fun P _ hP E hE hτ => ?_
  calc dist (w.A.w420401 P y) (w.v896483 P n (fun α m μ => c α * a α m μ) E)
      ≤ dist (w.A.w420401 P y) (w.A.w420401 P (w381257 Finset.univ fun α => c α • (J α).Y (U α))) +
        dist (w.A.w420401 P (w381257 Finset.univ fun α => c α • (J α).Y (U α)))
          (w.v896483 P n (fun α m μ => c α * a α m μ) E) := dist_triangle _ _ _
    _ ≤ 20 * N * e + (21 * N * e + δ) :=
        add_le_add ((w357961.w080701.w586893 P _ _).trans w590547) (hP E hE hτ)
    _ = 41 * N * e + δ := by ring

theorem w471575 {σ : Type} [Fintype σ] [DecidableEq σ] (sc : w816080) {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ} (J : ∀ α, w.w223076 sc.ω (q α) sc.n (a α) R B e τ ε) (ha : ∀ α, w849085 sc.n (a α))
    (U : ∀ α, w131897 → ZMod (q α)) (hU : ∀ α, w369767 (U α)) (c : σ → ℝ≥0) (hc : ∀ α, c α ≤ 1) {N : ℕ} (hN : Fintype.card σ ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hΛ : 8 * (N * (R + 2)) * N ^ 3 * (N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) /
      δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (w531659 : N * ε + δ ≤ 1 / 10) (w032394 : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (w297803 : N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.w937997 sc (fun α m μ => c α * a α m μ) (fun α => w136914 (U α)) (w381257 Finset.univ fun α => c α • (J α).Y (U α)) := by
  obtain ⟨w850081, ⟨y, hy, w590547, _⟩, w318454⟩ :=
    w.w501088 J ha U hU c hc hN hN1 hR hB he he1 hε hδ hΛ
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg w595136 he.le
  unfold w178017.w937997
  refine ⟨w850081, ⟨y, hy.mono hG w297803, by linarith⟩, ?_⟩
  unfold w178017.w062698 at w318454
  refine v052466.w953472.mono _ w318454 w531659 fun P _ hP E hE w355395 => ?_
  unfold w178017.v896483 at hP
  exact (hP E hE fun α => (w355395 α).trans hτ).trans (by linarith)

end w178017

end w883580

module
public import P.M74610
public import P.M12591
public import P.M19182
public import P.M01095
public import P.M00286
public import P.M42796

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

private theorem w602267 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type} (c : ℝ≥0)
    (s : Finset ι) (u : ι → X) : c • w381257 s u = w381257 s fun i => c • u i := by
  unfold w381257
  induction s.toList with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, w658576, ih]

private theorem w916392 (w579066 : w883580.w178017) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : w849085 n a) (c : ℝ≥0) {E : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) :
    w579066.v439092 P n (fun m μ => c * a m μ) E = c • w579066.v439092 P n a E := by
  unfold w883580.w178017.v439092
  split_ifs with h7
  · rw [show (fun m μ => c * a m μ) = c • a from rfl, w883580.Cone.w524991 (w579066.sys P h7) ha c hE, Core.w460046]
  · exact (w903466.v171606 c).symm

private theorem w888147 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (c : ℝ≥0) :
    w849085 n fun m μ => c * a m μ := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := ha
  refine ⟨fun m => (hm m).const_mul c, ⟨c * B, fun m μ => mul_le_mul_of_nonneg_left (hB m μ) c.2⟩,
    fun m μ => mul_le_mul_of_nonneg_left (hmono m μ) c.2, fun m hnm => ?_⟩
  funext μ
  simp [hz m hnm]

private theorem w434943 (n : ℕ) : w849085 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem w721937 {ι : Type} (s : Finset ι) (u : ι → w.W.M.F) :
    (w381257 s u).v463997 = ∑ i ∈ s, (u i).v463997 := by
  have key : ∀ l : List w.W.M.F, (l.foldr (· ⊞₂ ·) 0).v463997 = (l.map w560912.v463997).sum := by
    intro l
    induction l with
    | nil => simpa using w560912.w745794
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, w560912.w115079, ih]
  unfold w381257
  rw [key, List.map_map, Finset.sum_map_toList]
  rfl

theorem w062698.smul {ν : Type} [Fintype ν] [DecidableEq ν] {ω : v052466} {n : ℕ} {ε e τ : ℝ}
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ∀ i, w849085 n (a i)) {V : ν → w131897 → 𝓞 L} {x : w.W.M.F}
    (h : w.w062698 ω n ε e τ a V x) (c : ℝ≥0) :
    w.w062698 ω n ε (c * e) τ (fun i m μ => c * a i m μ) V (c • x) := by
  classical
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  unfold w178017.w062698 at h ⊢
  refine v052466.w953472.mono _ h le_rfl fun P _ hP E hE => ?_
  have hP' := hP E hE
  have w413653 : ∀ i, w369767 (E i) := (w834876.1 hE.1).1
  unfold w883580.w178017.v896483 at hP' ⊢
  have w046396 : (w381257 Finset.univ fun i => w.v886128.v439092 P n (fun m μ => c * a i m μ) (E i)) =
      c • w381257 Finset.univ fun i => w.v886128.v439092 P n (a i) (E i) := by
    rw [w602267]
    congr 1
    funext i
    exact w916392 w.v886128 P (ha i) c (w413653 i)
  rw [w.w048352, w046396]
  erw [w903466.v039638]
  exact mul_le_mul_of_nonneg_left hP' c.2

theorem w501088 {ν : Type} [Fintype ν] [DecidableEq ν] {ω : v052466} {n : ℕ} {q : ν → ℕ}
    [∀ α, NeZero (q α)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ i : ν × (L ≃ₐ[ℚ] L), w.w223076 ω i.2 (q i.1) n (a i) R B e τ ε) (ha : ∀ i, w849085 n (a i))
    (U : ∀ α, w131897 → w778835 w.D (q α)) (hU : ∀ α, w369767 (U α)) (c : ν × (L ≃ₐ[ℚ] L) → ℝ≥0) (hc : ∀ i, c i ≤ 1)
    {N : ℕ} (hN : Fintype.card (ν × (L ≃ₐ[ℚ] L)) ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.w231743 ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.w809109 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ ω.Λ) :
    (w381257 Finset.univ fun i => c i • (J i).Y (U i.1)).v463997 = 0 ∧
    (∃ y, w.IsRat y (2 * (N * (R + 2))) (N * B + w.w809109 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (w381257 Finset.univ fun i => c i • (J i).Y (U i.1)) ≤ 20 * N * e ∧
      w.w062698 ω n (N * ε + δ) (41 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.w623945 1 (U α)) y) ∧
    w.w062698 ω n (N * ε + δ) (21 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.w623945 1 (U α))
      (w381257 Finset.univ fun i => c i • (J i).Y (U i.1)) := by
  have hs : (Finset.univ : Finset (ν × (L ≃ₐ[ℚ] L))).card ≤ N := by rw [Finset.card_univ]; exact hN
  obtain ⟨happ, hcomm⟩ := w.w250156 Finset.univ hs hN1 (fun i => (J i).Y (U i.1)) c ω hω
    (fun i _ => w178017.w223076.v463997 w (J i) (hU i.1)) (fun i _ => (J i).approx (U i.1) (hU i.1)) (fun i _ => hc i)
    hR hB he he1 hδ rfl hΛ
  have hcard : (Fintype.card (ν × (L ≃ₐ[ℚ] L)) : ℝ) ≤ N := by exact_mod_cast hN
  have w850081 : (w381257 Finset.univ fun i => c i • (J i).Y (U i.1)).v463997 = 0 := by
    rw [w.w721937]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [w560912.w064075, w178017.w223076.v463997 w (J i) (hU i.1), mul_zero]
  have w143865 : ∀ i ∈ (Finset.univ : Finset (ν × (L ≃ₐ[ℚ] L))), ω.w953472 ε fun P => ∀ E : w131897 → ZMod ((P : ℕ) ^ n),
      w.w625872 P n τ E (fun o => w136914 (w.v072991 i.2) (U i.1 o)) →
        dist (w.v040221 P ((J i).Y (U i.1))) (w.v886128.v439092 P n (a i) E) ≤ e :=
    fun i _ => (J i).names (U i.1) (hU i.1)
  have w599502 := ω.w600634 Finset.univ (fun _ => ε) _ w143865
  have w531659 : ∑ _i : ν × (L ≃ₐ[ℚ] L), ε + δ ≤ N * ε + δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hcard hε) δ
  have w318454 : w.w062698 ω n (N * ε + δ) (21 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.w623945 1 (U α))
      (w381257 Finset.univ fun i => c i • (J i).Y (U i.1)) := by
    unfold w178017.w062698
    refine v052466.w953472.mono _ (v052466.w953472.v873474 _ w599502 hcomm) w531659 fun P _ hP E hE => ?_
    obtain ⟨hn, hc'⟩ := hP
    have w413653 : ∀ i, w369767 (E i) := by
      letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
      letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
      exact (w834876.1 hE.1).1
    unfold w883580.w178017.v896483
    have w220495 : ∀ i, dist (c i • w.v040221 P ((J i).Y (U i.1)))
        (w.v886128.v439092 P n (fun m μ => c i * a i m μ) (E i)) ≤ e := by
      intro i
      rw [w916392 w.v886128 P (ha i) (c i) (w413653 i)]
      erw [w903466.v039638]
      have hpr : v780494 (fun o => E i o ≠ w.w293067 P n (w136914 (w.v072991 i.2) (U i.1 o))) ≤ τ := by
        have h := hE.2 i.1 i.2
        simp only [← w.w453859] at h
        exact h
      have h1 := hn i (Finset.mem_univ i) (E i) ⟨w413653 i, hpr⟩
      have h2 : (c i : ℝ) ≤ 1 := by exact_mod_cast hc i
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans (by linarith)
    have hsum : ∑ i, dist (c i • w.v040221 P ((J i).Y (U i.1)))
        (w.v886128.v439092 P n (fun m μ => c i * a i m μ) (E i)) ≤ N * e := by
      calc _ ≤ ∑ _i : ν × (L ≃ₐ[ℚ] L), e := Finset.sum_le_sum fun i _ => w220495 i
        _ = Fintype.card (ν × (L ≃ₐ[ℚ] L)) * e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * e := mul_le_mul_of_nonneg_right hcard he.le
    calc dist (w.v040221 P (w381257 Finset.univ fun i => c i • (J i).Y (U i.1)))
          (w381257 Finset.univ fun i => w.v886128.v439092 P n (fun m μ => c i * a i m μ) (E i))
        ≤ dist (w.v040221 P (w381257 Finset.univ fun i => c i • (J i).Y (U i.1)))
            (w381257 Finset.univ fun i => c i • w.v040221 P ((J i).Y (U i.1))) +
          dist (w381257 Finset.univ fun i => c i • w.v040221 P ((J i).Y (U i.1)))
            (w381257 Finset.univ fun i => w.v886128.v439092 P n (fun m μ => c i * a i m μ) (E i)) :=
          dist_triangle _ _ _
      _ ≤ (20 * N * e + δ) + N * e := add_le_add hc' ((w121177 _ _ _).trans hsum)
      _ = 21 * N * e + δ := by ring
  refine ⟨w850081, ?_, w318454⟩
  obtain ⟨y, hy, w590547⟩ := happ
  refine ⟨y, hy, w590547, ?_⟩
  unfold w178017.w062698 at w318454 ⊢
  refine v052466.w953472.mono _ w318454 le_rfl fun P _ hP E hE => ?_
  calc dist (w.v040221 P y) (w.v886128.v896483 P n (fun i m μ => c i * a i m μ) E)
      ≤ dist (w.v040221 P y) (w.v040221 P (w381257 Finset.univ fun i => c i • (J i).Y (U i.1))) +
        dist (w.v040221 P (w381257 Finset.univ fun i => c i • (J i).Y (U i.1)))
          (w.v886128.v896483 P n (fun i m μ => c i * a i m μ) E) := dist_triangle _ _ _
    _ ≤ 20 * N * e + (21 * N * e + δ) := add_le_add ((w.w608838 P _ _).trans w590547) (hP E hE)
    _ = 41 * N * e + δ := by ring

theorem w471575 {ν : Type} [Fintype ν] [DecidableEq ν] (sc : w816080) {q : ν → ℕ}
    [∀ α, NeZero (q α)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ i : ν × (L ≃ₐ[ℚ] L), w.w223076 sc.ω i.2 (q i.1) sc.n (a i) R B e τ ε) (ha : ∀ i, w849085 sc.n (a i))
    (U : ∀ α, w131897 → w778835 w.D (q α)) (hU : ∀ α, w369767 (U α)) (c : ν × (L ≃ₐ[ℚ] L) → ℝ≥0) (hc : ∀ i, c i ≤ 1)
    {N : ℕ} (hN : Fintype.card (ν × (L ≃ₐ[ℚ] L)) ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.w231743 sc.ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.w809109 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (w531659 : N * ε + δ ≤ 1 / 10) (w032394 : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (w297803 : N * B + w.w809109 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.w937997 sc (fun i m μ => c i * a i m μ) (fun α => w.w623945 1 (U α))
      (w381257 Finset.univ fun i => c i • (J i).Y (U i.1)) := by
  obtain ⟨w850081, ⟨y, hy, w590547, _⟩, w318454⟩ :=
    w.w501088 J ha U hU c hc hN hN1 hR hB he he1 hε hδ hω hΛ
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg w595136 he.le
  unfold w178017.w937997
  refine ⟨w850081, ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans w297803⟩, by linarith⟩, ?_⟩
  unfold w178017.w062698 at w318454
  refine v052466.w953472.mono _ w318454 w531659 fun P _ hP E hE => ?_
  unfold w883580.w178017.v896483 at hP
  exact (hP E ⟨hE.1, fun α τ' => (hE.2 α τ').trans hτ⟩).trans (by linarith)

open Classical in
theorem w171611 {ν : Type} [Fintype ν] (β : (L ≃ₐ[ℚ] L)) (P : Nat.Primes) (n : ℕ)
    {b : ν → ℕ → ℝ → ℝ≥0} (hb : ∀ α, w849085 n (b α)) (E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n))
    (hE : w369767 fun o i => E i o) :
    w.v886128.v896483 P n (w408918 β b) E = w381257 Finset.univ fun α => w.v886128.v439092 P n (b α) (E (α, β)) := by
  unfold w883580.w178017.v896483
  have hst : ∀ i, w849085 n (w408918 β b i) := by
    intro i
    unfold w408918
    split_ifs
    · exact hb _
    · exact w434943 n
  rw [← w.v886128.w951617 P n (w408918 β b) hst E hE Finset.univ (fun α => (α, β))
    (fun i _ j _ h => (Prod.ext_iff.1 h).1)
    (fun i hi => by
      unfold w408918
      rw [if_neg]
      intro h'
      exact hi i.1 (Finset.mem_univ _) (Prod.ext rfl h'.symm))]
  simp [w408918]

theorem w537734 {ν : Type} [Fintype ν] [DecidableEq ν] {ω : v052466} {n : ℕ} {q : ν → ℕ}
    [∀ α, NeZero (q α)] {β : (L ≃ₐ[ℚ] L)} {a : ν → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ α, w.w223076 ω β (q α) n (a α) R B e τ ε) (ha : ∀ α, w849085 n (a α))
    (U : ∀ α, w131897 → w778835 w.D (q α)) (hU : ∀ α, w369767 (U α)) (c : ν → ℝ≥0) (hc : ∀ α, c α ≤ 1)
    {N : ℕ} (hN : Fintype.card ν ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.w231743 ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.w809109 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ ω.Λ) :
    (w381257 Finset.univ fun α => c α • (J α).Y (U α)).v463997 = 0 ∧
    (∃ y, w.IsRat y (2 * (N * (R + 2))) (N * B + w.w809109 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (w381257 Finset.univ fun α => c α • (J α).Y (U α)) ≤ 20 * N * e ∧
      w.w062698 ω n (N * ε + δ) (41 * N * e + δ) τ (w408918 β fun α m μ => c α * a α m μ) (fun α => w.w623945 1 (U α)) y) ∧
    w.w062698 ω n (N * ε + δ) (21 * N * e + δ) τ (w408918 β fun α m μ => c α * a α m μ) (fun α => w.w623945 1 (U α))
      (w381257 Finset.univ fun α => c α • (J α).Y (U α)) := by
  classical
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  have hs : (Finset.univ : Finset ν).card ≤ N := by rw [Finset.card_univ]; exact hN
  obtain ⟨happ, hcomm⟩ := w.w250156 Finset.univ hs hN1 (fun α => (J α).Y (U α)) c ω hω
    (fun α _ => w178017.w223076.v463997 w (J α) (hU α)) (fun α _ => (J α).approx (U α) (hU α)) (fun α _ => hc α)
    hR hB he he1 hδ rfl hΛ
  have hcard : (Fintype.card ν : ℝ) ≤ N := by exact_mod_cast hN
  have w850081 : (w381257 Finset.univ fun α => c α • (J α).Y (U α)).v463997 = 0 := by
    rw [w.w721937]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [w560912.w064075, w178017.w223076.v463997 w (J α) (hU α), mul_zero]
  have w599502 := ω.w600634 Finset.univ (fun _ => ε)
    (fun α P => ∀ E : w131897 → ZMod ((P : ℕ) ^ n), w.w625872 P n τ E (fun o => w136914 (w.v072991 β) (U α o)) →
      dist (w.v040221 P ((J α).Y (U α))) (w.v886128.v439092 P n (a α) E) ≤ e)
    (fun α _ => (J α).names (U α) (hU α))
  have w531659 : ∑ _α : ν, ε + δ ≤ N * ε + δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hcard hε
    linarith
  have w318454 : w.w062698 ω n (N * ε + δ) (21 * N * e + δ) τ (w408918 β fun α m μ => c α * a α m μ)
      (fun α => w.w623945 1 (U α)) (w381257 Finset.univ fun α => c α • (J α).Y (U α)) := by
    unfold w178017.w062698
    refine v052466.w953472.mono _ (v052466.w953472.v873474 _ w599502 hcomm) w531659 fun P _ hP E hE => ?_
    obtain ⟨hn, hc'⟩ := hP
    have w413653 : ∀ i, w369767 (E i) := (w834876.1 hE.1).1
    rw [w.w171611 β P n (fun α => w888147 (ha α) (c α)) E hE.1]
    have w220495 : ∀ α, dist (c α • w.v040221 P ((J α).Y (U α)))
        (w.v886128.v439092 P n (fun m μ => c α * a α m μ) (E (α, β))) ≤ e := by
      intro α
      rw [w916392 w.v886128 P (ha α) (c α) (w413653 (α, β))]
      erw [w903466.v039638]
      have hpr : v780494 (fun o => E (α, β) o ≠ w.w293067 P n (w136914 (w.v072991 β) (U α o))) ≤ τ := by
        have h := hE.2 α β
        simp only [← w.w453859] at h
        exact h
      have h1 := hn α (Finset.mem_univ α) (E (α, β)) ⟨w413653 (α, β), hpr⟩
      have h2 : (c α : ℝ) ≤ 1 := by exact_mod_cast hc α
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans (by linarith)
    have hsum : ∑ α, dist (c α • w.v040221 P ((J α).Y (U α)))
        (w.v886128.v439092 P n (fun m μ => c α * a α m μ) (E (α, β))) ≤ N * e := by
      calc _ ≤ ∑ _α : ν, e := Finset.sum_le_sum fun α _ => w220495 α
        _ = Fintype.card ν * e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * e := mul_le_mul_of_nonneg_right hcard he.le
    calc dist (w.v040221 P (w381257 Finset.univ fun α => c α • (J α).Y (U α)))
          (w381257 Finset.univ fun α => w.v886128.v439092 P n (fun m μ => c α * a α m μ) (E (α, β)))
        ≤ dist (w.v040221 P (w381257 Finset.univ fun α => c α • (J α).Y (U α)))
            (w381257 Finset.univ fun α => c α • w.v040221 P ((J α).Y (U α))) +
          dist (w381257 Finset.univ fun α => c α • w.v040221 P ((J α).Y (U α)))
            (w381257 Finset.univ fun α => w.v886128.v439092 P n (fun m μ => c α * a α m μ) (E (α, β))) :=
          dist_triangle _ _ _
      _ ≤ (20 * N * e + δ) + N * e := add_le_add hc' ((w121177 _ _ _).trans hsum)
      _ = 21 * N * e + δ := by ring
  refine ⟨w850081, ?_, w318454⟩
  obtain ⟨y, hy, w590547⟩ := happ
  refine ⟨y, hy, w590547, ?_⟩
  unfold w178017.w062698 at w318454 ⊢
  refine v052466.w953472.mono _ w318454 le_rfl fun P _ hP E hE => ?_
  calc dist (w.v040221 P y) (w.v886128.v896483 P n (w408918 β fun α m μ => c α * a α m μ) E)
      ≤ dist (w.v040221 P y) (w.v040221 P (w381257 Finset.univ fun α => c α • (J α).Y (U α))) +
        dist (w.v040221 P (w381257 Finset.univ fun α => c α • (J α).Y (U α)))
          (w.v886128.v896483 P n (w408918 β fun α m μ => c α * a α m μ) E) := dist_triangle _ _ _
    _ ≤ 20 * N * e + (21 * N * e + δ) := add_le_add ((w.w608838 P _ _).trans w590547) (hP E hE)
    _ = 41 * N * e + δ := by ring

theorem w490393 {ν : Type} [Fintype ν] [DecidableEq ν] (sc : w816080) {q : ν → ℕ}
    [∀ α, NeZero (q α)] {β : (L ≃ₐ[ℚ] L)} {a : ν → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ α, w.w223076 sc.ω β (q α) sc.n (a α) R B e τ ε) (ha : ∀ α, w849085 sc.n (a α))
    (U : ∀ α, w131897 → w778835 w.D (q α)) (hU : ∀ α, w369767 (U α)) (c : ν → ℝ≥0) (hc : ∀ α, c α ≤ 1)
    {N : ℕ} (hN : Fintype.card ν ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.w231743 sc.ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.w809109 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (w531659 : N * ε + δ ≤ 1 / 10) (w032394 : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (w297803 : N * B + w.w809109 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.w937997 sc (w408918 β fun α m μ => c α * a α m μ) (fun α => w.w623945 1 (U α))
      (w381257 Finset.univ fun α => c α • (J α).Y (U α)) := by
  obtain ⟨w850081, ⟨y, hy, w590547, _⟩, w318454⟩ :=
    w.w537734 J ha U hU c hc hN hN1 hR hB he he1 hε hδ hω hΛ (τ := τ)
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg w595136 he.le
  unfold w178017.w937997
  refine ⟨w850081, ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans w297803⟩, by linarith⟩, ?_⟩
  unfold w178017.w062698 at w318454
  refine v052466.w953472.mono _ w318454 w531659 fun P _ hP E hE => ?_
  unfold w883580.w178017.v896483 at hP
  exact (hP E ⟨hE.1, fun α τ' => (hE.2 α τ').trans hτ⟩).trans (by linarith)

end w178017

end w883580.Field.v690086


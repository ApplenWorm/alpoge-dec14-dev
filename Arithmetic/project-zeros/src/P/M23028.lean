module

public import P.M80458
public import P.M91504
public import P.M15920
public import P.M02951
public import P.M00967
public import P.M37888

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w954382
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w954854 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : Option ι → w354910 L) (q : Option ι → ℕ)
      [∀ i, NeZero (q i)] (X : ∀ i, w131897 → w778835 E.w.D (q i)), (Fintype.card (Option ι) : ℝ) ≤ E.Z ^ κ →
      (∀ i, E.w323743 m (a i) (q i)) → E.w295295 X →
      w530770 (E.v153280 (a none) (q none) (X none))
               (E.S.v040221 (E.w158919 (fun i => a (some i)) (fun i => q (some i)) (fun i => X (some i)))) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, w237077⟩ := w541013.v815277 (L := L) k
  obtain ⟨c₂, w985800⟩ := w541013.w033484 (L := L) κ
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m a q _ X hcard ha w513829
  have w371426 : E.v364617 c₁ := hE.mono (le_max_left _ _)
  have w463963 : E.v364617 c₂ := hE.mono (le_max_right _ _)
  have w512847 : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg (le_trans (by norm_num) E.w472339) κ
  let T' : w131897 → ∀ i : ι, w778835 E.w.D (q (some i)) := fun ω i => X (some i) ω
  have w254772 : w369767 (fun ω => (X none ω, T' ω)) :=
    w063112.w523873 w513829 (Equiv.piOptionEquivProd (β := fun o => w778835 E.w.D (q o)))
  have hJs : E.w295295 (fun i : ι => X (some i)) := w063112.w949131 (E := X none) (E' := T') w254772
  have hXs : ∀ i : ι, w369767 (X (some i)) :=
    fun i => ((w834876 (E := fun i : ι => X (some i))).1 hJs).1 i
  have hcs : (Fintype.card ι : ℝ) ≤ E.Z ^ κ := by
    have h := hcard
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one] at h
    linarith
  have w123776 : ∀ i : ι, w733139 E.w E.sc E.w229224 E.B m (a (some i)) :=
    fun i => ⟨(ha (some i)).1, (ha (some i)).2.1, E.g, E.w654594, E.w989337, (ha (some i)).2.2.2.1⟩
  set v := E.w158919 (fun i => a (some i)) (fun i => q (some i)) (fun i => X (some i))
  have w211637 : v050344 T' v :=
    w920300.v476373.w185167 hJs _ (fun i => E.ℛ.w252960 (X (some i)) (w123776 i) (ha (some i)).2.2.2.2 (hXs i))
      (fun i => E.ℛ.fix (X (some i)) (w123776 i) (ha (some i)).2.2.2.2 (hXs i))
  have w830639 : v050344 T' (0 : E.w.W.M.F) := fun g _ => by
    have h := w093033 g (∅ : Finset Empty) (fun j : Empty => (j.elim : E.w.W.M.F))
    simpa [w381257] using h
  have h0 : ∀ u : Empty → E.w.W.M.F, w381257 Finset.univ u = 0 := fun u => by simp [w381257]
  have htv : E.v970510 v := by
    have ht := w985800 E w463963 (μ := Empty) m (fun i => a (some i)) (fun i => q (some i)) (fun i => X (some i))
      (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hcs (by simpa using w512847) (fun i => ha (some i)) hXs
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    simp only [one_smul, h0, w903466.w360789] at ht
    exact ht
  have w846707 : E.v970510 0 := by
    have ht := w985800 E w463963 (ν := Empty) (μ := Empty) m (fun _ => 0) (fun _ => 1)
      (fun j => j.elim) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) (by simpa using w512847)
      (by simpa using w512847) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
      (fun j => j.elim) (fun j => j.elim)
    simpa only [h0, w903466.w360789] using ht
  have hs := w237077 E w371426 m (q none) (a none) (X none) T' 0 v (ha none) w254772 w830639 w211637 w846707 htv
  rw [w903466.w360789] at hs
  have w270027 : E.S.v040221 (0 : E.w.W.M.F) = 0 := by
    have h := w920300.w379801.w704844.w048352 E.S 0 (0 : E.w.W.M.F)
    simpa [zero_smul] using h
  have w772130 : w530770 (0 : E.S.R.F) (E.S.v040221 v) = 0 := by simp [w530770, w225675, dist_comm]
  rw [w270027, w772130, zero_add] at hs
  exact hs

end w920300.w541013.w954382

end

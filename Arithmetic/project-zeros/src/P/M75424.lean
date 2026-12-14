module

public import P.M91504
public import P.M75362

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w025866
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w984719 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b : ι → w354910 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)) (D : ∀ i, w131897 → w778835 E.w.D (E.P ^ r))
      (H : ∀ i, w131897 → w778835 E.w.D (E.w430760 r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.w323743 m (b i) (q i)) → (∀ i, E.v886155 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      w369767 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      dist (E.w158919 b q X ⊞₂ w851296 E.w.W (fun ω (i : ι) => D i ω))
        (E.w158919 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂
          w851296 E.w.W (fun ω (i : ι) => D i ω)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨κ + k + 6, ?_⟩
  intro E hE ι _ _ m r b q _ X D H hι hr w363919 w930558 w862835 hU
  obtain ⟨hcR, hZc, -⟩ := hE
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w404670 : 0 < E.sc.T := by linarith
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ w081952 (by omega)) hZc
  have hc : 1 ≤ E.w229224 := by omega
  have hXD : w369767 (v908891 (fun o (i : ι) => X i o) (fun o (i : ι) => D i o)) := by
    have h2 := w063112.w523873 hU (Equiv.prodAssoc _ _ _).symm
    exact w063112.w812984 (E' := fun o (i : ι) => H i o) h2
  have w085066 : ∀ i, w369767 (v908891 (X i) (D i)) := fun i => by
    have hb := w904530 ((Pi.evalAddMonoidHom (fun i => w778835 E.w.D (q i)) i).prodMap
      (Pi.evalAddMonoidHom (fun _ : ι => w778835 E.w.D (E.P ^ r)) i))
      (fun p => ⟨(Pi.single i p.1, Pi.single i p.2), by simp⟩)
    exact w357961.w080701.w369767.comp hXD hb
  have hX' : ∀ i, w369767 (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) := fun i =>
    w766061.w121644 (w085066 i)
  have hH : w357961.w080701.H (fun o (i : ι) => D i o) ≤ E.sc.T ^ 2 := by
    rw [w369767.H (w063112.w949131 hXD)]
    have hcard : (Fintype.card (ι → w778835 E.w.D (E.P ^ r)) : ℝ) =
        (((E.P : ℝ) ^ r) ^ Fintype.card E.w.D) ^ Fintype.card ι := by
      simp [ZMod.card, w883580.Field.w778835]
    rw [hcard, Real.log_pow, Real.log_pow, Real.log_pow]
    have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by
      have : 1 ≤ E.P := le_trans (by norm_num) E.w982104
      exact_mod_cast this
    have w011886 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
    have w409957 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
      have w683248 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := by simpa [w541013.P] using E.pow_le
      have h2 : Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z :=
        Real.log_le_log (by positivity) w683248
      rw [Real.log_pow] at h2
      exact h2.trans (Real.log_le_self (by linarith))
    calc (Fintype.card ι : ℝ) * ((Fintype.card E.w.D : ℝ) * ((r : ℝ) * Real.log (E.P : ℝ)))
        = (Fintype.card ι : ℝ) * r * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ E.Z ^ κ * E.Z ^ 3 * E.Z := by
          have h0 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) := by positivity
          have h1 : (Fintype.card ι : ℝ) * r ≤ E.Z ^ κ * E.Z ^ 3 :=
            mul_le_mul hι hr (by positivity) (by positivity)
          exact mul_le_mul h1 w409957 h0 (by positivity)
      _ = E.Z ^ (κ + 4) := by ring
      _ ≤ E.Z ^ (κ + k + 6) := pow_le_pow_right₀ w081952 (by omega)
      _ ≤ E.sc.T := hZc
      _ ≤ E.sc.T ^ 2 := le_self_pow₀ w857782 (by norm_num)
  have w069565 : ∀ i, v780494 (fun o => E.w.w623945 1 (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) o ≠
      (1 : 𝓞 L) * E.w.w623945 1 (X i) o + (fun (i : ι) (z : ι → w778835 E.w.D (E.P ^ r)) =>
        -(w883580.Field.w136914 (E.w.v072991 1) (z i))) i ((fun o (i : ι) => D i o) o)) ≤ E.sc.τ / 8 := by
    intro i
    have hind : w357961.w080701.Indep (X i) (fun ω => -(w883580.Field.w136914 (E.w.v072991 1) (D i ω))) :=
      (w250976.1 (w085066 i)).2.2.mono (fun ω ω' h => h) (fun ω ω' h => by rw [h])
    have hB : ∀ ω j, |(((E.w.v072991 1).repr (-(w883580.Field.w136914 (E.w.v072991 1) (D i ω))) j : ℤ) : ℝ)| ≤
        ((E.P ^ r : ℕ) : ℝ) := by
      intro ω j
      rw [map_neg, Finsupp.neg_apply, w766061.w465166]
      have := (D i ω j).val_lt
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact_mod_cast this.le
    have hp := w883580.Field.v690086.w993584.w984843.w155340 (E.w.v072991 1)
      (w063112.w812984 (w085066 i)) hind hB
    refine le_trans (le_of_eq ?_) (hp.trans (w766061.w547326 E (w930558 i) hc hZT))
    congr 1
    funext ω
    simp only [w883580.Field.v690086.w178017.w623945, one_mul, w766061.w853995 (E.w.v072991 1), ← sub_eq_add_neg]
  have hν : (Fintype.card ι : ℝ) ≤ E.sc.T :=
    le_trans hι (le_trans (pow_le_pow_right₀ w081952 (by omega : κ ≤ κ + k + 6)) hZc)
  have key := w920300.v476373.w632276 E.ℛ hν hc
    (fun i => ⟨(w363919 i).1, (w363919 i).2.1, E.g, E.w654594, E.w989337, (w363919 i).2.2.2.1⟩)
    (fun i => (w363919 i).2.2.2.2) (fun i => (w363919 i).2.2.2.2) (X := X)
    (X' := fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) hXD hX' hH (fun _ => 1)
    (fun _ => Or.inl rfl) (fun i z => -(w883580.Field.w136914 (E.w.v072991 1) (z i))) w069565
  unfold w541013.w158919
  rw [dist_comm]
  refine key.trans ?_
  obtain ⟨⟨⟨he, -⟩, -⟩, -⟩ := E.w654594
  have w019127 : 0 ≤ E.Z := by linarith
  have w630199 : E.Z ^ k * E.sc.T ^ 2 ≤ E.sc.T ^ E.w229224 := by
    calc E.Z ^ k * E.sc.T ^ 2 ≤ E.sc.T ^ k * E.sc.T ^ 2 := by gcongr
      _ = E.sc.T ^ (k + 2) := by ring
      _ ≤ E.sc.T ^ E.w229224 := pow_le_pow_right₀ w857782 (by omega)
  have w806963 : 0 < E.Z ^ k := by positivity
  calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.w229224)⁻¹ * E.sc.T ^ 2 := by gcongr
    _ ≤ (E.Z ^ k * E.sc.T ^ 2)⁻¹ * E.sc.T ^ 2 := by gcongr
    _ = (E.Z ^ k)⁻¹ := by field_simp

end w920300.w541013.w025866

end

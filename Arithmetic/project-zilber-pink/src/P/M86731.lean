module
public import P.M63480
public import P.M05607
public import P.M52545
public import P.M03106

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086.w469715
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {w255117 : κ → ℕ} [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734]

theorem w086172 {K : Type} [Field K] (W : w058570 K) {Γ Δ Δ' : Type} (Y : w131897 → Γ) {f : Γ → Δ}
    {g : Γ → Δ'} (h : Setoid.ker f = Setoid.ker g) :
    w851296 W (fun o => f (Y o)) = w851296 W (fun o => g (Y o)) := by
  apply w715882
  · intro ω ω' he
    exact (Setoid.ext_iff.mp h (Y ω) (Y ω')).mpr he
  · intro ω ω' he
    exact (Setoid.ext_iff.mp h (Y ω) (Y ω')).mp he

variable (D : w656129 w c c₁ k κ w255117 w875734) {X : κ × Fin D.N → w131897 → w778835 w.D w875734}

theorem w306254 (α : κ) : w255117 α = w.m0 * D.M α * D.v₁ := by
  rw [D.w387922 α]
  simp only [w656129.M, w656129.N₀]
  ring

theorem w285279 (α : κ) : w.m0 ≠ 0 ∧ D.M α ≠ 0 ∧ D.v₁ ≠ 0 ∧ D.v' α ≠ 0 := by
  have h1 : w255117 α ≠ 0 := NeZero.ne _
  have h2 : w875734 ≠ 0 := NeZero.ne _
  rw [w306254 D α] at h1
  rw [D.w228705 α] at h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; apply h1; simp [h]
  · intro h; apply h1; simp [h]
  · intro h; apply h1; simp [h]
  · intro h; apply h2; simp [h]

open Classical in
theorem w294880 (hX : w369767 fun o i => X i o) {p : v921748 L} (hp : p ∈ D.Ps ∪ D.P₂) :
    w381257 Finset.univ (fun i : κ × Fin D.N => (D.w392112 i.1 p).toNNReal • w851296 w.W (fun o =>
      (Ideal.Quotient.mk (D.w663594 p) (w.w623945 1 (fun o => w035907 (w255117 i.1) (X i o)) o),
        w847494 (D.Ω i.1) (w035907 (w255117 i.1) (X i o)), w625435 (w255117 i.1) (D.v' i.1) (X i o)))) = D.w637167 X p := by
  haveI : NeZero w.m0 := ⟨w.w949725.w768198.ne'⟩
  have w651203 := w834876.1 hX
  have w990265 : ∀ i : κ × Fin D.N, w704569 (D.w488433 X i) (X i) := by
    intro i ω ω' h
    simp only [w656129.w488433, w656129.w027634, w656129.w170613, w178017.w623945, h]
  unfold w656129.w637167
  by_cases hPs : p ∈ D.Ps
  · rw [if_pos hPs]
    unfold w392675
    refine congrArg (w381257 Finset.univ) (funext fun i => ?_)
    beta_reduce
    haveI : NeZero (D.M i.1) := ⟨(w285279 D i.1).2.1⟩
    haveI : NeZero D.v₁ := ⟨(w285279 D i.1).2.2.1⟩
    haveI : NeZero (D.v' i.1) := ⟨(w285279 D i.1).2.2.2⟩
    have w036893 : D.w392112 i.1 p = D.s i.1 p := by simp only [w656129.w392112, if_pos hPs]
    rw [w036893]
    congr 1
    have hι : p.1.ι ((w.m0 : ℕ) : 𝓞 L) ≠ 0 := by
      rw [map_natCast]
      intro h0
      rw [CharP.cast_eq_zero_iff (w637941 p.1.P) (p.1.P : ℕ)] at h0
      have hlt : (w.m0 : ℝ) < ((p.1.P : ℕ) : ℝ) := lt_of_le_of_lt w.w949725.w243462 (D.w890233 p hPs).2.1
      have hlt' : w.m0 < (p.1.P : ℕ) := by exact_mod_cast hlt
      exact absurd (Nat.le_of_dvd w.w949725.w768198 h0) (not_le.mpr hlt')
    have hn : D.w663594 p = RingHom.ker p.1.ι * Ideal.span {((w.m0 : ℕ) : 𝓞 L)} := by
      simp only [w656129.w663594, if_pos hPs]
    exact w086172 w.W (X i)
      (w596235 (w306254 D i.1) (D.w228705 i.1) (w.v072991 1) p.1.ι hι hn)
  · have hP2 : p ∈ D.P₂ := by
      rcases Finset.mem_union.1 hp with h | h
      · exact absurd h hPs
      · exact h
    rw [if_neg hPs]
    have hI : w380137 (D.w488433 X) := w883580.w380137.w318014 w651203.2 w990265
    have hL : ∀ i, Loc (D.w488433 X i) := fun i => Loc.w966344 (w651203.1 i).1 (w990265 i)
    calc _ = w392675 w.W (D.w488433 X) (D.a₂.toNNReal • 1) := by
          unfold w392675
          refine congrArg (w381257 Finset.univ) (funext fun i => ?_)
          haveI : NeZero (D.M i.1) := ⟨(w285279 D i.1).2.1⟩
          haveI : NeZero D.v₁ := ⟨(w285279 D i.1).2.2.1⟩
          haveI : NeZero (D.v' i.1) := ⟨(w285279 D i.1).2.2.2⟩
          have w036893 : D.w392112 i.1 p = D.a₂ := by simp only [w656129.w392112, if_neg hPs, if_pos hP2]
          rw [w036893, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
          congr 1
          have hn : D.w663594 p = Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)} := by
            simp only [w656129.w663594, if_neg hPs]
          exact w086172 w.W (X i)
            (w435321 (w306254 D i.1) (D.w228705 i.1) (w.v072991 1) ⟨D.u i.1, rfl⟩ hn)
      _ = D.a₂.toNNReal • w392675 w.W (D.w488433 X) 1 := w568908 w.W _ _
      _ = D.a₂.toNNReal • D.w335949 X := by
          rw [w231015 w.W hI hL]
          rfl

end w883580.Field.v690086.w469715

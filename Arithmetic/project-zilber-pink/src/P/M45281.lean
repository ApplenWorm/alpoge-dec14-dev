module
public import P.M66618
public import P.M34807
public import P.M03106
public import P.M74056

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field w883580

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w178017.w718519 (sc sc₁ : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ] [DecidableEq κ]
    {Lp : ℕ} (w785716 : κ → v298554 g Lp) (iA w563421 : κ → ℕ) {m0 v₁ q : ℕ} {M v' w255117 : κ → ℕ} [NeZero m0]
    [∀ k, NeZero (M k)] [NeZero v₁] [∀ k, NeZero (v' k)] [∀ k, NeZero (w255117 k)] [NeZero q]
    (hA : ∀ k, w255117 k = m0 * M k * v₁) (hq : ∀ k, q = w255117 k * v' k)
    (w412579 : ∀ k, w.w514595 sc₁ 1 (w255117 k) (g.w771401 (iA k) (w563421 k))) (JB : ∀ k, w.w514595 sc σ q ((w785716 k).w114037 (iA k)))
    (J : ∀ k, w.w464112 sc (M k) (fun τ' => (w148808 σ (g.w368565 (iA k) (w563421 k)) ((w785716 k).w924992 (iA k)) τ').w321324))
    {ρ : ℝ}
    (w776071 : ∀ k (Y : w131897 → w778835 w.D q), w369767 Y →
      dist (((w412579 k).Y (fun o => w035907 (w255117 k) (Y o)) ⊞₂ ((JB k).Y Y ⊞₂ w851296 w.W (fun o => w625435 (w255117 k) (v' k) (Y o)))) ⊞₂
          w851296 w.W (fun o => w050270 m0 (M k) v₁ (w255117 k) (Y o)))
        (w.w713064 (J k) (fun o => w645413 m0 (M k) (Y o)) ⊞₂ w851296 w.W (fun o => w521362 m0 (M k) (v₁ * v' k) (Y o))) ≤ ρ)
    (X : κ → w131897 → w778835 w.D q) (hX : w369767 fun o k => X k o) :
    dist ((w.v377735 w412579 (fun k o => w035907 (w255117 k) (X k o)) ⊞₂
          (w.v377735 JB X ⊞₂ w851296 w.W (fun o k => w625435 (w255117 k) (v' k) (X k o)))) ⊞₂
        w851296 w.W (fun o k => w050270 m0 (M k) v₁ (w255117 k) (X k o)))
      (w.w551967 J (fun k o => w645413 m0 (M k) (X k o)) ⊞₂ w851296 w.W (fun o k => w521362 m0 (M k) (v₁ * v' k) (X k o))) ≤
      ρ * Real.sqrt (Fintype.card κ) := by
  classical
  obtain ⟨w815779, w598021⟩ := w834876.1 hX
  have hcone : ∀ k, w848504 (w816920 w.tov166225 (X k)) := fun k => w471628 w.tov166225 (X k)
  have w800715 : ∀ k, w369767 (fun o => w035907 (w255117 k) (X k o)) := fun k =>
    w063112.w812984 (w790740 (hA k) (hq k) (w815779 k))
  have hmid : ∀ k, w369767 (fun o => w645413 m0 (M k) (X k o)) := fun k =>
    w063112.w812984 (w966404 (hA k) (hq k) (w815779 k))
  have w741467 : ∀ k, (w412579 k).Y (fun o => w035907 (w255117 k) (X k o)) ∈ w816920 w.tov166225 (X k) := fun k =>
    ⟨((w412579 k).fix _ (w800715 k)).mono (fun o o' h => congrArg (w035907 (w255117 k)) h), (w412579 k).w252960 _ (w800715 k)⟩
  have hfb : ∀ k, (JB k).Y (X k) ∈ w816920 w.tov166225 (X k) := fun k =>
    ⟨(JB k).fix _ (w815779 k), (JB k).w252960 _ (w815779 k)⟩
  have w707145 : ∀ k {Δ : Type} (f : w778835 w.D q → Δ), w851296 w.W (fun o => f (X k o)) ∈ w816920 w.tov166225 (X k) :=
    fun k Δ f => ⟨(w866599 (W := w.W) ((w598021.1 k).comp f)).mono (fun o o' h => congrArg f h),
      w386961 (W := w.W) ((w598021.1 k).comp f)⟩
  have hfm : ∀ k, w.w713064 (J k) (fun o => w645413 m0 (M k) (X k o)) ∈ w816920 w.tov166225 (X k) := fun k =>
    (hcone k).w381257 (s := Finset.univ) (u := fun τ' => (J k τ').Y (fun o => w645413 m0 (M k) (X k o)))
      (fun τ' _ => ⟨((J k τ').fix _ (hmid k)).mono (fun o o' h => congrArg (w645413 m0 (M k)) h), (J k τ').w252960 _ (hmid k)⟩)
  have hind : ∀ {Δ : κ → Type} (f : ∀ k, w778835 w.D q → Δ k), w380137 (fun k o => f k (X k o)) := fun f =>
    _root_.w883580.w380137.w318014 w598021 (fun k o o' h => congrArg (f k) h)
  have w046396 : ∀ {Δ : κ → Type} (f : ∀ k, w778835 w.D q → Δ k),
      w851296 w.W (fun o k => f k (X k o)) = w381257 Finset.univ (fun k => w851296 w.W (fun o => f k (X k o))) := fun f =>
    (w950493 w.tov166225 (V := fun k o => f k (X k o)) (hind f) (fun k => (w598021.1 k).comp (f k))).symm
  rw [w046396 (fun k x => w625435 (w255117 k) (v' k) x), w046396 (fun k x => w050270 m0 (M k) v₁ (w255117 k) x),
    w046396 (fun k x => w521362 m0 (M k) (v₁ * v' k) x)]
  unfold w178017.v377735 w178017.w551967
  have hT := fun k => w707145 k (w625435 (w255117 k) (v' k))
  have hC := fun k => w707145 k (w050270 m0 (M k) v₁ (w255117 k))
  have hR := fun k => w707145 k (w521362 m0 (M k) (v₁ * v' k))
  have w618193 := fun k => (hcone k).box _ (hfb k) _ (hT k)
  have w013814 := fun k => (hcone k).box _ (w741467 k) _ (w618193 k)
  rw [w532806 w.tov166225 w598021 _ _ hfb hT, w532806 w.tov166225 w598021 _ _ w741467 w618193,
    w532806 w.tov166225 w598021 _ _ w013814 hC, w532806 w.tov166225 w598021 _ _ hfm hR]
  have hsq := w780726 w.tov166225 w598021 _ _ (fun k => (hcone k).box _ (w013814 k) _ (hC k))
    (fun k => (hcone k).box _ (hfm k) _ (hR k))
  have hk := fun k => w776071 k (X k) (w815779 k)
  rcases isEmpty_or_nonempty κ with he | w713276
  · have h0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (hsq.trans (by simp))
    rw [h0]; simp
  · obtain ⟨k₀⟩ := w713276
    have hρ : 0 ≤ ρ := le_trans dist_nonneg (hk k₀)
    have hle := hsq.le.trans (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hk k) 2)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
    rw [mul_comm ρ]
    calc _ = Real.sqrt (dist _ _ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (Fintype.card κ * ρ ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (Fintype.card κ) * ρ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hρ]

end w883580.Field.v690086

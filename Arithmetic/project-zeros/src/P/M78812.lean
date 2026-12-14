module

public import P.M48366
public import P.M08298
public import P.M19271
public import P.M70864
public import P.M48550
public import P.M94734
public import P.M22128
public import P.M59184

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w504905 {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)]
    {A : w131897 → ∀ α, Γ α} {X : w131897 → ∀ α, Δ α} (h : w369767 (v908891 A X)) :
    (∀ α, w369767 fun o => (A o α, X o α)) ∧ w380137 fun α o => (A o α, X o α) := by
  have hu : w369767 (fun o (α : σ) => (A o α, X o α)) :=
    v477383.w723595 (f := fun p α => (p.1 α, p.2 α))
      (v477383.w546029
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }) _ h
  exact w834876.1 hu

theorem w215428 {qs Qs : σ → ℕ} [∀ α, NeZero (qs α)] [∀ α, NeZero (Qs α)]
    {as : σ → ℕ → ℝ → ℝ≥0} (hQ : ∀ α, (qs α : ℝ) * sc.T ^ 10 ≤ Qs α) (w869645 : ∀ α, Real.log (Qs α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : w841544 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : ∀ α, w.w514595 sc (Qs α) (as α)) {ζ : ∀ α, w551197 w sc (qs α) (as α)} (hζ : ∀ α, w464626 (ζ α)) :
    w623087 (v243971 1 qs (w889322.v361912 fun α => (J α).tow223076.tow889322)) (w889322.v361912 fun α => (ζ α).tow889322)
      (v670591 sc 1 * √(Fintype.card σ)) := by
  intro X hX
  obtain ⟨A, hA, w611673⟩ := w264918 (∀ α, ZMod (Qs α)) hX.1
  have w493827 : w369767 (v908891 X A) := w250976.2 ⟨hX, hA, w611673.symm⟩
  have w899075 : w369767 (v908891 A X) := w250976.2 ⟨hA, hX, w611673⟩
  obtain ⟨hcu, hci⟩ := w504905 w899075
  have hXs := (w834876 (E := fun α o => X o α)).1 hX
  have hAs := (w834876 (E := fun α o => A o α)).1 hA
  have w639781 : v050344 X ((w889322.v361912 fun α => (ζ α).tow889322).Y X) := (w889322.v361912 fun α => (ζ α).tow889322).fix X hX
  have w974297 : w521195 ((w889322.v361912 fun α => (ζ α).tow889322).Y X) := w518011 ((w889322.v361912 fun α => (ζ α).tow889322).mean X hX)
  have w651705 : w831599 X ((w889322.v361912 fun α => (ζ α).tow889322).Y X ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 A) =
      (w889322.v361912 fun α => (ζ α).tow889322).Y X :=
    w920300.v476208.w512242 w.A.tow058570 hX.1 hA.1 w611673.symm w974297 w639781 1
  show dist ((push (w690944 1 qs (w889322.v361912 fun α => (J α).tow223076.tow889322))).Y X) _ ≤ _
  rw [w870069 _ X A w493827, ← w651705]
  refine (v155653.w646289 X _ _).trans ?_
  show dist (w889322.w467756 (fun α => (J α).tow223076.tow889322) (fun o => w961946 (A o) (X o)) ⊞₂
      (1 : ℝ≥0) • w851296 w.A.tow058570 A)
    (w889322.w467756 (fun α => (ζ α).tow889322) X ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 A) ≤ _
  have hF : w851296 w.A.tow058570 A = w381257 Finset.univ fun α => w851296 w.A.tow058570 fun o => A o α :=
    (w950493 w.A hAs.2 fun α => (hAs.1 α).1).symm
  rw [one_smul, hF]
  set w975236 : ∀ α, w131897 → ZMod (Qs α) × ZMod (qs α) := fun α o => (A o α, X o α) with w123109
  set x : σ → w.A.M.F := fun α => (J α).Y (v156606 (fun o => A o α) (w136914 fun o => X o α)) with hx
  set x' : σ → w.A.M.F := fun α => (ζ α).Y fun o => X o α with hx'
  set f : σ → w.A.M.F := fun α => w851296 w.A.tow058570 fun o => A o α with hf
  have hS : ∀ α, (fun o => w961946 (A o) (X o) α) = v156606 (fun o => A o α) (w136914 fun o => X o α) := by
    intro α
    funext o
    simp [w961946, v156606, w136914]
  have w513829 : w889322.w467756 (fun α => (J α).tow223076.tow889322) (fun o => w961946 (A o) (X o)) = w381257 Finset.univ x := by
    unfold w889322.w467756
    refine congrArg _ (funext fun α => ?_)
    show (J α).Y _ = _
    rw [hS α]
  have w512847 : w889322.w467756 (fun α => (ζ α).tow889322) X = w381257 Finset.univ x' := rfl
  rw [w513829, w512847]
  have hmem : ∀ α, x α ∈ w816920 w.A (w975236 α) ∧ x' α ∈ w816920 w.A (w975236 α) ∧
      f α ∈ w816920 w.A (w975236 α) := by
    intro α
    have w238798 : w369767 fun o => A o α := hAs.1 α
    have w111153 : w369767 fun o => X o α := hXs.1 α
    have hind : Indep (fun o => A o α) (w136914 fun o => X o α) :=
      ((w250976 (E := fun o => A o α) (E' := fun o => X o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [w136914, h])
    have w240064 : w369767 (v156606 (fun o => A o α) (w136914 fun o => X o α)) := w357961.w080701.v887503.w515275 w238798 hind
    have w430589 : w704569 (v156606 (fun o => A o α) (w136914 fun o => X o α)) (w975236 α) := fun o o' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [v156606, w136914]
      rw [h1, h2]
    refine ⟨⟨((J α).fix _ w240064).mono w430589, (J α).mean _ w240064⟩,
      ⟨((ζ α).fix _ w111153).mono fun o o' h => (Prod.mk.inj h).2, (ζ α).mean _ w111153⟩,
      ⟨(w866599 w238798.1).mono fun o o' h => (Prod.mk.inj h).1, ?_⟩⟩
    simpa using w889322.w187570 (w := w) (1 : ℝ≥0) _ w238798
  have hxf : ∀ α, x α ⊞₂ f α ∈ w816920 w.A (w975236 α) := fun α =>
    ⟨w357961.w080701.w181844.w005887 (hmem α).1.1 (hmem α).2.2.1, by
      rw [w560912.w115079, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have w390425 : ∀ α, x' α ⊞₂ f α ∈ w816920 w.A (w975236 α) := fun α =>
    ⟨w357961.w080701.w181844.w005887 (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [w560912.w115079, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  rw [(w734171 w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    (w734171 w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2]
  have hsq := (w734171 w.A hci hxf w390425).1
  have w857782 : 1 ≤ sc.T := by linarith [sc.w487912]
  have w348468 : 0 < sc.T := by linarith
  have w082438 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have h3 := Real.sq_sqrt w348468.le
    have h2 : (2 : ℝ) ≤ √sc.T := by nlinarith [Real.sqrt_nonneg sc.T, sc.w487912]
    nlinarith [Real.sqrt_nonneg sc.T]
  have hcell : ∀ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ≤ 1 / sc.T := fun α =>
    (ζ α).cell (Qs α) (hQ α) ((w869645 α).trans w082438) (J α) (fun o => A o α) (fun o => X o α) (hcu α)
  have hT : 1 ≤ sc.T := by linarith [sc.w487912]
  have w404670 : 0 < sc.T := by linarith
  have w469865 : dist (w381257 Finset.univ fun α => x α ⊞₂ f α) (w381257 Finset.univ fun α => x' α ⊞₂ f α) ^ 2 ≤
      (1 / sc.T * √(Fintype.card σ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsq]
    calc ∑ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, (1 / sc.T) ^ 2 :=
          Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
      _ = (1 / sc.T) ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have w110546 : dist (w381257 Finset.univ fun α => x α ⊞₂ f α) (w381257 Finset.univ fun α => x' α ⊞₂ f α) ≤
      1 / sc.T * √(Fintype.card σ) := by
    have h := Real.sqrt_le_sqrt w469865
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h
  have w032394 : 1 / sc.T ≤ v670591 sc 1 := by
    unfold v670591
    have h1 : sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    rw [Real.rpow_neg_one] at h1
    rw [one_div]
    exact h1
  exact w110546.trans (mul_le_mul_of_nonneg_right w032394 (Real.sqrt_nonneg _))

end w920300.w648824

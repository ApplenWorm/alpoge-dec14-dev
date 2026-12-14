module

public import P.M58629
public import P.M85243
public import P.M24752
public import P.M52190
public import P.M93821
public import P.M67134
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

namespace w920300.v307400.w761928

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 w920300.w502244 w920300.v307400 w920300.v477383

theorem w146769 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {A : w131897 → ∀ α, Γ α} {X : w131897 → ∀ α, Δ α} (h : w369767 (v908891 A X)) :
    (∀ α, w369767 fun o => (A o α, X o α)) ∧ w380137 fun α o => (A o α, X o α) := by
  have hu : w369767 (fun o (α : σ) => (A o α, X o α)) :=
    v477383.w723595 (f := fun p α => (p.1 α, p.2 α))
      (v477383.w546029
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }) _ h
  exact w834876.1 hu

theorem w313609 {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0}
    (hQ : ∀ α, (N α : ℝ) * sc.T ^ 10 ≤ Q α) (w869645 : ∀ α, Real.log (Q α) ≤ sc.T / 2)
    (J : ∀ α, w.w514595 sc (Q α) (st α)) (ζ : ∀ α, w551197 w sc (N α) (st α))
    {B : w131897 → ∀ α, ZMod (Q α)} {W : w131897 → ∀ α, ZMod (N α)} (w739831 : w369767 (v908891 B W)) :
    dist (w889322.w467756 (fun α => (J α).tow223076.tow889322) (fun o => w961946 (B o) (W o)) ⊞₂
        (1 : ℝ≥0) • w851296 w.A.tow058570 B)
      (w889322.w467756 (fun α => (ζ α).tow889322) W ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 B) ≤
      1 / sc.T * √(Fintype.card σ) := by
  obtain ⟨hcu, hci⟩ := w146769 w739831
  have hB : w369767 B := (w250976.1 w739831).1
  have hW : w369767 W := (w250976.1 w739831).2.1
  have hWs := (w834876 (E := fun α o => W o α)).1 hW
  have hBs := (w834876 (E := fun α o => B o α)).1 hB
  have hF : w851296 w.A.tow058570 B = w381257 Finset.univ fun α => w851296 w.A.tow058570 fun o => B o α :=
    (w950493 w.A hBs.2 fun α => (hBs.1 α).1).symm
  rw [one_smul, hF]
  set w975236 : ∀ α, w131897 → ZMod (Q α) × ZMod (N α) := fun α o => (B o α, W o α) with w123109
  set x : σ → w.A.M.F := fun α => (J α).Y (v156606 (fun o => B o α) (w136914 fun o => W o α)) with hx
  set x' : σ → w.A.M.F := fun α => (ζ α).Y fun o => W o α with hx'
  set f : σ → w.A.M.F := fun α => w851296 w.A.tow058570 fun o => B o α with hf
  have hS : ∀ α, (fun o => w961946 (B o) (W o) α) = v156606 (fun o => B o α) (w136914 fun o => W o α) := by
    intro α
    funext o
    simp [w961946, v156606, w136914]
  have w513829 : w889322.w467756 (fun α => (J α).tow223076.tow889322) (fun o => w961946 (B o) (W o)) = w381257 Finset.univ x := by
    unfold w889322.w467756
    refine congrArg _ (funext fun α => ?_)
    show (J α).Y _ = _
    rw [hS α]
  have w512847 : w889322.w467756 (fun α => (ζ α).tow889322) W = w381257 Finset.univ x' := rfl
  rw [w513829, w512847]
  have hmem : ∀ α, x α ∈ w816920 w.A (w975236 α) ∧ x' α ∈ w816920 w.A (w975236 α) ∧
      f α ∈ w816920 w.A (w975236 α) := by
    intro α
    have w145841 : w369767 fun o => B o α := hBs.1 α
    have w841485 : w369767 fun o => W o α := hWs.1 α
    have hind : Indep (fun o => B o α) (w136914 fun o => W o α) :=
      ((w250976 (E := fun o => B o α) (E' := fun o => W o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [w136914, h])
    have w240064 : w369767 (v156606 (fun o => B o α) (w136914 fun o => W o α)) := w357961.w080701.v887503.w515275 w145841 hind
    have w430589 : w704569 (v156606 (fun o => B o α) (w136914 fun o => W o α)) (w975236 α) := fun o o' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [v156606, w136914]
      rw [h1, h2]
    refine ⟨⟨((J α).fix _ w240064).mono w430589, (J α).mean _ w240064⟩,
      ⟨((ζ α).fix _ w841485).mono fun o o' h => (Prod.mk.inj h).2, (ζ α).mean _ w841485⟩,
      ⟨(w866599 w145841.1).mono fun o o' h => (Prod.mk.inj h).1, ?_⟩⟩
    simpa using w889322.w187570 (w := w) (1 : ℝ≥0) _ w145841
  have hxf : ∀ α, x α ⊞₂ f α ∈ w816920 w.A (w975236 α) := fun α =>
    ⟨w357961.w080701.w181844.w005887 (hmem α).1.1 (hmem α).2.2.1, by
      rw [w560912.w115079, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have w390425 : ∀ α, x' α ⊞₂ f α ∈ w816920 w.A (w975236 α) := fun α =>
    ⟨w357961.w080701.w181844.w005887 (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [w560912.w115079, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  rw [(w734171 w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    (w734171 w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2]
  have hsq := (w734171 w.A hci hxf w390425).1
  have hcell : ∀ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ≤ 1 / sc.T := fun α =>
    (ζ α).cell (Q α) (hQ α) (w869645 α) (J α) (fun o => B o α) (fun o => W o α) (hcu α)
  have w404670 : 0 < sc.T := by linarith [sc.w487912]
  have w469865 : dist (w381257 Finset.univ fun α => x α ⊞₂ f α) (w381257 Finset.univ fun α => x' α ⊞₂ f α) ^ 2 ≤
      (1 / sc.T * √(Fintype.card σ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsq]
    calc ∑ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, (1 / sc.T) ^ 2 :=
          Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
      _ = (1 / sc.T) ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have h := Real.sqrt_le_sqrt w469865
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h

theorem w477495 (hS : w416668) :
    ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (ζ : ∀ α, w551197 w sc (N α) (st α)) (w716763 : ℝ), 2 ≤ w716763 →
      w152899 e N (|u| * w716763) 1 →
      v477383.w623087 (w828377 e (fun α => (J α).tow223076.tow889322) u N) (w479061 e (fun α => (ζ α).tow889322) u)
        (√(Fintype.card σ) * (5 * √(10 * Real.log w716763 / w716763) + 10 / sc.T)) := by
  refine ⟨10, ?_⟩
  intro w sc g _ _ Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H w181343 J u _ ζ w716763 w605446 w328243 Z w512847
  have hT : 100 ≤ sc.T := sc.w487912
  have w857782 : 1 ≤ sc.T := by linarith
  have w404670 : 0 < sc.T := by linarith
  have w586426 : ∀ α, (N α : ℝ) * sc.T ^ 10 ≤ Q α := w181343.w118401
  have w481416 : ∀ α, (N α : ℝ) * sc.T ^ 8 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) (Nat.cast_nonneg _)) (w586426 α)
  have w869645 : ∀ α, Real.log (Q α) ≤ sc.T / 2 := fun α => (w181343.w328857 α).trans (by linarith)
  obtain ⟨B', hB', w987637⟩ := w264918 (∀ α, ZMod (Q α)) w512847.1
  have w182151 : w369767 (v908891 B' Z) := w250976.2 ⟨hB', w512847, w987637⟩
  obtain ⟨B, w739831, hrel, w995398⟩ := w300622.w482675 w e u w605446 hT w328243 w481416 B' Z w182151
  have hB : w369767 B := (w250976.1 w739831).1
  have w892869 : Indep Z B :=
    ((w250976.1 w739831).2.2.mono (fun o o' h => h) (fun o o' h => (e.w381272 u).injective h)).symm
  have hcell : (w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z =
      w831599 Z (w889322.w467756 (fun α => (J α).tow223076.tow889322) (fun o => w961946 (B o) (e.w381272 u (Z o))) ⊞₂
        (1 : ℝ≥0) • w851296 w.A.tow058570 B') := by
    rw [w828377, w889322.w636330 _ B' Z w182151]
    have w167635 : (fun o => e.w381272 u (w961946 (B' o) (Z o))) = fun o => w961946 (B o) (e.w381272 u (Z o)) :=
      funext hrel
    show w831599 Z (w889322.w467756 (fun α => (J α).tow223076.tow889322) (fun o => e.w381272 u (w961946 (B' o) (Z o))) ⊞₂
      (1 : ℝ≥0) • w851296 w.A.tow058570 fun o => B' o) = _
    rw [w167635]
  have w347187 : w521195 ((w479061 e (fun α => (ζ α).tow889322) u).Y Z) :=
    w518011 ((w479061 e (fun α => (ζ α).tow889322) u).mean Z w512847)
  have w651705 : w831599 Z (w889322.w467756 (fun α => (ζ α).tow889322) (fun o => e.w381272 u (Z o)) ⊞₂
      (1 : ℝ≥0) • w851296 w.A.tow058570 B) = w889322.w467756 (fun α => (ζ α).tow889322) (fun o => e.w381272 u (Z o)) :=
    w920300.v476208.w512242 w.A.tow058570 w512847.1 hB.1 w892869 w347187 ((w479061 e (fun α => (ζ α).tow889322) u).fix Z w512847) 1
  show dist ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z) ((w479061 e (fun α => (ζ α).tow889322) u).Y Z) ≤ _
  rw [hcell]
  change dist _ (w889322.w467756 (fun α => (ζ α).tow889322) (fun o => e.w381272 u (Z o))) ≤ _
  rw [← w651705]
  refine (v155653.w646289 Z _ _).trans ?_
  have h1 : ∀ P : w.A.M.F, dist (P ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 B') (P ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 B) ≤
      dist (w851296 w.A.tow058570 B') (w851296 w.A.tow058570 B) := fun P => by
    rw [one_smul, one_smul]
    exact (w933315 _ _ _ _).trans (by rw [dist_self, zero_add])
  have h2 := w313609 w586426 w869645 J ζ w739831
  refine (dist_triangle _ (w889322.w467756 (fun α => (J α).tow223076.tow889322) (fun o => w961946 (B o) (e.w381272 u (Z o))) ⊞₂
    (1 : ℝ≥0) • w851296 w.A.tow058570 B) _).trans ?_
  refine (add_le_add (h1 _) h2).trans ?_
  have hM := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  have hϖ := Real.sqrt_nonneg (10 * Real.log w716763 / w716763)
  have h5 : 5 / sc.T ≤ 10 / sc.T := div_le_div_of_nonneg_right (by norm_num) w404670.le
  calc dist (w851296 w.A.tow058570 B') (w851296 w.A.tow058570 B) + 1 / sc.T * √(Fintype.card σ)
      ≤ √(Fintype.card σ) * (4 * √(10 * Real.log w716763 / w716763) + 4 / sc.T) + 1 / sc.T * √(Fintype.card σ) := by
        linarith
    _ = √(Fintype.card σ) * (4 * √(10 * Real.log w716763 / w716763) + 5 / sc.T) := by ring
    _ ≤ √(Fintype.card σ) * (5 * √(10 * Real.log w716763 / w716763) + 10 / sc.T) :=
        mul_le_mul_of_nonneg_left (by linarith) hM

end w920300.v307400.w761928

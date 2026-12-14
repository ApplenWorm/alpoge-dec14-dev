import P.M57049

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w716763
open Filter Topology
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : ι → E → E} {p : E} {F G : E → ℂ} {x : ι} {σ : ℂ ≃+* ℂ}

theorem w625784 (u w : List ι) : w636601 V (u ++ w) F = w636601 V u (w636601 V w F) := List.foldr_append
theorem w036388 (h : F =ᶠ[𝓝 p] G) : w269440 V x F =ᶠ[𝓝 p] w269440 V x G := (h.fderiv (𝕜 := ℂ)).mono fun q e => by rw [w269440, w269440, e]
theorem w879997 (h : F =ᶠ[𝓝 p] G) (w : List ι) : w636601 V w F =ᶠ[𝓝 p] w636601 V w G := by
  induction w with
  | nil => exact h
  | cons _ _ ih => exact w036388 ih
theorem w967150 (a : ℂ) : w269440 V x (fun _ => a) = 0 := funext fun q => by simp [w269440]
theorem w493598 (a : AnalyticAt ℂ F p) (b : AnalyticAt ℂ G p) : w269440 V x (F + G) =ᶠ[𝓝 p] w269440 V x F + w269440 V x G :=
  (a.eventually_analyticAt.and b.eventually_analyticAt).mono fun q h => by
    rw [w269440, fderiv_add h.1.differentiableAt h.2.differentiableAt]; rfl
theorem w837436 (a : AnalyticAt ℂ F p) (b : AnalyticAt ℂ G p) : w269440 V x (F * G) =ᶠ[𝓝 p] F * w269440 V x G + G * w269440 V x F :=
  (a.eventually_analyticAt.and b.eventually_analyticAt).mono fun q h => by
    rw [w269440, fderiv_mul h.1.differentiableAt h.2.differentiableAt]; rfl
theorem w226948 (v : AnalyticAt ℂ (V x) p) (a : AnalyticAt ℂ F p) : AnalyticAt ℂ (w269440 V x F) p :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ a.fderiv v
theorem w338298 (v : ∀ x, AnalyticAt ℂ (V x) p) (a : AnalyticAt ℂ F p) (w : List ι) : AnalyticAt ℂ (w636601 V w F) p := by
  induction w with
  | nil => exact a
  | cons _ _ ih => exact w226948 (v _) ih

inductive w467740 (Γ : Set (E → ℂ)) (p : E) : ℕ → ℕ → (E → ℂ) → Prop
  | gen {g} : g ∈ Γ → w467740 Γ p 1 1 g
  | zero : w467740 Γ p 0 0 0
  | add {N N' d F G} : w467740 Γ p N d F → w467740 Γ p N' d G → w467740 Γ p (N + N') d (F + G)
  | mul {N N' d d' F G} : w467740 Γ p N d F → w467740 Γ p N' d' G → w467740 Γ p (N * N') (d + d') (F * G)
  | mono {N N' d d' F G} : w467740 Γ p N d F → N ≤ N' → d ≤ d' → F =ᶠ[𝓝 p] G → w467740 Γ p N' d' G
variable {Γ : Set (E → ℂ)} {N d M : ℕ}
theorem w467740.w464246 (a : ∀ g ∈ Γ, AnalyticAt ℂ g p) (h : w467740 Γ p N d F) : AnalyticAt ℂ F p := by
  induction h with
  | gen m => exact a _ m
  | zero => exact analyticAt_const
  | add _ _ u v => exact u.add v
  | mul _ _ u v => exact u.mul v
  | mono _ _ _ e u => exact u.congr e
theorem w467740.v509008 {S : Subring ℂ} (a : ∀ g ∈ Γ, g p ∈ S) (h : w467740 Γ p N d F) : F p ∈ S := by
  induction h with
  | gen m => exact a _ m
  | zero => exact zero_mem S
  | add _ _ u v => exact add_mem u v
  | mul _ _ u v => exact mul_mem u v
  | mono _ _ _ e u => exact e.eq_of_nhds ▸ u
theorem w467740.le {R : ℝ} (r : 1 ≤ R) (a : ∀ g ∈ Γ, ‖σ (g p)‖ ≤ R) (h : w467740 Γ p N d F) : ‖σ (F p)‖ ≤ N * R ^ d := by
  induction h with
  | gen m => simpa using a _ m
  | zero => simp
  | add _ _ u v => rw [Pi.add_apply, map_add, Nat.cast_add, add_mul]; exact norm_add_le_of_le u v
  | mul _ _ u v =>
    rw [Pi.mul_apply, map_mul, Nat.cast_mul, pow_add, mul_mul_mul_comm]; exact norm_mul_le_of_le u v
  | mono _ i j e u => exact e.eq_of_nhds ▸ u.trans (by gcongr)
theorem w467740.w269440 (a : ∀ g ∈ Γ, AnalyticAt ℂ g p) (b : ∀ g ∈ Γ, w467740 Γ p M M (w269440 V x g)) (h : w467740 Γ p N d F) :
    w467740 Γ p (N * d * M) (d + M) (w269440 V x F) := by
  induction h with
  | gen m => exact (b _ m).mono (by omega) (by omega) .rfl
  | zero => exact w467740.zero.mono zero_le zero_le (w967150 0).symm.eventuallyEq
  | add s t u v => exact (u.add v).mono (le_of_eq (by ring)) le_rfl (w493598 (s.w464246 a) (t.w464246 a)).symm
  | mul s t u v =>
    exact ((s.mul v).add ((t.mul u).mono le_rfl (by omega) .rfl)).mono (le_of_eq (by ring)) (by omega)
      (w837436 (s.w464246 a) (t.w464246 a)).symm
  | mono _ i j e u => exact u.mono (by gcongr) (by omega) (w036388 e)

theorem w569409 : w563564 := by
  rintro E ι _ _ _ V v p F ⟨m, u, i₀, e, h⟩ s
  choose P hP using fun i => (h i).2
  let Γ := fun b : Finset ℂ => Set.range (fun i q => u q i) ∪ Function.const E '' b
  have k : ∀ Q : MvPolynomial (Fin m) ℂ, ∀ᶠ b in atTop, ∀ᶠ N in atTop, w467740 (Γ b) p N N fun q => MvPolynomial.eval (u q) Q := by
    have l : ∀ {b N d F G}, w467740 (Γ b) p N d F → F = G → ∀ᶠ N in atTop, w467740 (Γ b) p N N G := fun h e =>
      ((eventually_ge_atTop _).and (eventually_ge_atTop _)).mono fun _ c => h.mono c.1 c.2 e.eventuallyEq
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => exact (eventually_ge_atTop {a}).mono fun b c => l (.gen (.inr ⟨a, c (Finset.mem_singleton_self a), rfl⟩))
              (funext fun q => (MvPolynomial.eval_C a).symm)
    | add _ _ i j => exact (i.and j).mono fun b c => (c.1.and c.2).exists.elim fun _ c => l (c.1.add c.2)
                      (funext fun q => (map_add _ _ _).symm)
    | mul_X _ n i => exact i.mono fun b c => c.exists.elim fun _ c => l (c.mul (.gen (.inl ⟨n, rfl⟩)))
                      (funext fun q => by simp)
  obtain ⟨b, w747348, w583709⟩ := ((eventually_all.2 fun i => (eventually_all_finset s).2 fun x _ => k (P i x)).and
    (eventually_all.2 fun i => eventually_ge_atTop {u p i})).exists
  obtain ⟨M, hM⟩ := (eventually_all.2 fun i => (eventually_all_finset s).2 (w747348 i)).exists
  have g : ∀ g ∈ Γ b, AnalyticAt ℂ g p ∧ g p ∈ b ∧ ∀ x ∈ s, w467740 (Γ b) p M M (w269440 V x g) := by
    rintro _ (⟨i, rfl⟩ | ⟨a, m, rfl⟩)
    · exact ⟨(h i).1, w583709 i (Finset.mem_singleton_self _), fun x c => (hM i x c).mono le_rfl le_rfl (hP i x).symm⟩
    · exact ⟨analyticAt_const, m, fun x _ => w467740.zero.mono zero_le zero_le (w967150 a).symm.eventuallyEq⟩
  have j : ∀ w : List ι, (∀ x ∈ w, x ∈ s) → w467740 (Γ b) p (((M + 1) ^ 2) ^ (w.length + 1) * w.length.factorial)
      ((M + 1) * (w.length + 1)) (w636601 V w F) := fun w c => by
    induction w with
    | nil => exact (w467740.gen (.inl ⟨i₀, rfl⟩)).mono (Nat.succ_le_of_lt (by positivity)) (by simp) e.symm
    | cons x w ih =>
      refine ((ih fun y m => c y (.tail _ m)).w269440 (fun a m => (g a m).1) fun a m => (g a m).2.2 x (c x (.head _))).mono
        ((Nat.mul_le_mul_left _ M.le_succ).trans_eq ?_) ?_ .rfl
      · rw [List.length_cons, Nat.factorial_succ, Nat.succ_eq_add_one]; ring
      · rw [List.length_cons, mul_add_one _ (w.length + 1)]; omega
  refine ⟨b, fun w c => (j w c).v509008 fun a m => Subring.subset_closure (g a m).2.1, fun R =>
    ⟨(M + 1) ^ 2 * max R 1 ^ (M + 1), fun σ r w c => ((j w c).le (le_max_right R 1) fun a m =>
      (r _ (g a m).2.1).trans (le_max_left _ _)).trans_eq ?_⟩⟩
  rw [mul_pow, pow_mul]; push_cast; ring

end w581521.w240050.w716763

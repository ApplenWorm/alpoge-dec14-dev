module
public import P.M37836
public import P.M86660
public import P.M24216
public import P.M17198
public import P.M73749
public import P.M62551

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893.w202097
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.v349236.w785909 w063112

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : w541013 L}

section w696525

variable {S : w923560} {D : Type} [Fintype D] [DecidableEq D]

theorem w363558 (X : w673210 S D) : w704569 (X.X 0) (v908891 X.w110366 X.V) := by
  intro ω ω' h
  simp only [v908891, Prod.mk.injEq] at h
  funext c
  simp [w673210.X, w673210.w627666, w673210.T, h.1, h.2]

theorem w308716 (X : w673210 S D) {ω ω' : w131897} (w911548 : X.w110366 ω = X.w110366 ω') (hV : X.V ω = X.V ω')
    (hA : X.A ω = X.A ω') : ∀ j, X.T j ω = X.T j ω' ∧ X.w627666 j ω = X.w627666 j ω' := by
  have w366542 : ∀ j, X.w627666 j ω = X.w627666 j ω' := by
    intro j
    funext c
    simp only [w673210.w627666, hV, hA]
  intro j
  refine ⟨?_, w366542 j⟩
  induction j with
  | zero =>
    funext c
    simp only [w673210.T, w911548]
  | succ j ih =>
    funext c
    simp only [w673210.T, ih, w366542 j]

theorem w766535 (X : w673210 S D) {ω ω' : w131897} (w911548 : X.w110366 ω = X.w110366 ω') (hV : X.V ω = X.V ω')
    (hA : X.A ω = X.A ω') (j : ℕ) : X.X' j ω = X.X' j ω' := by
  obtain ⟨w404670, ha0⟩ := w308716 X w911548 hV hA j
  obtain ⟨w857782, w350689⟩ := w308716 X w911548 hV hA (j + 1)
  funext c
  simp only [w673210.X', w673210.X, w404670, ha0, w857782, w350689]

end w696525

theorem w560302 (hH : v690086.w416668 L) : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w168529,
    ∀ j < F.S.r, w355524 E.w.toExt {w603824 F j} {F.B, wt F j} := by
  refine ⟨0, fun E _ F j hj => ?_⟩
  let w271445 : Fin F.S.r := ⟨j, hj⟩
  let T : w131897 → w778835 E.w.D F.S.w245590 := fun ω => F.X.U ω w271445
  let T' : w131897 → w778835 E.w.D F.S.Ω × w778835 E.w.D F.S.w211167 × ((i : Fin F.S.r) → w778835 E.w.D (F.S.N ((i : ℕ) + 1))) ×
      ({i : Fin F.S.r // i ≠ w271445} → w778835 E.w.D F.S.w245590) :=
    fun ω => (F.X.w110366 ω, F.X.V ω, F.X.A ω, fun i => F.X.U ω i)
  let e0 := Equiv.piSplitAt w271445 (fun _ : Fin F.S.r => w778835 E.w.D F.S.w245590)
  let e : (w778835 E.w.D F.S.Ω × w778835 E.w.D F.S.w211167 × ((i : Fin F.S.r) → w778835 E.w.D (F.S.N ((i : ℕ) + 1))) ×
      (Fin F.S.r → w778835 E.w.D F.S.w245590)) ≃ (w778835 E.w.D F.S.w245590 × (w778835 E.w.D F.S.Ω × w778835 E.w.D F.S.w211167 ×
      ((i : Fin F.S.r) → w778835 E.w.D (F.S.N ((i : ℕ) + 1))) × ({i : Fin F.S.r // i ≠ w271445} → w778835 E.w.D F.S.w245590))) :=
    { toFun := fun p => ((e0 p.2.2.2).1, (p.1, p.2.1, p.2.2.1, (e0 p.2.2.2).2))
      invFun := fun p => (p.2.1, p.2.2.1, p.2.2.2.1, e0.symm (p.1, p.2.2.2.2))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hP : w369767 (v908891 T T') := w063112.w523873 F.X.w405995 e
  obtain ⟨-, hT', -⟩ := w250976.1 hP
  have hU : w369767 F.X.U := by
    obtain ⟨-, w118877, -⟩ := w250976.1 (F.X.w405995 : w369767 (v908891 F.X.w110366 (v908891 F.X.V (v908891 F.X.A F.X.U))))
    obtain ⟨-, hAU, -⟩ := w250976.1 w118877
    exact (w250976.1 hAU).2.1
  have w399732 : ∀ k (hk : k < F.S.r), w369767 fun ω => F.X.U ω ⟨k, hk⟩ := fun k hk => (w834876.1 hU).1 ⟨k, hk⟩
  have w123776 : ∀ k, w733139 E.w E.sc E.w229224 E.B F.m' (F.e k) := fun k =>
    ⟨F.w562341.trans F.w206267, F.w881334, E.g, E.w654594, E.w989337, w346616.w205903.w608962 F k⟩
  have hcone := (w140289 (X := E.w.W.M.F) T').1
  have hoff : ∀ k, k ≠ j → v050344 T' (w603824 F k) := by
    intro k hkj
    by_cases hk : k < F.S.r
    · have w990265 : w704569 (fun ω => F.X.U ω ⟨k, hk⟩) T' := by
        intro ω ω' h
        have w713276 : (⟨k, hk⟩ : Fin F.S.r) ≠ w271445 := fun h' => hkj (congrArg Fin.val h')
        exact congrArg (fun p => p.2.2.2 ⟨⟨k, hk⟩, w713276⟩) h
      rw [w603824, dif_pos hk]
      exact v050344.mono (E.ℛ.fix _ (w123776 k) F.w243707 (w399732 k hk)) w990265
    · rw [w603824, dif_neg hk]
      exact hcone.zero
  have hX' : ∀ i : ℕ, w704569 (F.X.X' i) T' := by
    intro i ω ω' h
    simp only [T', Prod.mk.injEq] at h
    exact w766535 F.X h.1 h.2.1 h.2.2.1 i
  have w240723 : v050344 T' F.w653813 := by
    refine hcone.w381257 fun i _ => hcone.smul _ _ ?_
    exact v050344.mono (w866599 (hT'.1.w966344 (hX' i))) (hX' i)
  have w326185 : v050344 T' (w344057 F (j + 1)) := hcone.w381257 fun i _ => hoff _ (by omega)
  have w966046 : w369767 (F.X.X 0) := by
    have h0 := F.X.w536483 0 (Nat.zero_le _)
    have h1 := (w250976.1 (w250976.1 h0).2.1).1
    exact (w834876.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have w161427 : w733139 E.w E.sc E.w229224 E.B F.m (E.w740982 F.v) :=
    ⟨F.w988617.1, F.w988617.2.1, E.g, E.w654594, E.w989337, F.w988617.2.2.2.1⟩
  have hfB : w704569 (F.X.X 0) T' := by
    intro ω ω' h
    simp only [T', Prod.mk.injEq] at h
    exact w363558 F.X ω ω' (by simp only [v908891, Prod.mk.injEq]; exact ⟨h.1, h.2.1⟩)
  have hB : v050344 T' F.B := v050344.mono (E.ℛ.fix (F.X.X 0) w161427 F.w988617.2.2.2.2 w966046) hfB
  have hR : v050344 T (w603824 F j) := by
    rw [w603824, dif_pos hj]
    exact E.ℛ.fix _ (w123776 j) F.w243707 (w399732 j hj)
  refine w920300.w379801.w640158 hP ?_ ?_
  · intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    exact hR
  · intro z hz
    rcases hz with rfl | hz
    · exact hB
    · rw [Set.mem_singleton_iff.1 hz]
      exact hcone.box _ w326185 _ (hcone.smul _ _ w240723)

end w920300.w541013.w262893.w202097

end

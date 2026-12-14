module
public import P.M09698
public import P.M41127
public import P.M70864
public import P.M48550
public import P.M38826
public import P.M59184
public import P.M22128
public import P.M30674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w125510

open w883580 w357961 w357961.w080701 w903466 w920300.Filter

private theorem w794013 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {A : w131897 → ∀ α, Γ α} {X : w131897 → ∀ α, Δ α} (h : w369767 (v908891 A X)) :
    (∀ α, w369767 fun o => (A o α, X o α)) ∧ w380137 fun α o => (A o α, X o α) := by
  have hu : w369767 (fun o (α : σ) => (A o α, X o α)) :=
    w369767.comp h (f := fun p α => (p.1 α, p.2 α))
      (w546029
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  exact w834876.1 hu

theorem w948080 {w : w883580.w178017} {sc : w816080} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (w536022 κ m → ℤ)}
    {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {a : w536022 κ m → ℕ → ℝ → ℝ≥0}
    (J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (a α)) {Q₂ : w536022 κ m → ℕ} [∀ α, NeZero (Q₂ α)]
    (J₂ : ∀ α : w536022 κ m, w.w514595 sc (Q₂ α) (a α)) (w802026 : ∀ α : w536022 κ m, 4 * (Q α.2 : ℝ) ≤ sc.τ * Q₂ α)
    (hcard : ∀ α : w536022 κ m, (Q₂ α : ℝ) ≤ Real.exp sc.T) {w223642 t : ℝ}
    (w279686 : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) (ht : ∀ i, w223642 / Q i ≤ t) (w404545 : t ≤ 1 / 4)
    (B' : w131897 → w231710 (κ := κ) Q) (X : w131897 → w799124 𝓔 N) (D : w131897 → ∀ α : w536022 κ m, ZMod (Q₂ α))
    (hU : w369767 (v908891 D (v908891 B' X))) :
    dist ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y (fun o => w345773 1 (B' o) (X o)) ⊞₂ w851296 w.A.tow058570 D)
      ((w889322.v361912 fun α => (J₂ α).tow223076.tow889322).Y (fun o α => D o α + (((B' o α).val : ℕ) : ZMod (Q₂ α)) +
          ((w877402 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α))) ⊞₂ w851296 w.A.tow058570 D) ≤
      √(Fintype.card (w536022 κ m) : ℝ) * (50 * sc.e) +
        Fintype.card (w536022 κ m) * (20 * sc.e + 20 * w176568 (2 * t + 2 * sc.τ) sc.T) := by
  classical
  set M : ℝ := (Fintype.card (w536022 κ m) : ℝ) with hM
  obtain ⟨hD, hBX, w793388⟩ := (w250976 (E := D) (E' := v908891 B' X)).1 hU
  obtain ⟨hB', hX, hB'X⟩ := (w250976 (E := B') (E' := X)).1 hBX
  set V : w131897 → w231710 (κ := κ) Q := fun o => w345773 1 (B' o) (X o) with hV
  have w406998 : w369767 V := v477383.w723595 w889345 _ hBX
  have w737560 : w704569 V (v908891 B' X) := fun o o' h => by
    have h1 : B' o = B' o' := congrArg Prod.fst h
    have h2 : X o = X o' := congrArg Prod.snd h
    show w345773 1 (B' o) (X o) = w345773 1 (B' o') (X o')
    rw [h1, h2]
  have w415589 : Indep V D := w793388.symm.mono w737560 (w063112.w656511 D)
  have w149565 : w369767 (v908891 D V) := w250976.2 ⟨hD, w406998, w415589.symm⟩
  obtain ⟨hcu, hci⟩ := w794013 w149565
  have hDs := (w834876 (E := fun α o => D o α)).1 hD
  have hVs := (w834876 (E := fun α o => V o α)).1 w406998
  have w495367 := (w834876 (E := fun α o => B' o α)).1 hB'
  have hF : w851296 w.A.tow058570 D = w381257 Finset.univ fun α => w851296 w.A.tow058570 fun o => D o α :=
    (w950493 w.A hDs.2 fun α => (hDs.1 α).1).symm
  set W : ∀ α : w536022 κ m, w131897 → ZMod (Q₂ α) := fun α => v156606 (fun o => D o α) (w136914 fun o => V o α) with hW
  have hDiv : ∀ α : w536022 κ m, Indep (fun o => D o α) (w136914 fun o => V o α) := fun α =>
    ((w250976 (E := fun o => D o α) (E' := fun o => V o α)).1 (hcu α)).2.2.mono
      (fun o o' h => h) (fun o o' h => by simp only [w136914, h])
  have w527015 : ∀ α, w369767 (W α) := fun α => w357961.w080701.v887503.w515275 (hDs.1 α) (hDiv α)
  set W₂ : ∀ α : w536022 κ m, w131897 → ZMod (Q₂ α) := fun α o => D o α + (((B' o α).val : ℕ) : ZMod (Q₂ α)) +
    ((w877402 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α)) with hW₂
  have w638232 : ∀ α, w369767 (W₂ α) := fun α => by
    have hi : Indep (fun o => D o α) (fun o => ((B' o α).val : ℤ) + w877402 𝓔 N (X o) α) :=
      w793388.mono (fun o o' h => by simp only [h]) (fun o o' h => by
        have h1 : B' o = B' o' := congrArg Prod.fst h
        have h2 : X o = X o' := congrArg Prod.snd h
        simp only [h1, h2])
    have h := w357961.w080701.v887503.w515275 (hDs.1 α) hi
    convert h using 1
    funext o
    simp only [hW₂, v156606]
    push_cast
    ring
  set x : w536022 κ m → w.A.M.F := fun α => (J α).Y fun o => V o α with hx
  set y : w536022 κ m → w.A.M.F := fun α => (J₂ α).Y (W α) with hy
  set z : w536022 κ m → w.A.M.F := fun α => (J₂ α).Y (W₂ α) with hz
  set w461042 : w536022 κ m → w.A.M.F := fun α => w851296 w.A.tow058570 fun o => D o α with w369937
  have hgoal : dist ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y (fun o => w345773 1 (B' o) (X o)) ⊞₂
        w851296 w.A.tow058570 D)
      ((w889322.v361912 fun α => (J₂ α).tow223076.tow889322).Y (fun o α => D o α + (((B' o α).val : ℕ) : ZMod (Q₂ α)) +
          ((w877402 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α))) ⊞₂ w851296 w.A.tow058570 D) =
      dist (w381257 Finset.univ x ⊞₂ w381257 Finset.univ w461042) (w381257 Finset.univ z ⊞₂ w381257 Finset.univ w461042) := by
    rw [hF]; rfl
  rw [hgoal]
  set w975236 : ∀ α : w536022 κ m, w131897 → ZMod (Q₂ α) × ZMod (Q α.2) := fun α o => (D o α, V o α) with w123109
  have hmem : ∀ α, x α ∈ w816920 w.A (w975236 α) ∧ y α ∈ w816920 w.A (w975236 α) ∧
      w461042 α ∈ w816920 w.A (w975236 α) := by
    intro α
    refine ⟨⟨((J α).fix _ (hVs.1 α)).mono fun o o' h => congrArg Prod.snd h, (J α).mean _ (hVs.1 α)⟩,
      ⟨((J₂ α).fix _ (w527015 α)).mono fun o o' h => ?_, (J₂ α).mean _ (w527015 α)⟩,
      ⟨(w866599 (hDs.1 α).1).mono fun o o' h => congrArg Prod.fst h, ?_⟩⟩
    · have h1 : D o α = D o' α := congrArg Prod.fst h
      have h2 : V o α = V o' α := congrArg Prod.snd h
      simp only [hW, v156606, w136914, h1, h2]
    · simpa using w889322.w187570 (w := w) (1 : ℝ≥0) _ (hDs.1 α)
  have hxf : ∀ α, x α ⊞₂ w461042 α ∈ w816920 w.A (w975236 α) := fun α =>
    ⟨w357961.w080701.w181844.w005887 (hmem α).1.1 (hmem α).2.2.1, by
      rw [w560912.w115079, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have hyf : ∀ α, y α ⊞₂ w461042 α ∈ w816920 w.A (w975236 α) := fun α =>
    ⟨w357961.w080701.w181844.w005887 (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [w560912.w115079, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  have hxy := (w734171 w.A hci hxf hyf).1
  rw [← (w734171 w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    ← (w734171 w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2] at hxy
  have hA : ∀ α, dist (y α ⊞₂ w461042 α) (x α ⊞₂ w461042 α) ≤ 50 * sc.e := fun α => by
    have w583471 : Indep (fun o => V o α) (fun o => D o α) :=
      ((w250976 (E := fun o => D o α) (E' := fun o => V o α)).1 (hcu α)).2.2.symm
    have w201064 : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α))
    have w281706 : (Fintype.card (ZMod (Q₂ α)) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]; exact hcard α
    refine w920300.v476208.w991921 w (J₂ α) (J α) (w856897 := 1) le_rfl (fun P _ => Nat.coprime_one_left P)
      (hDs.1 α).1 w281706 (hVs.1 α) w583471 (fun d => ((d.val : ℕ) : ℤ)) (w527015 α) ?_
    have w069565 := w401992 (X := fun o => D o α) (V := w136914 fun o => V o α) (hDs.1 α) (hDiv α) (m := Q α.2)
      (fun o => by
        have h1 : ((V o α).val : ℝ) < Q α.2 := by exact_mod_cast ZMod.val_lt (V o α)
        simp only [w136914]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        exact h1.le)
    have hle : (Q α.2 : ℝ) / Q₂ α ≤ sc.τ / 4 := by
      rw [div_le_div_iff₀ w201064 (by norm_num)]
      linarith [w802026 α]
    refine le_trans (le_of_eq ?_) (w069565.trans hle)
    simp [w136914, W]
  have hB : ∀ α, dist (y α) (z α) ≤ 20 * sc.e + 20 * w176568 (2 * t + 2 * sc.τ) sc.T := fun α => by
    refine w883580.w178017.w514595.w979577 w (J₂ α) (J₂ α) (w527015 α) (w638232 α) w404545 ?_
    have w648258 : Indep (fun o => B' o α) (fun o => w877402 𝓔 N (X o) α) :=
      hB'X.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
    have w069565 := w357961.w080701.v724198.w401992 (X := fun o => B' o α) (V := fun o => w877402 𝓔 N (X o) α) (w495367.1 α) w648258
      (b := w223642) (fun o => w279686 (X o) α)
    refine le_trans ?_ (w069565.trans (ht α.2))
    unfold v780494
    refine measureReal_mono (fun o ho => ?_)
    simp only [Set.mem_ofPred_eq] at ho ⊢
    intro w713276
    apply ho
    have hV' : ((V o α).val : ℤ) = ((B' o α).val : ℤ) + w877402 𝓔 N (X o) α := by
      have : V o α = B' o α + ((w877402 𝓔 N (X o) α : ℤ) : ZMod (Q α.2)) := by
        simp [hV, w345773]
      rw [this]; exact w713276
    have w012486 : W α o = W₂ α o := by
      simp only [hW, hW₂, v156606, w136914]
      rw [hV']
      push_cast
      ring
    simp only [w136914, w012486]
  have hb₁ : 0 ≤ 50 * sc.e := by have := sc.w126749; positivity
  have w110546 : dist (w381257 Finset.univ x ⊞₂ w381257 Finset.univ w461042) (w381257 Finset.univ y ⊞₂ w381257 Finset.univ w461042) ≤
      √M * (50 * sc.e) := by
    have hsq : dist (w381257 Finset.univ x ⊞₂ w381257 Finset.univ w461042) (w381257 Finset.univ y ⊞₂ w381257 Finset.univ w461042) ^ 2 ≤
        (√M * (50 * sc.e)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hxy]
      calc ∑ α, dist (x α ⊞₂ w461042 α) (y α ⊞₂ w461042 α) ^ 2 ≤ ∑ _α : w536022 κ m, (50 * sc.e) ^ 2 :=
            Finset.sum_le_sum fun α _ => by
              refine pow_le_pow_left₀ dist_nonneg ?_ 2
              rw [dist_comm]
              exact hA α
        _ = M * (50 * sc.e) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h
  have w469865 : dist (w381257 Finset.univ y ⊞₂ w381257 Finset.univ w461042) (w381257 Finset.univ z ⊞₂ w381257 Finset.univ w461042) ≤
      M * (20 * sc.e + 20 * w176568 (2 * t + 2 * sc.τ) sc.T) := by
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (w121177 _ _ _).trans ?_
    calc ∑ α, dist (y α) (z α) ≤ ∑ _α : w536022 κ m, (20 * sc.e + 20 * w176568 (2 * t + 2 * sc.τ) sc.T) :=
          Finset.sum_le_sum fun α _ => hB α
      _ = M * (20 * sc.e + 20 * w176568 (2 * t + 2 * sc.τ) sc.T) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc dist (w381257 Finset.univ x ⊞₂ w381257 Finset.univ w461042) (w381257 Finset.univ z ⊞₂ w381257 Finset.univ w461042)
      ≤ dist (w381257 Finset.univ x ⊞₂ w381257 Finset.univ w461042) (w381257 Finset.univ y ⊞₂ w381257 Finset.univ w461042) +
        dist (w381257 Finset.univ y ⊞₂ w381257 Finset.univ w461042) (w381257 Finset.univ z ⊞₂ w381257 Finset.univ w461042) :=
        dist_triangle _ _ _
    _ ≤ √M * (50 * sc.e) + M * (20 * sc.e + 20 * w176568 (2 * t + 2 * sc.τ) sc.T) := add_le_add w110546 w469865

end w920300.w125510

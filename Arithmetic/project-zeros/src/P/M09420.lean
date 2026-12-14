module
public import P.M84161
public import P.M01722

@[expose] public section

open scoped BigOperators
namespace w883580
open w357961 w357961.w080701

def w723862 (n' : ℕ) (ℓ : ℕ → w131897 → ℤ) (j : ℕ) : w131897 → (Fin (n' - j) → ℤ) := fun ω i => ℓ (j + i) ω

def v866889 (j m : ℕ) : (Fin j → ZMod m) × ZMod m ≃ (Fin (j + 1) → ZMod m) where
  toFun p := Fin.snoc (α := fun _ => ZMod m) p.1 p.2
  invFun g := (Fin.init g, g (Fin.last j))
  left_inv p := by simp [Fin.init_snoc, Fin.snoc_last]
  right_inv g := by simp [Fin.snoc_init_self]

theorem w567557 {n' : ℕ} {ℓ : ℕ → w131897 → ℤ} {j : ℕ} (hj : j < n') :
    w704569 (v908891 (ℓ j) (w723862 n' ℓ (j + 1))) (w723862 n' ℓ j) := by
  intro ω ω' h
  have h0 := congrFun h ⟨0, by omega⟩
  simp only [w723862, Nat.add_zero] at h0
  refine Prod.ext h0 (funext fun i => ?_)
  have h3 := congrFun h ⟨(i : ℕ) + 1, by omega⟩
  simp only [w723862] at h3 ⊢
  rwa [show j + ((i : ℕ) + 1) = j + 1 + i by omega] at h3

theorem w894535 {Q : ℕ} [NeZero Q] (Y : w131897 → ZMod Q) : w704569 Y (w136914 Y) := by
  intro ω ω' h
  simp only [w136914, Nat.cast_inj] at h
  exact ZMod.val_injective Q h

theorem w469827 (n' m : ℕ) [NeZero m] (ℓ : ℕ → w131897 → ℤ) (ε : ℕ → ℝ)
    (hY : ∀ j < n', ∃ (Q : ℕ) (_ : NeZero Q) (Y : w131897 → ZMod Q), w369767 Y ∧ ℓ j = w136914 Y ∧ (m : ℝ) / Q ≤ ε j)
    (hI : ∀ j < n', Indep (ℓ j) (w723862 n' ℓ (j + 1))) :
    ∃ G : w131897 → (Fin n' → ZMod m), w369767 G ∧ ∀ j : Fin n', v780494 (fun ω => G ω j ≠ w398963 m (ℓ j) ω) ≤ ε j := by
  have hloc : ∀ j ≤ n', Loc (w723862 n' ℓ j) := by
    intro j hj
    exact Loc.v361912 fun i => (hI (j + i) (by omega)).1
  suffices h : ∀ j ≤ n', ∃ G : w131897 → (Fin j → ZMod m), w369767 G ∧ Indep G (w723862 n' ℓ j) ∧
      ∀ i : Fin j, v780494 (fun ω => G ω i ≠ w398963 m (ℓ i) ω) ≤ ε i by
    obtain ⟨G, hG, -, he⟩ := h n' le_rfl
    exact ⟨G, hG, he⟩
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ i => i.elim0, ⟨v724198.w307206 _, fun c => ?_⟩, ?_, fun i => i.elim0⟩
    · rw [show Fintype.card (Fin 0 → ZMod m) = 1 by simp]
      rw [w063112.w147101 fun ω => Subsingleton.elim _ _]
      norm_num
    · exact (v724198.w873154 (hloc 0 (Nat.zero_le _))).symm.mono (fun _ _ _ => Subsingleton.elim _ _)
        (fun _ _ h => h)
  | succ j ih =>
    intro hj
    obtain ⟨G, w690464, w498175, w415612⟩ := ih (by omega)
    obtain ⟨Q, hQ, Y, w388665, hℓ, hε⟩ := hY j (by omega)
    haveI := hQ
    have h1 : Indep G (v908891 (ℓ j) (w723862 n' ℓ (j + 1))) :=
      w498175.mono (fun _ _ h => h) (w567557 (by omega))
    obtain ⟨h2, h3⟩ := Indep.v084743 h1 (hI j (by omega))
    have w581869 : w704569 Y (ℓ j) := by rw [hℓ]; exact w894535 Y
    have h4 : Indep Y (v908891 G (w723862 n' ℓ (j + 1))) := h3.mono w581869 (fun _ _ h => h)
    obtain ⟨E, w904687, w952469, w748464⟩ : ∃ E : w131897 → ZMod m, w369767 E ∧ Indep E (v908891 G (w723862 n' ℓ (j + 1))) ∧
        v780494 (fun ω => E ω ≠ w398963 m (ℓ j) ω) ≤ ε j := by
      by_cases w710219 : m ≤ Q
      · obtain ⟨E, w297251, hu, hi, hp⟩ := w528022 w710219 w388665 h4
        refine ⟨E, (w250976.mp hu).1, hi.mono (fun ω ω' h => congrArg Prod.fst h) (fun _ _ h => h), ?_⟩
        refine le_trans (v724198.w344807 fun ω hω => ?_) (le_trans hp hε)
        intro heq
        apply hω
        show E ω = ((ℓ j ω : ℤ) : ZMod m)
        rw [hℓ, heq]
        simp [w136914]
      · obtain ⟨E, w904687, w952469⟩ := w264918 (ZMod m) h4.2.1
        refine ⟨E, w904687, w952469, le_trans (v724198.w019106 _) ?_⟩
        have w332728 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
        have : (1 : ℝ) ≤ m / Q := by
          rw [le_div_iff₀ w332728, one_mul]
          exact_mod_cast (le_of_lt (not_le.mp w710219))
        linarith
    have hGE : Indep G E := (w952469.mono (fun _ _ h => h) (fun ω ω' h => congrArg Prod.fst h)).symm
    refine ⟨fun ω => v866889 j m (G ω, E ω), ?_, ?_, ?_⟩
    · exact w063112.w523873 (w250976.mpr ⟨w690464, w904687, hGE⟩) (v866889 j m)
    · have h5 : Indep G (w723862 n' ℓ (j + 1)) := h2.mono (fun ω ω' h => congrArg Prod.fst h) (fun _ _ h => h)
      obtain ⟨w911673, -⟩ := Indep.v084743 w952469 h5
      refine w911673.mono (fun ω ω' h => ?_) (fun _ _ h => h)
      simp only [v908891, Prod.mk.injEq] at h
      simp only [h.1, h.2]
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [v866889, Fin.snoc_last] using w748464
      · simpa [v866889, Fin.snoc_castSucc] using w415612 i
end w883580

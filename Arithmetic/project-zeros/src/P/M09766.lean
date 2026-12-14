module

public import P.M64843
public import P.M04028
public import P.M89108
public import P.M27406
public import P.M08450
public import P.M93005

@[expose] public section

namespace w920300.w842245

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem w066031 {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (τ : Representation ℂ G W) :
    w588024 (G := G) (fun (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V) => Module.finrank ℂ (ρ.linHom τ).invariants) := by
  refine ⟨?_, ?_⟩
  · intro V V' _ _ _ _ _ _ ρ ρ' h
    obtain ⟨e⟩ := h
    exact w024137 ρ ρ' τ e
  · intro V V' _ _ _ _ _ _ ρ σ
    exact w885496 ρ σ τ

open Classical in
theorem w159497 {N : w432428 G} (hN : w588024 N) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (τ : Representation ℂ G W),
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), N V ρ = Module.finrank ℂ (ρ.linHom τ).invariants := by
  obtain ⟨k, E, _, _, _, σ, hirr, hcov⟩ := w622504 (G := G)
  obtain ⟨a, w112074⟩ : ∃ a : Fin k → ℕ, ∀ j, a j =
      if ∃ i < j, Nonempty ((σ i).Equiv (σ j)) then 0 else N (E j) (σ j) := ⟨_, fun _ => rfl⟩
  refine ⟨∀ j, Fin (a j) → E j, inferInstance, inferInstance, inferInstance,
    w121098 fun j => w121098 fun _ : Fin (a j) => σ j, ?_⟩
  intro V _ _ _ ρ
  refine v585240 hN (w066031 _) ?_ ρ
  intro U _ _ _ π hπ
  show N U π = Module.finrank ℂ (π.linHom (w121098 fun j => w121098 fun _ : Fin (a j) => σ j)).invariants
  simp only [w944115, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨j₁, hj₁⟩ := hcov U π hπ
  set S : Finset (Fin k) := Finset.univ.filter fun j => Nonempty (π.Equiv (σ j)) with hS
  have w901280 : S.Nonempty := ⟨j₁, by simp [S, hj₁]⟩
  obtain ⟨j₀, w829891, w855199⟩ : ∃ j₀ ∈ S, ∀ j ∈ S, j₀ ≤ j :=
    ⟨S.min' w901280, S.min'_mem w901280, fun j hj => S.min'_le j hj⟩
  have w095346 : Nonempty (π.Equiv (σ j₀)) := by simpa [S] using w829891
  have w159613 : ∀ j, Nonempty (π.Equiv (σ j)) → j₀ ≤ j := fun j hj => w855199 j (by simp [S, hj])
  obtain ⟨f₀⟩ := w095346
  have ha₀ : a j₀ = N (E j₀) (σ j₀) := by
    rw [w112074, if_neg]
    rintro ⟨i, hi, ⟨e⟩⟩
    exact absurd (w159613 i ⟨f₀.trans e.symm⟩) (not_le.mpr hi)
  have ha : ∀ j, j ≠ j₀ → Nonempty (π.Equiv (σ j)) → a j = 0 := by
    intro j w713276 hn
    obtain ⟨f⟩ := hn
    have hlt : j₀ < j := lt_of_le_of_ne (w159613 j ⟨f⟩) (Ne.symm w713276)
    rw [w112074, if_pos ⟨j₀, hlt, ⟨f₀.symm.trans f⟩⟩]
  have key : ∀ j, a j * Module.finrank ℂ (π.linHom (σ j)).invariants =
      if j = j₀ then N (E j₀) (σ j₀) else 0 := by
    intro j
    rw [w658958 π (σ j) hπ (hirr j)]
    by_cases w610183 : j = j₀
    · subst w610183
      rw [if_pos ⟨f₀⟩, if_pos rfl, ha₀, mul_one]
    · rw [if_neg w610183]
      by_cases hn : Nonempty (π.Equiv (σ j))
      · rw [ha j w610183 hn, zero_mul]
      · rw [if_neg hn, mul_zero]
  rw [Finset.sum_congr rfl fun j _ => key j]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact hN.1 U (E j₀) π (σ j₀) ⟨f₀⟩

end

end w920300.w842245

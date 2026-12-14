module

public import P.M18967

@[expose] public section

noncomputable section

namespace w920300.w196431.w907395.w940265

open w357961 w357961.w903466 w357961.w080701

variable {𝔏 : Type*} [w694147 𝔏] {X : Type*} [MetricSpace X]


variable (S : w907395 𝔏 X)

theorem w872953 (w668408 : Set (w560912 𝔏)) (n : X) {k k' : ℕ} (h : k ≤ k') :
    S.w003193 w668408 n k ⊆ S.w003193 w668408 n k' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans fun m hm => Or.inl hm

theorem w504915 (w668408 : Set (w560912 𝔏)) {n m : X} {j : ℕ} (hm : m ∈ S.w003193 w668408 n j) (i : ℕ) :
    S.w003193 w668408 m i ⊆ S.w003193 w668408 n (j + i) := by
  induction i with
  | zero =>
    intro μ hμ
    have h : μ = m := hμ
    subst h
    exact hm
  | succ i ih =>
    rintro μ (hμ | ⟨n', hn', z, hz, rfl⟩)
    · exact Or.inl (ih hμ)
    · exact Or.inr ⟨n', ih hn', z, hz, rfl⟩

theorem w931794 {w668408 : Set (w560912 𝔏)} {Λ μ : X} (hμ : μ ∈ S.w003193 w668408 Λ 2) :
    μ = Λ ∨ (∃ z ∈ w668408, μ = S.R Λ z) ∨ ∃ z ∈ w668408, ∃ w ∈ w668408, μ = S.R (S.R Λ z) w := by
  rcases hμ with (hμ | ⟨n', hn', z, hz, rfl⟩) | ⟨n', hn', w, hw, rfl⟩
  · exact Or.inl hμ
  · have h : n' = Λ := hn'
    subst h
    exact Or.inr (Or.inl ⟨z, hz, rfl⟩)
  · rcases hn' with hn' | ⟨n'', hn'', z, hz, rfl⟩
    · have h : n' = Λ := hn'
      subst h
      exact Or.inr (Or.inl ⟨w, hw, rfl⟩)
    · have h : n'' = Λ := hn''
      subst h
      exact Or.inr (Or.inr ⟨z, hz, w, hw, rfl⟩)

theorem w106740 {m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : w560912 𝔏} (hy : w106374 y) :
    |S.b y m - S.b y m'| ≤ w225675 y * dist m m' := by
  have h0 : w106374 (0 : w560912 𝔏) := w560912.w745794
  have h := S.w200129 m hm m' hm' y 0 hy h0
  rw [S.w384365 m hm, S.w384365 m' hm', sub_zero, sub_zero] at h
  exact h

end w920300.w196431.w907395.w940265


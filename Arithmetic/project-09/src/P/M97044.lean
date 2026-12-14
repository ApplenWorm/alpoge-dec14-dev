import P.M38855

noncomputable section

open w439130.V.w052580

namespace w439130.w772194.w631018.w941028

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : v827334 k K} (G : w941028 Y)

def index : Fin (Y.M + 1) × Fin (G.R + 1) ≃ Fin (G.v452872.M + 1) := G.v798633

abbrev w023087 (j : Fin (G.v452872.M + 1)) : Fin (Y.M + 1) := (G.index.symm j).1

abbrev w029428 (j : Fin (G.v452872.M + 1)) : Fin (G.R + 1) := (G.index.symm j).2

@[simp]
theorem w827234 (p : Fin (Y.M + 1) × Fin (G.R + 1)) : G.w023087 (G.index p) = p.1 := by
  simp [w023087]

@[simp]
theorem w889407 (p : Fin (Y.M + 1) × Fin (G.R + 1)) : G.w029428 (G.index p) = p.2 := by
  simp [w029428]

theorem w536011 : G.index (0, 0) = 0 := G.w968693

theorem w141775 (j : Fin (G.v452872.M + 1)) : Y.w667821 (G.w023087 j) ≤ G.v452872.w667821 j := by
  obtain ⟨p, rfl⟩ := G.index.surjective j
  simp only [w827234]
  exact G.w188066 p.1 p.2

theorem w325236 (j : Fin (G.v452872.M + 1)) (m : Fin (G.R + 1)) :
    G.g m / G.g (G.w029428 j) ∈ G.v452872.w667821 j := by
  obtain ⟨p, rfl⟩ := G.index.surjective j
  simp only [w889407]
  exact G.w237097 p.1 p.2 m

theorem w343383 (j j' : Fin (G.v452872.M + 1)) :
    G.v452872.x j' / G.v452872.x j =
      Y.x (G.w023087 j') / Y.x (G.w023087 j) * (G.g (G.w029428 j') / G.g (G.w029428 j)) := by
  obtain ⟨p, rfl⟩ := G.index.surjective j
  obtain ⟨p', rfl⟩ := G.index.surjective j'
  simp only [w827234, w889407]
  exact G.w938526 p.1 p'.1 p.2 p'.2

theorem w012691 (j : Fin (G.v452872.M + 1)) :
    ∀ y ∈ G.v452872.w667821 j,
      y ∈ Algebra.adjoin (Y.w667821 (G.w023087 j))
        (Set.range fun m => G.g m / G.g (G.w029428 j)) := by
  set S := Algebra.adjoin (Y.w667821 (G.w023087 j)) (Set.range fun m => G.g m / G.g (G.w029428 j))
  have hgen : ∀ j', G.v452872.x j' / G.v452872.x j ∈ S := by
    intro j'
    rw [w343383]
    have h1 : G.g (G.w029428 j') / G.g (G.w029428 j) ∈ S := Algebra.subset_adjoin ⟨G.w029428 j', rfl⟩
    have hm : Y.x (G.w023087 j') / Y.x (G.w023087 j) ∈ Y.w667821 (G.w023087 j) :=
      Algebra.subset_adjoin ⟨G.w023087 j', rfl⟩
    have h2 : Y.x (G.w023087 j') / Y.x (G.w023087 j) ∈ S :=
      S.algebraMap_mem (⟨_, hm⟩ : Y.w667821 (G.w023087 j))
    exact S.mul_mem h2 h1
  have hle : G.v452872.w667821 j ≤ S.restrictScalars k :=
    Algebra.adjoin_le (by rintro _ ⟨j', rfl⟩; exact hgen j')
  exact fun y hy => hle hy

end w439130.w772194.w631018.w941028

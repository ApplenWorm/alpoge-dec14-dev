module
public import P.M75877

@[expose] public section

noncomputable section

namespace w439130.w611278

variable {g M : ℕ}

def w685880 (P : w466598 g M) (σ₀ : w935068 g 2 → w935068 g M)
    (n₂ : (w935068 g 2 → w935068 g M) → ℤ) : Prop :=
  w908040 σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → w908040 σ) ∧ (w890875 M σ₀).1 ≠ 0 ∧
    w692956 M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
      (x₁ : w951984 g) = algebraMap (w034115 g) (w951984 g) (w890875 M σ₀).1 →
      (x₂ : w951984 g) = algebraMap (w034115 g) (w951984 g) (w692956 M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)

def w269956 (g M : ℕ) : Prop := 2 ≤ g ∧ 0 < M ∧ 4 ∣ M ∧ w399623 g M ∧ w555918 g M ∧
  w921191 g M ∧ w703035 g M ∧ w688208 g M ∧
    ∀ P : w466598 g M, ∃ σ₀ n₂, w685880 P σ₀ n₂

def w272443 (g : ℕ) : ℕ := 4 * (w945527 g + 1)

theorem w633158 : Computable w272443 :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 4)
    (Primrec.nat_add.to_comp.comp w600430 (Computable.const 1))).of_eq fun g =>
      (w272443.eq_1 g).symm

theorem w587213 {g M : ℕ} (hg : 2 ≤ g) (hM : 0 < M) (h4 : 4 ∣ M) (hle : w945527 g ≤ M) :
    w269956 g M := by
  have hL := w353744 hM h4 hle
  have hF : ∀ g' ≤ g, w096935 g' M := fun g' hg' => w298983 (hL.mono hg')
  obtain ⟨hfin, w592256, hgr, -, w775088⟩ := hF g le_rfl
  have w062432 := w490353 hL hF
  refine ⟨hg, hM, h4, hfin, w592256, hgr, w775088, w062432, fun P => ?_⟩
  obtain ⟨σ₀, n₂, h⟩ := P.w583003 v276569.w406444 w062432
    (w466598.w131303 v276569.w809632 hg hL hF P)
  exact ⟨σ₀, n₂, h⟩

theorem w360186 :
    ∀ g, 2 ≤ g → 0 < w272443 g ∧ ∀ M, 0 < M → w272443 g ∣ M → w269956 g M := by
  intro g hg
  refine ⟨by unfold w272443; omega, fun M hM hdvd => ?_⟩
  have h4 : 4 ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hle : w945527 g ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    unfold w272443 at this
    omega
  exact w587213 hg hM h4 hle

end w439130.w611278

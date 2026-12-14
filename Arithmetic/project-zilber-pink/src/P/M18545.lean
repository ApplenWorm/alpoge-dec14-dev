module
public import P.M51206
public import P.M71675
public import P.M64213
public import P.M21725
public import P.M47894
public import P.M51347
public import P.M99059
public import P.M45281
public import P.M79256
public import P.M68529

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {w255117 : κ → ℕ} [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734]

namespace w656129

def w233982 (D : w656129 w c c₁ k κ w255117 w875734) (X : κ × Fin D.N → w131897 → w778835 w.D w875734) : w.W.M.F :=
  (w.v377735 (fun i : κ × Fin D.N => D.w412579 i.1) (fun i o => w035907 (w255117 i.1) (X i o)) ⊞₂
      (w.v377735 (fun i : κ × Fin D.N => D.JB i.1) X ⊞₂ w851296 w.W (fun o i => w625435 (w255117 i.1) (D.v' i.1) (X i o)))) ⊞₂
    w851296 w.W (fun o i => w050270 w.m0 (D.M i.1) D.v₁ (w255117 i.1) (X i o))

end w656129

open Classical in
theorem w656129.w789546 (hH : w416668 L) (hR : w327258 L) (w307653 : w782170 L) :
    ∃ cG : ℕ, ∀ {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {w255117 : κ → ℕ}
      [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734] (D : w656129 w c c₁ k κ w255117 w875734), cG ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c →
    ∀ X : κ × Fin D.N → w131897 → w778835 w.D w875734, w369767 (fun o i => X i o) →
    ∃ (ŷ w421579 : w.W.M.F) (w223361 : Type) (_ : Fintype w223361) (Z : w131897 → w223361),
      w369767 (fun o => ((fun i => X i o), Z o)) ∧
      w521195 ŷ ∧ ŷ.v463997 = 0 ∧ v050344 (fun o i => X i o) ŷ ∧
      dist (D.w233982 X) ŷ ≤ (D.w454187.T ^ 5)⁻¹ * Real.sqrt (Fintype.card κ * D.N) ∧
      w521195 w421579 ∧ w421579.v463997 = 0 ∧ v050344 Z w421579 ∧
      w.v090508 w421579 (D.w454187.T ^ cG) (D.g.β * D.w454187.T ^ cG) (D.w454187.T ^ 20)⁻¹ ∧
      (∀ p ∈ D.Ps, (w.v485645 p).b (ŷ ⊞₂ w421579) ((D.ν X).n p) ≤
        ∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + Real.log (Nat.card (D.w130799 i.1)) + 3 * D.g.η) +
          200 * D.sc.n * Real.log (D.g.β * D.w454187.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.w454187.T) ∧
      w530770 (ŷ ⊞₂ w421579) (D.w335949 X) ≤ ∑ i : κ × Fin D.N, Real.log (Nat.card (D.w130799 i.1)) +
        Fintype.card κ * D.N / D.w454187.T ∧
      w225675 (ŷ ⊞₂ w421579) ^ 2 ≤ D.w454187.T ^ 9 := by
  obtain ⟨w591178, hC⟩ := w600696.w140552 w307653
  obtain ⟨cF, hF⟩ := w600696.w532879 hH hR
  obtain ⟨w175595, w513829⟩ := w600696.w140537 hH (max (max w591178 cF) 20)
  refine ⟨max (max w175595 (4 * max (max w591178 cF) 20 + 4)) (max w591178 cF), ?_⟩
  intro w c c₁ k κ _ _ w255117 _ w875734 _ D w344235 hk hc X hX
  set a := max (max w591178 cF) 20 with w112074
  have w277847 : w175595 ≤ c₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) w344235
  have ha4 : 4 * a + 4 ≤ c₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) w344235
  have w772902 : w591178 ≤ c₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) w344235
  have hcF : cF ≤ c₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) w344235
  have w642212 : 20 ≤ a := le_max_right _ _
  have w943180 : w591178 ≤ a := le_trans (le_max_left _ _) (le_max_left _ _)
  have haF : cF ≤ a := le_trans (le_max_right _ _) (le_max_left _ _)
  haveI := w600696.w106523 D
  obtain ⟨s, s₁, sU, hs, h₁, hU⟩ := w600696.w807932 D a w642212 ha4 hk
  have hs' := hs
  obtain ⟨-, hsn, -, hsY, w941848, -, -, w671154, w048101⟩ := hs'
  have hsn' : s.n = D.sc.n := hsn.trans D.w717015.2.1
  have w371321 : s.Y = D.sc.Y := hsY.trans D.w717015.2.2.2.1
  have w494636 : sU.e = s.T ^ 2 * s.e := hU.2.2.2.2.2.2.1
  obtain ⟨w412579, JB, w170529, J, w817069, hJB⟩ := w513829 D w277847 hk hc s s₁ hs h₁
  have w776071 := w600696.w999985 D w642212 hs h₁ hU w412579 JB w170529 J
  have w363308 := w178017.w718519 (w := w) s s₁ D.g D.σ (fun i : κ × Fin D.N => D.w785716 i.1)
    (fun i => D.iA i.1) (fun i => D.w563421 i.1) (m0 := w.m0) (v₁ := D.v₁) (q := w875734) (M := fun i => D.M i.1)
    (v' := fun i => D.v' i.1) (w255117 := fun i => w255117 i.1)
    (fun i => by rw [D.w387922 i.1]; simp only [w656129.M, w656129.N₀]; ring) (fun i => D.w228705 i.1)
    (fun i => w412579 i.1) (fun i => JB i.1) (fun i => J i.1) (ρ := 50 * s.e + 50 * sU.e)
    (fun i Y hY => w776071 i.1 Y hY) X hX
  obtain ⟨w223361, w755122, Z, w421579, hXZ, w126389, w418712, w619914, w898539, w045178, hSn, hSA, w773264⟩ :=
    hC D w772902 hk hc s hsn' w371321 w941848 (w178017.w451918.mono w w943180 w048101) J X hX
  have w641820 := hF D hcF hk hc s hsn' w371321 w941848 (w178017.w451918.mono w haF w048101) J X hX
  obtain ⟨w328037, w895458, w726112, w286368⟩ := w600696.w145944 D (by omega) hk w941848 J X hX
  have hswap := w178017.w001817 w (fun i : κ × Fin D.N => J i.1) (w600696.w998654 D X)
    (fun i o => D.w170613 X i o) Z w421579 w126389 w418712 ⟨w619914, w045178⟩
  have w879478 : (100 : ℝ) ≤ D.w454187.T := D.w454187.w487912
  have hρ : 50 * s.e + 50 * sU.e ≤ (D.w454187.T ^ 5)⁻¹ := by
    rw [w494636, w671154, w941848]
    have w553500 : 0 < D.w454187.T ^ a := by positivity
    have w462571 : D.w454187.T ^ 8 ≤ D.w454187.T ^ a := pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : (50 + 50 * D.w454187.T ^ 2) * D.w454187.T ^ 5 ≤ D.w454187.T ^ 8 := by
      have : 50 + 50 * D.w454187.T ^ 2 ≤ D.w454187.T ^ 3 := by nlinarith
      calc (50 + 50 * D.w454187.T ^ 2) * D.w454187.T ^ 5 ≤ D.w454187.T ^ 3 * D.w454187.T ^ 5 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = D.w454187.T ^ 8 := by ring
    rw [show 50 * (D.w454187.T ^ a)⁻¹ + 50 * (D.w454187.T ^ 2 * (D.w454187.T ^ a)⁻¹) =
        (50 + 50 * D.w454187.T ^ 2) / D.w454187.T ^ a by ring, div_le_iff₀ w553500, inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    linarith
  refine ⟨w.w551967 (fun i : κ × Fin D.N => J i.1) (w600696.w998654 D X) ⊞₂
      w851296 w.W (fun o i => D.w170613 X i o), w421579, w223361, w755122, Z, hXZ, w328037, w895458, w726112, ?_, w619914, w898539, w045178,
      hSA _ (le_trans (le_max_left _ _) (le_max_right _ _)), ?_, ?_, ?_⟩
  · have e1 : D.w233982 X = (w.v377735 (fun i : κ × Fin D.N => w412579 i.1) (fun i o => w035907 (w255117 i.1) (X i o)) ⊞₂
          (w.v377735 (fun i : κ × Fin D.N => JB i.1) X ⊞₂ w851296 w.W (fun o i => w625435 (w255117 i.1) (D.v' i.1) (X i o)))) ⊞₂
        w851296 w.W (fun o i => w050270 w.m0 (D.M i.1) D.v₁ (w255117 i.1) (X i o)) := by
      simp only [w656129.w233982, w178017.v377735, w817069, hJB]
    rw [e1]
    refine w363308.trans ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_right hρ (Real.sqrt_nonneg _)
  · intro p hp
    rw [hswap]
    exact w773264 p hp
  · rw [hswap]
    have h := w178017.w811631 w (fun i : κ × Fin D.N => J i.1) (w600696.w998654 D X)
      (fun i o => D.w170613 X i o) Z w421579 w126389 w418712 ⟨w619914, w045178⟩ D.N₀ (θ := 1 / s.T) w641820
    clear hC hF w513829 w776071 w363308
    rw [w941848] at h
    refine (le_of_eq rfl).trans (h.trans (le_of_eq ?_))
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  · rw [hswap, w178017.w404162 w (fun i : κ × Fin D.N => J i.1) (w600696.w998654 D X)
      (fun i o => D.w170613 X i o) Z w421579 w126389 w418712 ⟨w619914, w045178⟩]
    have h0 := w603083 w421579
    have w376869 : w225675 w421579 ^ 2 ≤ D.w454187.T ^ 8 := by
      calc w225675 w421579 ^ 2 ≤ (D.w454187.T ^ 4) ^ 2 := pow_le_pow_left₀ h0 hSn 2
        _ = D.w454187.T ^ 8 := by ring
    linarith

end w883580.Field.v690086

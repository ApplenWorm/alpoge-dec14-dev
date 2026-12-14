module
public import P.M54921
public import P.M21884

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Field.v690086.v893965
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone w883580.w957514 w883580.w154282

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} {w886607 : w911996 D} {n : ℕ}
  {w651553 w479881 : w131897 → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset v642603}
  {G : Subgroup w328301} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → w131897 → ℤ} {ε₁ δ' δ M η w009972 ζ ρ : ℝ}

theorem w306202 (F : w862803 w886607 n w651553 w479881 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η w009972 ζ ρ) :
    w225675 (w255659 w886607 n (w218785 t lam e om) w651553 ⊞₂ w255659 w886607 n (w356057 e om) w479881) ≤ 6 * M ^ 2 := by
  have hb := w028869 F.hyps
  have h1 := F.hSM
  have h2 := F.hn
  have h3 := F.hM
  refine w669070 w886607 F.hw F.hM F.hn F.hnp hb.1 hb.2 (fun i μ => ?_) (fun i μ => ?_) F.w405995
  · have := (w162517 F.hyps i μ).2.2.2.2.2.2.2.2.1
    show (w883580.w321511 (w610601 t lam) e om i μ : ℝ) ≤ 4 * M
    linarith
  · have := (w162517 F.hyps i μ).2.2.2.2.2.2.2.2.2
    show (w883580.w136937 e om i μ : ℝ) ≤ 4 * M
    linarith

theorem w957730 (F : w862803 w886607 n w651553 w479881 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η w009972 ζ ρ) :
    v376252 p n (w218785 t lam e om) (w218785 t lam e om) + v376252 p n (w356057 e om) (w356057 e om) ≤ 36 * M ^ 4 := by
  have hb := w028869 F.hyps
  have h := Cone.w569116.w461574 w886607 (a := w218785 t lam e om) (c := w356057 e om) hb.1 hb.2 F.w405995
    ((0 : ZMod p) : OnePoint (ZMod p))
  rw [w926424] at h
  have w911673 := w306202 F
  have h0 := w603083 (w255659 w886607 n (w218785 t lam e om) w651553 ⊞₂ w255659 w886607 n (w356057 e om) w479881)
  rw [← h]
  calc w225675 (w255659 w886607 n (w218785 t lam e om) w651553 ⊞₂ w255659 w886607 n (w356057 e om) w479881) ^ 2 ≤ (6 * M ^ 2) ^ 2 := by gcongr
    _ = 36 * M ^ 4 := by ring

theorem w105883 (F : w862803 w886607 n w651553 w479881 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η w009972 ζ ρ) (θ : Θ × G) (Z : W.M.F) (w512847 : dist (w851296 W (Lv (ν θ.1))) Z ≤ η) :
    dist (w733407 w886607 n om w651553 w479881 t e I₀ G (Lv ∘ ν) θ)
      (t.toNNReal • ((w753808 w886607 n om w651553 w479881 ⊞₂ Z) ⊞₂ (1 / 2 + e.toNNReal) • ((θ.2 : w328301) • w457746 W I₀))) ≤
      t * η := by
  have ht := F.ht
  unfold w733407
  rw [w903466.v039638, Real.coe_toNNReal _ (by linarith)]
  have h1 := w933315 (w753808 w886607 n om w651553 w479881 ⊞₂ w851296 W ((Lv ∘ ν) θ.1))
    ((1 / 2 + e.toNNReal) • ((θ.2 : w328301) • w457746 W I₀)) (w753808 w886607 n om w651553 w479881 ⊞₂ Z)
    ((1 / 2 + e.toNNReal) • ((θ.2 : w328301) • w457746 W I₀))
  have h2 := w933315 (w753808 w886607 n om w651553 w479881) (w851296 W ((Lv ∘ ν) θ.1)) (w753808 w886607 n om w651553 w479881) Z
  have hZ' : dist (w851296 W ((Lv ∘ ν) θ.1)) Z ≤ η := w512847
  rw [dist_self] at h1 h2
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem w707057 (F : w862803 w886607 n w651553 w479881 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η w009972 ζ ρ) (θ : Θ × G) :
    ∃ y : W.M.F, w406324 y ∧ dist (w733407 w886607 n om w651553 w479881 t e I₀ G (Lv ∘ ν) θ)
      (t.toNNReal • (((w255659 w886607 n (w551851 om n)
          (fun o => w651553 o + ((sl (ν θ.1) : ℤ) : ZMod (p ^ n)) * w479881 o) ⊞₂ w255659 w886607 n om w479881) ⊞₂ y) ⊞₂
        (w579144.w456816 e).toNNReal • (⟨(θ.2 : w328301), I₀⟩ : w036615).v480196 W)) ≤ t * η := by
  have hom : w849085 n om := by
    refine Cone.w329844.w650086 F.hyps.w321324 ?_
    have h1 := F.hyps.w917391
    have h2 : 0 < 1 / (2 * e) := by have := F.hyps.w126749; positivity
    exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)
  rw [w348408, w622016 F.hyps.w126749.le]
  obtain ⟨v, L', h⟩ := F.lifts.w060783 θ.1
  rcases h with ⟨w573381, ⟨w558391⟩⟩ | ⟨w573381, ⟨w558391⟩⟩
  · have hl : Loc w558391.w719592 := w558391.w666349.1.1.comp Prod.snd
    refine ⟨w851296 W w558391.w719592, (w866599 hl).w982659 hl, ?_⟩
    rw [← w573381, ← (w558391.w501422 w886607 F.hw hom F.w405995).1, w281605 w886607 F.w405995 hom]
    exact w105883 F θ _ w558391.w305471
  · have hl : Loc w558391.w040413 := w558391.w666349.2.1.comp Prod.snd
    refine ⟨w851296 W w558391.w040413, (w866599 hl).w982659 hl, ?_⟩
    rw [← w573381, ← (w558391.w501422 w886607 F.hw hom F.w405995).2, w281605 w886607 F.w405995 hom]
    exact w105883 F θ _ w558391.w040689

end w883580.Field.v690086.v893965

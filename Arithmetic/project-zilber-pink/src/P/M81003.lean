module
public import P.M78686
public import P.M25480
public import P.M74183
public import P.M92068
public import P.M75466

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w827800
open w357961 w357961.w080701 w903466 w714229

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] (D : v873289 W)

theorem w382040 (v : OnePoint (ZMod p)) : w509259 p 2 (w924615 v) := by
  intro i hi
  cases v with
  | infty =>
    have := Finsupp.support_single_subset hi
    simp_all
  | coe c =>
    have h := Finsupp.support_add hi
    rcases Finset.mem_union.1 h with h | h
    · have := Finsupp.support_single_subset h
      simp_all
    · have := Finsupp.support_single_subset (Finsupp.support_smul h)
      simp_all

theorem w057376 {e₁ e₂ : w131897 → ZMod p} (he : w369767 (v908891 e₁ e₂)) :
    ∃ B : w052702 p W.M, B.m.real Set.univ = Real.log p ∧
      ∀ γ, w485894 p γ → (∀ c : ZMod p, w714229.v957874 B γ c = D.w173384 γ fun ω => e₁ ω + c * e₂ ω) ∧
        w714229.v957874 B γ OnePoint.infty = D.w173384 γ e₂ := by
  set E : Fin 2 → w131897 → ZMod p := ![e₁, e₂] with w730890
  have hE : w369767 fun ω α => E α ω := by
    have h := he.comp (w546029 (finTwoArrowEquiv (ZMod p)).symm)
    convert h using 1
    funext ω α
    fin_cases α <;> simp [w730890, finTwoArrowEquiv]
  obtain ⟨w865836, w222776⟩ := w369767.w763413 hE
  obtain ⟨B, w536209, hF, -, -⟩ := D.w361818 hE w222776
  refine ⟨B, by rw [w536209]; exact D.w550038.2.2, fun γ hγ => ⟨fun c => ?_, ?_⟩⟩
  · rw [w714229.v957874, hF γ _ hγ (w888454 _) (w382040 _)]
    congr 1
    funext ω
    simp [Fin.sum_univ_two, w924615, e, w730890, Finsupp.single_apply]
  · rw [w714229.v957874, hF γ _ hγ (w888454 _) (w382040 _)]
    congr 1
    funext ω
    simp [Fin.sum_univ_two, w924615, e, w730890, Finsupp.single_apply]

theorem w306329 {k : ℕ} (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : w485894 p f)
    (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (w501775 : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) {e₁ e₂ : w131897 → ZMod p} (he : w369767 (v908891 e₁ e₂))
    (s : ℤ) :
    dist (w512847 p (v645675.v272779 k) (fun v => D.w173384 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s)
        ((k : ℝ≥0) • (D.w173384 (w734125 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.w173384 (f - w734125 k f) e₂)) ≤
      2 * k * hi * √(Real.log p) / p := by
  obtain ⟨B, hm, hl⟩ := w057376 D he
  have hc : Function.Injective fun i : Fin k => ((v645675.v272779 k i : ℤ) : ZMod p) :=
    v645675.w224038 (ZMod p) p hkp
  have hN : (w502244.v259673 p (v645675.v272779 k)).card = k := w502244.w612760 hc
  have w429363 : w512847 p (v645675.v272779 k) (fun v => D.w173384 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s =
      v812354 p (w502244.v259673 p (v645675.v272779 k)) (w714229.v957874 B f) (w502244.v272779 p s) := by
    apply w502244.w024930
    intro i
    show w714229.v957874 B f ((((v645675.v272779 k i : ℤ) : ZMod p)) : OnePoint (ZMod p)) = _
    rw [(hl f hf).1]
    congr 1
    funext ω
    simp only [v645675.v272779]
    push_cast
    ring
  rw [w429363, ← (hl _ (w266941 k hf)).1, ← (hl _ (w295321 k hf)).2]
  have h := w311981 B (w502244.v259673 p (v645675.v272779 k)) (by omega) (s : ZMod p) hm hf hfμ hhi w501775
  rw [hN] at h
  exact h

end w883580.w827800

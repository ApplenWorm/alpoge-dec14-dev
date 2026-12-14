import P.M45289
import P.M28844

set_option autoImplicit false
noncomputable section
namespace w675311.E
open MvPolynomial w419881.w688233 w419881.w351627 w341306.w618655 w341306.w618655.w935852 w735868

theorem w493640.v044035 (K : w032377) (w393737 : w348858) (w187845 : w484239) (pl : w073375) {Γ : w632472} {s N T p e : Γ.α → ℕ} {F : ∀ a, w572068 (s a) (N a) ℂ}
    {y : ∀ a, Fin (T a) → ℂ} {w : ∀ a, Fin (p a) → ℂ} (hs : w417231 Γ s) (hN : w417231 Γ N) (hT : w417231 Γ T) (hp : w417231 Γ p) (he : w417231 Γ e)
    (hF : w309431 Γ F) (hy : w295602 Γ y) (hw : w295602 Γ w) : w418122 Γ fun a => ∃ g g' : Fin (N a) → Fin (N a) → ℂ,
      Matrix.of g * Matrix.of g' = 1 ∧ (∀ i j, w851393 (e a) (y a) (g i j)) ∧
        ∀ α, (w547636 g (F a)).coeff α ∈ {t | w851393 (e a) (w a) t} := by
  have t := w616670 K hN
  refine w790841 K t t fun Δ σ μ g hg => w790841 K (w864074 K μ t :) (w864074 K μ t :) fun Θ τ μ' g' hg' => ?_
  have M := v879687 K μ μ'
  have a1 := w078504 K (w864074 K M t :) (g := fun b => Matrix.of (g (τ b))) (g' := fun b => Matrix.of (g' b)) (w119351 K μ' hg :) hg'
  have w512847 : w117227 Δ fun b => {t | w851393 (e (σ b)) (w (σ b)) t} := w973183 K (Z := fun b => {t | w851393 (e (σ b)) (w (σ b)) t})
    fun Ξ ρ μ'' c hc => ((w393737 Ξ _ (w864074 K (v879687 K μ μ'' :) (w616670 K hp) :) _ _ c (w408590 K (v879687 K μ μ'' :) he :) (w119351 K (v879687 K μ μ'' :) hw :) hc).2.2 :)
  have a3 := ((w187845.1 Δ _ (w864074 K μ (w917920 K (w616670 K (w317951 K hs (w220534 1))) t) :)).2 _ _ _ w512847
    (((pl Δ _ _ (w408590 K μ hs :) (w408590 K μ hN :)).2 _ (w462872 K μ hF :)).1 g hg).1 (w408590 K μ he :)).1
  have a2 : w418122 Δ fun b => ∀ i j, w851393 (e (σ b)) (y (σ b)) (g b i j) := by
    refine w465623 K (w864074 K μ t :) fun Ξ ρ m i hi => w465623 K (w864074 K (v879687 K μ m :) t :) fun Ψ π m' j hj => ?_
    have M' := v879687 K (v879687 K μ m :) m'
    exact ((w393737 Ψ _ (w864074 K M' (w616670 K hT) :) _ _ _ (w408590 K M' he :) (w119351 K M' hy :) (e2 K (v879687 K m m' :) hg (w184345 K m' hi :) hj :)).2.2 :)
  exact (w464246 K a1 (w567507 K μ' (w464246 K a2 a3) :) :)

theorem w167707 : w806945 → w484239 → w813794 → w073375 → w589933 :=
  fun f w187845 _ pl Γ _ _ hs hN _ _ _ _ _ hT hk hG hy _ _ _ hp hw =>
    (w493640.v044035 f.tow032377 f.w377076 w187845 pl hs hN hT hp hk ((pl Γ _ _ hs hN).1 _ hG) hy hw :)

end w675311.E

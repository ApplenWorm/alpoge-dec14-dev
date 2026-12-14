import P.M45289
import P.M28844

set_option autoImplicit false
noncomputable section
namespace w675311.E
open MvPolynomial w419881.w688233 w419881.w351627 w341306.w618655.w935852
namespace w735868

variable (K : w032377) (w187845 : w484239) (pf : w813794) (pl : w073375) {Γ : w632472} {s N c e : Γ.α → ℕ} {Z : Γ.α → Set ℂ}
  {F : ∀ a, w572068 (s a) (N a) ℂ} {z : ∀ a, Fin (e a) → v973332 (s a) (N a) → ℂ} {m : ∀ a, Fin (N a) × Fin (N a) → Fin (e a) → ℂ}
  (hs : w417231 Γ s) (hN : w417231 Γ N) (he : w417231 Γ e)
include K hs hN

theorem w328124 : w568236 Γ fun a => v973332 (s a) (N a) := w917920 K (w616670 K (w317951 K hs (w220534 1))) (w616670 K hN)

include he

theorem v122109 (w512847 : w117227 Γ Z) (hz : w295602 Γ fun a (u : Fin (e a) × v973332 (s a) (N a)) => z a u.1 u.2)
    (hm : w295602 Γ fun a (u : (Fin (N a) × Fin (N a)) × Fin (e a)) => m a u.1 u.2) :
    w418122 Γ fun a => ∀ t, (∀ q, z a t q ∈ Z a) ∧ ∀ u, m a u t ∈ Z a := by
  refine w465623 K (w616670 K he) fun Δ σ μ t ht => w464246 K (w465623 K (w864074 K μ (w328124 K hs hN) :) fun Θ τ μ' q hq => ?_)
    (w465623 K (w864074 K μ (w917920 K (w616670 K hN) (w616670 K hN)) :) fun Θ τ μ' u hu => ?_)
  · exact (w646542 K (v879687 K μ μ' :) w512847 (e2 K (v879687 K μ μ' :) hz (w184345 K μ' ht :) hq :) :)
  · exact (w646542 K (v879687 K μ μ' :) w512847 (e2 K (v879687 K μ μ' :) hm hu (w184345 K μ' ht :) :) :)

include pf pl

theorem v224196 (hF : w309431 Γ F) (hz : w295602 Γ fun a (u : Fin (e a) × v973332 (s a) (N a)) => z a u.1 u.2)
    (hm : w295602 Γ fun a (u : (Fin (N a) × Fin (N a)) × Fin (e a)) => m a u.1 u.2) :
    w418122 Γ fun a => ∀ (Y : Fin (N a) → Fin (N a) → ℂ) u, ∑ t, m a u t * eval (z a t) (w393319 Y (F a)) = Y u.1 u.2 := by
  refine v104270 K (w616670 K hN) (w616670 K hN) fun Δ σ μ Y hY => w465623 K (w864074 K μ (w917920 K (w616670 K hN) (w616670 K hN)) :) fun Θ τ μ' u hu => ?_
  have hA := (((pl Δ _ _ (w408590 K μ hs :) (w408590 K μ hN :)).2 _ (w462872 K μ hF :)).1 Y hY).2
  have M := v879687 K μ μ'
  refine eq K (v940888 K (w864074 K M (w616670 K he) :) fun Ξ ρ μ'' t ht => ?_) (w191004 K μ' hY hu :)
  have M' := v879687 K M μ''
  have hA' := w462872 K (v879687 K μ' μ'' :) hA
  exact (v665522 K (e2 K M' hm (w184345 K μ'' hu :) ht :)
    (((pf.1 Ξ _ (w864074 K M' (w328124 K hs hN) :)).2.2.1 _ _ hA' hA').2.2.2.2 _ (row K M' hz ht :)) :)

include w187845

theorem v395425 (hc : w417231 Γ c) (w512847 : w117227 Γ Z) (hF : w309431 Γ F) (hz : w295602 Γ fun a (u : Fin (e a) × v973332 (s a) (N a)) => z a u.1 u.2)
    {l : ∀ a, Fin (N a)} (hl : w063846 Γ l) :
    w418122 Γ fun a => v251885 (Z a) (e a) (w939442 (c a) fun t => w238639 (F a) (z a t)) (X (l a) ^ e a) := by
  have hG : w727035 Γ fun a t => w238639 (F a) (z a t) := w794211 K (G := fun a t => w238639 (F a) (z a t)) fun Δ σ μ t ht =>
    (((pl Δ _ _ (w408590 K μ hs :) (w408590 K μ hN :)).2 _ (w462872 K μ hF :)).2.1 _ (row K μ hz ht :) :)
  have hX := (pf.1 Γ _ (w616670 K hN)).1 l hl
  exact (w187845.2.1 Γ _ (w597710 K (w616670 K he) (w917920 K (w354098 K (w616670 K he) hc) (w354098 K (w616670 K hN) hc))) N _ hN
    ((pf.2 Γ _ (w616670 K he) N _ hN hG).2 c hc) Z e _ w512847 he (((pf.1 Γ _ (w616670 K hN)).2.2.1 _ _ hX hX).2.2.2.1 e he) :)

theorem v392561 (hc : w417231 Γ c) (w512847 : w117227 Γ Z) (hF : w309431 Γ F) : w418122 Γ fun a => w837877 (Z a) (c a) (e a) (F a) := by
  unfold w837877
  refine w464246 K ((w187845.1 Γ _ (w328124 K hs hN)).2 Z F e w512847 hF he).1 (w790841 K (w328124 K hs hN) (w616670 K he) fun Δ σ μ z hz =>
    w790841 K (w864074 K μ (w616670 K he) :) (w864074 K μ (w917920 K (w616670 K hN) (w616670 K hN)) :) fun Θ τ μ' m hm => ?_)
  have M := v879687 K μ μ'
  have hz' := w119351 K μ' hz
  have a1 := v122109 K (z := fun b => z (τ b)) (Z := fun b => Z (σ (τ b))) (w408590 K M hs :) (w408590 K M hN :) (w408590 K M he :) (pS K M w512847 :) hz' hm
  have a2 := v224196 K pf pl (z := fun b => z (τ b)) (w408590 K M hs :) (w408590 K M hN :) (w408590 K M he :) (w462872 K M hF :) hz' hm
  refine w464246 K a1 (w464246 K a2 (w465623 K (w864074 K M (w616670 K hN) :) fun Ξ ρ μ'' l hl => ?_))
  have M' := v879687 K M μ''
  exact (v395425 K w187845 pf pl (z := fun b => z (τ (ρ b))) (Z := fun b => Z (σ (τ (ρ b)))) (w408590 K M' hs :) (w408590 K M' hN :) (w408590 K M' he :)
    (w408590 K M' hc :) (pS K M' w512847 :) (w462872 K M' hF :) (w119351 K μ'' hz' :) hl :)

end w735868

theorem w746321 : w806945 → w484239 → w813794 → w073375 → w998480 :=
  fun f w187845 pf pl Γ _ _ hs hN _ _ _ _ he hT hk hG hy _ =>
    (w735868.v392561 f.tow032377 w187845 pf pl hs hN he hk ((w187845.1 Γ _ (w616670 f.tow032377 hT)).1 _ hy) ((pl Γ _ _ hs hN).1 _ hG) :)

end w675311.E

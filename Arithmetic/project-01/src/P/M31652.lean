import P.M45289
import P.M28844

set_option autoImplicit false
noncomputable section
namespace w675311.E
open MvPolynomial w419881.w688233 w419881.w351627 w341306.w618655 w341306.w618655.w935852 w735868

theorem w337958 : w806945 → w484239 → w813794 → w073375 → w119500 w155721 := by
  intro f w187845 _ pl Γ D k hs hN _ _ _ _ _ hT hk hG hy hg E _
  have K := f.tow032377
  have t := w616670 K hN
  have hF := (pl Γ _ _ hs hN).1 _ hG
  have p := (pl Γ _ _ hs hN).2 _ hF
  have w512847 := (w187845.1 Γ _ (w616670 K hT)).1 _ hy
  have c := (w187845.1 Γ _ (w917920 K (w616670 K (w317951 K hs (w220534 1))) t)).2
  have a1 := v989661 K (f.more.2.2.2 Γ _ _ hN hg)
  have w531508 : w418122 Γ fun z => ∀ i j, w851393 (k z) (D z).y ((D z).g i j) := by
    refine w465623 K t fun Δ σ m i hi => w465623 K (w864074 K m t :) fun Θ τ m' j hj => ?_
    have M := v879687 K m m'
    exact ((f.w377076 Θ _ (w864074 K M (w616670 K hT) :) _ _ _ (w408590 K M hk :) (w119351 K M hy :)
      (e2 K M (g := fun z => (D z).g) hg (w184345 K m' hi :) hj :)).2.2 :)
  exact (v825352 K a1 (v825352 K p.2.2 (v825352 K (c _ _ _ w512847 hF hk).1 (v825352 K (c _ _ _ w512847 (p.1 (fun z => (D z).g) hg).1 hk).1 w531508))) :)

end w675311.E

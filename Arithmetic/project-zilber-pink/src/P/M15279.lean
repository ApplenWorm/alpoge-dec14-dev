import P.M97865
import P.M98300

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

open w080701 w816222 w703576 in
theorem w642673 : w356957 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c w920358 N N' _ w418967 hunif w070485 w070265 w435227 w516984
  have hγ := ok.pf
  have hγ' : w727035 p (lam • w157580 p - w868153 U) := (w925589.smul lam).v121055 hγ.1.1
  have hj : o + 1 ≤ m + 1 := ho
  set V := w357546 ι (v663444 0 : w617383 p o)
  set E := w357546 ι (v663444 1 : w617383 p m)
  set I₀ := w773382 (p ^ (o + 1)) ι {0}
  set I₁ := w773382 (p ^ (m + 1)) ι {1}
  have hd : Disjoint I₀ I₁ := by
    rw [Finset.disjoint_left]
    intro a h₁ h₂
    simp only [I₀, I₁, Finset.image_singleton, Finset.mem_singleton] at h₁ h₂
    rw [h₁, v558972, v558972] at h₂
    exact absurd (ι.injective (Prod.ext_iff.1 h₂).2) (by decide)
  have w285140 : DependsOn V (I₀ : Set v642603) := w896041 ι Finsupp.support_single_subset
  have w544493 : DependsOn E (I₁ : Set v642603) := w896041 ι Finsupp.support_single_subset
  have hV : w369767 V := w575947 0
  have hE : w369767 E := w575947 1
  have w168197 : Indep V E := w188743 w285140 w544493 hd
  have w166090 : N'.up = S.G (w868153 U) (o + 1) (o + 1) V := by
    rw [w435227, S.w530185 (Submodule.fg_span_singleton _), ← w103036,
      S.w930692 hγ (show w820074 (v663444 0 : w617383 p o) from w601781 1 0) le_rfl]
  have w507814 : N.up = S.G (w868153 U) (m + 1) (m + 1) E := by
    rw [w070485, S.w530185 (Submodule.fg_span_singleton _), ← w103036,
      S.w930692 hγ (show w820074 (v663444 1 : w617383 p m) from w601781 1 1) le_rfl]
  have w707079 : N'.w807418 = S.co (w868153 U) lam (o + 1) V ⊞₂ lam • w457746 W I₀ :=
    w516984.trans (w051482 p W Dg S U lam o ι 0 hU hI ok).1
  have w755437 : N.w807418 = S.co (w868153 U) lam (m + 1) E ⊞₂ lam • w457746 W I₁ :=
    w070265.trans (w051482 p W Dg S U lam m ι 1 hU hI ok).1
  have w246706 := w169297 S hγ hV lam
  have w879939 := w169297 S hγ hE lam
  have w769639 := w182975 S hγ hV
  have w269027 := w182975 S hγ hE
  have w807418 : N'.w807418 ⊞₂ N.w807418 =
      (S.co (w868153 U) lam (o + 1) V ⊞₂ S.co (w868153 U) lam (m + 1) E) ⊞₂ lam • w457746 W (I₀ ∪ I₁) := by
    rw [w707079, w755437, w114564.w623700 hd (w246706.2.w658189 w285140) (w879939.2.w658189 w544493)]
  have top : (S.G (w868153 U) (o + 1) (o + 1) V ⊞₂ S.G (w868153 U) (m + 1) (m + 1) E) ⊞₂
      (S.co (w868153 U) lam (o + 1) V ⊞₂ S.co (w868153 U) lam (m + 1) E) = lam • w851296 W (w886509 (I₀ ∪ I₁)) := by
    have w636277 := w048431 S hγ ok.le hV
    rw [(w986775 w168197 w769639.1 w246706.1 w636277.box w769639.2 w246706.2 w269027.2 w879939.2).2.2, S.w117004 hγ ok.le hV,
      S.w117004 hγ ok.le hE, ← w658576, w308644, w308644, ← w244004 hd]
  have w459613 : w369767 (v908891 w920358 E) := by
    have e : w523928 w920358 E 0 false = w920358 := funext fun ω => by simp [w523928]
    have := w703576.w644385 hunif (a := false) (b := true) (by decide)
    rwa [e] at this
  set κ : ZMod (p ^ (m + 1)) := (p : ZMod (p ^ (m + 1))) ^ c
  set Y : w131897 → ZMod (p ^ (m + 1)) := fun ω => w920358 ω + κ * E ω
  set w524497 : w131897 → ZMod (p ^ (o + 1)) := fun ω => v040221 p (o + 1) (Y ω)
  have hYE : w369767 (v908891 Y E) := w695525.w089268 w459613 κ
  have hY : w369767 Y := (w250976.1 hYE).1
  have w373938 : w369767 w524497 := w551233.w185481 hj hY
  have split : ∀ ω, w524497 ω = V ω + v040221 p (o + 1) κ * v040221 p (o + 1) (E ω) := fun ω => by
    simp only [w524497, Y]
    rw [w315292 hj, w574632 hj, ← congrFun w418967 ω]
  have w295031 : Indep w524497 E :=
    (w250976.1 hYE).2.2.mono (fun ω ω' e => congrArg (v040221 p (o + 1)) e) fun _ _ e => e
  have w025150 : S.G (w868153 U) (o + 1) (o + 1) w524497 = S.G (w868153 U) (m + 1) (o + 1) Y := by
    rw [S.w951578]
    rfl
  have low : ∀ γ, S.G γ (m + 1) (o + 1) w920358 = S.G γ (o + 1) (o + 1) V := fun γ => by
    rw [← S.w122130 le_rfl hj]
    exact congrArg _ w418967
  have w381272 : ∀ γ, w727035 p γ → S.G γ (o + 1) (o + 1) V ⊞₂ S.G γ (m + 1) (m + 1) E =
      S.G γ (m + 1) (o + 1) Y ⊞₂ S.G γ (m + 1) (m + 1) E := fun γ w730233 => by
    have sh := S.w826114 w730233 hj le_rfl (by omega : o + 1 ≤ m + 1 + c) 1 w920358 E w459613
    simp only [mul_one] at sh
    rw [← low γ]
    exact sh.symm
  have w956057 : ∀ n (Z : w131897 → ZMod (p ^ n)),
      S.co (w868153 U) lam n Z = S.G (lam • w157580 p - w868153 U) n n Z ⊞₂ lam • w433116 Dg n Z := fun n Z => by
    rw [S.w951578]
    rfl
  have w919233 : w521195 (lam • w433116 Dg (o + 1) V) ∧ v050344 V (lam • w433116 Dg (o + 1) V) :=
    ⟨((w911996.w810188 (D := Dg) _).w252960 _ hV).smul lam, (w140289 _).1.smul lam _ ((w911996.w810188 (D := Dg) _).eqv.v062926 hV)⟩
  have w277091 : w521195 (lam • w433116 Dg (m + 1) E) ∧ v050344 E (lam • w433116 Dg (m + 1) E) :=
    ⟨((w911996.w810188 (D := Dg) _).w252960 _ hE).smul lam, (w140289 _).1.smul lam _ ((w911996.w810188 (D := Dg) _).eqv.v062926 hE)⟩
  have w054955 := w182975 S hγ' hV
  have w197981 := w182975 S hγ' hE
  have w154686 : S.co (w868153 U) lam (o + 1) V ⊞₂ S.co (w868153 U) lam (m + 1) E =
      (S.G (lam • w157580 p - w868153 U) (o + 1) (o + 1) V ⊞₂ S.G (lam • w157580 p - w868153 U) (m + 1) (m + 1) E) ⊞₂
        (lam • w433116 Dg (o + 1) V ⊞₂ lam • w433116 Dg (m + 1) E) := by
    rw [w956057, w956057, (w986775 w168197 w054955.1 w919233.1 (w956057 _ V ▸ w246706.1) w054955.2 w919233.2 w197981.2 w277091.2).2.2]
  have w797486 : (I₀ : Set v642603) ⊆ (I₀ ∪ I₁ : Finset v642603) := Finset.coe_subset.2 Finset.subset_union_left
  have w628140 : (I₁ : Set v642603) ⊆ (I₀ ∪ I₁ : Finset v642603) := Finset.coe_subset.2 Finset.subset_union_right
  have hx : w964890 (I₀ ∪ I₁) (S.G (w868153 U) (o + 1) (o + 1) V ⊞₂ S.G (w868153 U) (m + 1) (m + 1) E) :=
    (w070183 _).1.box _ (w769639.2.w658189 (w285140.mono w797486)) _ (w269027.2.w658189 (w544493.mono w628140))
  have hxc : w521195 (S.co (w868153 U) lam (o + 1) V ⊞₂ S.co (w868153 U) lam (m + 1) E) ∧
      w964890 (I₀ ∪ I₁) (S.co (w868153 U) lam (o + 1) V ⊞₂ S.co (w868153 U) lam (m + 1) E) :=
    ⟨v362312.w797064 (S.w994413 hγ lam (o + 1)) (S.w994413 hγ lam (m + 1)) (w250976.2 ⟨hV, hE, w168197⟩),
      (w070183 _).1.box _ (w246706.2.w658189 (w285140.mono w797486)) _ (w879939.2.w658189 (w544493.mono w628140))⟩
  obtain ⟨-, -, -, w990904⟩ := w315823 (B := w036615.v114596 (I₀ ∪ I₁)) ⟨hxc.1, w924746.2 hxc.2⟩ (w924746.2 hx)
    (by rw [w983851]; exact top)
  rw [w166090, w507814, w807418, ← w803737]
  have w315313 := (w182975 S hγ w373938).2
  refine w990904 _ (w924746.2 (w315313.w658189 fun ω ω' h => ?_)) ?_
  · rw [split, split, w285140 fun n hn => h n (w797486 hn), w544493 fun n hn => h n (w628140 hn)]
  have mass : w903466.w530770 (S.G (w868153 U) (o + 1) (o + 1) w524497) (w851296 W (w886509 (I₀ ∪ I₁))) =
      ((o + 1 : ℕ) : ℝ) * w254600 p (w868153 U) := by
    have w951878 : w851296 W V = w851296 W (w886509 I₀) := w308644 0
    have w038366 : w851296 W E = w851296 W (w886509 I₁) := w308644 1
    have e : w851296 W (w886509 (I₀ ∪ I₁)) = w851296 W (v908891 w524497 E) := by
      rw [w244004 hd, ← w951878, ← w038366, ← (w878789 w168197).1]
      refine w715882 (fun ω ω' e => ?_) (fun ω ω' e => ?_)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        have h₁ := split ω
        have h₂ := split ω'
        rw [show w524497 ω = w524497 ω' from e₁, show E ω = E ω' from e₂] at h₁
        exact add_right_cancel (h₁.symm.trans h₂)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        show w524497 ω = w524497 ω'
        rw [split, split, show V ω = V ω' from e₁, show E ω = E ω' from e₂]
    rw [e, (w075432 w295031 w315313).1, w044525, S.w308441 hγ le_rfl w373938]
  rw [w983851, mass, w025150, w381272 _ hγ, w154686, w381272 _ hγ']
  have pos : ∀ u, w406324 u → 0 ≤ w903466.w530770 (S.G (w868153 U) (m + 1) (o + 1) Y) u := fun u hu =>
    w398690 (S.w907751 hγ hj) (S.w515524 hγ hγ le_rfl le_rfl hj) hY hu
  have n₁ := pos _ ⟨I₁, w269027.2.mono (w945478 w544493)⟩
  have n₂ := pos _ ⟨I₁, w197981.2.mono (w945478 w544493)⟩
  have n₃ := pos _ ⟨I₀ ∪ I₁, (w140289 _).1.box _ (w919233.2.mono (w945478 (w285140.mono w797486))) _
    (w277091.2.mono (w945478 (w544493.mono w628140)))⟩
  have b₁ := w828581 (S.G (w868153 U) (m + 1) (o + 1) Y) (S.G (w868153 U) (m + 1) (o + 1) Y)
    (S.G (w868153 U) (m + 1) (m + 1) E)
  have b₂ := w828581 (S.G (w868153 U) (m + 1) (o + 1) Y)
    (S.G (lam • w157580 p - w868153 U) (m + 1) (o + 1) Y ⊞₂ S.G (lam • w157580 p - w868153 U) (m + 1) (m + 1) E)
    (lam • w433116 Dg (o + 1) V ⊞₂ lam • w433116 Dg (m + 1) E)
  have b₃ := w828581 (S.G (w868153 U) (m + 1) (o + 1) Y) (S.G (lam • w157580 p - w868153 U) (m + 1) (o + 1) Y)
    (S.G (lam • w157580 p - w868153 U) (m + 1) (m + 1) E)
  have g₁ := S.gram (w868153 U) (w868153 U) (m + 1) (o + 1) (o + 1) Y hγ hγ hj hj hY
  have g₂ := S.gram (w868153 U) (lam • w157580 p - w868153 U) (m + 1) (o + 1) (o + 1) Y hγ hγ' hj hj hY
  rw [min_self] at g₁ g₂
  have key : (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * w254600 p (w868153 U)) =
      ((o + 1 : ℕ) : ℝ) * w025060 p (w868153 U) (w868153 U) + ((o + 1 : ℕ) : ℝ) * w025060 p (w868153 U) (lam • w157580 p - w868153 U) := by
    rw [← mul_add, w682223 hγ ok.le]
    ring
  change (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * w254600 p (w868153 U)) ≤ _
  linarith

end w439130.w906888.w565755

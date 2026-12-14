import P.M50401
import P.M78471
import P.M01397
import P.M62620
import P.M54571

section

open scoped NNReal
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w205921
open w080701

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ}
  {lam : ℝ≥0}

omit [NeZero p] in
theorem w222712 (ok : v364617 p (w868153 U) lam) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) :
    w521195 (S.w966821 (w868153 U) lam ι (v657442 (v663444 l : w617383 p m))) ∧
      w964890 {w573943 p m ι l} (S.w966821 (w868153 U) lam ι (v657442 (v663444 l : w617383 p m))) := by
  have e : v657442 (v663444 l : w617383 p m) = w560388.v642264 (v663444 l) (m + 1) := by simp [v657442, w560388.v642264]
  have w228972 := S.w907751 ok.pf (le_refl (m + 1))
  rw [e, S.w530185 (w616680 _ _), S.w930692 ok.pf w884232 le_rfl]
  exact ⟨w228972.w252960 _ w575947,
    (w228972.eqv.v062926 (w575947 (ι := ι) (l := l))).w658189
        (w108994 (Finset.mem_singleton_self _))⟩

theorem w005251 (hU : IsOpen U) (hI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (m : ℕ) (ι : ℕ ↪ ℕ)
    (l : ℕ) : w521195 (S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p m) l)) ∧
      w964890 {w573943 p m ι l} (S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p m) l)) :=
  ⟨(S.w563457 ok (.inr (w995239 1 l))).1, (w051482 p W D S U lam m ι l hU hI ok).2⟩

omit [NeZero p] in
theorem w881318 {I I' : Finset v642603} (hd : Disjoint I I') (N : w816164 W.M)
    (hu : w964890 I N.up)
    (hd' : w964890 I N.w807418) {z : W.M.F} (hz : w521195 z) (on : w964890 I' z) :
        w560912.w746031 N.up N.w807418 z := by
  rw [N.w224517.w584887, w450247 hd.symm hz on hu, w450247 hd.symm hz on hd', add_zero]

end w205921

open w080701 w205921 in
theorem w821321 : w205921 := by
  intro p _ _ W _ D S U lam m hU hI ok o _ ι N N' hu hd hu' hd'
  have ne : Disjoint ({w573943 p m ι 1} : Finset v642603) {w573943 p o ι 0} := by
    refine Finset.disjoint_singleton.2 fun e => ?_
    have := ι.injective (congrArg Prod.snd e)
    exact one_ne_zero this
  have bu := w222712 S ok m ι 1
  have w236842 := w005251 S hU hI ok m ι 1
  have w241320 := w222712 S ok o ι 0
  have w612395 := w005251 S hU hI ok o ι 0
  rw [← hu, ← hd] at *
  rw [← hu', ← hd'] at *
  refine ⟨fun b => ?_, fun i j => ?_⟩
  · cases b
    exacts [N'.w224517, N.w224517]
  · cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨N'.w224517.w472739, N'.w224517.w190929⟩
    · exact ⟨w881318 ne.symm N' w241320.2 w612395.2 bu.1 bu.2,
          w881318 ne.symm N' w241320.2 w612395.2 w236842.1 w236842.2⟩
    · exact ⟨w881318 ne N bu.2 w236842.2 w241320.1 w241320.2,
          w881318 ne N bu.2 w236842.2 w612395.1 w612395.2⟩
    · exact ⟨N.w224517.w472739, N.w224517.w190929⟩

end w439130.w906888.w565755

end

end

section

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
    ⟨((w911996.w810188 (D := Dg) _).w252960 _ hV).smul lam,
        (w140289 _).1.smul lam _ ((w911996.w810188 (D := Dg) _).eqv.v062926 hV)⟩
  have w277091 : w521195 (lam • w433116 Dg (m + 1) E) ∧ v050344 E (lam • w433116 Dg (m + 1) E) :=
    ⟨((w911996.w810188 (D := Dg) _).w252960 _ hE).smul lam,
        (w140289 _).1.smul lam _ ((w911996.w810188 (D := Dg) _).eqv.v062926 hE)⟩
  have w054955 := w182975 S hγ' hV
  have w197981 := w182975 S hγ' hE
  have w154686 : S.co (w868153 U) lam (o + 1) V ⊞₂ S.co (w868153 U) lam (m + 1) E =
      (S.G (lam • w157580 p - w868153 U) (o + 1) (o + 1) V ⊞₂ S.G (lam • w157580 p - w868153 U) (m + 1)
          (m + 1) E) ⊞₂
        (lam • w433116 Dg (o + 1) V ⊞₂ lam • w433116 Dg (m + 1) E) := by
    rw [w956057, w956057, (w986775 w168197 w054955.1 w919233.1 (w956057 _ V ▸ w246706.1) w054955.2 w919233.2 w197981.2 w277091.2).2.2]
  have w797486 : (I₀ : Set v642603) ⊆ (I₀ ∪ I₁ : Finset v642603) :=
      Finset.coe_subset.2 Finset.subset_union_left
  have w628140 : (I₁ : Set v642603) ⊆ (I₀ ∪ I₁ : Finset v642603) :=
      Finset.coe_subset.2 Finset.subset_union_right
  have hx : w964890 (I₀ ∪ I₁) (S.G (w868153 U) (o + 1) (o + 1) V ⊞₂ S.G (w868153 U) (m + 1) (m + 1) E) :=
    (w070183 _).1.box _ (w769639.2.w658189 (w285140.mono w797486)) _ (w269027.2.w658189 (w544493.mono w628140))
  have hxc : w521195 (S.co (w868153 U) lam (o + 1) V ⊞₂ S.co (w868153 U) lam (m + 1) E) ∧
      w964890 (I₀ ∪ I₁) (S.co (w868153 U) lam (o + 1) V ⊞₂ S.co (w868153 U) lam (m + 1) E) :=
    ⟨v362312.w797064 (S.w994413 hγ lam (o + 1)) (S.w994413 hγ lam (m + 1))
        (w250976.2 ⟨hV, hE, w168197⟩),
      (w070183 _).1.box _ (w246706.2.w658189 (w285140.mono w797486)) _ (w879939.2.w658189 (w544493.mono w628140))⟩
  obtain ⟨-, -, -, w990904⟩ := w315823 (B := w036615.v114596 (I₀ ∪ I₁)) ⟨hxc.1, w924746.2 hxc.2⟩
      (w924746.2 hx)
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
      ((o + 1 : ℕ) : ℝ) * w025060 p (w868153 U) (w868153 U) + ((o + 1 : ℕ) : ℝ) * w025060 p (w868153 U)
          (lam • w157580 p - w868153 U) := by
    rw [← mul_add, w682223 hγ ok.le]
    ring
  change (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * w254600 p (w868153 U)) ≤ _
  linarith

end w439130.w906888.w565755

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w336758
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem w518605 (ok : v364617 p (w868153 U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (g : w080701.w328301) {a : w617383 p m}
    (ha : w820074 a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.w966821 (w868153 U) lam ι (v642264 a i) = S.G (w868153 U) (m + 1) i (w080701.w205776 g (w357546 ι a)) := by
  rw [S.w530185 (w616680 a i), S.w930692 ok.pf ha hi, (S.w907751 ok.pf hi).eqv g _ (w308142 ha)]

theorem w991830 (hU : IsOpen U) (hI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) {o : ℕ} (ι : ℕ ↪ ℕ)
    {a : w617383 p o}
    (ha : a 0 = 1) (N' : w816164 W.M) (hu : N'.up = S.w966821 (w868153 U) lam ι (v657442 (v663444 0 : w617383 p o)))
    (hd : N'.w807418 = S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p o) 0)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, N'.v286093 p D c (S.w966821 (w868153 U) lam ι (v657442 a)) := by
  obtain ⟨Ω, X, φ, hφ, e⟩ := S.w308583 hU hI ok o ι
  have hN : N' = (X.w110838 0).map hφ := w816164.ext
    (by rw [hu, ← e _ (.inl (Submodule.fg_span_singleton _)), ← X.w778701]; rfl)
    (by rw [hd, ← e _ (.inr (w995239 _ _)), ← X.w198644]; rfl)
  obtain ⟨c, hc⟩ := X.w717780 ha
  refine ⟨c, hc.mono fun D hD => ?_⟩
  rw [hN, ← e _ (.inl (Submodule.fg_span_singleton _))]
  exact (w816164.v286093.v274980 hφ).2 (hD ())

end w336758

open w336758 in
theorem w494711 : w336758 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c w920358 N' _ w418967 _ w435227 w516984
  have hle : o + 1 ≤ m + 1 := ho
  set I := ({w573943 p o ι 1, w573943 p m ι 1} : Finset _)
  have w760408 : w080701.w369767 fun ω => w080701.v040221 p (o + 1) (w357546 ι (v663444 1 : w617383 p m) ω) := by
    have := (w575947 (ι := ι) (l := 1) (m := m)).comp
      (w080701.w904530 (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (o + 1)))).toAddMonoidHom
        (ZMod.castHom_surjective (pow_dvd_pow p hle)))
    simp only [w080701.w659106 hle]
    exact this
  obtain ⟨g, hg, w247319⟩ := w080701.conj (Z := w357546 ι (v663444 1 : w617383 p o))
    (Z' := fun ω => w080701.v040221 p (o + 1) (w357546 ι (v663444 1 : w617383 p m) ω)) (I := I)
    (w108994 (by simp [I]))
    (fun _ _ h => congrArg (w080701.v040221 p (o + 1)) (w108994 (by simp [I]) h))
    (w080701.w063112.w664926 w575947 w760408)
  have hd : Disjoint {w573943 p o ι 0} I := Finset.disjoint_singleton_left.2 (by
    simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => zero_ne_one (ι.injective (congrArg Prod.snd e)),
      fun e => zero_ne_one (ι.injective (congrArg Prod.snd e))⟩)
  have w955478 : w080701.w205776 g (w357546 ι (v663444 0 : w617383 p o)) = w357546 ι (v663444 0) :=
    v084879.w560690.w525708 hg hd (w108994 (Finset.mem_singleton_self _))
  set a : w617383 p o := v663444 0 + (p : ZMod (p ^ (o + 1))) ^ c • v663444 1
  have ha : a 0 = 1 := by simp [a]
  have hy : S.G (w868153 U) (o + 1) (o + 1) (fun ω =>
      w080701.v040221 p (o + 1) (w920358 ω + (p : ZMod (p ^ (m + 1))) ^ c *
      w357546 ι (v663444 1 : w617383 p m) ω)) = g • S.w966821 (w868153 U) lam ι (v657442 a) := by
    rw [show v657442 a = v642264 a (o + 1) from (w103036 a).symm,
        w518605 S ok ι g (w616397 ha) le_rfl]
    congr 1
    funext ω
    have e0 := congrFun w955478 ω
    have e1 := congrFun w247319 ω
    have w337609 := congrFun w418967 ω
    simp only [w080701.w205776, Function.comp_apply] at e0 e1 w337609 ⊢
    simp only [a, w357546, w080701.w964112, w080701.w246463] at e0 e1 ⊢
    have hp : w080701.v040221 p (o + 1) ((p : ZMod (p ^ (m + 1))) ^ c) =
        (p : ZMod (p ^ (o + 1))) ^ c := by
      rw [w080701.w659106 hle, map_pow, map_natCast]
    rw [w080701.w315292 hle, w080701.w574632 hle, w337609, e0, e1, hp]
  have up := (v084879.w926814 p W Dg S U lam o hU hI ok ι 0 (o + 1) le_rfl).2 g I hg hd
  have w807418 := (w051482 p W Dg S U lam o ι 0 hU hI ok).2 g I hg hd
  have hfix : N'.map (W.w610832 g) = N' := w816164.ext (by show g • N'.up = N'.up; rw [w435227]; exact up)
    (by show g • N'.w807418 = N'.w807418; rw [w516984]; exact w807418)
  obtain ⟨c', hc'⟩ := w991830 S hU hI ok ι ha N' w435227 w516984
  refine ⟨c', hc'.mono fun D hD => ?_⟩
  have key := (w816164.v286093.v274980 (W.w610832 g)).2 hD
  rw [hfix] at key
  rw [hy]
  exact key

end w439130.w906888.w565755

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w517416
variable {p : ℕ} [Fact p.Prime]

theorem w176953 [NeZero p] (y : v608917 p) : w012146 (w306335 y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [w306335] at this

end w517416

end w439130.w906888.w565755

end

end

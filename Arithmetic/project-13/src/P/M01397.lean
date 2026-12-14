import P.M62620
import P.M84916
import P.M33169
import P.M65132

noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444)

namespace w898345
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem w128008 (g : w234091 p m) (v : w844553 p) :
    w988010 g v = Finsupp.linearCombination (v608917 p) (fun l => w018176 (g.1 (v663444 l))) v :=
  (Finsupp.linearCombination_apply _ _).symm

theorem w456324 (g : w234091 p m) (v : w844553 p) (i : ℕ)
    (h : ∀ l, v l ≠ 0 → g.1 (v663444 l) i = 0) : w988010 g v i = 0 := by
  unfold w988010
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  simp [w018176, h l (Finsupp.mem_support_iff.1 hl)]

omit [Fact p.Prime] in
theorem w070218 {a : w617383 p m} (ha : a ∈ w560388.hyp (1 : w234091 p m) 0) : a 0 = 0 := by
  have hle : w560388.hyp (1 : w234091 p m) 0 ≤ LinearMap.ker (Finsupp.lapply 0) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    change (Finsupp.single k (1 : ZMod (p ^ (m + 1)))) 0 = 0
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd h (Set.mem_compl_singleton_iff.1 hk)
  simpa using hle ha

def w293022 (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* w702044 p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (w702044 p)

def v711957 : w844553 p →+ (ℕ →₀ w702044 p) :=
  Finsupp.mapRange.addMonoidHom (WittVector.constantCoeff (p := p) (R := w702044 p)).toAddMonoidHom

def reduce (g : w234091 p m) : (ℕ →₀ w702044 p) →ₗ[w702044 p] (ℕ →₀ w702044 p) :=
  Finsupp.linearCombination (w702044 p) fun l => (g.1 (v663444 l)).mapRange (w293022 p m) (map_zero _)

theorem w556478 (x : ZMod (p ^ (m + 1))) :
    WittVector.constantCoeff ((x.val : v608917 p)) = w293022 p m x := by
  rw [map_natCast, w293022, ZMod.castHom_apply, ZMod.natCast_val]

theorem w105912 (x : v608917 p) (a : w617383 p m) :
    v711957 (x • w018176 a) = WittVector.constantCoeff x • a.mapRange (w293022 p m)
        (map_zero _) := by
  ext i
  show WittVector.constantCoeff (x * ((a i).val : v608917 p)) =
      WittVector.constantCoeff x * w293022 p m (a i)
  rw [map_mul, w556478]

theorem w026179 (g : w234091 p m) (v : w844553 p) : v711957 (w988010 g v) =
    reduce g (v711957 v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [w128008]
  | add v w w573381 hw =>
    rw [w128008, map_add, ← w128008,
      ← w128008, map_add, w573381, hw, map_add, map_add]
  | single l x =>
    rw [w988010, Finsupp.sum_single_index (by rw [zero_smul]), w105912]
    simp [v711957, reduce, Finsupp.linearCombination_single]

theorem w496383 (g : w234091 p m) (a : w617383 p m) :
    reduce g (a.mapRange (w293022 p m) (map_zero _)) =
        (g.1 a).mapRange (w293022 p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapRange_add (map_add _), map_add, ha, hb]
  | single l r =>
    have w240005 : (Finsupp.single l r : w617383 p m) = r • v663444 l := by simp
    rw [Finsupp.mapRange_single, reduce, Finsupp.linearCombination_single, w240005, map_smul]
    ext i
    simp

theorem w749255 (g : w234091 p m) : Function.Injective (reduce g) := by
  have hinv : (reduce g⁻¹).comp (reduce g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l b => ?_
    have w266882 : (g⁻¹).1 (g.1 (v663444 l)) = v663444 l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    have w240005 : reduce g (Finsupp.single l b) =
        b • (g.1 (v663444 l)).mapRange (w293022 p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, w240005, map_smul, w496383, w266882, Finsupp.mapRange_single,
        map_one, Finsupp.smul_single_one, LinearMap.id_apply]
  exact Function.LeftInverse.injective (g := reduce g⁻¹) fun w => LinearMap.congr_fun hinv w

theorem w076022 (x : v608917 p) : IsUnit x ↔ WittVector.constantCoeff x ≠ 0 :=
  ⟨fun h => (h.map _).ne_zero, fun h => WittVector.isUnit_of_coeff_zero_ne_zero x
      (by simpa using h)⟩

theorem w261646 (g : w234091 p m) {v : w844553 p} (w573381 : v.v522967) :
    (w988010 g v).v522967 := by
  obtain ⟨l, hl⟩ := w573381
  have w713276 : v711957 v ≠ 0 := fun h =>
    (w076022 _).1 hl (by simpa [v711957] using DFunLike.congr_fun h l)
  have hne' : v711957 (w988010 g v) ≠ 0 := by
    rw [w026179]
    exact fun h => w713276 (w749255 g (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne'
  exact ⟨i, (w076022 _).2 (by simpa [v711957] using hi)⟩

end w898345

open w898345 in
theorem w434728 : w898345 := by
  intro p _ m g v i w961853 _ w495259 w573381
  refine ⟨w456324 g v 0 fun l hl => ?_, w261646 g w573381,
    w456324 g v i, fun c => ?_⟩
  · have w308160 : l ≠ 0 := by
      rintro rfl
      exact hl w961853
    have hmem : v663444 l ∈ w560388.hyp (1 : w234091 p m) 0 := Submodule.subset_span ⟨l, w308160, rfl⟩
    refine w070218 ?_
    rw [← w495259]
    exact Submodule.mem_map_of_mem hmem
  · simp only [w128008, map_smul]

end w439130.w906888.w565755.v084879

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w075859
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem w575224 (ok : v364617 p (w868153 U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.w966821 (w868153 U) lam ι (v642264 (v663444 i : w617383 p m) k) = S.G (w868153 U) (m + 1) k (w357546 ι (v663444 i : w617383 p m)) := by
  rw [S.w530185 (w616680 _ k), S.w930692 ok.pf w884232 hk]

theorem w931057 (ok : v364617 p (w868153 U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    w080701.w964890 {w573943 p m ι i} (S.w966821 (w868153 U) lam ι (v642264 (v663444 i : w617383 p m) k)) := by
  rw [w575224 S ok ι i hk]
  exact ((S.w907751 ok.pf hk).eqv.v062926 w575947).w658189 (w108994 (Finset.mem_singleton_self _))

end w075859

theorem w926814 : w075859 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨w075859.w931057 S ok ι i hk, ?_⟩
  rw [v657442, ← w103036]
  exact w075859.w931057 S ok ι i le_rfl

end w439130.w906888.w565755.v084879

end

end

noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w560388 w439130.w906888 w439130.w906888.w565755
open w357961.w080701 (w702044 w617383 v663444)

namespace w575546

theorem w671286 {p m : ℕ} (k : ℕ) (a : ZMod (p ^ (m + 1))) :
    (Finsupp.single k a : w617383 p m) = a • v663444 k := by
  simp [v663444, Finsupp.smul_single]

end w575546

open w568932 w575546 in
theorem w347810 : w575546 := by
  intro hD p _ m w
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => w282259 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, w282259,
        List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    exact ⟨l, hl, c, w671286 l _⟩
  · intro l
    rw [w604997, Finset.sum_map_toList w.support fun i =>
        w658767 (w282259 (m := m) i (t i) (m + 1))]
    simp only [w721719 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end w439130.w906888.w565755.v084879

end

section

open Filter
noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w347164

open w464698

theorem w266286 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} (h : w354531) {x y : W.M.F} {c : ℝ}
    (hn : w623087 x y c) : w623087 (h • x) (h • y) c :=
  (w088271 (W.w610832 h)).2 hn

theorem w090103 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : ℕ ↪ ℕ} {h : w354531} {g : w234091 p m} {i k c : ℕ}
    {w : w844553 p}
    (hw0 : w 0 = 0) (hwi : w i = 0) (hk : w k ≠ 0) (hH : v481252 g (hyp 1 0) = hyp 1 0)
    (hgi : g.1 (v663444 k) i = 0)
    (w182117 : w205776 h (w357546 ι (v663444 k : w617383 p m)) = w357546 ι (g.1 (v663444 k))) :
    let a : w617383 p m := (p : ZMod (p ^ (m + 1))) ^ c • v663444 k
    a 0 = 0 ∧ a i = 0 ∧ g.1 a 0 = 0 ∧ g.1 a i = 0 ∧ w205776 h (w357546 ι a) = w357546 ι (g.1 a) := by
  intro a
  have w532320 : k ≠ 0 := fun e => hk (e ▸ hw0)
  have hki : k ≠ i := fun e => hk (e ▸ hwi)
  have off : ∀ j, j ≠ k → a j = 0 := fun j hj => by
    simp [a, Ne.symm hj]
  refine ⟨off 0 (Ne.symm w532320), off i (Ne.symm hki), ?_, ?_, ?_⟩
  · exact w072332 hH (off 0 (Ne.symm w532320))
  · simp only [a, map_smul, Finsupp.smul_apply, hgi, _root_.smul_zero]
  · simp only [a, map_smul, w357546, w080701.w246463]
    funext ω
    have e := congrFun w182117 ω
    simp only [w205776, Function.comp_apply, w357546] at e ⊢
    rw [e]

end w347164

open w347164 w464698 in
theorem w763819 : w347164 := by
  intro lim w395860 w535681 hz w727902 p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ link O h g s i w hs w802658
      hw0 hwi hg0 hH
    w495259 w329077 hfix
  obtain ⟨u, hu, huw⟩ := w395860 p m w
  have w223371 : ∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧
      w205776 h (w357546 ι l.1) = w357546 ι (g.1 l.1) := fun l hl => by
    obtain ⟨k, hk, c, hc⟩ := hu l hl
    rw [hc]
    exact w090103 hw0 hwi hk hH (w495259 k hk).1 (w495259 k hk).2
  set u' := u.map fun l => (g.1 l.1, l.2)
  have w343311 : ∀ l ∈ u', l.1 0 = 0 := fun l hl => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    exact (w223371 y hy).2.2.1
  have hc' : (w658767 u').v341837 (m + 1) (w988010 g w) :=
    w021584 (v660856 (w112142 g u)) (w571439 g huw)
  have step : ∀ E, h • w169362 hφ (X.a s • X.w857491 E (w270168 E u)) =
      w169362 hφ (X.a s • X.w857491 E (w270168 E u')) :=
    fun E => by
      have e := w535681 hz w727902 p W D S U lam m hU hI ok ι Ω κ X φ hφ link h g s i E
          (w270168 E u) hs w802658
        (fun l hl => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
          exact w223371 y hy) w329077 hfix
      rw [e]
      simp [u', w270168, List.map_map, Function.comp_def]
  obtain ⟨c₁, h₁⟩ := O.word u w (fun l hl => (w223371 l hl).1) huw
  obtain ⟨c₂, h₂⟩ := O.word u' (w988010 g w) w343311 hc'
  have t₁ : w775657 p (fun E => w169362 hφ (X.a s • X.w857491 E (w270168 E u')))
      (h • w169362 hφ (X.a s • O.pt w)) :=
    ⟨c₁, h₁.mono fun E hE => by
      dsimp only at hE ⊢
      rw [← step E]
      exact w266286 h ((w088271 hφ).2 (hE.smul _))⟩
  have t₂ : w775657 p (fun E => w169362 hφ (X.a s • X.w857491 E (w270168 E u')))
      (w169362 hφ (X.a s • O.pt (w988010 g w))) :=
    ⟨c₂, h₂.mono fun E hE => (w088271 hφ).2 (hE.smul _)⟩
  exact (lim p W.M _).2.1 _ _ t₁ t₂

end w439130.w906888.w565755.v084879

end

end

section

open scoped NNReal
noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w115611
open w080701
variable {K : Type} [Field K] {W : w058570 K} [W.IsDense]

private theorem w430833 {I : Finset v642603} {x x' : W.M.F} (h : w560912.w880964 x x') (hx : w964890 I x)
    (hx' : w964890 I x') {U : W.M.Sub Unit} (hU : U ∈ w516530 W I) : w560912.w911999 x x' U := by
  obtain ⟨I', hd, hU⟩ := hU
  have indep : ∀ {y : W.M.F}, w964890 I y → ∀ a, w322504.w553964 (U ⊓ y.step a) =
      w322504.w553964 U * w322504.w553964 (y.step a) := fun hy a => by
    have := w849817 hU (hy.v187697 hd.symm a)
    rwa [v747052.Sub.w972527, inf_comm, mul_comm] at this
  rw [w560912.w911999, w338052 (indep hx), w338052 (indep hx'), h.v463997]
  ring

private theorem w560012 {I : Finset v642603} {x x' : W.M.F} (h : w560912.w880964 x x') (hx : w964890 I x)
    (hx' : w964890 I x') {S : W.M.Sub Unit} (hS : w788341 W I S) : w560912.w911999 x x' S := by
  have shift : ∀ {U : W.M.Sub Unit},
      w560912.w911999 x x' U ↔ w560912.w911999 (x.v933416 (-x.v463997)) (x'.v933416 (-(-x.v463997))) U :=
          fun {U} => by
    rw [w560912.w911999, w560912.w911999, w560912.w744319, w560912.w744319]
    constructor <;> intro e <;> linarith
  have mass : v296260 (W.M.Sub Unit) = 1 := W.mass
  refine shift.2 (w322504.w092001 (h.v933416 _) ?_
      (fun U hU => shift.1 (w430833 h hx hx' hU)) hS)
  rw [w560912.w669734, mass]
  ring

end w115611

theorem w013211 : w115611 := by
  intro p _ _ W _ D S U lam m _ _ ok ι Ω κ X φ hφ hζ i y n hy up w807418
  refine hy W.M φ hφ n fun N hN => ?_
  rw [hζ N hN.w207211]
  obtain ⟨d, on⟩ := S.w536340 ok hN
  exact fun t => w115611.w560012 n.w224517 up w807418 (on.v187697 w606729 t)

end w439130.w906888.w565755.v084879

end

end

noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w630197)

theorem w089000 : w876072 := by
  intro p _ _ W h
  refine ⟨fun x y => w058570.w648701 _ h x y, fun n x hu hd hx => ?_⟩
  have w403448 := w322504.w391645 _ (W.w610832 h Unit) n.w224517 hx
  change w560912.w746031 (h • n.up) (h • n.w807418) (h • x) at w403448
  rwa [hu, hd] at w403448

end w439130.w906888.w565755.v084879

end

noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289)

namespace w820635

theorem w517104 {L : Type} [w694147 L] {x y : w560912 L} (h : w623087 x y 0) : x = y := by
  ext a
  have h₁ := h.1 a
  have h₂ := h.2 a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end w820635

theorem w103334 : w820635 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k x y hk w990904 h
  obtain ⟨o₁, w542027, -, w123209, w166791⟩ := S.w291541 (ι := ι) ok i (le_refl (m + 1))
  obtain ⟨o₂, w373843, -, w442274, -⟩ := S.w291541 (ι := ι) ok i hk
  have line : ∀ j ≤ m + 1, S.w966821 (w868153 U) lam ι (v642264 (v663444 i : w617383 p m) j) =
      S.G (w868153 U) (m + 1) j (w357546 ι (v663444 i : w617383 p m)) :=
    fun j hj => (S.w530185 (w616680 _ _)).trans (S.w930692 ok.pf w884232 hj)
  have w345646 : ∀ j ≤ m + 1, w080701.w964890 {w573943 p m ι i}
      (S.G (w868153 U) (m + 1) j (w357546 ι (v663444 i : w617383 p m))) := by
    intro j hj
    have := ((S.w907751 ok.pf hj).eqv.v062926 (w575947 (ι := ι) (l := i))).on w305671.ge
    simpa [w080701.w036615.w662836, w080701.w036615.v114596] using this
  have top : S.w966821 (w868153 U) lam ι (v657442 (v663444 i : w617383 p m)) =
      S.G (w868153 U) (m + 1) (m + 1) (w357546 ι (v663444 i : w617383 p m)) :=
    (congrArg _ (w103036 _).symm).trans (line _ le_rfl)
  rw [top, line k hk] at h
  let n₁ : w816164 W.M := ⟨_, o₁, w542027⟩
  let n₂ : w816164 W.M := ⟨_, o₂, w373843⟩
  obtain ⟨x₁, y₁⟩ := w990904 n₁ (w345646 _ le_rfl) w123209
  obtain ⟨x₂, y₂⟩ := w990904 n₂ (w345646 _ hk) w442274
  have base : w623087 (x ⊞₂ S.G (w868153 U) (m + 1) k (w357546 ι (v663444 i : w617383 p m)) ⊞₂ S.G (w868153 U) (m + 1) (m + 1)
      (w357546 ι (v663444 i)))
      (y ⊞₂ S.G (w868153 U) (m + 1) k (w357546 ι (v663444 i : w617383 p m)) ⊞₂ S.G (w868153 U) (m + 1) (m + 1)
          (w357546 ι (v663444 i))) 0 := by
    rw [h]
    exact w623087.v419109 _ le_rfl
  have w575121 := w623087.v193183 w542027 (w542027.w867545 x₁ (w166791 k hk))
      (w542027.w867545 y₁ (w166791 k hk)) base
  exact w820635.w517104 (w575121.v193183 w373843 x₂ y₂)

end w439130.w906888.w565755.v084879

end

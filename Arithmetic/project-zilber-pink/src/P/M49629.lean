module

public import P.M43883

public import P.M78526

import P.M12953

namespace w357961.w534253.w357961.w080701.w910652
export _root_.w357961.w080701.w910652 (w055446)
end w357961.w534253.w357961.w080701.w910652
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w246182 w515599 w313528 w348493 w946462 w442896)
export _root_.w357961.w080701 (w166090)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w910652
open _root_.w357961 _root_.w357961.w080701 _root_.w357961.w080701.w910652

open w903466

variable {p : ℕ} [hp : Fact p.Prime] {i : ℕ} {u u' : ℕ ↪ ℕ}

abbrev all : ℕ ↪ ℕ := Function.Embedding.refl ℕ

def w876644 (g : w921064 p) : w328301 := w687699 p all g

theorem w755352 (g : w921064 p) (d : v954643 p) : w205776 (w876644 g) (v489398 p all d) = v489398 p all (g.1 d) :=
  w257700 all hp.out.two_le g d

theorem w077817 {d : v954643 p} (h : w509259 p i d) : d ∈ Submodule.span (ZMod p)
    (e p '' Set.Iio i) := by
  rw [← Finsupp.sum_single d]
  refine Submodule.sum_mem _ fun l hl => ?_
  rw [← mul_one (d l), ← smul_eq_mul, ← Finsupp.smul_single]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, Finset.mem_range.1 (h hl), rfl⟩)

theorem w625738 {g : w921064 p} (hg : w666990.w231743 (R := ZMod p) g i) {d : v954643 p}
    (h : w509259 p i d) : w509259 p i (g.1 d) := by
  exact w191077.w600299 hg h

structure v743419 (i : ℕ) (u u' : ℕ ↪ ℕ) where
  σ : Equiv.Perm ℕ
  fin : ∀ᶠ n in atTop, σ n = n
  eq : ∀ m < i, σ (u m) = u' m

theorem v743419.v221347 (i : ℕ) (u u' : ℕ ↪ ℕ) : Nonempty (v743419 i u u') := by
  induction i with
  | zero => exact ⟨⟨1, Eventually.of_forall fun _ => rfl, fun m hm => absurd hm
      (Nat.not_lt_zero m)⟩⟩
  | succ i ih =>
    obtain ⟨c⟩ := ih
    refine ⟨⟨Equiv.swap (c.σ (u i)) (u' i) * c.σ, ?_, fun m hm => ?_⟩⟩
    · filter_upwards [c.fin, eventually_gt_atTop (c.σ (u i)), eventually_gt_atTop (u' i)]
        with n hn h₁ h₂
      rw [Equiv.Perm.mul_apply, hn, Equiv.swap_apply_of_ne_of_ne h₁.ne' h₂.ne']
    rw [Equiv.Perm.mul_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · rw [c.eq m hm]
      refine Equiv.swap_apply_of_ne_of_ne (fun he => hm.ne ?_) (fun he => hm.ne (u'.injective he))
      rw [← c.eq m hm] at he
      exact u.injective (c.σ.injective he)
    · exact Equiv.swap_apply_left _ _

def v743419.w733344 (c : v743419 i u u') (p : ℕ) [Fact p.Prime] : w921064 p := w348493 c.σ c.fin

private theorem v743419.w281832 (c : v743419 i u u') (v : v954643 p) :
    (c.w733344 p).1 v = Finsupp.mapDomain c.σ v := by
  simp [v743419.w733344, w348493, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]

theorem v743419.w197320 (c : v743419 i u u') (n : ℕ) : (c.w733344 p).1 (e p n) = e p (c.σ n) := by
  rw [c.w281832]
  exact Finsupp.mapDomain_single

theorem v743419.w631691 (c : v743419 i u u') {d : v954643 p} (h : w509259 p i d) : (c.w733344 p).1
    (w166090 u d) = w166090 u' d := by
  rw [c.w281832]
  simp only [w166090, Finsupp.lmapDomain_apply]
  rw [← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_congr fun m hm => c.eq m (Finset.mem_range.1 (h hm))

private theorem w452720 (v : ℕ ↪ ℕ) (φ : w042895 p) (m : ℕ) : w946462 v φ (e p (v m)) = φ (e p m) := by
  simpa [w166090, e] using w442896 v φ (e p m)

theorem w922507 {φ : w042895 p} (h : ∀ l, i ≤ l → φ (e p l) = 0) {n : ℕ}
    (hn : ∀ m < i, u m ≠ n) :
    w946462 u φ (e p n) = 0 := by
  by_cases hr : ∃ m, u m = n
  · obtain ⟨m, rfl⟩ := hr
    rw [w452720]; exact h m (not_lt.1 fun hm => hn m hm rfl)
  · exact w055446 φ hr

theorem v743419.w800803 (c : v743419 i u u') {φ : w042895 p} (h : ∀ l, i ≤ l → φ (e p l) = 0) :
    w246182 (c.w733344 p) (w946462 u φ) = w946462 u' φ := by
  refine Finsupp.basisSingleOne.ext fun n => ?_
  simp only [Finsupp.coe_basisSingleOne, w246182, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply]
  have hs : (c.w733344 p).1.symm (Finsupp.single n 1) = e p (c.σ.symm n) := by
    rw [LinearEquiv.symm_apply_eq, c.w197320, Equiv.apply_symm_apply]; rfl
  rw [hs]
  show w946462 u φ (e p (c.σ.symm n)) = w946462 u' φ (e p n)
  by_cases hr : ∃ m < i, u' m = n
  · obtain ⟨m, hm, rfl⟩ := hr
    rw [← c.eq m hm, Equiv.symm_apply_apply, w452720, c.eq m hm, w452720]
  · push Not at hr
    rw [w922507 h fun m hm he => hr m hm (by rw [← c.eq m hm, he, Equiv.apply_symm_apply]),
      w922507 h hr]

omit hp in
theorem w229241 : Function.Injective (v558972 p) := by
  intro a b hab
  simpa [v558972] using congrArg Prod.snd hab

theorem w443677 (S : Finset ℕ) (ω ω' : w131897) :
    w253013 (S.image (v558972 p)) ω ω' ↔ ∀ l ∈ S, v724479 p l ω = v724479 p l ω' := by
  rw [w359708.w947243, Finset.forall_mem_image]
  exact forall₂_congr fun l _ => w191077.w851228.symm

private theorem v743419.w040069 (c : v743419 i u u') (l : ℕ) (ω : w131897) :
    v724479 p l ((w876644 (c.w733344 p)).1.symm ω) = v724479 p (c.σ l) ω := by
  have hf := congrFun (w755352 (c.w733344 p) (e p l)) ω
  rw [c.w197320] at hf
  simpa [w205776, e, w037283] using hf

theorem v743419.w901088 (c : v743419 i u u') (S : Finset ℕ) :
    (w253013 (S.image (v558972 p))).move (w876644 (c.w733344 p)).1 = w253013 ((S.image c.σ).image (v558972 p)) := by
  ext ω ω'
  rw [w359708.w863001, w443677, w443677, Finset.forall_mem_image]
  simp only [c.w040069 (p := p)]

theorem v743419.w299417 (c : v743419 i u u') (S : Finset ℕ) :
    (v187697 (S.image (v558972 p))).move (w876644 (c.w733344 p)).1 = v187697 ((S.image c.σ).image (v558972 p)) := by
  obtain ⟨N, hN⟩ := (w666990.w902114 (c.w733344 p)).exists
  have hT : ∀ (ω : w131897) n, (∀ l ∈ Finset.range N, v558972 p l ≠ n) → (w876644 (c.w733344 p)).1.symm ω n = ω n :=
    fun ω n hn => by
      have hx := w359708.w741378.1 ((w480470 all hp.out.two_le hN).1 ((w876644 (c.w733344 p)).1.symm ω)) n
        (by simp only [w490805, Finset.mem_image, not_exists, not_and]; exact fun l hl => hn l hl)
      simpa [w876644] using hx.symm
  ext ω ω'
  rw [w359708.w863001, w359708.w741378, w359708.w741378]
  constructor <;> intro hw n hn <;> by_cases hr : ∃ l, v558972 p l = n
  · obtain ⟨l, rfl⟩ := hr
    have e₁ := c.w040069 (p := p) (c.σ.symm l) ω
    have e₂ := c.w040069 (p := p) (c.σ.symm l) ω'
    rw [Equiv.apply_symm_apply] at e₁ e₂
    rw [← w191077.w851228, ← e₁, ← e₂, w191077.w851228]
    refine hw _ fun hm => hn (Finset.mem_image.2
        ⟨l, Finset.mem_image.2 ⟨_, ?_, Equiv.apply_symm_apply _ _⟩, rfl⟩)
    obtain ⟨y, hy, w446436⟩ := Finset.mem_image.1 hm
    rwa [← w229241 w446436]
  · push Not at hr
    rw [← hT ω n fun l _ => hr l, ← hT ω' n fun l _ => hr l]
    exact hw n (by simp [hr])
  · obtain ⟨l, rfl⟩ := hr
    rw [← w191077.w851228, c.w040069 (p := p), c.w040069 (p := p), w191077.w851228]
    refine hw _ fun hm => hn ?_
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hm
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [c.σ.injective (w229241 hxe)] at hy
    exact Finset.mem_image.2 ⟨l, hy, rfl⟩
  · push Not at hr
    rw [hT ω n fun l _ => hr l, hT ω' n fun l _ => hr l]
    exact hw n (by simp [hr])

theorem v743419.move (c : v743419 i u u') : (w253013 (w490805 p u i)).move (w876644 (c.w733344 p)).1 = w253013
    (w490805 p u' i) ∧
    (v187697 (w490805 p u i)).move (w876644 (c.w733344 p)).1 = v187697 (w490805 p u' i) := by
  have hn : ∀ v : ℕ ↪ ℕ, w490805 p v i = ((Finset.range i).image v).image (v558972 p) := fun v => by
    rw [Finset.image_image]; rfl
  have hσ : ((Finset.range i).image u).image c.σ = (Finset.range i).image u' := by
    rw [Finset.image_image]
    exact Finset.image_congr fun m hm => c.eq m (Finset.mem_range.1 (Finset.mem_coe.1 hm))
  rw [hn u, hn u', ← hσ]
  exact ⟨c.w901088 (p := p) _, c.w299417 (p := p) _⟩

omit hp in
theorem w689074 (h : Disjoint (Set.range u) (Set.range u')) : Disjoint (w490805 p u i)
    (w490805 p u' i) := by
  rw [Finset.disjoint_left]
  intro n hn hn'
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨m', -, he⟩ := Finset.mem_image.1 hn'
  exact Set.disjoint_left.1 h ⟨m, rfl⟩ ⟨m', w229241 he⟩

theorem w651216 (ι : ℕ ↪ ℕ) {d : v954643 p} (hd : d ≠ 0) : w369767 (v489398 p ι d) := by
  exact w191077.w651216 hd

theorem w933580 (ι : ℕ ↪ ℕ) (φ : w042895 p) : DependsOn (w807336 ι i φ)
    (w490805 p ι i : Set v642603) := by
  intro ω ω' hw
  funext d
  show v489398 p ι d.1 ω = v489398 p ι d.1 ω'
  refine w191077.w273362 fun l hl => ?_
  rw [w191077.w851228]
  exact hw _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨l, d.2.1 hl, rfl⟩))

private theorem w918819 (I : Finset v642603) : w253013 I ⊓ v187697 I = ⊥ := by
  refine eq_bot_iff.2 fun ω ω' hw => ?_
  rw [Setoid.inf_iff_and, w359708.w947243, w359708.w741378] at hw
  funext n
  by_cases hn : n ∈ I
  exacts [hw.1 n hn, hw.2 n hn]

private theorem w373396 {Y : v973332 v642603} {I : Finset v642603}
    (hY : v973332.w662836 Y I) : Y ⊓ v187697 I ⊔ w253013 I = Y := by
  classical
  refine le_antisymm (sup_le inf_le_left hY) fun ω ω' hw => ?_
  let w644953 : v257026 v642603 := fun n => if n ∈ I then ω' n else ω n
  have h₁ : w253013 I w644953 ω' := w359708.w947243.2 fun n hn => by simp [w644953, hn]
  have h₃ : (Y ⊓ v187697 I) ω w644953 := Setoid.inf_iff_and.2
    ⟨Y.iseqv.trans hw (Y.iseqv.symm (hY h₁)), w359708.w741378.2 fun n hn => by simp [w644953, hn]⟩
  exact (Y ⊓ v187697 I ⊔ w253013 I).iseqv.trans (le_sup_left (b := w253013 I) h₃)
      (le_sup_right (a := Y ⊓ v187697 I) h₁)

private theorem w142485 {Y : v973332 v642603} {I : Finset v642603} (hY : v973332.w662836 Y I) :
    w142571.lift ((1 : NNReal) : ℝ) I (w142571.w747705 Y I) = w142571.F Y := by
  funext t
  simp only [w142571.lift, w142571.v377247, w142571.w747705, w142571.F, NNReal.coe_one]
  rcases le_or_gt t 0 with h₀ | h₀
  · simp only [h₀, (by linarith : t - 1 ≤ -1), ↓reduceIte, bot_sup_eq, w918819]
  rcases le_or_gt t 1 with h₁ | h₁
  · simp only [not_le.2 h₀, h₁, not_le.2 (by linarith : -1 < t - 1), (by linarith : t - 1 ≤ 0),
      ↓reduceIte, w373396 hY]
  · simp only [not_le.2 h₀, not_le.2 h₁, not_le.2 (by linarith : -1 < t - 1),
      not_le.2 (by linarith : 0 < t - 1), ↓reduceIte, top_sup_eq]

theorem w625681 {K : Type} [Field K] {W : w058570 K} {Y : v973332 v642603} {I : Finset v642603} (h : Y.w662836 I) :
    W.F (.w747705 Y I) = W.F (.F Y) ⊞₂ w457746 W I := by
  have hx := w142571.w566887 h
  have hl := W.lift 1 I _ hx
  rw [w142485 h, one_smul] at hl
  have hk : w560912.w746031 (w851296 W (w886509 I)) (w457746 W I) (W.F (w142571.w747705 Y I)) := fun a =>
    w313528 (w322504.w684433 (v747052.v968609.gen ⟨_, a, ⟨I, hx⟩, hx, rfl⟩))
  rw [hl, w903466.w661912 (W.F (w142571.F (w253013 I)))]
  exact ((w616543 I).w527326 hk).symm

variable {W : w630197 p} (D : v873289 W)

theorem w029412 {d : v954643 p} (hd : d ≠ 0) : (D.B all).F 1 d = w851296 W (v489398 p all d) := by
  rw [D.link all 1 d w191077.w735187 hd, D.one _ (w191077.w651216 hd)]

theorem w713344 (g : w921064 p) {d : v954643 p} (hd : d ≠ 0) : w876644 g • (D.B all).F 1 d =
    (D.B all).F 1 (g.1 d) := by
  have hgd : g.1 d ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hd
  rw [w029412 D hd, w029412 D hgd, w700113 _ (w191077.w118172 d), w755352]

private theorem w351933 {g : w921064 p} (hg : w666990.w231743 (R := ZMod p) g i) {d : v954643 p} (hd : w509259 p i d) :
    w509259 p i (g.1.symm d) := by
  let M := Finsupp.supported (ZMod p) (ZMod p) (↑(Finset.range i) : Set ℕ)
  have hM : ∀ v : v954643 p, v ∈ M ↔ w509259 p i v := fun v => by
      rw [Finsupp.mem_supported, Finset.coe_subset]; rfl
  have : Module.Finite (ZMod p) M := Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
  let f : M →ₗ[ZMod p] M := g.1.toLinearMap.restrict fun v w573381 => (hM _).2 (w625738 hg ((hM v).1 w573381))
  obtain ⟨⟨w, hw⟩, hfw⟩ := (LinearMap.injective_iff_surjective.1 fun a b hab =>
    Subtype.ext (g.1.injective (congrArg Subtype.val hab)) : Function.Surjective f) ⟨d, (hM d).2 hd⟩
  rw [← show g.1 w = d from congrArg Subtype.val hfw, LinearEquiv.symm_apply_apply]
  exact (hM w).1 hw

theorem w564854 (g : w921064 p) {φ : w042895 p} (hφ : w736061 p φ) :
    w876644 g • (D.B all).H 1 φ = (D.B all).H 1 (w246182 g φ) := by
  obtain ⟨i, hi⟩ := eventually_atTop.1 (hφ.2.and (w666990.w902114 g))
  have hg : w666990.w231743 g i := (hi i le_rfl).2
  have w096076 : ∀ l, i ≤ l → φ (e p l) = 0 := fun l hl => (hi l hl).1
  have w388551 : ∀ v, w246182 g φ v = φ (g.1.symm v) := fun _ => rfl
  have w971930 : ∀ l, i ≤ l → w246182 g φ (e p l) = 0 := fun l hl => by
    have he : g.1.symm (e p l) = e p l := by rw [LinearEquiv.symm_apply_eq]; exact (hg.1 l hl).symm
    rw [w388551, he]; exact w096076 l hl
  have w365541 : ∀ (ω : w131897) (d : v954643 p), v489398 p all d ((w876644 g).1.symm ω) = v489398 p all (g.1 d) ω :=
    fun ω d => congrFun (w755352 g d) ω
  rw [D.w909116 all φ i w096076 hφ.1, D.w909116 all (w246182 g φ) i w971930 (hφ.w246182 g).1, w497732,
    w191077.w280359 (g := w876644 g) (w480470 all hp.out.two_le hg), w700113 _
        ⟨_, w933580 all φ⟩]
  congr 1
  refine w715882 (fun ω ω' hw => ?_) (fun ω ω' hw => ?_) <;> funext d
  · have hd : w509259 p i (g.1 d) ∧ w246182 g φ (g.1 d) = 0 :=
      ⟨w625738 hg d.2.1, by rw [w388551, LinearEquiv.symm_apply_apply]; exact d.2.2⟩
    show v489398 p _ d.1 _ = v489398 p _ d.1 _
    rw [w365541, w365541]
    exact congrFun hw ⟨_, hd⟩
  · have hd : w509259 p i (g.1.symm d) ∧ φ (g.1.symm d) = 0 :=
      ⟨w351933 hg d.2.1, by rw [← w388551]; exact d.2.2⟩
    have hw' := congrFun hw ⟨_, hd⟩
    simp only [w205776, Function.comp_apply, w807336, w365541, LinearEquiv.apply_symm_apply] at hw'
    exact hw'

structure w834178 (i : ℕ) (y : (ℕ ↪ ℕ) → W.M.F) : Prop where
  w780036 : ∃ x : w142571 v642603, x.w892331 (w490805 p all i) ∧ W.F x = y all
  carry : ∀ u u' (c : v743419 i u u'), w876644 (c.w733344 p) • y u = y u'

theorem w834178.w404701 {y : (ℕ ↪ ℕ) → W.M.F} (h : w834178 i y) (u : ℕ ↪ ℕ) :
    ∃ x : w142571 v642603, x.w892331 (w490805 p u i) ∧ W.F x = y u := by
  obtain ⟨x, hx, hxy⟩ := h.w780036
  obtain ⟨c⟩ := v743419.v221347 i all u
  obtain ⟨hf, ho⟩ := c.move (p := p)
  refine ⟨w142571.move (w876644 (c.w733344 p)).1 x, hx.move hf ho, ?_⟩
  rw [← w515599 _ ⟨_, hx⟩, hxy, h.carry]

theorem w632164 {d : v954643 p} (hd : d ≠ 0) : ∀ᶠ i in atTop, w834178 i fun u => (D.B all).F 1
    (w166090 u d) := by
  filter_upwards [eventually_gt_atTop (d.support.sup id)] with i hi
  have hdi : w509259 p i d := fun l hl => Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hi)
  have w974735 : ∀ u : ℕ ↪ ℕ, w166090 u d ≠ 0 := fun u h0 =>
    hd (Finsupp.mapDomain_injective u.injective (h0.trans Finsupp.mapDomain_zero.symm))
  refine ⟨⟨w142571.F (Setoid.ker (v489398 p all d)), w142571.w861120 fun ω ω' hw => ?_, ?_⟩,
      fun u u' c => ?_⟩
  · exact w191077.w273362 fun l hl =>
      w191077.w851228.2 (w359708.w947243.1 hw _ (Finset.mem_image.2 ⟨l, hdi hl, rfl⟩))
  · rw [show w166090 all d = d from Finsupp.mapDomain_id, w029412 D hd]; rfl
  · rw [w713344 D _ (w974735 u), c.w631691 hdi]

theorem w341684 {φ : w042895 p} (hφ : w736061 p φ) : ∀ᶠ i in atTop, w834178 i fun u =>
    (D.B all).H 1 (w946462 u φ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop N] with i hi
  have w096076 : ∀ l, i ≤ l → φ (e p l) = 0 := fun l hl => hN l (hi.trans hl)
  have w408410 : v973332.w662836 (Setoid.ker (w807336 all i φ)) (w490805 p all i) :=
    fun ω ω' hw => w933580 all φ fun n hn => w359708.w947243.1 hw n hn
  have w759487 : w946462 all φ = φ := Finsupp.basisSingleOne.ext fun n => by
    simp only [Finsupp.coe_basisSingleOne]; exact w452720 all φ n
  refine ⟨⟨w142571.w747705 (Setoid.ker (w807336 all i φ)) (w490805 p all i), w142571.w566887 w408410, ?_⟩,
      fun u u' c => ?_⟩
  · rw [w759487, D.w909116 all φ i w096076 hφ.1]
    exact w625681 w408410
  · rw [w564854 D _ (hφ.w946462 u), c.w800803 w096076]

end w357961.w534253.w357961.w080701.w910652

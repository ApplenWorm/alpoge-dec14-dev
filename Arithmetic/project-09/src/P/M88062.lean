module

public import P.M19709
public import P.M78526
import P.M12953

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w910652
open w903466
variable {p : ℕ} [hp : Fact p.Prime] {i : ℕ} {u u' : ℕ ↪ ℕ}

abbrev all : ℕ ↪ ℕ := Function.Embedding.refl ℕ
def w876644 (g : w921064 p) : w328301 := w687699 p all g
theorem w755352 (g : w921064 p) (d : v954643 p) : w205776 (w876644 g) (v489398 p all d) = v489398 p all (g.1 d) :=
  w257700 all hp.out.two_le g d

theorem w077817 {d : v954643 p} (h : w509259 p i d) : d ∈ Submodule.span (ZMod p) (e p '' Set.Iio i) := by
  have : d ∈ Finsupp.supported (ZMod p) (ZMod p) (Set.Iio i) := fun l hl => Finset.mem_range.1 (h hl)
  rwa [Finsupp.supported_eq_span_single] at this
theorem w625738 {g : w921064 p} (hg : w666990.w231743 (R := ZMod p) g i) {d : v954643 p} (h : w509259 p i d) : w509259 p i (g.1 d) := by
  have : Submodule.span (ZMod p) (e p '' Set.Iio i) ≤
      (Finsupp.supported (ZMod p) (ZMod p) (Finset.range i)).comap g.1.toLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hg.2 l hl)
  exact this (w077817 h)

structure v743419 (i : ℕ) (u u' : ℕ ↪ ℕ) where
  σ : Equiv.Perm ℕ
  fin : ∀ᶠ n in atTop, σ n = n
  eq : ∀ m < i, σ (u m) = u' m
theorem v743419.v221347 (i : ℕ) (u u' : ℕ ↪ ℕ) : Nonempty (v743419 i u u') := by
  induction i with
  | zero => exact ⟨1, .of_forall fun _ => rfl, by simp⟩
  | succ i ih =>
    obtain ⟨c⟩ := ih
    refine ⟨Equiv.swap (c.σ (u i)) (u' i) * c.σ, (c.fin.and (w285459 (c.σ (u i)) (u' i))).mono fun n hn => ?_,
      fun m hm => ?_⟩
    · rw [Equiv.Perm.mul_apply, hn.1, hn.2]
    · rcases (Nat.lt_succ_iff.1 hm).eq_or_lt with rfl | hm
      · exact Equiv.swap_apply_left _ _
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simpa using hm.ne)
          (by rw [c.eq m hm]; simpa using hm.ne), c.eq m hm]
def v743419.w733344 (c : v743419 i u u') (p : ℕ) [Fact p.Prime] : w921064 p := w348493 c.σ c.fin
theorem v743419.w197320 (c : v743419 i u u') (n : ℕ) : (c.w733344 p).1 (e p n) = e p (c.σ n) := w525421 _ _ n
theorem v743419.w631691 (c : v743419 i u u') {d : v954643 p} (h : w509259 p i d) : (c.w733344 p).1 (w166090 u d) = w166090 u' d :=
  LinearMap.eqOn_span' (f := (c.w733344 p).1.toLinearMap ∘ₗ w166090 u) (g := w166090 u')
    (by rintro _ ⟨m, hm, rfl⟩; simp [c.w197320, c.eq m hm]) (w077817 h)
theorem w922507 {φ : w042895 p} (h : ∀ l, i ≤ l → φ (e p l) = 0) {n : ℕ} (hn : ∀ m < i, u m ≠ n) :
    w946462 u φ (e p n) = 0 := by
  by_cases h' : n ∈ Set.range u
  · obtain ⟨m, rfl⟩ := h'
    rw [← w331788, w442896, h m (not_lt.1 fun hm => hn m hm rfl)]
  · exact w055446 φ h'
theorem v743419.w800803 (c : v743419 i u u') {φ : w042895 p} (h : ∀ l, i ≤ l → φ (e p l) = 0) :
    w246182 (c.w733344 p) (w946462 u φ) = w946462 u' φ := w782537 fun n => by
  obtain ⟨n, rfl⟩ := c.σ.surjective n
  have : w246182 (c.w733344 p) (w946462 u φ) (e p (c.σ n)) = w946462 u φ (e p n) := by simp [← c.w197320]
  rw [this]
  by_cases hn : ∃ m < i, u m = n
  · obtain ⟨m, hm, rfl⟩ := hn
    rw [c.eq m hm, ← w331788, ← w331788, w442896, w442896]
  · rw [w922507 h (by simpa using hn), w922507 h fun m hm e => hn ⟨m, hm, ?_⟩]
    exact c.σ.injective ((c.eq m hm).trans e)

omit hp in
theorem w229241 : Function.Injective (v558972 p) := fun _ _ e => congrArg Prod.snd e
theorem w443677 (S : Finset ℕ) (ω ω' : w131897) :
    w253013 (S.image (v558972 p)) ω ω' ↔ ∀ l ∈ S, v724479 p l ω = v724479 p l ω' := by
  rw [w359708.w947243, Finset.forall_mem_image]
  refine forall₂_congr fun l _ => ?_
  have : Setoid.ker (v724479 p l) = w253013 {v558972 p l} := w583069 hp.out.two_le l
  rw [← Setoid.ker_def, this, w359708.w947243]
  simp
theorem v743419.w901088 (c : v743419 i u u') (S : Finset ℕ) :
    (w253013 (S.image (v558972 p))).move (w876644 (c.w733344 p)).1 = w253013 ((S.image c.σ).image (v558972 p)) := by
  have coord : ∀ l ω, v724479 p l ((w876644 (c.w733344 p)).1.symm ω) = v724479 p (c.σ l) ω := fun l ω => by
    have := congrFun (w755352 (c.w733344 p) (e p l)) ω
    rwa [c.w197320, e, e, w037283, w037283] at this
  ext ω ω'
  simp only [w359708.w863001, w443677, Finset.forall_mem_image, coord]
theorem v743419.w299417 (c : v743419 i u u') (S : Finset ℕ) :
    (v187697 (S.image (v558972 p))).move (w876644 (c.w733344 p)).1 = v187697 ((S.image c.σ).image (v558972 p)) := by
  obtain ⟨n, hn, hS⟩ := ((w666990.w902114 (R := ZMod p) (c.w733344 p)).and
    (tendsto_finset_range.eventually_ge_atTop S)).exists
  have w876644 : Renaming (w876644 (c.w733344 p)).1 ((Finset.range n).image (v558972 p)) := w480470 all hp.out.two_le hn
  have keep : (Finset.range n).image c.σ = Finset.range n := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun l hl => ?_)
      (Finset.card_image_of_injective _ c.σ.injective).ge
    have := hn.2 l (Finset.mem_range.1 hl)
    rw [← e, c.w197320] at this
    exact this (by simp [e])
  have split : ∀ S ⊆ Finset.range n, v187697 (S.image (v558972 p)) =
      w253013 ((Finset.range n \ S).image (v558972 p)) ⊓ v187697 ((Finset.range n).image (v558972 p)) := fun S hS => by
    rw [← w189136, ← Finset.image_sdiff _ _ w229241, Finset.sdiff_sdiff_eq_self hS]
  rw [split S hS, split _ ((Finset.image_subset_image hS).trans keep.le), v973332.w005936, w876644.w901088.2, c.w901088,
    Finset.image_sdiff _ _ c.σ.injective, keep]
theorem v743419.move (c : v743419 i u u') : (w253013 (w490805 p u i)).move (w876644 (c.w733344 p)).1 = w253013 (w490805 p u' i) ∧
    (v187697 (w490805 p u i)).move (w876644 (c.w733344 p)).1 = v187697 (w490805 p u' i) := by
  have w373349 : ∀ u : ℕ ↪ ℕ, w490805 p u i = ((Finset.range i).image u).image (v558972 p) := fun u => by
    rw [Finset.image_image]; rfl
  have : ((Finset.range i).image u).image c.σ = (Finset.range i).image u' := by
    rw [Finset.image_image]
    exact Finset.image_congr fun m hm => c.eq m (Finset.mem_range.1 hm)
  rw [w373349, w373349, ← this]
  exact ⟨c.w901088 _, c.w299417 _⟩
omit hp in
theorem w689074 (h : Disjoint (Set.range u) (Set.range u')) : Disjoint (w490805 p u i) (w490805 p u' i) := by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
  exact Set.disjoint_left.1 h ⟨m, rfl⟩ ⟨m', w229241 e⟩

theorem w651216 (ι : ℕ ↪ ℕ) {d : v954643 p} (hd : d ≠ 0) : w369767 (v489398 p ι d) :=
  (w063844 ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd)).comp
    (w546029 (Equiv.funUnique Unit _))
theorem w933580 (ι : ℕ ↪ ℕ) (φ : w042895 p) : DependsOn (w807336 ι i φ) (w490805 p ι i : Set v642603) :=
  fun _ _ h => funext fun d => w968086 ι d.2.1 h

theorem w625681 {K : Type} [Field K] {W : w058570 K} {Y : v973332 v642603} {I : Finset v642603} (h : Y.w662836 I) :
    W.F (.w747705 Y I) = W.F (.F Y) ⊞₂ w457746 W I := by
  have on := w142571.w566887 h
  have lift : (w142571.w747705 Y I).lift ((1 : ℝ≥0) : ℝ) I = .F Y := by
    funext t
    simp only [w142571.lift, w142571.v377247, w142571.w747705, w142571.F, NNReal.coe_one, tsub_le_iff_right, neg_add_cancel, zero_add]
    split_ifs
    · rw [bot_sup_eq]
      refine le_bot_iff.1 fun a b e => funext fun n => ?_
      by_cases hn : n ∈ I
      exacts [w359708.w947243.1 e.1 n hn, w359708.w741378.1 e.2 n hn]
    · refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
      have w305471 : w253013 I a fun n => if n ∈ I then a n else b n := w359708.w947243.2 fun n hn => (ite_eq_left hn).symm
      exact (Y ⊓ v187697 I ⊔ w253013 I).trans' (le_sup_right (a := Y ⊓ v187697 I) w305471) (le_sup_left (b := w253013 I)
        ⟨Y.trans' (Y.symm' (h w305471)) e, w359708.w741378.2 fun n hn => ite_eq_right hn⟩)
    · exact top_sup_eq _
  have w990904 := W.w096182 on (w142571.w413883 (I := ∅)) (Finset.disjoint_empty_right I)
  rw [w142571.w020905, (W.w562655 I).w584887] at w990904
  rw [← lift, W.lift 1 I _ on, one_smul, w661912 (W.F (.F _))]
  exact (w478944.v193183 (W.w562655 I) w990904).symm

variable {W : w630197 p} (D : v873289 W)
theorem w029412 {d : v954643 p} (hd : d ≠ 0) : (D.B all).F 1 d = w851296 W (v489398 p all d) :=
  (D.link all 1 d (w485894.const 1) hd).trans (D.one _ (w651216 all hd))
theorem w713344 (g : w921064 p) {d : v954643 p} (hd : d ≠ 0) : w876644 g • (D.B all).F 1 d = (D.B all).F 1 (g.1 d) := by
  rw [w029412 D hd, w029412 D (by simpa using hd), w700113 _ (w651216 all hd).1, w755352]
theorem w564854 (g : w921064 p) {φ : w042895 p} (hφ : w736061 p φ) :
    w876644 g • (D.B all).H 1 φ = (D.B all).H 1 (w246182 g φ) := by
  obtain ⟨n, ⟨hg, hg'⟩, h₁, h₂⟩ := (((w666990.w902114 (R := ZMod p) g).and (w666990.w902114 (R := ZMod p) g⁻¹)).and
    ((eventually_forall_ge_atTop.2 hφ.2).and (eventually_forall_ge_atTop.2 (hφ.w246182 g).2))).exists
  have w876644 : Renaming (w876644 g).1 (w490805 p all n) := w480470 all hp.out.two_le hg
  have neg : w910652.w876644 g • w457746 W (w490805 p all n) = w457746 W (w490805 p all n) :=
    (w036615.w787614 (B := ⟨_, _⟩) (B' := .v114596 _) w876644.w901088.2).trans (one_smul _ _)
  have val : ∀ ω d, w205776 (w910652.w876644 g) (w807336 all n φ) ω d = v489398 p all (g.1 d) ω := fun ω d =>
    congrFun (w755352 g d) ω
  rw [D.w909116 all φ n h₁ hφ.1, D.w909116 all _ n h₂ (hφ.w246182 g).1, w497732, neg, w700113 _ ⟨_, w933580 all φ⟩]
  refine congrArg (· ⊞₂ _) (w715882 (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun d => ?_)
  · rw [val, val]
    exact congrFun h ⟨g.1 d, w625738 hg d.2.1, by simpa using d.2.2⟩
  · have := congrFun h ⟨g.1.symm d, w625738 hg' d.2.1, d.2.2⟩
    rwa [val, val, LinearEquiv.apply_symm_apply] at this

structure w834178 (i : ℕ) (y : (ℕ ↪ ℕ) → W.M.F) : Prop where
  w780036 : ∃ x : w142571 v642603, x.w892331 (w490805 p all i) ∧ W.F x = y all
  carry : ∀ u u' (c : v743419 i u u'), w876644 (c.w733344 p) • y u = y u'
theorem w834178.w404701 {y : (ℕ ↪ ℕ) → W.M.F} (h : w834178 i y) (u : ℕ ↪ ℕ) :
    ∃ x : w142571 v642603, x.w892331 (w490805 p u i) ∧ W.F x = y u := by
  obtain ⟨x, on, hx⟩ := h.w780036
  obtain ⟨c⟩ := v743419.v221347 i all u
  exact ⟨_, on.move c.move.1 c.move.2, by rw [← w515599 _ ⟨_, on⟩, hx, h.carry]⟩

theorem w632164 {d : v954643 p} (hd : d ≠ 0) : ∀ᶠ i in atTop, w834178 i fun u => (D.B all).F 1 (w166090 u d) := by
  filter_upwards [tendsto_finset_range.eventually_ge_atTop d.support] with i hi
  refine ⟨⟨_, w142571.w861120 (w736670.1 (w968086 all hi)), ?_⟩, fun u u' c => ?_⟩
  · rw [show w166090 all d = d from Finsupp.mapDomain_id, w029412 D hd, w851296]
  · rw [w713344 D _ (w577917 hd), c.w631691 hi]
theorem w341684 {φ : w042895 p} (hφ : w736061 p φ) : ∀ᶠ i in atTop, w834178 i fun u => (D.B all).H 1 (w946462 u φ) := by
  filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with i hi
  refine ⟨⟨_, w142571.w566887 (w736670.1 (w933580 all φ)), ?_⟩, fun u u' c => ?_⟩
  · have : w946462 all φ = φ := w782537 fun n => (congrArg _ (w331788 all n).symm).trans (w442896 all φ _)
    rw [this, D.w909116 all φ i hi hφ.1, w625681 (w736670.1 (w933580 all φ)), w851296]
  · rw [w564854 D _ (hφ.w946462 u), c.w800803 hi]

end w357961.w080701.w910652

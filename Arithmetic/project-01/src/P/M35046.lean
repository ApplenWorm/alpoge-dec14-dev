module

public import P.M40156
public import P.M69044

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w115140
open w903466 v767560
variable {p : ℕ} [Fact p.Prime]

section w052702
theorem w570056 {d d' : v954643 p} {φ : w042895 p} (hd : d ≠ 0) (h : φ d = 0) (h' : φ d' ≠ 0) :
    LinearIndependent (ZMod p) ![d, d'] := LinearIndependent.pair_iff.2 fun s t e => by
  have ht : t = 0 := by simpa [h, h'] using congrArg φ e
  exact ⟨by simpa [ht, hd] using e, ht⟩
theorem w823771 (a : ℕ) : w736061 p (Finsupp.lapply a) :=
  ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single a 1),
    (eventually_ne_atTop a).mono fun n hn => by simp [e, hn.symm]⟩

variable {M : w322504.{0} (w702044 p)} (B : w052702 p M) {γ γ' δ : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ')
  {d d' : v954643 p} {φ φ' : w042895 p} (hφ : w736061 p φ) (hφ' : w736061 p φ')
include hγ hγ' hφ hφ'
theorem w154686 (h₁ : φ d ≠ 0) (h₂ : φ' d' ≠ 0) (h₃ : φ' d = 0) {k k' : M.F} (hk : B.w543273 k)
    (hk' : B.w543273 k') :
    (k ⊞₂ B.F γ d) ⊞₂ (k' ⊞₂ B.F γ' d') = (k ⊞₂ k') ⊞₂ (B.F γ d ⊞₂ B.F γ' d') := by
  have hd : d ≠ 0 := fun e => h₁ (by simp [e])
  have o₁ := B.w224517 hγ hφ h₁
  have o₂ := B.w224517 hγ' hφ' h₂
  have p₁ : ∀ k, B.w543273 k → w903466.w478944 (B.F γ d) (B.H γ φ) k := fun k hk =>
    (o₁.w584887 k).1 ((hk.w740982 hγ).2.2 d φ hφ h₁)
  have p₂ : ∀ k, B.w543273 k → w903466.w478944 (B.F γ' d') (B.H γ' φ') k := fun k hk =>
    (o₂.w584887 k).1 ((hk.w740982 hγ').2.2 d' φ' hφ' h₂)
  have p₃ : w903466.w478944 (B.F γ' d') (B.H γ' φ') (B.F γ d) := by
    rw [w903466.w478944, B.w219161 hγ hγ' (w570056 hd h₃ h₂), B.w620473 hγ hγ' hφ' hd h₃, add_zero]
  rw [← w903466.w478944.v084743 o₂ (w903466.w478944.box o₂ (p₂ k hk) p₃) (p₂ k' hk'), w661912 _ k',
    ← w903466.w478944.v084743 o₁ (p₁ k' hk') (p₁ k hk), w661912 k' k,
    w903466.w478944.v084743 o₂ (p₂ _ (B.w338977.cone.box _ hk _ hk')) p₃]
theorem w001487 (hδ : w485894 p δ) (le : δ ≤ γ) (le' : δ ≤ γ') (h₁ : φ d = 1) (h₂ : φ d' = 0) (h₃ : φ' d = 0)
    (h₄ : φ' d' = 1) : ∫ μ, (δ μ * δ μ : ℝ) ∂B.m ≤ w530770 (B.F δ d) (B.F γ d' ⊞₂ B.F γ' (d + d')) := by
  have hd : d ≠ 0 := fun e => by simp [e] at h₁
  have hd' : d' ≠ 0 := fun e => by simp [e] at h₄
  have hs : d + d' ≠ 0 := fun e => by simpa [h₁, h₂] using congrArg φ e
  have li := w570056 hd h₃ (h₄.trans_ne one_ne_zero)
  have w341340 := w570056 (d' := d + d') hd h₃ (by simp [h₃, h₄])
  have hψ : w736061 p (φ' - φ) := ⟨fun e => by simpa [h₂, h₄] using LinearMap.congr_fun e d',
    (hφ.2.and hφ'.2).mono fun n hn => by simp [hn.1, hn.2]⟩
  obtain ⟨𝒦, flat, mem, -⟩ := B.w084757 ![d', d + d'] ![φ' - φ, φ] (Fin.forall_fin_two.2 ⟨hψ, hφ⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  have w096850 := hγ.v121055 hδ.1
  have w983006 := hγ'.v121055 hδ.1
  have split : B.F γ d' ⊞₂ B.F γ' (d + d') =
      (B.F δ d ⊞₂ B.F δ d') ⊞₂ (B.F (γ - δ) d' ⊞₂ B.F (γ' - δ) (d + d')) := by
    rw [← B.w357752 hδ li, w661912 _ (B.F δ d')]
    conv_lhs => rw [← add_tsub_cancel_of_le le, ← add_tsub_cancel_of_le le', B.w793539 hδ w096850 hd', B.w793539 hδ w983006 hs]
    exact w593003 flat (mem _ 0 hδ).1 (mem _ 0 w096850).1 (mem _ 1 hδ).1 (mem _ 1 w983006).1
  have i₁ := w828581 (B.F δ d) (B.F δ d ⊞₂ B.F δ d') (B.F (γ - δ) d' ⊞₂ B.F (γ' - δ) (d + d'))
  have i₂ := w828581 (B.F δ d) (B.F δ d) (B.F δ d')
  have i₃ := w828581 (B.F δ d) (B.F (γ - δ) d') (B.F (γ' - δ) (d + d'))
  rw [B.w418773 hδ hδ hd, B.w219161 hδ hδ li] at i₂
  rw [B.w219161 hδ w096850 li, B.w219161 hδ w983006 w341340] at i₃
  rw [split]
  linarith
end w052702

variable {W : w630197 p} {j : ℕ}
theorem w688438 (m : ℕ) : w135277 (v663444 m : w617383 p j) = Finsupp.single m 1 := by
  rw [w135277, Finsupp.mapRange_single, w906325]
theorem w486378 (a b : w617383 p j) : w135277 (a + b) = w135277 a + w135277 b := Finsupp.mapRange_add w142077 a b
theorem w140190 (m : ℕ) : w135277 (v663444 m : w617383 p j) ≠ 0 := by simp [w688438]
theorem w418990 : w095390 fun m => w864189 (v663444 m : w617383 p j) := fun _ _ _ i => w407738 1 i
theorem w669412 {m : ℕ} (hm : m ≠ 0) : ∃ g : w234091 p j, v099498 g 0 = v663444 0 + v663444 m ∧ v099498 g m = v663444 m := by
  obtain ⟨g, hg⟩ := w911203 (p := p) (n := j) ![v663444 m, v663444 0 + v663444 m] (by
    convert w570056 (p := p) (d := Finsupp.single m (1 : ZMod p))
      (d' := Finsupp.single 0 (1 : ZMod p) + Finsupp.single m (1 : ZMod p)) (φ := Finsupp.lapply 0)
      (by simp) (by simp [hm.symm]) (by simp [hm.symm]) using 1
    funext i
    fin_cases i <;> simp [w486378, w688438]) ⟨![m, 0], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [hm, hm.symm]⟩
  exact ⟨g, hg 1, hg 0⟩
theorem w447330 (g : w234091 p j) {a b : ℕ} (hab : a ≠ b) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    v821188 W w509575 g (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)) =
      s • w851296 W (w864189 (v099498 g a)) ⊞₂ t • w851296 W (w864189 (v099498 g b)) := by
  have level : ∀ (n n' : W.M.F) (c : ℝ≥0), w499190 n n' c = c • n := fun n n' c => by
    simp [w499190, Real.toNNReal_of_nonpos (neg_nonpos.2 c.coe_nonneg)]
  have supp : (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)).support = {a, b} := by
    ext i
    by_cases h : i = a <;> by_cases h' : i = b <;> simp_all [Finsupp.single_apply, eq_comm]
  rw [v821188, supp, w853008 hab, (w022300 g a).top, (w022300 g b).top]
  simp [hab, hab.symm, level]

variable [W.IsDense] {D : v873289 W} {η l : ℝ} {G : w583508 W j} {O : w787681 D η l G} (h : w478944 p η l)
  (hG : w767388 D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : w583508 W (j + 1)} (hx : O.Lift ϱ β x) {m : ℕ} (hm : m ≠ 0)
omit [W.IsDense] in
theorem w047329 (c : ℝ≥0) : Eqv fun E : w131897 → ZMod (p ^ (j + 1)) => c • w851296 W E := fun g E hE => by
  rw [smul_comm, w700113 g hE.1]
include h hG
theorem w758887 (g : w234091 p j) (i : ℕ) (c : ℝ≥0) : w160238 G g (Finsupp.single i c) (c • w851296 W (w864189 (v099498 g i))) :=
  w800500 h hG g i (w047329 c) (w291415.smul c) fun L hL => by
    rw [w126598, (hG.w649889 h j.le_succ).2.2.2.2.1 L hL]
include hx hm
theorem w828726 (hc : c ≠ 0) (le : c ≤ ϱ) :
    w160238 G 1 (Finsupp.single m (ϱ : ℝ) + Finsupp.single 0 (c : ℝ)) (w131330 c x (w864189 (v663444 0)) (w864189 (v663444 m))) := by
  obtain ⟨g, g₀, g₁⟩ := w669412 (p := p) (j := j) hm
  have w041845 : ϱ ≠ 0 := (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
  have := w160238.box h hG (hx.w414198 h hG g m) (w758887 h hG g 0 c)
  rw [g₀, g₁, w864189, w864189, w964112] at this
  refine w160238.congr h hG this ?_
  rw [w447330 g hm w041845 hc, w447330 1 hm w041845 hc, g₀, g₁, w864189, w864189, w964112, w661912, w661912 (ϱ • _)]
  exact Le.w107773 (w047329 c) (w291415.smul c) le _ _ (w418990.v908891 hm.symm)

theorem w248279 (le : c ≤ ϱ) : O.w779923 (w131330 c x (w864189 (v663444 0)) (w864189 (v663444 m))) =
    ((ϱ • O.G' (v663444 m) ⊞₂ c • O.G' (v663444 0)) ⊞₂ (O.Z.F β (Finsupp.single m 1) ⊞₂
      O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))) ⊞₂
        O.w779923 (c • w686899 D η l j (w864189 (v663444 0 + v663444 m))) := by
  obtain ⟨g, g₀, g₁⟩ := w669412 (p := p) (j := j) hm
  have pair := w418990 (p := p) (j := j).v908891 hm.symm
  have w274745 : w369767 (w080701.v908891 (w864189 (v663444 m : w617383 p j)) (w864189 (v663444 0 + v663444 m : w617383 p j))) := by
    rw [w864189, w864189, w964112]
    exact w298491 pair
  have hS := w949131 w274745
  have w199037 : w135277 (v663444 0 + v663444 m : w617383 p j) = Finsupp.single 0 1 + Finsupp.single m 1 := by
    rw [w486378, w688438, w688438]
  have w026117 : w135277 (v663444 0 + v663444 m : w617383 p j) ≠ 0 := fun e => by simpa [w199037, hm.symm] using DFunLike.congr_fun e 0
  have w384715 := (O.v752160 h hG).smul h hG c
  have w570789 := fun c => (O.w823148 h hG).smul h hG c
  simp only [mul_one] at w384715 w570789
  have split : w131330 c x (w864189 (v663444 0)) (w864189 (v663444 m)) = (x (w864189 (v663444 m)) ⊞₂ c • w419586 G (w864189 (v663444 0 + v663444 m))) ⊞₂
      c • w686899 D η l j (w864189 (v663444 0 + v663444 m)) := by
    rw [← (w408906 (w882778 w274745) (hx.w228972.w252960 _ (w812984 w274745)) (hx.w228972.eqv.v062926 (w812984 w274745))
      (w384715.w228972.eqv.v062926 hS) ((w140289 _).1.smul c _ ((hG.w955512 h).eqv.v062926 hS))).2, ← w658576, hG.w427619 h hS,
      w864189, w864189, w864189, w964112]
    rfl
  have u₁ := hx.w414198 h hG g m
  have w188269 := w384715.w414198 h hG g 0
  have u₃ := w758887 h hG g 0 c
  have v₁ := (w570789 ϱ).w414198 h hG g m
  have v₂ := (w570789 c).w414198 h hG g 0
  have w₁ := (w570789 ϱ).w414198 h hG 1 m
  have w₂ := (w570789 c).w414198 h hG 1 0
  have C0 := (w418739 h hG g 0).2
  rw [g₀] at w188269 u₃ v₂ C0
  rw [g₁] at u₁ v₁
  have add : ∀ᶠ d in atTop, w530770 (w071100 G d) ((x (w864189 (v663444 m)) ⊞₂ c • w419586 G (w864189 (v663444 0 + v663444 m))) ⊞₂
      c • w686899 D η l j (w864189 (v663444 0 + v663444 m))) = w530770 (w071100 G d) (x (w864189 (v663444 m)) ⊞₂ c • w419586 G (w864189 (v663444 0 + v663444 m))) +
        w530770 (w071100 G d) (c • w686899 D η l j (w864189 (v663444 0 + v663444 m))) := by
    filter_upwards [w160238.box h hG u₁ w188269, w160238.box h hG u₁ u₃, C0] with d e₁ e₂ e₃
    have e₃ := (e₃ ⊥ bot_le).1
    rw [w710765 h hG] at e₃
    rw [← split, e₁.2, w659468, e₃, mul_zero, add_zero, ← e₂.2, w864189, w864189, w864189, w964112]
    rfl
  have w516318 : ϱ • O.G' (v663444 m) ⊞₂ c • O.G' (v663444 0 + v663444 m) = ϱ • O.G' (v663444 m) ⊞₂ c • O.G' (v663444 0) := by
    have e := (w570789 c).mono h hG (w570789 ϱ) le (fun _ _ => by simp) _ _ pair
    rw [← w964112, w661912, w661912 (c • _)] at e
    simp only [← O.T.w827884]
    rw [← (w526243 h hG O.T (subset_closure ⟨_, v₁⟩) (subset_closure ⟨_, v₂⟩)).2.1, e]
    exact (w526243 h hG O.T (subset_closure ⟨_, w₁⟩) (subset_closure ⟨_, w₂⟩)).2.1
  have w403448 : ∀ (c : ℝ≥0) (a : w617383 p j), w135277 a ≠ 0 → O.Z.w543273 (c • O.G' a) := fun c a ha =>
    O.Z.w338977.cone.smul c _ (O.w223809 h hG ha)
  have const : c • (1 : ℝ → ℝ≥0) = fun _ => c := funext fun _ => mul_one c
  rw [split, w787681.w779923, (O.T.w689340 add).2, (w526243 h hG O.T (subset_closure ⟨_, u₁⟩) (subset_closure ⟨_, w188269⟩)).2.1,
    ← w787681.w779923, ← w787681.w779923, hx.w610311 h hG (w140190 m), w384715.w610311 h hG w026117, w199037, w688438, const,
    w154686 O.Z hx.w740982 (w485894.const c) (w823771 m) (w823771 0) (by simp) (by simp [hm.symm])
      (by simp [hm.symm]) (w403448 _ _ (w140190 m)) (w403448 _ _ w026117), w516318]

omit hx hm in
theorem w670857 (m : ℕ) : w225675 (O.G' (v663444 m)) ^ 2 = j * v489123 η := by
  rw [w787681.G', w787681.w779923, w322504.w976979.w392085, (w560912.w023146 _ _ _ _ 0).2]
  exact hG.w803044 h ((w501424 (w140190 m)).comp (w884073 j.le_succ))

theorem v388482 (le : c ≤ ϱ) : c * c * (j * v489123 η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m ≤
    w530770 (O.w779923 (w131330 c x (w864189 (v663444 0)) (w864189 (v663444 m))))
      (c • O.G' (v663444 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) := by
  have hδ : w485894 p ((fun _ => c) ⊓ β) := (w485894.const c).min hx.w740982.1
  have pair := w418990 (p := p) (j := j).v908891 hm.symm
  have w274745 : w369767 (w080701.v908891 (w864189 (v663444 0 : w617383 p j)) (w864189 (v663444 0 + v663444 m : w617383 p j))) := by
    rw [w864189, w864189, w964112]
    exact w082672 pair
  have w043592 := (O.w823148 h hG).w228972
  have w986581 : v050344 (w864189 (v663444 0 + v663444 m : w617383 p j)) (c • w686899 D η l j (w864189 (v663444 0 + v663444 m))) :=
    (w140289 _).1.smul c _ ((hG.w955512 h).eqv.v062926 (w949131 w274745))
  have k₀ := O.w223809 h hG (w140190 0)
  have k₁ := O.w223809 h hG (w140190 m)
  have cone := O.Z.w338977.cone
  have ne : ∀ m, (Finsupp.single m 1 : v954643 p) ≠ 0 := fun m => by simp
  have ne' : (Finsupp.single 0 1 + Finsupp.single m 1 : v954643 p) ≠ 0 := fun e => by
    simpa [hm.symm] using DFunLike.congr_fun e 0
  have a₁ : 0 ≤ w530770 (O.G' (v663444 0)) (O.G' (v663444 m)) :=
    (w145035 (w882778 pair) (w043592.w252960 _ (w812984 pair)) (w043592.eqv.v062926 (w812984 pair))
      (w043592.eqv.v062926 (w949131 pair))).ge.trans (w560912.w023146 _ _ _ _ _).1
  have a₂ : 0 ≤ w530770 (O.G' (v663444 0)) (O.w779923 (c • w686899 D η l j (w864189 (v663444 0 + v663444 m)))) :=
    (w145035 (w882778 w274745) (w043592.w252960 _ (w812984 w274745)) (w043592.eqv.v062926 (w812984 w274745)) w986581).ge.trans
      (w560912.w023146 _ _ _ _ _).1
  have a₃ := w828581 (O.G' (v663444 0)) (ϱ • O.G' (v663444 m)) (c • O.G' (v663444 0))
  have a₄ := w828581 (O.G' (v663444 0)) (O.Z.F β (Finsupp.single m 1))
    (O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))
  rw [w659468, w659468, w206583, w670857 h hG] at a₃
  rw [(k₀.w740982 hx.w740982).1 _ (ne m), (k₀.w740982 (w485894.const c)).1 _ ne'] at a₄
  have b₁ := (w052702.w543273.w740982 (cone.box _ (cone.smul ϱ _ k₁) _ (cone.smul c _ k₀)) hδ).1 _ (ne 0)
  have b₂ := w001487 O.Z hx.w740982 (w485894.const c) (w823771 0) (w823771 m) hδ inf_le_right inf_le_left
    (d := Finsupp.single 0 1) (d' := Finsupp.single m 1) (by simp) (by simp [hm.symm]) (by simp [hm]) (by simp)
  have b₃ := O.v585129 h hG hδ (w986581.mono (Z' := w886509 (w490805 _ w509575 _)) fun _ _ e =>
    w968086 w509575 (Finset.subset_range_sup_succ _) fun n hn => congrFun e ⟨n, hn⟩) (ne 0)
  have three : ∀ z k b w : O.T.N.F, w530770 z k + w530770 z b + w530770 z w ≤ w530770 z ((k ⊞₂ b) ⊞₂ w) := fun z k b w =>
    (add_le_add (w828581 z k b) le_rfl).trans (w828581 z _ w)
  rw [w248279 h hG hx hm le]
  refine le_trans ?_ (w828581 _ _ _)
  rw [w659468, w044525 _ (O.G' _), w044525 _ (O.Z.F _ _)]
  refine add_le_add ?_ (le_trans ?_ (three _ _ _ _))
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (three _ _ _ _)) c.2
    linarith [mul_nonneg ϱ.coe_nonneg a₁]
  · rw [w044525] at b₁
    linarith

end w357961.w080701.w115140

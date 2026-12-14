module

public import P.M97165
public import P.M37220

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.w115140
open _root_.w357961 _root_.w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime]

section w052702
theorem w570056 {d d' : v954643 p} {φ : w042895 p} (hd : d ≠ 0) (h : φ d = 0) (h' : φ d' ≠ 0) :
    LinearIndependent (ZMod p) ![d, d'] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have e' := congrArg φ e
  simp [h, h'] at e'
  subst e'
  simp_all
theorem w823771 (a : ℕ) : w736061 p (Finsupp.lapply a) := w151609.w823771 a
variable {M : w322504.{0} (w702044 p)} (B : w052702 p M) {γ γ' δ : ℝ → ℝ≥0} (hγ : w485894 p γ)
  (hγ' : w485894 p γ') {d d' : v954643 p} {φ φ' : w042895 p} (hφ : w736061 p φ) (hφ' : w736061 p φ')
include hγ hγ' hφ hφ'
theorem w154686 (h₁ : φ d ≠ 0) (h₂ : φ' d' ≠ 0) (h₃ : φ' d = 0) {k k' : M.F} (hk : B.w543273 k)
    (hk' : B.w543273 k') :
    (k ⊞₂ B.F γ d) ⊞₂ (k' ⊞₂ B.F γ' d') = (k ⊞₂ k') ⊞₂ (B.F γ d ⊞₂ B.F γ' d') := by
  have hd : d ≠ 0 := fun e => h₁ (by rw [e, map_zero])
  have o := B.w224517 hγ' hφ' h₂
  have K := (w015067 B.w948958 o).cone
  have w507001 : w560912.w746031 (B.F γ' d') (B.H γ' φ') (B.F γ d) := (o.w584887 _).2 (by
    rw [B.w219161 hγ hγ' (w570056 hd h₃ h₂), B.w620473 hγ hγ' hφ' hd h₃, add_zero])
  have w219224 := (hk.w740982 hγ').2.2 d' φ' hφ' h₂
  have w449888 := (hk'.w740982 hγ').2.2 d' φ' hφ' h₂
  rw [← o.w184614 (K.box _ w219224 _ w507001) w449888, w661912 (k ⊞₂ _) k', ← (B.w224517 hγ hφ h₁).w184614
    ((hk'.w740982 hγ).2.2 d φ hφ h₁) ((hk.w740982 hγ).2.2 d φ hφ h₁), w661912 k' k,
    o.w184614 (K.box _ w219224 _ w449888) w507001]
theorem w001487 (hδ : w485894 p δ) (le : δ ≤ γ) (le' : δ ≤ γ') (h₁ : φ d = 1) (h₂ : φ d' = 0)
    (h₃ : φ' d = 0) (h₄ : φ' d' = 1) :
    ∫ μ, (δ μ * δ μ : ℝ) ∂B.m ≤ w530770 (B.F δ d) (B.F γ d' ⊞₂ B.F γ' (d + d')) := by
  have ha := hγ.v121055 hδ.1
  have hb := hγ'.v121055 hδ.1
  have hd : d ≠ 0 := fun e => by simp [e] at h₁
  have li := w570056 hd h₃ (show φ' d' ≠ 0 by simp [h₄])
  have w341340 := w570056 (d' := d + d') hd h₃ (by simp [h₃, h₄])
  have hψ : ∀ α, w736061 p (![φ, φ' - φ] α) := fun α => by
    fin_cases α
    · exact hφ
    · refine ⟨fun e => by simpa [h₂, h₄] using LinearMap.congr_fun e d', ?_⟩
      filter_upwards [hφ.2, hφ'.2] with n e e'
      simp [e, e']
  obtain ⟨𝒦, flat, mem, -⟩ := B.w084757 ![d + d', d'] ![φ, φ' - φ] hψ fun α β => by
    fin_cases α <;> fin_cases β <;> simp [h₁, h₂, h₃, h₄]
  have m₀ : ∀ ε, w485894 p ε → B.F ε (d + d') ∈ 𝒦 := fun ε hε => (mem ε 0 hε).1
  have m₁ : ∀ ε, w485894 p ε → B.F ε d' ∈ 𝒦 := fun ε hε => (mem ε 1 hε).1
  have s : ∀ ε, δ ≤ ε → ε = δ + (ε - δ) := fun ε le => (add_tsub_cancel_of_le le).symm
  rw [s γ le, s γ' le']
  rw [B.w793539 hδ ha (show d' ≠ 0 from li.ne_zero 1),
    B.w793539 hδ hb (show d + d' ≠ 0 from w341340.ne_zero 1),
    w115140.w593003 flat (m₁ δ hδ) (m₁ _ ha) (m₀ δ hδ) (m₀ _ hb), w661912 (B.F δ d'),
    B.w357752 hδ li]
  refine le_trans ?_ ((add_le_add (w828581 _ _ _) (w828581 _ _ _)).trans (w828581 _ _ _))
  rw [B.w418773 hδ hδ hd, B.w219161 hδ hδ li, B.w219161 hδ ha li, B.w219161 hδ hb w341340]
  simp
end w052702

variable {W : w630197 p} {j : ℕ}
theorem w688438 (m : ℕ) : w135277 (v663444 m : w617383 p j) = Finsupp.single m 1 := w151609.w688438 m
theorem w486378 (a b : w617383 p j) : w135277 (a + b) = w135277 a + w135277 b := w151609.w486378 a b
theorem w140190 (m : ℕ) : w135277 (v663444 m : w617383 p j) ≠ 0 := w439512.w140190 m
theorem w418990 : w095390 fun m => w864189 (v663444 m : w617383 p j) := fun _ _ _ i => w407738 1 i
theorem w669412 {m : ℕ} (hm : m ≠ 0) :
    ∃ g : w234091 p j, v099498 g 0 = v663444 0 + v663444 m ∧ v099498 g m = v663444 m := by
  have e : (fun i => w135277 (![v663444 0 + v663444 m, v663444 m] i : w617383 p j)) =
      ![Finsupp.single 0 1 + Finsupp.single m 1, Finsupp.single m 1] := by
    funext i
    fin_cases i <;> simp [w486378, w688438]
  obtain ⟨g, hg⟩ := w911203 ![v663444 0 + v663444 m, v663444 m]
    (e ▸ w570056 (φ := Finsupp.lapply m - Finsupp.lapply 0)
      (fun h => by simpa [hm, hm.symm] using DFunLike.congr_fun h 0) (by simp [hm, hm.symm])
      (by simp [hm, hm.symm]))
    ⟨![0, m], fun a b e => by fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  exact ⟨g, hg 0, hg 1⟩
private theorem w453408 (g : w234091 p j) {m : ℕ} (g₀ : v099498 g 0 = v663444 0 + v663444 m) (w656176 : v099498 g m = v663444 m) :
    Submodule.span (ZMod (p ^ (j + 1))) (v099498 g '' ({0, m} : Finset ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (v099498 1 '' ({0, m} : Finset ℕ)) := by
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton, g₀,
    w656176, w151609.w981806]
  refine Submodule.span_eq_span ?_ ?_ <;> rintro v (rfl | rfl) <;>
    rw [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, 1, by simp⟩, ⟨0, 1, by simp⟩, ⟨1, -1, by simp⟩, ⟨0, 1, by simp⟩]
theorem w447330 (g : w234091 p j) {a b : ℕ} (hab : a ≠ b) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    v821188 W w509575 g (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)) =
      s • w851296 W (w864189 (v099498 g a)) ⊞₂ t • w851296 W (w864189 (v099498 g b)) := by
  rw [v821188, w439512.w269676 hab, (w022300 g a).top, (w022300 g b).top]
  · simp [w439512.w180882, Finsupp.single_apply, hab, hab.symm]
  · exact Finsupp.support_add.trans
      (Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
  · intro i hi
    rw [Finsupp.notMem_support_iff.1 hi]
    exact (w439512.w180882 _ _ 0).trans (w903466.v720974 _)
private theorem w136993 {K : Type} [Field K] {M : w322504.{0} K} {w a b : M.F} {c ϱ : ℝ≥0}
    (le : c ≤ ϱ) (e : c • w ⊞₂ c • a = c • w ⊞₂ c • b) : ϱ • w ⊞₂ c • a = ϱ • w ⊞₂ c • b := by
  obtain ⟨δ, rfl⟩ := exists_add_of_le le
  have k : ∀ v, (c + δ) • w ⊞₂ c • v = (c • w ⊞₂ c • v) ⊞₂ δ • w := fun v => by
    rw [w661912 ((c + δ) • w), ← w080701.w493080, w661912 (c • v)]
  rw [k, k, e]
variable [W.IsDense] {D : v873289 W} {η l : ℝ} {G : w583508 W j} {O : w787681 D η l G} (h : w478944 p η l)
  (hG : w767388 D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : w583508 W (j + 1)} (hx : O.Lift ϱ β x)
  {m : ℕ} (hm : m ≠ 0)
omit [W.IsDense] in
theorem w047329 (c : ℝ≥0) : Eqv fun E : w131897 → ZMod (p ^ (j + 1)) => c • w851296 W E :=
  w401404.smul c
include h hG
theorem w758887 (g : w234091 p j) (i : ℕ) (c : ℝ≥0) :
    w160238 G g (Finsupp.single i c) (c • w851296 W (w864189 (v099498 g i))) :=
  ((w787681.w758887 h hG g i).smul h hG c).congr h hG (congrArg _ (by simp))
include hx hm
theorem w828726 (hc : c ≠ 0) (le : c ≤ ϱ) :
    w160238 G 1 (Finsupp.single m (ϱ : ℝ) + Finsupp.single 0 (c : ℝ))
      (w131330 c x (w864189 (v663444 0)) (w864189 (v663444 m))) := by
  obtain ⟨g, g₀, w656176⟩ := w669412 (p := p) (j := j) hm
  have hu := (hx.w414198 h hG g m).box h hG (w758887 h hG g 0 c)
  rw [w656176, g₀, show w864189 (v663444 0 + v663444 m : w617383 p j) = _ from w964112 w509575 _ _] at hu
  refine hu.congr h hG ?_
  have hb : ∀ i, (Finsupp.single 0 (c : ℝ) + Finsupp.single m (c : ℝ) : ℕ →₀ ℝ) i =
      if i ∈ ({0, m} : Finset ℕ) then (c : ℝ) else 0 := fun i => by
    by_cases h₀ : i = 0 <;> by_cases h₁ : i = m <;> simp_all [Finsupp.single_apply, eq_comm]
  have w041845 : ϱ ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.2 hc) le).ne'
  have key := w302057 h hG g 1 _ _ (w453408 g g₀ w656176) c _ _ hb hb
  rw [w447330 g (Ne.symm hm) hc hc, w447330 1 (Ne.symm hm) hc hc, g₀, w656176, w151609.w981806,
    w151609.w981806] at key
  rw [w447330 g hm w041845 hc, w447330 1 hm w041845 hc, g₀, w656176, w151609.w981806, w151609.w981806]
  exact w136993 le ((w661912 _ _).trans (key.trans (w661912 _ _)))
theorem w248279 (le : c ≤ ϱ) : O.w779923 (w131330 c x (w864189 (v663444 0)) (w864189 (v663444 m))) =
    ((ϱ • O.G' (v663444 m) ⊞₂ c • O.G' (v663444 0)) ⊞₂ (O.Z.F β (Finsupp.single m 1) ⊞₂
      O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))) ⊞₂
        O.w779923 (c • w686899 D η l j (w864189 (v663444 0 + v663444 m))) := by
  obtain ⟨g, g₀, w656176⟩ := w669412 (p := p) (j := j) hm
  have b₀ : w135277 (v099498 g 0) = Finsupp.single 0 1 + Finsupp.single m 1 := by
    rw [g₀, w486378, w688438, w688438]
  rw [← g₀, show w131330 c x (w864189 (v663444 0)) (w864189 (v663444 m)) = x (w864189 (v663444 m)) ⊞₂ c • w851296 W (w864189 (v099498 g 0)) by
    rw [w131330, g₀, show w864189 (v663444 0 + v663444 m : w617383 p j) = _ from w964112 w509575 _ _]]
  have hp := (show w095390 fun l => w864189 (v099498 g l) from fun _ _ _ i => w407738 g i).v908891
    (a := 0) (b := m) hm.symm
  simp only [w656176] at hp
  have w304400 : w369767 (w864189 (v099498 g 0)) := w812984 hp
  have n₀ := w151609.w479567 g 0
  have fix := (w140289 (X := W.M.F) (w864189 (v099498 g 0))).1
  have w990987 := hx.w414198 h hG g m
  have i₁ := w787681.w769052 h hG g m
  rw [w656176] at w990987 i₁
  have w768789 : w160238 G g (Finsupp.single 0 (c : ℝ)) (c • w419586 G (w864189 (v099498 g 0))) :=
    (((O.v752160 h hG).w414198 h hG g 0).smul h hG c).congr h hG (congrArg _ (by simp))
  have A := (w986775 (w882778 hp) (((hG.w628497 h).w252960 _ w304400).smul c)
    (((hG.w955512 h).w252960 _ w304400).smul c)
    (by rw [← w658576, hG.w427619 h w304400]; exact (w386961 w304400.1).smul c)
    (fix.smul c _ ((hG.w628497 h).eqv.v062926 w304400)) (fix.smul c _ ((hG.w955512 h).eqv.v062926 w304400))
    (hx.w228972.eqv.v062926 (w949131 hp)) (w140289 (X := W.M.F) _).1.zero).2.2
  rw [w360789, w360789, ← w658576, hG.w427619 h w304400, w661912 (c • w419586 G (w864189 (v099498 g 0))),
    w661912 (c • w851296 W (w864189 (v099498 g 0)))] at A
  have hV := w019895 h hG g 1 {0, m} {0, m} (w453408 g g₀ w656176)
  simp only [w151294, w115140.w853008 (Ne.symm hm), w656176, w151609.w981806] at hV
  have w831888 := (O.w500710 h hG w990987.v509008 w768789.v509008).trans (by
    rw [hx.w610311 h hG (w140190 m), w688438,
      ((O.v752160 h hG).smul h hG c).w610311 h hG n₀, mul_one,
      show c • (1 : ℝ → ℝ≥0) = fun _ => c from funext fun _ => by simp, b₀])
  have cone := O.Z.w338977.cone
  refine (congrArg O.w779923 A.symm).trans ((O.T.w689340 ?_).2.trans ?_)
  · filter_upwards [w990987.box h hG (w758887 h hG g 0 c), w990987.box h hG w768789, w151609.w491226 h hG g 0]
      with n e₁ e₂ e₃
    rw [A, e₁.2, ← e₂.2, w659468, e₃, mul_zero, add_zero]
  show O.w779923 _ ⊞₂ O.w779923 _ = _
  exact congrArg (· ⊞₂ _) (w831888.trans ((w154686 O.Z hx.w740982 (w485894.const c) (w823771 m)
    (w823771 0) (d := Finsupp.single m 1) (d' := Finsupp.single 0 1 + Finsupp.single m 1)
    (by simp) (by simp [hm]) (by simp [hm]) (cone.smul ϱ _ (O.w223809 h hG (w140190 m)))
    (cone.smul c _ (O.w223809 h hG n₀))).trans (congrArg (· ⊞₂ _)
    (w136993 (w := O.G' (v663444 m)) (a := O.G' (v099498 g 0)) (b := O.G' (v663444 0))
      le ((w658576 c _ _).symm.trans ((congrArg (c • ·)
      ((O.w500710 h hG i₁.v509008 (w787681.w769052 h hG g 0).v509008).symm.trans ((congrArg O.w779923
        ((w661912 _ _).trans (hV.trans (w661912 _ _)))).trans
        (O.w500710 h hG (w787681.w769052 h hG 1 m).v509008 (w787681.w769052 h hG 1 0).v509008)))).trans
      (w658576 c _ _)))))))
omit hx hm in
theorem w670857 (m : ℕ) : w225675 (O.G' (v663444 m)) ^ 2 = j * v489123 η := by
  rw [← w206583]
  exact O.w170861 h hG 1 m
theorem v388482 (le : c ≤ ϱ) :
    c * c * (j * v489123 η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m ≤
      w530770 (O.w779923 (w131330 c x (w864189 (v663444 0)) (w864189 (v663444 m))))
        (c • O.G' (v663444 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) := by
  have hδ := (w485894.const (p := p) c).min hx.w740982.1
  have w676101 := (w418990 (p := p) (j := j)).v908891 hm.symm
  have w147088 : w369767 (w080701.v908891 (w864189 (v663444 0 : w617383 p j)) (w864189 (v663444 0 + v663444 m : w617383 p j))) := by
    rw [show w864189 (v663444 0 + v663444 m : w617383 p j) = _ from w964112 w509575 _ _]
    exact w082672 w676101
  have w043592 := (O.w823148 h hG).w228972
  have w464974 := (w140289 (X := W.M.F) _).1.smul c _ ((hG.w955512 h).eqv.v062926 (w949131 w147088))
  have k₀ := O.w223809 h hG (w140190 0)
  have cone := O.Z.w338977.cone
  have w769639 := w828581 (O.G' (v663444 0)) (ϱ • O.G' (v663444 m)) (c • O.G' (v663444 0))
  rw [w659468, w659468, w206583, w670857 h hG] at w769639
  have w180953 := w828581 (O.G' (v663444 0)) (O.Z.F β (Finsupp.single m 1))
    (O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))
  rw [(k₀.w740982 hx.w740982).1 _ (by simp), (k₀.w740982 (w485894.const c)).1 _ fun e => by
    simpa [hm.symm] using DFunLike.congr_fun e 0] at w180953
  have w327204 := mul_nonneg ϱ.coe_nonneg ((w145035 (w882778 w676101) (w043592.w252960 _ (w812984 w676101))
    (w043592.eqv.v062926 (w812984 w676101)) (w043592.eqv.v062926 (w949131 w676101))).ge.trans (O.w492002 _ _))
  have w153652 := (w145035 (w882778 w147088) (w043592.w252960 _ (w812984 w147088)) (w043592.eqv.v062926 (w812984 w147088))
    w464974).ge.trans (O.w492002 _ _)
  have w170666 := ((cone.box _ (cone.smul ϱ _ (O.w223809 h hG (w140190 m))) _
    (cone.smul c _ k₀)).w740982 hδ).1 (Finsupp.single 0 1) (by simp)
  rw [w044525] at w170666
  have w084578 := w001487 O.Z hx.w740982 (w485894.const c) (w823771 0) (w823771 m) hδ
    inf_le_right inf_le_left (d := Finsupp.single 0 1) (d' := Finsupp.single m 1) (by simp)
    (by simp [hm.symm]) (by simp [hm]) (by simp)
  have w977481 := O.v585129 h hG hδ (w464974.mono (Z' := w886509 (w490805 _ w509575 _)) fun _ _ e =>
    w968086 w509575 (Finset.subset_range_sup_succ _) fun n hn => congrFun e ⟨n, hn⟩)
    (by simp : (Finsupp.single 0 1 : v954643 p) ≠ 0)
  rw [w248279 h hG hx hm le]
  refine le_trans ?_ (w828581 _ _ _)
  rw [w659468, w044525 _ (O.G' _), w044525 _ (O.Z.F _ _), mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ c.2) ?_ <;>
    refine le_trans ?_ ((add_le_add (w828581 _ _ _) le_rfl).trans (w828581 _ _ _)) <;> linarith
end w357961.w534253.w357961.w080701.w115140

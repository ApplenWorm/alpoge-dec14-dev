module

public import P.M96696

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
open w904492
variable {K : Type} [Field K] {M : w322504.{0} K} {A B : M.Sub Unit}

structure v942538 (A : M.Sub Unit) (c c' : w904492.v174840 M) : Prop where
  w990904 : w560912.w911999 c.z c.z' A
  w874710 : w560912.w911999 c'.z c'.z' A
  z : ∀ t, c.z.step t ⊓ A = c'.z.step t ⊓ A
  z' : ∀ t, c.z'.step t ⊓ A = c'.z'.step t ⊓ A

namespace v942538
variable {c c' : w904492.v174840 M} (h : v942538 A c c')
include h
theorem symm : v942538 A c' c := ⟨h.w874710, h.w990904, (h.z · |>.symm), (h.z' · |>.symm)⟩

theorem smul {n : ℕ} (hn : n ≠ 0) : v942538 A (c.smul n) (c'.smul n) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨h.w990904.smul _, h.w874710.smul _, fun t => ?_, fun t => ?_⟩ <;>
    simp only [w904492.v174840.smul, w560912.w927538 hn', h.z, h.z']

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {𝔟 : w657597 M} (w028456 : 𝔟 ≤ .const A)
include hg w028456
private theorem w184087 {R j : ℕ} (hj : j < 2 * R + 1) :
    𝔟.v382616 g c.z R j ⊓ A = 𝔟.v382616 g c'.z R j ⊓ A := by
  have w560890 : 𝔟.w324956 g (2 * R + 1) ≤ w264436 fun _ => A :=
    (w657597.w724590 w028456 g _).trans (w657597.w494597 A hg _).le
  have lead : ∀ Z : Fin (2 * R + 1) → M.Sub Unit,
      (𝔟.w324956 g (2 * R + 1) ⊓ w264436 Z).map (v724479 K (2 * R + 1) j) ≤ A := fun Z => by
    refine v747052.Sub.w122697.2 (inf_le_left.trans (w560890.trans ((iInf_le _ ⟨j, hj⟩).trans_eq ?_)))
    congr 1; funext _ i; simp only [v724479]; split_ifs <;> simp_all [Fin.ext_iff]
  unfold w657597.v382616; rw [sup_inf_assoc_of_le _ (lead _), sup_inf_assoc_of_le _ (lead _), h.z]
  congr 2; rw [← inf_eq_left.2 w560890, inf_assoc, inf_assoc, w139815, w139815]
  simp only [inf_comm A, h.z]

private theorem w806174 (hR : c.R = c'.R) : 𝔟.w467236 g c ≤ 𝔟.w467236 g c' := by
  refine iSup_le fun ⟨j, hj⟩ => le_trans ?_ (le_iSup _ ⟨j, hR ▸ hj⟩)
  have part := (le_iSup _ ⟨j, hj⟩).trans ((w657597.w866856 c w028456).trans_eq
    ((w657597.w450087 hg c A).trans (c.w926285 h.w990904)))
  dsimp only at part ⊢
  rw [← inf_eq_left.2 part, inf_inf_distrib_right, hR, h.w184087 hg w028456 (hR ▸ hj), h.z']
  exact inf_le_inf inf_le_left inf_le_left

theorem w262998 : 𝔟.w467236 g c = 𝔟.w467236 g c' := by
  let c₁ : w904492.v174840 M := ⟨c.z, c.z', max c.R c'.R, c.w224517, c.int.mono (le_max_left _ _)⟩
  let c₂ : w904492.v174840 M := ⟨c'.z, c'.z', max c.R c'.R, c'.w224517, c'.int.mono (le_max_right _ _)⟩
  have h₁ : v942538 A c₁ c₂ := ⟨h.w990904, h.w874710, h.z, h.z'⟩
  rw [← w657597.w535311 hg 𝔟 c hg (one_smul K _).symm c₁ 0 (by simp [c₁]) (by simp [c₁]),
    ← w657597.w535311 hg 𝔟 c' hg (one_smul K _).symm c₂ 0 (by simp [c₂]) (by simp [c₂])]
  exact le_antisymm (h₁.w806174 hg w028456 rfl) (h₁.symm.w806174 hg w028456 rfl)

end v942538

private theorem w783438 (s : OnePoint K) : (w004295 s).det ≠ 0 := by simp [w554659]

variable [Infinite K] {Λ : w143928 K} (j : ℕ) (s : OnePoint K)

private theorem w376583 (x : w775528 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ i 𝔟 h, w919496.v560712 x (w775528.gen Λ (j + i) 𝔟 h) ≤ ε := by
  obtain ⟨f, 𝔟, w028456, w305471⟩ := x.2 ε hε
  have up : ∀ n, ∃ 𝔞 ha, w775528.gen Λ (f + n) 𝔞 ha = w775528.gen Λ f 𝔟 w028456 := fun n =>
    n.rec ⟨𝔟, w028456, rfl⟩ fun n ⟨𝔞, ha, e⟩ => ⟨_, _, (w775528.w927745 (f + n) ha).trans e⟩
  obtain ⟨𝔞, ha, e⟩ := up j
  exact ⟨f, 𝔞, ha, by rw [add_comm j f, e]; exact (w775528.w898529 _ _ _).2 w305471⟩

private theorem w082076 (A : M.Sub Unit) (f : ℕ) : w775528.w220534 Λ A = w775528.gen Λ f (.const A)
    (w657597.w079396 A).1 := w775528.ext fun _ => (w657597.w166962 A _).symm

private theorem w105992 {c : w904492.v174840 M} (h : w560912.w911999 c.z c.z' A) :
    w775528.w639134 j s c (w775528.w220534 Λ A) = A := by
  rw [w082076 A j]
  exact (w775528.w283177 j s c 0 _ _).trans
    ((w657597.w450087 (w783438 _) _ A).trans ((c.smul _).w926285 (h.smul _)))

theorem v942538.w639134 {c c' : w904492.v174840 M} (h : v942538 A c c') {y : w775528 Λ M} (hy : y ≤ w775528.w220534 Λ A) :
    w775528.w639134 j s c y = w775528.w639134 j s c' y := by
  refine w919496.w015167 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (w919496.w678893 ..))
  obtain ⟨i, 𝔟, w028456, w305471⟩ := w376583 j y (half_pos hε)
  obtain ⟨G, w415612⟩ : ∃ G, G = w775528.gen Λ (j + i) _ (w028456.v467638 (w657597.w079396 A).1) := ⟨_, rfl⟩
  have hG : w919496.v560712 y G ≤ ε / 2 := by
    rw [w415612, w775528.w044243 _ w028456 (w657597.w079396 A).1, ← w082076, ← inf_eq_left.2 hy]
    exact (w919496.w899867 _ _ _).trans w305471
  have d₁ := w919496.w446086 (w775528.w639134 j s c).mono (w775528.w907956 j s c) y G
  rw [show w775528.w639134 j s c G = w775528.w639134 j s c' G by
    rw [w415612, w775528.w283177, w775528.w283177]
    exact (h.smul (pow_ne_zero _ Λ.q_pos.ne')).w262998 (w783438 _)
      (w657597.v186788.2 fun _ => inf_le_right)] at d₁
  linarith [w919496.w654087 (w775528.w639134 j s c y) (w775528.w639134 j s c' G) (w775528.w639134 j s c' y),
    w919496.w640794 y G, w919496.w446086 (w775528.w639134 j s c').mono (w775528.w907956 j s c') G y]

theorem w759430 {c : w904492.v174840 M} (hAB : A ⊓ B = ⊥) (hA : w560912.w911999 c.z c.z' A)
    (hB : w560912.w911999 c.z c.z' B) {x : w775528 Λ M} (hx : ∀ t, x.1 t = (x.1 t ⊓ A) ⊔ (x.1 t ⊓ B)) :
    w775528.w639134 j s c x ⊓ A = w775528.w639134 j s c (x ⊓ w775528.w220534 Λ A) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  set F := w775528.w639134 (Λ := Λ) j s c
  have w480044 : F (x ⊓ w775528.w220534 Λ A) ≤ A := (F.mono inf_le_right).trans (w105992 j s hA).le
  have w466689 : F (x ⊓ w775528.w220534 Λ B) ≤ B := (F.mono inf_le_right).trans (w105992 j s hB).le
  have split : ∀ {P Q : M.Sub Unit}, P ≤ A → Q ≤ B → val (P ⊔ Q) = val P + val Q :=
    fun {P Q} hP hQ => by
      have := w919496.w391512 P Q
      rwa [le_bot_iff.1 ((inf_le_inf hP hQ).trans hAB.le), w694147.val_bot, add_zero] at this
  have w107972 : val x = val (x ⊓ w775528.w220534 Λ A) + val (x ⊓ w775528.w220534 Λ B) := by
    refine tendsto_nhds_unique tendsto_const_nhds
      (((w775528.v691101 x _).add (w775528.v691101 x _)).congr fun t => ?_)
    show val (x.1 t ⊓ A) + val (x.1 t ⊓ B) = val x
    rw [← split inf_le_right inf_le_right, ← hx, w775528.w415611]
  have hsup : F (x ⊓ w775528.w220534 Λ A) ⊔ F (x ⊓ w775528.w220534 Λ B) = F x := by
    refine w919496.w088851 (sup_le (F.mono inf_le_left) (F.mono inf_le_left)) ?_
    rw [split w480044 w466689, w775528.w907956, w775528.w907956, w775528.w907956, w107972]
  rw [← hsup, sup_inf_assoc_of_le _ w480044,
    le_bot_iff.1 ((inf_le_inf_right A w466689).trans (inf_comm B A ▸ hAB).le), sup_bot_eq]

theorem w541098 {e c c' : w904492.v174840 M} (ξ : w628217 Λ M) (hξ : ∀ t, w560912.w746031 e.z e.z' (ξ.v892529 t))
    (hc : w560912.w746031 e.z e.z' c.z ∧ w560912.w746031 e.z e.z' c.z')
    (hc' : w560912.w746031 e.z e.z' c'.z ∧ w560912.w746031 e.z e.z' c'.z')
    {m : ℤ} (h : ∀ t, c.z.step t ⊓ w189907 e m = c'.z.step t ⊓ w189907 e m ∧
      c.z'.step t ⊓ w189907 e m = c'.z'.step t ⊓ w189907 e m) (t : ℝ) :
    (ξ.w467236 j s c).step t ⊓ w189907 e m = (ξ.w467236 j s c').step t ⊓ w189907 e m := by
  have w169351 := c.w224517.w982359 e.w224517 hc.1 hc.2
  have w258857 := c'.w224517.w982359 e.w224517 hc'.1 hc'.2
  have hx : ∀ u, (ξ.step t).1 u = ((ξ.step t).1 u ⊓ w189907 e m) ⊔ ((ξ.step t).1 u ⊓ w433116 e m) :=
    fun u => w533903 (hξ u t) m
  have w412269 : v942538 (w189907 e m) c c' := ⟨w547701 c.w224517 w169351.1 w169351.2 m,
    w547701 c'.w224517 w258857.1 w258857.2 m, fun u => (h u).1, fun u => (h u).2⟩
  show w775528.w639134 j s c (ξ.step t) ⊓ _ = w775528.w639134 j s c' (ξ.step t) ⊓ _
  rw [w759430 j s (w724922 e m) w412269.w990904 (w159207 c.w224517 w169351.1 w169351.2 m) hx,
    w759430 j s (w724922 e m) w412269.w874710 (w159207 c'.w224517 w258857.1 w258857.2 m) hx]
  exact w412269.w639134 j s inf_le_right

theorem w277757 {e c c' : w904492.v174840 M} {cs : ℤ → w904492.v174840 M} {k : ℤ → ℤ}
    (hc : w352155 e c cs) (hc' : w352155 e c' fun m => w248739 (cs m) (k m)) (ξ : w628217 Λ M)
    (hξ : ∀ t, w560912.w746031 e.z e.z' (ξ.v892529 t)) (hk : ∀ m, w560912.w746031 e.z e.z' (cs m).z ∧
      w560912.w746031 e.z e.z' (cs m).z') : ξ.w467236 j s c' = ξ.w467236 j s c := by
  refine w560912.ext (funext fun t => w343562
    (w628217.w869116 ξ j s c' e.w224517 hξ hc'.w990904.1 hc'.w990904.2 t)
    (w628217.w869116 ξ j s c e.w224517 hξ hc.w990904.1 hc.w990904.2 t) fun m _ => ?_)
  rw [w541098 j s ξ hξ hc'.w990904 (w005343 hc.w990904 (k m)) (fun u =>
      ⟨(hc'.eq m u).1.trans (hc.eq m _).1.symm, (hc'.eq m u).2.trans (hc.eq m _).2.symm⟩) t,
    w628217.w535311 ξ j s c (w248739 c (k m)) (k m) rfl rfl]

end w357961.w080701

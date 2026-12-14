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
theorem symm : v942538 A c' c := ⟨h.w874710, h.w990904, fun t => (h.z t).symm, fun t => (h.z' t).symm⟩

theorem smul {n : ℕ} (hn : n ≠ 0) : v942538 A (c.smul n) (c'.smul n) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨h.w990904.smul _, h.w874710.smul _, fun t => ?_, fun t => ?_⟩ <;> simp only [w904492.v174840.smul, w560912.w927538 hn']
  exacts [h.z _, h.z' _]

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {𝔟 : w657597 M} (w028456 : 𝔟 ≤ w657597.const A)
include hg w028456
private theorem w184087 (R j : ℕ) : 𝔟.v382616 g c.z R j ⊓ A = 𝔟.v382616 g c'.z R j ⊓ A := by
  have w324956 : 𝔟.w324956 g (2 * R + 1) ≤ w264436 fun _ => A := (w657597.w724590 w028456 g _).trans_eq (w657597.w494597 A hg _)
  have w502884 : ∀ (z : M.F) (a : Fin (2 * R + 1) → ℝ), 𝔟.w324956 g (2 * R + 1) ⊓ w264436 (fun i => z.step (a i)) =
      𝔟.w324956 g (2 * R + 1) ⊓ w264436 fun i => z.step (a i) ⊓ A := fun z a => by
    rw [← w139815, ← inf_assoc, eq_comm, inf_eq_left]
    exact inf_le_left.trans w324956
  have lead : ∀ X : M.Sub (Fin (2 * R + 1)), (𝔟.w324956 g (2 * R + 1) ⊓ X).map (v724479 K _ j) ≤ A := fun X => by
    rintro _ ⟨x, hx, rfl⟩
    have : v089970 M.W (v724479 K _ j) x = ∑ i, v724479 K _ j () i • fun _ : Unit => x i := by
      funext u
      simp [w830422]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((w380618 _ x).1 (w324956 hx.1) i)
  rw [w657597.v382616, w657597.v382616, sup_inf_assoc_of_le _ (lead _), sup_inf_assoc_of_le _ (lead _), w502884 c.z, w502884 c'.z]
  simp only [h.z]

private theorem w806174 (hR : c.R = c'.R) : 𝔟.w467236 g c ≤ 𝔟.w467236 g c' := by
  have le : 𝔟.w467236 g c ≤ A :=
    (w657597.w866856 c w028456).trans_eq ((w657597.w450087 hg c A).trans (c.w926285 h.w990904))
  refine iSup_le fun j => le_iSup_of_le (j.cast (by rw [hR])) ?_
  have le' : 𝔟.v382616 g c.z c.R j ⊓ c.z'.step (j - c.R) ≤ A :=
    (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.v382616 g c.z c.R j ⊓ c.z'.step (j - c.R)) j).trans le
  rw [← inf_eq_left.2 le', inf_inf_distrib_right, h.w184087 hg w028456, h.z', ← inf_inf_distrib_right, Fin.val_cast,
    ← hR]
  exact inf_le_left

theorem w262998 : 𝔟.w467236 g c = 𝔟.w467236 g c' := by
  let wide : w904492.v174840 M → ℕ → w904492.v174840 M := fun c n => ⟨c.z, c.z', c.R + n, c.w224517, c.int.mono (Nat.le_add_right _ _)⟩
  have e : ∀ c n, 𝔟.w467236 g (wide c n) = 𝔟.w467236 g c := fun c n =>
    w657597.w535311 hg 𝔟 c hg (a := 1) (one_smul _ _).symm _ 0 (by simp [wide]) (by simp [wide])
  have H : v942538 A (wide c c'.R) (wide c' c.R) := ⟨h.w990904, h.w874710, h.z, h.z'⟩
  rw [← e c c'.R, ← e c' c.R]
  exact le_antisymm (H.w806174 hg w028456 (add_comm _ _)) (H.symm.w806174 hg w028456 (add_comm _ _))
end v942538

private theorem w783438 (s : OnePoint K) : (w004295 s).det ≠ 0 := by rw [w554659]; exact one_ne_zero

variable [Infinite K] {Λ : w143928 K} (j : ℕ) (s : OnePoint K)

private theorem w376583 (x : w775528 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ i 𝔟 h, w919496.v560712 x (w775528.gen Λ (j + i) 𝔟 h) ≤ ε := by
  obtain ⟨f, 𝔟, h, w305471⟩ := x.2 ε hε
  have up : ∀ k, ∃ w359321 h', w775528.gen Λ (k + f) w359321 h' = w775528.gen Λ f 𝔟 h := fun k => by
    induction k with
    | zero => exact ⟨𝔟, h, by rw [zero_add]⟩
    | succ k ih =>
      obtain ⟨w359321, h', e⟩ := ih
      exact ⟨w359321.pull Λ, _, by rw [add_right_comm, w775528.w927745 _ h', e]⟩
  obtain ⟨w359321, h', e⟩ := up j
  exact ⟨f, w359321, h', e ▸ (w775528.w898529 _ _ ε).2 w305471⟩

private theorem w082076 (A : M.Sub Unit) (f : ℕ) : w775528.w220534 Λ A = w775528.gen Λ f (.const A) (w657597.w079396 A).1 :=
  w775528.ext fun _ => (w657597.w166962 A _).symm

private theorem w105992 {c : w904492.v174840 M} (h : w560912.w911999 c.z c.z' A) : w775528.w639134 j s c (w775528.w220534 Λ A) = A := by
  rw [w082076 A (j + 0), w775528.w283177, w657597.w450087 (w783438 _)]
  exact (c.smul (Λ.q ^ 0)).w926285 (h.smul ((Λ.q ^ 0 : ℕ) : ℝ≥0))

theorem v942538.w639134 {c c' : w904492.v174840 M} (h : v942538 A c c') {y : w775528 Λ M} (hy : y ≤ w775528.w220534 Λ A) :
    w775528.w639134 j s c y = w775528.w639134 j s c' y := by
  refine w919496.w015167 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (w919496.w678893 _ _))
  obtain ⟨i, 𝔟, fin, w305471⟩ := w376583 j y (half_pos hε)
  have w040689 : w919496.v560712 y (w775528.gen Λ (j + i) _ (fin.v467638 (w657597.w079396 A).1)) ≤ ε / 2 := by
    rw [w775528.w044243 _ fin (w657597.w079396 A).1, ← w082076, ← inf_eq_left.2 hy]
    exact (w919496.w899867 _ _ _).trans w305471
  have w994276 : ∀ c : w904492.v174840 M, w919496.v560712 (w775528.w639134 j s c y)
      (w775528.w639134 j s c (w775528.gen Λ (j + i) _ (fin.v467638 (w657597.w079396 A).1))) ≤ ε / 2 := fun c =>
    (w919496.w446086 (w775528.w639134 j s c).monotone (w775528.w907956 j s c) _ _).trans w040689
  have h₁ := w994276 c
  have h₂ := w994276 c'
  rw [w775528.w283177] at h₁ h₂
  rw [(h.smul (pow_ne_zero i Λ.q_pos.ne')).w262998 (w783438 _) fun _ => inf_le_right] at h₁
  rw [w919496.w640794] at h₂
  linarith [w919496.w654087 (w775528.w639134 j s c y) _ (w775528.w639134 j s c' y) |>.trans (add_le_add h₁ h₂)]

theorem w759430 {c : w904492.v174840 M} (hAB : A ⊓ B = ⊥) (hA : w560912.w911999 c.z c.z' A) (hB : w560912.w911999 c.z c.z' B)
    {x : w775528 Λ M} (hx : ∀ t, x.1 t = (x.1 t ⊓ A) ⊔ (x.1 t ⊓ B)) :
    w775528.w639134 j s c x ⊓ A = w775528.w639134 j s c (x ⊓ w775528.w220534 Λ A) := by
  have add : ∀ {S T : M.Sub Unit}, S ≤ A → T ≤ B → val (S ⊔ T) = val S + val T := fun {S T} hS hT => by
    rw [← w919496.w391512, le_bot_iff.1 ((inf_le_inf hS hT).trans hAB.le), w694147.val_bot, add_zero]
  have sum : val x = val (x ⊓ w775528.w220534 Λ A) + val (x ⊓ w775528.w220534 Λ B) := by
    refine tendsto_nhds_unique tendsto_const_nhds
      (((w775528.v691101 x (w775528.w220534 Λ A)).add (w775528.v691101 x (w775528.w220534 Λ B))).congr fun t => ?_)
    rw [← w775528.w415611 t x, hx t, add inf_le_right inf_le_right, ← hx t]
    rfl
  have le : ∀ {A : M.Sub Unit}, w560912.w911999 c.z c.z' A → w775528.w639134 j s c (x ⊓ w775528.w220534 Λ A) ≤ A := fun hA =>
    ((w775528.w639134 j s c).monotone inf_le_right).trans_eq (w105992 j s hA)
  have split : w775528.w639134 j s c (x ⊓ w775528.w220534 Λ A) ⊔ w775528.w639134 j s c (x ⊓ w775528.w220534 Λ B) = w775528.w639134 j s c x :=
    w919496.w088851
      (sup_le ((w775528.w639134 j s c).monotone inf_le_left) ((w775528.w639134 j s c).monotone inf_le_left))
      (by rw [add (le hA) (le hB), w775528.w907956, w775528.w907956, w775528.w907956, sum])
  rw [← split, sup_inf_assoc_of_le _ (le hA), le_bot_iff.1 ((inf_le_inf_right A (le hB)).trans_eq
    ((inf_comm _ _).trans hAB)), sup_bot_eq]

theorem w541098 {e c c' : w904492.v174840 M} (ξ : w628217 Λ M) (hξ : ∀ t, w560912.w746031 e.z e.z' (ξ.v892529 t))
    (hc : w560912.w746031 e.z e.z' c.z ∧ w560912.w746031 e.z e.z' c.z') (hc' : w560912.w746031 e.z e.z' c'.z ∧ w560912.w746031 e.z e.z' c'.z')
    {m : ℤ} (h : ∀ t, c.z.step t ⊓ w189907 e m = c'.z.step t ⊓ w189907 e m ∧
      c.z'.step t ⊓ w189907 e m = c'.z'.step t ⊓ w189907 e m) (t : ℝ) :
    (ξ.w467236 j s c).step t ⊓ w189907 e m = (ξ.w467236 j s c').step t ⊓ w189907 e m := by
  have k := c.w224517.w982359 e.w224517 hc.1 hc.2
  have k' := c'.w224517.w982359 e.w224517 hc'.1 hc'.2
  have H : v942538 (w189907 e m) c c' :=
    ⟨w547701 c.w224517 k.1 k.2 m, w547701 c'.w224517 k'.1 k'.2 m, fun t => (h t).1, fun t => (h t).2⟩
  have split : ∀ u, (ξ.step t).1 u = ((ξ.step t).1 u ⊓ w189907 e m) ⊔ ((ξ.step t).1 u ⊓ w433116 e m) := fun u =>
    w533903 (hξ u t) m
  exact (w759430 j s (w724922 e m) H.w990904 (w159207 c.w224517 k.1 k.2 m) split).trans
    ((H.w639134 j s inf_le_right).trans
      (w759430 j s (w724922 e m) H.w874710 (w159207 c'.w224517 k'.1 k'.2 m) split).symm)

theorem w277757 {e c c' : w904492.v174840 M} {cs : ℤ → w904492.v174840 M} {k : ℤ → ℤ} (hc : w352155 e c cs)
    (hc' : w352155 e c' fun m => w248739 (cs m) (k m)) (ξ : w628217 Λ M) (hξ : ∀ t, w560912.w746031 e.z e.z' (ξ.v892529 t))
    (hk : ∀ m, w560912.w746031 e.z e.z' (cs m).z ∧ w560912.w746031 e.z e.z' (cs m).z') : ξ.w467236 j s c' = ξ.w467236 j s c := by
  refine w560912.ext (funext fun t => w343562 (ξ.w869116 j s c' e.w224517 hξ hc'.w990904.1 hc'.w990904.2 t)
    (ξ.w869116 j s c e.w224517 hξ hc.w990904.1 hc.w990904.2 t) fun m _ => ?_)
  rw [w541098 j s ξ hξ hc'.w990904 (w005343 (hk m) _) (hc'.eq m),
    w541098 j s ξ hξ hc.w990904 (hk m) (hc.eq m), ξ.w535311 j s (cs m) _ (k m) rfl rfl]

end w357961.w080701

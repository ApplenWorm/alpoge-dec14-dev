module

public import P.M94378

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {σ : Type} [Fintype σ] {n : ℕ}

abbrev w035907 (i : ℕ) (E : σ → w131897 → ZMod (p ^ n)) : w131897 → σ → ZMod (p ^ i) := fun ω α => v040221 p i (E α ω)
abbrev w432545 (i : ℕ) (E : σ → w131897 → ZMod (p ^ n)) : w131897 → {a : σ × Fin n // i ≤ a.2} → ZMod p :=
  fun ω a => w117678 p a.1.2 (E a.1.1 ω)

structure w228368 (D : v873289 W) (E : σ → w131897 → ZMod (p ^ n)) (𝒦 : Set W.M.F) : Prop where
  flat : w062227 𝒦
  w173384 : ∀ {γ}, w485894 p γ → ∀ α, ∀ i < n, D.w173384 γ (w117678 p i ∘ E α) ∈ 𝒦
  w252960 : ∀ x ∈ 𝒦, w521195 x
  fix : ∀ x ∈ 𝒦, v050344 (fun ω α => E α ω) x
  w780036 : ∀ {Δ : Type} (Z : w131897 → Δ) (P : σ → ℕ → Prop),
    (∀ ω ω', Z ω = Z ω' ↔ ∀ α, ∀ i < n, P α i → w117678 p i (E α ω) = w117678 p i (E α ω')) → w851296 W Z ∈ 𝒦

namespace w228368
variable {D : v873289 W} {E : σ → w131897 → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : w228368 D E 𝒦)
include h
omit [Fintype σ] in
theorem v040221 (α : σ) {i : ℕ} (hi : i ≤ n) : w851296 W (v040221 p i ∘ E α) ∈ 𝒦 :=
  h.w780036 _ (fun β k => β = α ∧ k < i) fun _ _ => (w459080 hi _ _).trans
    ⟨fun e _ k _ hk => hk.1 ▸ e k hk.2, fun e k hk => e α k (hk.trans_le hi) ⟨rfl, hk⟩⟩
omit [Fintype σ] in
theorem low {i : ℕ} (hi : i ≤ n) : w851296 W (w035907 i E) ∈ 𝒦 :=
  h.w780036 _ (fun _ k => k < i) fun _ _ => funext_iff.trans (forall_congr' fun _ => (w459080 hi _ _).trans
    ⟨fun e k _ hk => e k hk, fun e k hk => e k (hk.trans_le hi) hk⟩)
omit [Fintype σ] in
theorem high (i : ℕ) : w851296 W (w432545 i E) ∈ 𝒦 :=
  h.w780036 _ (fun _ k => i ≤ k) fun _ _ => funext_iff.trans
    ⟨fun e α k hk hi => e ⟨(α, ⟨k, hk⟩), hi⟩, fun e a => e _ _ a.1.2.2 a.2⟩
omit [Fintype σ] in
theorem w596062 (α : σ) : w532075 W n (E α) ∈ 𝒦 := h.flat.w298875 fun _ hi => h.v040221 α (Finset.mem_range.1 hi).le
theorem w267720 : w075987 W n E ∈ 𝒦 := h.flat.w298875 fun α _ => h.w596062 α
omit [Fintype σ] in
theorem w901719 {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, w485894 p (γ i)) (α : σ) : w901719 D n γ (E α) ∈ 𝒦 :=
  h.flat.w298875 fun i hi => h.w173384 (hγ i) α i (Finset.mem_range.1 hi)
end w228368

variable [W.IsDense] [DecidableEq σ] {E L : σ → w131897 → ZMod (p ^ n)}
theorem w904035 (D : v873289 W) (hE : w369767 fun ω α => E α ω) : ∃ 𝒦, w228368 D E 𝒦 := by
  classical
  have hd := w775807 hE
  obtain ⟨𝒦, flat, w173384, mem, -⟩ := D.flat (E := fun a : σ × Fin n => w117678 p a.2 ∘ E a.1) hd
  refine ⟨𝒦, flat, fun hγ α i hi => w173384 _ (α, ⟨i, hi⟩) hγ, fun x hx => (mem x hx).1,
    fun x hx => (mem x hx).2.mono fun ω ω' e => funext fun a => congrArg (w117678 p a.2) (congrFun e a.1), fun Z P w512847 => ?_⟩
  rw [w845605 hd (Finset.univ.filter fun a => P a.1 a.2) fun ω ω' => (w512847 ω ω').trans
    ⟨fun e a ha => e _ _ a.2.2 (Finset.mem_filter.1 ha).2, fun e α i hi hP => e (α, ⟨i, hi⟩) (by simpa using hP)⟩]
  refine flat.w298875 fun a _ => ?_
  rw [← D.one _ ((w834876.1 hd).1 a)]
  exact w173384 _ a (w485894.const 1)

omit [W.IsDense] in
theorem w385507 (hE : w369767 fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : w369767 (w035907 i E) := by
  have := hE.comp (w904530 ((ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))).toAddMonoidHom.compLeft σ)
    (ZMod.castHom_surjective (pow_dvd_pow p hi)).comp_left)
  convert this using 1
  funext ω α
  exact w659106 hi _

theorem w637279 (hE : w369767 fun ω α => E α ω) : w075987 W n E = w381257 (Finset.range n) fun i => w851296 W (w035907 i E) := by
  obtain ⟨D⟩ := w480219 (W := W)
  obtain ⟨𝒦, h⟩ := w904035 D hE
  refine (h.flat.w132189 fun α _ i hi => h.v040221 α (Finset.mem_range.1 hi).le).trans (w660159 fun i hi => ?_)
  exact (w845605 (e := fun α => v040221 p i ∘ E α) (w385507 hE (Finset.mem_range.1 hi).le) Finset.univ
    fun _ _ => by simp [funext_iff]).symm

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem w933111.w606721 (h : w933111 E L) {i : ℕ} (hi : i ≤ n) : w851296 W (w035907 i L) = w851296 W (w035907 i E) :=
  w715882 (fun ω ω' e => funext ((h i hi ω ω').1 (congrFun e))) fun ω ω' e => funext ((h i hi ω ω').2 (congrFun e))

theorem w933111.w267720 (h : w933111 E L) (hE : w369767 fun ω α => E α ω) : w075987 W n L = w075987 W n E := by
  rw [w637279 hE, w637279 (h.w405995 hE)]
  exact w660159 fun i hi => h.w606721 (Finset.mem_range.1 hi).le

omit [W.IsDense] in
theorem w481628 (hE : w369767 fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : Indep (w035907 i E) (w432545 i E) :=
  w133732 (w775807 hE) (fun a => a.2 < i)
    (fun _ _ e => funext fun α => (w459080 hi _ _).2 fun k hk => e (α, ⟨k, hk.trans_le hi⟩) hk)
    fun _ _ e => funext fun a => e a.1 a.2.not_gt

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem w094692 {i : ℕ} (hi : i ≤ n) : w851296 W (v908891 (w035907 i E) (w432545 i E)) = w851296 W fun ω α => E α ω := by
  refine w715882 (fun ω ω' e => Prod.ext (funext fun α => congrArg (v040221 p i) (congrFun e α))
    (funext fun a => congrArg (w117678 p a.1.2) (congrFun e a.1.1))) fun ω ω' e => funext fun α => (w510632 n).1 ?_
  funext k
  rcases lt_or_ge k.1 i with hk | hk
  · exact (w459080 hi _ _).1 (congrFun (congrArg Prod.fst e) α) k hk
  · exact congrFun (congrArg Prod.snd e) ⟨(α, k), hk⟩

theorem w315823 {B : w036615} {x w972207 : W.M.F} (hxc : w521195 w972207 ∧ B.w662836 w972207) (hx : B.w662836 x) {ϱ : ℝ≥0}
    (h : x ⊞₂ w972207 = ϱ • B.top W) : w560912.w880964 x (w972207 ⊞₂ ϱ • B.v480196 W) ∧ w521195 (w972207 ⊞₂ ϱ • B.v480196 W) ∧
      B.w662836 (w972207 ⊞₂ ϱ • B.v480196 W) ∧
      ∀ u, B.w662836 u → ϱ * w530770 u (B.top W) ≤ w530770 u x + w530770 u w972207 → w560912.w746031 x (w972207 ⊞₂ ϱ • B.v480196 W) u := by
  have w224517 : ϱ • B.v480196 W ⊞₂ ϱ • B.top W = 0 := w586972 ((w661912 _ _).trans B.w224517) ϱ
  have par : ∀ u : W.M.F, B.w662836 u → w903466.w478944 (ϱ • B.v480196 W) (ϱ • B.top W) u := fun u hu =>
    (w903466.w478944.symm ((B.w224517.w584887 u).1 (w036615.w626181 hu))).v391426 ϱ
  have w066619 : w560912.w880964 x (w972207 ⊞₂ ϱ • B.v480196 W) := by
    rw [w560912.w880964, ← w903466.w478944.v084743 w224517 (par x hx) (par w972207 hxc.2), h, w661912]
    exact w224517
  refine ⟨w066619, (w524001 B.w224517 ⟨B.w252960.1, B.w208856.1.w590214⟩ ⟨B.w252960.2, B.w208856.2.w590214⟩ hxc.1
    (w036615.w626181 hxc.2) ϱ).2, (w607628 B).1.box _ hxc.2 _ ((w607628 B).1.smul _ _ B.w208856.2), fun u hu e => ?_⟩
  have h₁ := w828581 u x w972207
  have h₂ : w530770 u (ϱ • B.v480196 W) + w530770 u (ϱ • B.top W) = 0 := par u hu
  rw [h] at h₁
  rw [w066619.w584887, w903466.w478944.w828581 w224517 (par w972207 hxc.2) (par u hu)]
  rw [w659468 _ u (B.top W)] at h₁ h₂
  linarith

theorem w697326 (hE : w369767 fun ω α => E α ω) {B : w036615} (hB : B.Is fun ω α => E α ω) :
    ∃ w264715, w560912.w880964 (w075987 W n E) w264715 ∧ (w521195 (w075987 W n E) ∧ B.w662836 (w075987 W n E)) ∧
      (w521195 w264715 ∧ B.w662836 w264715) ∧ (∀ y, B.w932892 W y → w560912.w746031 (w075987 W n E) w264715 y) ∧
      ∀ i < n, ∀ y, v050344 (fun ω α => w117678 p i (E α ω)) y → w560912.w746031 (w075987 W n E) w264715 y := by
  obtain ⟨D⟩ := w480219 (W := W)
  obtain ⟨𝒦, h⟩ := w904035 D hE
  have le : ∀ i ∈ Finset.range n, i ≤ n := fun i hi => (Finset.mem_range.1 hi).le
  have on : ∀ x ∈ 𝒦, w521195 x ∧ B.w662836 x := fun x hx => ⟨h.w252960 x hx, (h.fix x hx).on hB.ge⟩
  have high : (w381257 (Finset.range n) fun i => w851296 W (w432545 i E)) ∈ 𝒦 := h.flat.w298875 fun i _ => h.high i
  have sum : w075987 W n E ⊞₂ (w381257 (Finset.range n) fun i => w851296 W (w432545 i E)) = (n : ℝ≥0) • B.top W := by
    rw [w637279 hE, ← h.flat.w761187 (fun i hi => h.low (le i hi)) fun i _ => h.high i,
      w660159 fun i hi => (w878789 (w481628 hE (le i hi))).1.symm.trans (w094692 (le i hi)),
      w975095, Finset.card_range, hB.top]
  obtain ⟨w224517, w252960, w937026, w990904⟩ := w315823 (on _ high) (on _ h.w267720).2 sum
  refine ⟨_, w224517, on _ h.w267720, ⟨w252960, w937026⟩, fun y hy => (w838467 w224517 (on _ h.w267720) ⟨w252960, w937026⟩ hy).1, fun i hi y hy => ?_⟩
  refine w990904 y ((hy.mono fun ω ω' e => funext fun α => congrArg _ (congrFun e α)).on hB.ge) ?_
  have w038678 : ∀ k ∈ Finset.range n, w530770 y (B.top W) = w530770 y (w851296 W (w035907 k E)) + w530770 y (w851296 W (w432545 k E)) := by
    intro k hk
    have ind := w481628 hE (le k hk)
    rw [hB.top, ← w094692 (le k hk)]
    rcases lt_or_ge i k with hik | hik
    · obtain ⟨e₁, e₂⟩ := w075432 ind (hy.mono fun ω ω' e => funext fun α =>
        (w459080 (le k hk) _ _).1 (congrFun e α) i hik)
      rw [e₁, e₂, add_zero]
    · obtain ⟨e₁, e₂⟩ := w075432 ind.symm (hy.mono fun ω ω' e => funext fun α => congrFun e ⟨(α, ⟨i, hi⟩), hik⟩)
      rw [e₂, zero_add, ← e₁]
      exact congrArg _ (w715882 (fun _ _ e => congrArg Prod.swap e) fun _ _ e => congrArg Prod.swap e)
  rw [w637279 hE]
  refine le_trans (le_of_eq ?_) (add_le_add (w667358 y _ _) (w667358 y _ _))
  rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl w038678]
  simp

end w357961.w080701

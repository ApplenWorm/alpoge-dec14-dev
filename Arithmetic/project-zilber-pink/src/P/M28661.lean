module

public import P.M98568

import P.M97326

import P.M98928

import P.M64917

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

noncomputable section

namespace w357961.w080701

open w903466 v767560

section Cone

variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X]

structure w848504 (𝒦 : Set X) : Prop where
  zero : (0 : X) ∈ 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦

def w502595 (u : ℕ → X) : ℕ → X
  | 0 => 0
  | i + 1 => w502595 u i ⊞₂ u i

def w114542 (u : ℕ → X) (N : ℕ) : X := (N : ℝ≥0)⁻¹ • w502595 u N

def w381257 {σ : Type} (s : Finset σ) (u : σ → X) : X := (s.toList.map u).foldr (· ⊞₂ ·) 0

def w199037 (u : ℕ → X) (N : ℕ) : X := w831868 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u

def w499190 (n n' : X) (α : ℝ) : X := α.toNNReal • n ⊞₂ (-α).toNNReal • n'

theorem w848504.w014900 {𝒦 : Set X} (h : w848504 𝒦) (hc : IsClosed 𝒦) : w248633 𝒦 :=
  ⟨hc, w903466.w051577 h.smul h.box, ⟨0, h.zero⟩⟩

theorem w848504.v911682 {𝒦 : Set X} (h : w848504 𝒦) : w848504 (closure 𝒦) where
  zero := subset_closure h.zero
  smul c x hx := map_mem_closure (w903466.v984805.comp (continuous_const.prodMk
    continuous_id)) hx fun y hy => h.smul c y hy
  box x hx y hy := map_mem_closure₂ (f := fun a b : X => w903466.box a b)
    (w903466.w327532.comp (continuous_fst.prodMk continuous_snd)) hx hy h.box

theorem w142346 (u : X) : w848504 {x | 0 ≤ w530770 u x} ∧ IsClosed {x | 0 ≤ w530770 u x} := by
  refine ⟨⟨by simp, fun c x hx => ?_, fun x hx y hy => ?_⟩, isClosed_le
    continuous_const (w903466.w491093.comp (continuous_const.prodMk continuous_id))⟩
  · simp only [Set.mem_ofPred_eq, w903466.w659468] at hx ⊢; exact mul_nonneg c.2 hx
  · simp only [Set.mem_ofPred_eq] at hx hy ⊢; linarith [w903466.w828581 u x y]

theorem w304560 {𝒦 : Set X} (h : w848504 𝒦) (hc : IsClosed 𝒦) (z : X) :
    proj 𝒦 z ∈ 𝒦 ∧ w530770 z (proj 𝒦 z) = w225675 (proj 𝒦 z) ^ 2 ∧ (∀ u ∈ 𝒦, w530770 z u ≤ w530770 (proj 𝒦 z) u) ∧
    (∀ u ∈ 𝒦, w530770 z u - w225675 u ^ 2 / 2 ≤ w225675 (proj 𝒦 z) ^ 2 / 2) ∧
    ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ w225675 (proj 𝒦 z) ^ 2 - (2 * w530770 z u - w225675 u ^ 2) := by
  obtain ⟨h₁, h₂⟩ := w903466.w303733 (w848504.w014900 h hc) h.smul z
  have hd : ∀ u ∈ 𝒦, dist u (v767560.proj 𝒦 z) ^ 2 ≤
      w903466.w225675 (v767560.proj 𝒦 z) ^ 2 - (2 * w903466.w530770 z u - w903466.w225675 u ^ 2) := fun u hu => by
    rw [w903466.v758105, w903466.w044525]; linarith [h₂ u hu]
  exact ⟨v767560.w441289 (w848504.w014900 h hc) z, h₁, h₂,
    fun u hu => by nlinarith [hd u hu, sq_nonneg (dist u (v767560.proj 𝒦 z))], hd⟩

private theorem w131718 (u u' : ℕ → X) {δ : ℝ} :
    ∀ N : ℕ, (∀ i < N, dist (u i) (u' i) ≤ δ) → dist (w502595 u N) (w502595 u' N) ≤ N * δ
  | 0, _ => by simp [show w502595 u 0 = 0 from rfl, show w502595 u' 0 = 0 from rfl]
  | N + 1, h => (w903466.w933315 (w502595 u N) (u N) (w502595 u' N) (u' N)).trans <| by
      push_cast
      linarith [w131718 u u' N fun i hi => h i (Nat.lt_succ_of_lt hi), h N N.lt_succ_self]

private theorem w188270 {σ : Type} (u u' : σ → X) : ∀ l : List σ,
    dist ((l.map u).foldr w903466.box 0) ((l.map u').foldr w903466.box 0) ≤
      (l.map fun i => dist (u i) (u' i)).sum
  | [] => by simp
  | i :: l => (w903466.w933315 _ _ _ _).trans (add_le_add le_rfl (w188270 u u' l))

private theorem w894829.w340780 {𝒦 : Set X} (hK : w848504 𝒦) (hc : IsClosed 𝒦)
    {z u : X} (hu : u ∈ 𝒦)
    (hle : ∀ v ∈ 𝒦, w530770 z v ≤ w530770 u v) (hn : w225675 u ^ 2 ≤ w530770 z u) : proj 𝒦 z = u := by
  obtain ⟨hp, h₁, h₂, -⟩ := w304560 hK hc z
  have hsq : dist (proj 𝒦 z) u ^ 2 ≤ 0 := by
    rw [w903466.v758105]; linarith [hle _ hp, h₂ u hu, w903466.w044525 (proj 𝒦 z) u]
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := proj 𝒦 z) (y := u)])

private theorem w894829.w172433 {𝒦 : Set X} (hK : w848504 𝒦) (hc : IsClosed 𝒦) (z : X) :
    w225675 z ^ 2 = w225675 (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [w903466.v758105]; linarith [(w304560 hK hc z).2.1]

theorem w394038 {𝒦 : Set X} (h : w848504 𝒦) (hc : IsClosed 𝒦) {z z' : X}
    (e : ∀ u ∈ 𝒦, w530770 z u = w530770 z' u) :
    proj 𝒦 z = proj 𝒦 z' := by
  obtain ⟨hp, h₁, h₂, -⟩ := w304560 h hc z'
  exact w894829.w340780 h hc hp (fun v w573381 => (e v w573381).trans_le (h₂ v w573381))
    (h₁.symm.trans (e _ hp).symm).le

open Finset in
theorem w270718 (u : ℕ → X) (N : ℕ) :
    (∀ z, (∑ i ∈ Finset.range (N + 1), w530770 (u i) z) / (N + 1) ≤ w530770 (w199037 u N) z) ∧
    (∑ i ∈ Finset.range (N + 1), dist (w199037 u N) (u i) ^ 2) / (N + 1) =
      (∑ i ∈ Finset.range (N + 1), w225675 (u i) ^ 2) / (N + 1) - w225675 (w199037 u N) ^ 2 ∧
    (∀ u' : ℕ → X, dist (w199037 u N) (w199037 u' N) ≤
        (∑ i ∈ Finset.range (N + 1), dist (u i) (u' i)) / (N + 1)) ∧
    ∀ 𝒦 : Set X, w248633 𝒦 → (∀ i ≤ N, u i ∈ 𝒦) → w199037 u N ∈ 𝒦 := by
  have h0 : ∀ i ∈ range (N + 1), (0 : ℝ) ≤ 1 / (N + 1) := fun _ _ => by positivity
  have h1 : ∑ _i ∈ range (N + 1), (1 / (N + 1 : ℝ)) = 1 := by simp; field_simp
  have hip := w142297 (range (N + 1)) _ u h0 h1
  refine ⟨fun z => ?_, ?_, fun u' => ?_, fun 𝒦 w209780 hu => v767560.w273300 _ _ u h0 h1 w209780
    fun i hi => hu i (Nat.lt_succ_iff.mp (mem_range.mp hi))⟩
  · simpa [← mul_sum, div_eq_inv_mul, w080701.w199037] using hip.1 z
  · unfold w080701.w199037
    set b := v767560.w831868 (range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u
    have hS : ∑ i ∈ range (N + 1), w530770 b (u i) = (N + 1) * w225675 b ^ 2 := by
      simp_rw [w044525 b]; rw [← mul_sum] at hip; rw [← hip.2]; field_simp
    simp_rw [v758105, sum_sub_distrib, sum_add_distrib, ← mul_sum, hS]
    simp; field_simp; ring
  · have := v767560.w822073 _ _ u h0 h1 u'
    simpa [← mul_sum, div_eq_inv_mul, w080701.w199037] using this

theorem w172238 (z : X) (u : ℕ → X) (N : ℕ) : ∑ i ∈ Finset.range N, w530770 z (u i) ≤ w530770 z
    (w502595 u N) := by
  convert w903466.w172238 z u N using 2
  induction N with
  | zero => rfl
  | succ n ih => simp only [w080701.w502595, w903466.w502595, ih]

theorem w667358 {σ : Type} (z : X) (s : Finset σ) (u : σ → X) : ∑ i ∈ s, w530770 z (u i) ≤ w530770 z
    (w381257 s u) := by
  suffices ∀ l : List X, (l.map (w530770 z)).sum ≤ w530770 z (l.foldr (· ⊞₂ ·) 0) by
    have h := this (s.toList.map u); rwa [List.map_map, Finset.sum_map_toList] at h
  intro l
  induction l with
  | nil => simp [w087532]
  | cons a l ih => simpa using by linarith [w828581 z a (l.foldr (· ⊞₂ ·) 0)]

theorem w178317 (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
    dist (w114542 u N) (w114542 u' N) ≤ δ := by
  rw [w114542, w114542, w357961.w903466.w889043]
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa using h0
  · simpa using (inv_mul_le_iff₀ (by exact_mod_cast hN)).2 (w131718 u u' N h)

theorem w848504.w381257 {𝒦 : Set X} (h : w848504 𝒦) {σ : Type} {s : Finset σ} {u : σ → X}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    w381257 s u ∈ 𝒦 :=
  w046331.w821314 h.zero h.box
    (by simpa only [List.forall_mem_map, Finset.mem_toList] using hu)

theorem w121177 {σ : Type} (s : Finset σ) (u u' : σ → X) :
    dist (w381257 s u) (w381257 s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  rw [← Finset.sum_map_toList]
  exact w188270 u u' s.toList

theorem w665105 {𝒦 : Set X} (h : w062227 𝒦) {σ : Type} [DecidableEq σ] {s : Finset σ}
    {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : w381257 (insert a s) u = u a ⊞₂ w381257 s u :=
  w046331.w092999 h (l' := (a :: s.toList).map u)
    (((Finset.cons_eq_insert a s ha) ▸ Finset.toList_cons ha).map u)
    (by simpa only [List.forall_mem_map, Finset.mem_toList] using hu)

theorem v224196 {w900721 w984073 w690982 : Set X} (h₀ : w848504 w900721) (c₀ : IsClosed w900721) (h₁ : w848504 w984073)
    (c₁ : IsClosed w984073)
    (h₂ : w848504 w690982) (c₂ : IsClosed w690982) (h : ∀ y ∈ w690982, proj w984073 y ∈ w900721) (u : X) :
    w225675 (proj w984073 u) ^ 2 + w225675 (proj w690982 u) ^ 2 ≤ w225675 u ^ 2 + w225675 (proj w900721 u) ^ 2 := by
  have : dist u (proj w900721 u) ^ 2 ≤ dist u (proj w984073 (proj w690982 u)) ^ 2 := by
    gcongr; exact w655158 (w848504.w014900 h₀ c₀) u (h _ (w441289 (w848504.w014900 h₂ c₂) u))
  linarith [w813468 (w848504.w014900 h₁ c₁) u (proj w690982 u), w894829.w172433 h₀ c₀ u,
    w894829.w172433 h₁ c₁ u, w894829.w172433 h₂ c₂ u]

end Cone

section G

variable {X : Type} [MulAction w328301 X] {Γ Δ Θ : Type}

def v050344 (Z : w131897 → Γ) (y : X) : Prop := ∀ g : w328301, w205776 g Z = Z → g • y = y

def w610132 (y : X) : Prop := ∀ g : w328301, g • y = y

def w964890 (I : Finset v642603) (y : X) : Prop :=
  ∀ (g : w328301) (I' : Finset v642603), Renaming g.1 I' → Disjoint I I' → g • y = y

def w036615.w662836 (B : w036615) (y : X) : Prop := w964890 B.I (B.g⁻¹ • y)

def w748083 (y : X) : Prop := ∃ I, w964890 I y

def w406324 (y : X) : Prop := ∃ I, v050344 (w886509 I) y

def Eqv [Fintype Γ] (x : (w131897 → Γ) → X) : Prop := ∀ (g : w328301)
    (E : w131897 → Γ), w369767 E → g • x E = x (w205776 g E)

open Classical in
def w963006 (E₀ : w131897 → Γ) (y : X) (E : w131897 → Γ) : X := if h : ∃ g : w328301, w205776 g E₀ = E then
    h.choose • y else y

theorem v050344.mono {Z : w131897 → Γ} {Z' : w131897 → Δ} {y : X} (h : v050344 Z y) (w512847 : w704569 Z Z') : v050344 Z' y :=
  fun g hg => h g (funext fun ω => w512847 _ _ (congrFun hg ω))

theorem v050344.smul {Z : w131897 → Γ} {y : X} (h : v050344 Z y) (g : w328301) : v050344 (w205776 g Z)
    (g • y) := fun k hh => by
  have hk := h (g⁻¹ * k * g) (funext fun ω => by
    have := congrFun hh (g.1 ω)
    simp only [w205776, Function.comp_apply, Equiv.symm_apply_apply] at this
    exact this)
  nth_rw 2 [← hk]
  simp [smul_smul, mul_assoc]

theorem w610132.v062926 {y : X} (h : w610132 y) (Z : w131897 → Γ) : v050344 Z y :=
  fun g _ => h g

theorem v050344.w982659 {Z : w131897 → Γ} {y : X} (h : v050344 Z y) (w512847 : Loc Z) : w406324 y :=
  w512847.imp fun _ hI => v050344.mono h fun _ _ h => hI fun n hn => congrFun h ⟨n, hn⟩

theorem v050344.w658189 {Z : w131897 → Γ} {y : X} (h : v050344 Z y) {I : Finset v642603}
    (w512847 : DependsOn Z (I : Set v642603)) :
    w964890 I y :=
  fun g _ hg hd => h g (Renaming.w238273 hg hd.symm w512847)

theorem v050344.on {Z : w131897 → Γ} {y : X} (h : v050344 Z y) {B : w036615} (w512847 : B.w901580 Z) : B.w662836 y := by
  refine v050344.w658189 (h.smul B.g⁻¹) ?_
  rw [w736670, w651897, w357961.v973332.w662836, Setoid.le_def]
  exact fun hab => w512847 (show w357961.w253013 B.I _ _ by simpa [Equiv.Perm.inv_def] using hab)

theorem w964890.mono {I J : Finset v642603} {y : X} (h : w964890 I y) (w513829 : I ⊆ J) : w964890 J y :=
  fun g I' hg hd => h g I' hg (Disjoint.mono_left w513829 hd)

theorem w964890.w800454 {I I₁ I₂ : Finset v642603} {y : X} (h : w964890 (I ∪ I₁) y) {g : w328301}
    (hg : w617952 g I₁ I₂)
    (hd : Disjoint I (I₁ ∪ I₂)) : w964890 (I ∪ I₂) (g • y) := by
  intro k I' hh hd'
  rw [Finset.disjoint_union_left] at hd'
  obtain ⟨I'', w792662, h₁, h₂⟩ := w046331.w497811 hg hh
  simpa [smul_smul, mul_assoc] using congrArg (g • ·) (h _ I'' w792662
    (Finset.disjoint_union_left.2 ⟨h₂ I hd hd'.1, (h₁ hd'.2.symm).symm⟩))

private theorem w741378 {I : Finset v642603} {a b : w131897} : v187697 I a b ↔ ∀ n, n ∉ I → a n = b n := by
  unfold v187697; rw [Setoid.ker_def, funext_iff]; simp

private theorem w947243 {I : Finset v642603} {a b : w131897} : w253013 I a b ↔ ∀ n ∈ I, a n = b n := by
  unfold w253013; rw [Setoid.ker_def, funext_iff]; simp

private theorem w826309 {Y Y' : v973332 v642603} {q : Equiv.Perm w131897}
    (h : Y.move q = Y') (a b : w131897) :
    Y a b ↔ Y' (q a) (q b) := by
  subst h; show _ ↔ Y (q.symm (q a)) (q.symm (q b)); simp

private theorem w189136 (A I : Finset v642603) : v187697 (A \ I) = w253013 I ⊓ v187697 A :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, w947243, w741378, Finset.mem_sdiff]; grind

private theorem w068260 {g : Equiv.Perm w131897} {I' : Finset v642603} (hg : Renaming g I')
    {u v : w131897} (h : w253013 I' (g u) (g v)) : w253013 I' u v := by
  let w : w131897 := fun n => if n ∈ I' then u n else v n
  have hw := w947243.1 (hg.2 u w (w947243.2 fun n hn => by simp [w, hn]))
  have := w947243.1 h; have := w741378.1 (hg.1 w); have := w741378.1 (hg.1 v)
  have hwv : w = v := g.injective (funext fun n => by grind)
  exact w947243.2 fun n hn => by simpa [w, hn] using congrFun hwv n

private theorem w394087 {g : Equiv.Perm w131897} {I I' : Finset v642603}
    (hg : Renaming g I') (hd : Disjoint I I') (u v : w131897) : v187697 I u v ↔ v187697 I (g u) (g v) := by
  have := w741378.1 (hg.1 u); have := w741378.1 (hg.1 v); have hd' := Finset.disjoint_right.1 hd
  simp only [w741378]; refine ⟨fun h => ?_, fun h => ?_⟩
  · have := w947243.1 (hg.2 u v (w947243.2 fun n hn => h n (hd' hn))); grind
  · have := w947243.1 (w068260 hg (w947243.2 fun n hn => h n (hd' hn))); grind

private theorem w564245 {g : w328301} {I I' : Finset v642603} (hg : Renaming (↑g) I')
    (hd : Disjoint I I') : v973332.move (↑g) (v187697 I) = v187697 I :=
  Setoid.ext fun ω ω' => (w394087 hg hd _ _).trans <| by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem w362018 {k : Equiv.Perm w131897} {J I : Finset v642603} (hk : Renaming k J)
    (hfix : ∀ a, w253013 I (k a) a) (hoff : ∀ a b, v187697 I a b → v187697 I (k a) (k b)) :
    Renaming k (J \ I) := by
  refine ⟨fun a => by rw [w189136]; exact ⟨hfix a, hk.1 a⟩,
    fun a b hab => w947243.2 fun n hn => ?_⟩
  let c : w131897 := fun m => if m ∈ I then b m else a m
  refine (w741378.1 (hoff a c (w741378.2 fun m hm => by simp [c, hm])) n
    (Finset.mem_sdiff.1 hn).2).trans (w947243.1 (hk.2 c b (w947243.2 fun m hm => ?_)) n
    (Finset.mem_sdiff.1 hn).1)
  by_cases w438260 : m ∈ I
  · simp [c, w438260]
  · simpa [c, w438260] using w947243.1 hab m (Finset.mem_sdiff.2 ⟨hm, w438260⟩)

private theorem w524710 {I I' : Finset v642603} {z : X} (hz : w964890 I z) {q : w328301}
    (w365556 : (w253013 I).move (q : Equiv.Perm w131897) = w253013 I')
    (hoff : (v187697 I).move (q : Equiv.Perm w131897) = v187697 I') : w964890 I' (q • z) := by
  intro h J hh hd
  set k : w328301 := q⁻¹ * h * q
  have w912812 : ∀ a, (q : Equiv.Perm w131897) ((k : Equiv.Perm w131897) a) =
      (h : Equiv.Perm w131897) ((q : Equiv.Perm w131897) a) := fun a => by simp [k]
  have hm := w564245 hh hd
  obtain ⟨J₀, hJ₀⟩ := (k.2 : w663204 (k : Equiv.Perm w131897))
  have hk := w362018 (I := I) hJ₀ (fun a => (w826309 w365556 _ _).2 (by
      rw [w912812, w947243]; exact fun m hm => w741378.1 (hh.1 _) m (Finset.disjoint_left.1 hd hm)))
    fun a b hab => by
      rw [w826309 hoff, w912812, w912812, ← w826309 hm]
      exact (w826309 hoff a b).1 hab
  exact inv_smul_eq_iff.1 (by simpa [k, mul_smul] using hz k _ hk Finset.disjoint_sdiff)

theorem w964890.renaming {I : Finset v642603} {y : X} (h : w964890 I y) {g : w328301}
    (hg : Renaming g.1 I) :
    w964890 I (g • y) :=
  w524710 h hg.w901088.1 hg.w901088.2

theorem w036615.w662836.w590214 {B : w036615} {y : X} (h : B.w662836 y) : w748083 y := by
  obtain ⟨J, w513829⟩ := (B.g.2 : w663204 (B.g : Equiv.Perm w131897))
  exact ⟨B.I ∪ J, smul_inv_smul B.g y ▸ w964890.renaming (y := B.g⁻¹ • y)
    (fun g I' hg hd => h g I' hg (Disjoint.mono_left Finset.subset_union_left hd))
    (w513829.mono Finset.subset_union_right)⟩

theorem v050344.w590214 {Z : w131897 → Γ} {y : X} (h : v050344 Z y) (w512847 : Loc Z) : w748083 y :=
  ⟨_, v050344.w658189 h w512847.choose_spec⟩

private theorem w534462 {B B' : w036615} (w573381 : B.v910903 = B'.v910903) (hc : B.w511153 = B'.w511153) {y : X}
    (hy : B.w662836 y) : B'.w662836 y := by
  have e : ∀ Y Y' : v973332 v642603, Y.move (B.g : Equiv.Perm w131897) = Y'.move (B'.g : Equiv.Perm w131897) →
      Y.move ((B'.g⁻¹ * B.g : w328301) : Equiv.Perm w131897) = Y' := fun Y Y' h => by
    rw [Subgroup.coe_mul, v973332.move_mul, h, ← v973332.move_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
  simpa [w036615.w662836, mul_smul] using w524710 hy (e _ _ w573381) (e _ _ hc)

theorem w036615.w381547 {B B' : w036615} (h : B.v910903 = B'.v910903) (h' : B.w511153 = B'.w511153)
    (y : X) : B.w662836 y ↔ B'.w662836 y :=
  ⟨w534462 h h', w534462 h.symm h'.symm⟩

theorem Eqv.v062926 [Fintype Γ] {x : (w131897 → Γ) → X} (h : Eqv x) {E : w131897 → Γ}
    (hE : w369767 E) : v050344 E (x E) :=
  fun g hg => (h g E hE).trans (by rw [hg])

theorem Eqv.comp [Fintype Γ] [Fintype Δ] {x : (w131897 → Δ) → X} (h : Eqv x) {f : Γ → Δ}
    (hf : v527728 f) :
    Eqv fun E : w131897 → Γ => x (f ∘ E) :=
  fun g E hE => h g (f ∘ E) (w369767.comp hE hf)

theorem w470654 {E₀ : w131897 → Γ} {y : X} (h : v050344 E₀ y) (g : w328301) : w963006 E₀ y
    (w205776 g E₀) = g • y := by
  have hex : ∃ g', w205776 g' E₀ = w205776 g E₀ := ⟨g, rfl⟩
  simp only [w963006, hex, dite_true]
  have hfix : w205776 (g⁻¹ * hex.choose) E₀ = E₀ := (congrArg (w205776 g⁻¹) hex.choose_spec).trans
    (show w205776 (g⁻¹ * g) E₀ = E₀ by rw [inv_mul_cancel]; rfl)
  calc hex.choose • y = g • (g⁻¹ * hex.choose) • y := by rw [smul_smul, mul_inv_cancel_left]
    _ = g • y := by rw [h _ hfix]

theorem w621449 [Fintype Γ] {E₀ : w131897 → Γ} {y : X} (h₀ : w369767 E₀) (h : v050344 E₀ y) :
    Eqv (w963006 E₀ y) ∧ w963006 E₀ y E₀ = y := by
  refine ⟨fun g E hE => ?_, (w470654 h 1).trans (one_smul _ _)⟩
  obtain ⟨g', rfl⟩ := conj' h₀.1 hE.1
    (w063112.w664926 h₀ hE)
  rw [w470654 h, show w205776 g (w205776 g' E₀) = w205776 (g * g') E₀ from rfl, w470654 h,
    mul_smul]

variable [MetricSpace X] [w903466 X] [v767560 X]

def w831599 (Z : w131897 → Γ) (u : X) : X := proj {y | v050344 Z y} u

def w962033 (u : X) : X := proj {y | w610132 y} u

def w497544 (I : Finset v642603) (u : X) : X := proj {y | w964890 I y} u

def w521195 (x : X) : Prop := ∀ p : X, w610132 p → w530770 x p ≤ 0

variable [IsIsometricSMul w328301 X] [SMulCommClass w328301 ℝ≥0 X]

theorem w834850 (g : w328301) : g • (0 : X) = 0 := by
  rw [← w903466.zero_smul' (0 : X), smul_comm, w903466.zero_smul', w903466.zero_smul']

theorem w497732 (g : w328301) (x y : X) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  simp only [box, mid]
  rw [smul_comm, w773943 g x y ⟨by norm_num, by norm_num⟩]

theorem w446982 (g : w328301) (x y : X) : w530770 (g • x) (g • y) = w530770 x y := by
  simp only [w530770, w225675]
  conv_lhs => rw [← w834850 (X := X) g]
  simp only [_root_.dist_smul]

theorem w093033 (g : w328301) {σ : Type} (s : Finset σ)
    (u : σ → X) : g • w381257 s u = w381257 s fun i => g • u i := by
  change g • (s.toList.map u).foldr (· ⊞₂ ·) 0 = (s.toList.map fun i => g • u i).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact w834850 g
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, w497732, ih]

theorem w942978 (g : w328301) {𝒦 : Set X} (h : w248633 𝒦) (u : X) : g • proj 𝒦 u = proj
    ((g • ·) '' 𝒦) (g • u) := by
  exact v767560.w179507 (isometry_smul X g) h u

private theorem w863466 (g : w328301) (x y : X) : g • v767560.mid x y = v767560.mid
    (g • x) (g • y) := by
  have hm := v767560.w283495 (g • x) (g • y) (g • v767560.mid x y)
  have hx := v767560.w283495 x y x
  have hy := v767560.w283495 x y y
  simp only [_root_.dist_smul, dist_self] at hm hx hy
  rw [dist_comm x, dist_comm y, dist_comm y x] at *
  exact dist_le_zero.mp (by
    nlinarith [@dist_nonneg X _ (g • v767560.mid x y) (v767560.mid (g • x) (g • y))])

private theorem w838728 (g : w328301) (Z : w131897 → Γ) :
    (g • · : X → X) '' {y | v050344 Z y} = {y | v050344 (w205776 g Z) y} := by
  refine Set.ext fun y => ⟨?_, fun hy => ⟨g⁻¹ • y, ?_, smul_inv_smul g y⟩⟩
  · rintro ⟨x, hx, rfl⟩; exact v050344.smul hx g
  · have h := v050344.smul hy g⁻¹
    rwa [show w205776 g⁻¹ (w205776 g Z) = Z from funext fun i => by simp [w205776, Equiv.Perm.inv_def]] at h

theorem w822078 (S : Set w328301) : w848504 {y : X | ∀ g ∈ S, g • y = y} ∧ IsClosed
    {y : X | ∀ g ∈ S, g • y = y} := by
  refine ⟨⟨fun g _ => ?_, fun c x hx g hg => ?_, fun x hx y hy g hg => ?_⟩, ?_⟩
  · rw [← w903466.zero_smul' (0 : X), smul_comm, w903466.zero_smul', w903466.zero_smul']
  · rw [smul_comm, hx g hg]
  · rw [w903466.box, smul_comm, w863466, hx g hg, hy g hg]
  · simp only [Set.ofPred_forall]
    exact isClosed_biInter fun g _ => isClosed_eq (isometry_smul X g).continuous continuous_id

theorem w140289 (Z : w131897 → Γ) : w848504 {y : X | v050344 Z y} ∧ IsClosed {y : X | v050344 Z y} :=
  w822078 fun g => w205776 g Z = Z

theorem w070370 : w848504 {y : X | w610132 y} ∧ IsClosed {y : X | w610132 y} := by
  simpa only [w610132, Set.mem_univ, forall_const] using w822078 (X := X) Set.univ

theorem w070183 (I : Finset v642603) : w848504 {y : X | w964890 I y} ∧ IsClosed
    {y : X | w964890 I y} := by
  simpa only [w964890, Set.mem_ofPred_eq, forall_exists_index, and_imp] using
    w822078 (X := X) {g | ∃ I', Renaming g.1 I' ∧ Disjoint I I'}

theorem w607628 (B : w036615) : w848504 {y : X | B.w662836 y} ∧ IsClosed {y : X | B.w662836 y} := by
  obtain ⟨hc, w005232⟩ := w070183 (X := X) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩, w005232.preimage (continuous_const_smul B.g⁻¹)⟩
  · exact (congrArg (w964890 B.I) (w834850 B.g⁻¹)).mpr hc.zero
  · exact (congrArg (w964890 B.I) (smul_comm B.g⁻¹ c x)).mpr (hc.smul c _ hx)
  · exact (congrArg (w964890 B.I) (w497732 B.g⁻¹ x y)).mpr (hc.box _ hx _ hy)

theorem w622988 (g : w328301) (Z : w131897 → Γ) (u : X) : g • w831599 Z u = w831599 (w205776 g Z) (g • u) := by
  have hS : w848504 {y : X | v050344 Z y} ∧ IsClosed {y : X | v050344 Z y} :=
    w822078 {h | w205776 h Z = Z}
  have h := v767560.w179507 (isometry_smul X g) (w848504.w014900 hS.1 hS.2) u
  rwa [w838728] at h

theorem w406459 (g : w328301) (u : X) : w962033 (g • u) = w962033 u ∧ g • w962033 u = w962033 u := by
  obtain ⟨hc, w005232⟩ := w070370 (X := X)
  have hfix : g • w962033 u = w962033 u := (w304560 hc w005232 u).1 g
  have w102701 : (fun x : X => g • x) '' {y | w610132 y} = {y | w610132 y} :=
    Set.ext fun y => ⟨by rintro ⟨x, hx, rfl⟩; exact show w610132 (g • x) by rw [hx g]; exact hx,
      fun hy => ⟨y, hy, hy g⟩⟩
  have hg := w942978 g (w848504.w014900 hc w005232) u
  rw [w102701] at hg
  exact ⟨hg.symm.trans hfix, hfix⟩

theorem w542026 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : w704569 Z Z') (h' : w704569 Z' Z)
    (u : X) : w831599 Z u = w831599 Z' u := by
  unfold w831599
  congr 1
  exact Set.ext fun _ => ⟨fun hy => v050344.mono hy h, fun hy => v050344.mono hy h'⟩

theorem w487753 (c : Γ) (u : X) : w831599 (fun _ => c) u = w962033 u := by
  unfold w831599 w962033
  congr 1
  exact Set.ext fun _ => ⟨fun hy g => hy g rfl, fun hy g _ => hy g⟩

theorem w999140 (x : X) : w521195 x ↔ w962033 x = 0 := by
  obtain ⟨hc, w005232⟩ := w070370 (X := X)
  obtain ⟨hmem, w547274, hle, -⟩ := w304560 hc w005232 x
  refine ⟨fun hx => ?_, fun h0 p hp => (hle p hp).trans_eq (by
    rw [show proj {y : X | w610132 y} x = 0 from h0, w468558])⟩
  have hsq : w225675 (w962033 x) ^ 2 = 0 := le_antisymm (w547274 ▸ hx _ hmem) (sq_nonneg _)
  exact w196176.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)

theorem w521195.g {x : X} (h : w521195 x) (g : w328301) : w521195 (g • x) := fun p hp =>
  (congrArg (w530770 (g • x)) (hp g)).symm.trans (w446982 g x p) ▸ h p hp

theorem w521195.smul {x : X} (h : w521195 x) (c : ℝ≥0) : w521195 (c • x) := fun p hp => by
  rw [w126598]
  exact mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg (h p hp)

theorem w622094 : IsClosed {x : X | w521195 x} := by
  have w181343 : {x : X | w521195 x} = ⋂ p ∈ {p : X | w610132 p}, {x | w530770 x p ≤ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rfl
  rw [w181343]
  exact isClosed_biInter fun p _ => isClosed_le (by unfold w903466.w530770 w903466.w225675; fun_prop)
    continuous_const

structure w986132 (I I₁ : Finset v642603) (σ : ℕ → w328301) (J : ℕ → Finset v642603) : Prop where
  w306285 : Disjoint I I₁
  w800454 : ∀ i, w617952 (σ i) I₁ (J i)
  w215328 : ∀ i, Disjoint (J i) (I ∪ I₁)
  w821279 : Pairwise fun i i' => Disjoint (J i) (J i')

theorem w235487 {I I₁ : Finset v642603} (h : Disjoint I I₁) (I₀ : Finset v642603) :
    ∃ σ J, w986132 I I₁ σ J ∧ ∀ i, Disjoint (J i) I₀ := by
  obtain ⟨σ, J, hex, w513829, w683248⟩ := w046331.w137082 I₁ (I ∪ I₀)
  exact ⟨σ, J, ⟨h, hex, fun i => (w513829 i).mono_right (Finset.union_subset
    (Finset.subset_union_left.trans Finset.subset_union_right) Finset.subset_union_left), w683248⟩,
    fun i => (w513829 i).mono_right (Finset.subset_union_right.trans Finset.subset_union_right)⟩

private def w604761 (Z : w131897 → Γ) (I : Finset v642603) : Subgroup w328301 where
  carrier := {g | w205776 g Z = Z ∧ ∃ I', w357961.Renaming (g : Equiv.Perm w131897) I' ∧ Disjoint I' I}
  mul_mem' := fun ⟨hg, I₁, hr₁, hd₁⟩ ⟨hh, I₂, hr₂, hd₂⟩ =>
    ⟨show w205776 _ (w205776 _ Z) = Z by rw [hh, hg], I₁ ∪ I₂,
      Renaming.mul (hr₁.mono Finset.subset_union_left) (hr₂.mono Finset.subset_union_right),
      Finset.disjoint_union_left.2 ⟨hd₁, hd₂⟩⟩
  one_mem' := ⟨rfl, ∅, Renaming.v122109 ∅, Finset.disjoint_empty_left I⟩
  inv_mem' := fun {g} ⟨hg, I', hr, hd⟩ =>
    ⟨by simpa [hg] using w046331.w455801 g Z, I', by simpa using hr.v308409, hd⟩

private theorem w642648 (S : Set w328301) : w248633 {y : X | ∀ g ∈ S, g • y = y} :=
  w848504.w014900 (w822078 S).1 (w822078 S).2

private theorem w209135 (H : Subgroup w328301) {C : Set X} (hC : w248633 C) {u : X}
    (hu : ∀ h ∈ H, h • u ∈ C) : proj {y : X | ∀ g ∈ H, g • y = y} u ∈ C := by
  set C₀ := ⋂ h : H, {x : X | (h : w328301)⁻¹ • x ∈ C}
  have hmem : ∀ {x}, x ∈ C₀ ↔ ∀ h ∈ H, h⁻¹ • x ∈ C := by simp [C₀]
  have w407711 : u ∈ C₀ := hmem.2 fun h hh => hu _ (H.inv_mem hh)
  have hC₀ : w248633 C₀ := by
    refine w248633.v189769 (fun h => ⟨hC.closed.preimage (continuous_const_smul _), fun x hx y
        hy t ht => ?_,
      ⟨(h : w328301) • u, by simpa using hu 1 H.one_mem⟩⟩) ⟨u, w407711⟩
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    convert hC.convex _ hx _ hy t ht using 1
    exact w773943 _ x y ht
  set y := proj {y : X | ∀ g ∈ H, g • y = y} u
  have w726112 : ∀ g ∈ H, g • y = y := w441289 (w642648 H) u
  have hy' : ∀ g ∈ H, g • proj C₀ y = proj C₀ y := fun g hg => by
    refine w024543 hC₀ (hmem.2 fun h hh => ?_) (le_of_eq ?_)
    · rw [smul_smul]
      simpa [mul_inv_rev] using hmem.1 (w441289 hC₀ y) (g⁻¹ * h) (H.mul_mem (H.inv_mem hg) hh)
    rw [← _root_.dist_smul g y (proj C₀ y), w726112 g hg]
  have hle : dist u (proj C₀ y) ≤ dist u y := by
    simpa [w999090 hC₀ w407711] using (w576907 hC₀).dist_le_mul u y
  have hy₀ : y ∈ C₀ := (show proj C₀ y = y from w024543 (w642648 H) hy' hle) ▸
      w441289 hC₀ y
  simpa using hmem.1 hy₀ 1 H.one_mem

private theorem w469420 (Z : w131897 → Γ) (H : Subgroup w328301) {F : Set X}
    (hF : ∀ y, y ∈ F ↔ ∀ g ∈ H, g • y = y) (hH : ∀ g ∈ H, w205776 g Z = Z) {K : Finset v642603 → Set X}
    (hK : ∀ A, w248633 (K A)) (hmono : Monotone K) (u : X) (hu : ∀ h ∈ H, ∃ A, h • u ∈ K A)
    (hk : ∀ k : w328301, w205776 k Z = Z → ∀ A, ∀ z ∈ K A, ∀ y : X, (∀ g ∈ H, g • y = y) →
      dist (k • y) y ≤ 4 * dist y z) :
    proj F u = w831599 Z u := by
  obtain rfl : F = {y | ∀ g ∈ (H : Set w328301), g • y = y} := Set.ext hF
  set F := {y : X | ∀ g ∈ (H : Set w328301), g • y = y}
  obtain ⟨w005232, -⟩ := w240175 hK hmono u
  have hy : proj F u ∈ _ := w209135 H w005232 fun h hh => subset_closure
      (Set.mem_iUnion.2 (hu h hh))
  refine (w260704 (w642648 {g | w205776 g Z = Z}) (w642648 H)
      (fun _ hy g hg => hy g (hH g hg))
    fun k w759933 => dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)).symm
  obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.1 hy (ε / 4) (by positivity)
  obtain ⟨A, hz⟩ := Set.mem_iUnion.1 hz
  linarith [hk k w759933 A z hz (proj F u) (w441289 (w642648 H) u)]

private theorem w498375 (Z : w131897 → Γ) {W : w131897 → Δ} {I B : Finset v642603}
    (hW : DependsOn W (I : Set v642603)) (hIB : I ⊆ B) : w704569 (v908891 Z W) (v908891 Z (w886509 B)) :=
  fun _ _ h => Prod.ext (Prod.ext_iff.1 h).1
    (hW fun n hn => congrFun (Prod.ext_iff.1 h).2 ⟨n, hIB hn⟩)

theorem w149863 {I I₁ : Finset v642603} (hd : Disjoint I I₁) {Z : w131897 → Γ} {Z₁ : w131897 → Δ}
    (w512847 : DependsOn Z (I : Set v642603)) (w641926 : DependsOn Z₁ (I₁ : Set v642603)) {u : X}
             (hu : v050344 (v908891 Z Z₁) u) :
    w497544 I u = w831599 Z u := by
  have w260019 := hd
  refine w469420 Z (w604761 Z I)
    (by exact fun y => ⟨fun h g ⟨_, I', hr, hd⟩ => h g I' hr hd.symm,
    fun h g I' hr hd => h g ⟨Renaming.w238273 hr hd.symm w512847, I', hr, hd.symm⟩⟩)
    (fun g hg => hg.1) (K := fun A => {z | v050344 (v908891 Z (w886509 (A \ I))) z})
        (fun A => w642648 {g | w205776 g (v908891 Z (w886509 (A \ I))) = _})
    (fun A A' hA z hz => v050344.mono hz (w498375 Z
      (w063112.w866709 _) (Finset.sdiff_subset_sdiff hA le_rfl))) u
    (fun h ⟨w945647, I', hr, hd⟩ => ⟨I₁ ∪ I', ?_⟩) fun k hk A z hz y hy => ?_
  · have hfix := v050344.smul hu h
    rw [w046331.w570000, w945647] at hfix
    show v050344 _ _
    rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_union_left.2 ⟨w260019.symm, hd⟩)]
    exact v050344.mono hfix (w498375 Z (w063112.w482408
      (hr.mono Finset.subset_union_right) (w641926.mono (by simp))) le_rfl)
  obtain ⟨J, w513829⟩ := k.2
  obtain ⟨π, A', hA', hex⟩ := w070184 (A \ I) (I ∪ J)
  have w916011 := (w617952.renaming hex).1
  have w315615 : Disjoint (A \ I ∪ A') I := Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint,
    hA'.mono_right (Finset.subset_union_left.trans Finset.subset_union_right)⟩
  have w451939 := Renaming.w238273 w916011 w315615 w512847
  have w578199 : DependsOn (w205776 π (w886509 (A \ I))) (A' : Set v642603) := by
    simpa using w617952.v006956 hex (J := ∅) (by simp)
      (by simpa using w063112.w866709 (A \ I))
  have w881811 : k • π • z = π • z := by
    have hfz := v050344.smul hz π
    rw [w046331.w570000, w451939] at hfz
    refine hfz k ?_
    rw [w046331.w570000, hk, Renaming.w238273 w513829
      (hA'.mono_right (Finset.subset_union_right.trans Finset.subset_union_right)).symm w578199]
  calc dist (k • y) y ≤ dist (k • y) (k • π • z) + dist (k • π • z) y := dist_triangle _ _ _
    _ = 2 * dist (π • y) (π • z) := by
      rw [hy π ⟨w451939, _, w916011, w315615⟩, _root_.dist_smul, w881811, dist_comm (π • z)]; ring
    _ ≤ 4 * dist y z := by rw [_root_.dist_smul]; linarith [dist_nonneg (x := y) (y := z)]

theorem w222082 {I₁ : Finset v642603} {u : X} (hu : w964890 I₁ u) : w497544 ∅ u = w962033 u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun h g => h g _ g.2.choose_spec
    (Finset.disjoint_empty_left _), fun h g _ _ _ => h g⟩)

theorem w067924 {Z : w131897 → Γ} {Z' : w131897 → Δ} {E : w131897 → Θ} (h : w917932 Z Z' E) (hE : w704569 E Z) {u : X}
    (hu : v050344 Z' u) : w831599 Z u = w831599 E u := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨g, I₁, w260019, w455624, w990265⟩ := w917932.w855205 h hE hI
  have hT := w063112.w866709 I₁
  have w562297 : v050344 (v908891 E (w886509 I₁)) (g • u) := v050344.mono (v050344.smul hu g) w990265
  refine MulAction.injective g ?_
  show g • w831599 Z u = g • w831599 E u
  rw [w622988, w622988, w455624, w046331.w948667 hE w455624,
    ← w149863 w260019 hI hT (v050344.mono w562297 fun ω ω' h => Prod.ext (hE ω ω' (Prod.ext_iff.1 h).1)
      (Prod.ext_iff.1 h).2), w149863 w260019 (w063112.w366782 hI hE) hT w562297]

theorem w821894 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {u : X}
    (hu : v050344 Z' u) : w831599 Z u = w962033 u := by
  rw [w067924 (w046331.w010826 h) (fun _ _ _ => rfl) hu]
  exact congrArg (proj · u) (Set.ext fun _ => ⟨fun h g => h g rfl, fun h g _ => h g⟩)

private theorem w422344 (I : Finset v642603) : w248633 {y : X | w964890 I y} :=
  w848504.w014900 (w070183 I).1 (w070183 I).2

theorem w699592 {I I₀ : Finset v642603} (hd : Disjoint I I₀) {Z : w131897 → Γ}
    (w512847 : DependsOn Z (I : Set v642603)) {u : X}
    (hu : w964890 I u) :
    proj {y : X | ∀ (g : w328301) (I' : Finset v642603), w205776 g Z = Z → Renaming g.1 I' → Disjoint I' I₀ →
        g • y = y} u =
      w831599 Z u := by
  have hQ : w046331.w444861 (fun g _ => w205776 g Z = Z) I := fun σ g S _ _ hσ hS _ hg => by
    have h1 := Renaming.w238273 hσ hS.symm w512847
    have h2 : w205776 σ⁻¹ Z = Z := by simpa [h1] using w046331.w455801 σ Z
    show w205776 σ⁻¹ (w205776 g (w205776 σ Z)) = Z
    rw [h1, hg, h2]
  refine (w046331.w458144 w834850 hQ hu hd.symm).trans
    (congrArg (proj · u) (Set.ext fun y => ⟨fun h g hg => ?_, fun h g _ hg _ _ => h g hg⟩))
  obtain ⟨J, w513829⟩ := g.2
  exact h g J hg w513829 (Finset.disjoint_empty_right J)

theorem w390182 {I : Finset v642603} {Z : w131897 → Γ} (w512847 : DependsOn Z (I : Set v642603)) (u : X) :
    w964890 I (w831599 Z u) := fun g _ hr hd =>
  w441289 (w642648 {g | w205776 g Z = Z}) u g (Renaming.w238273 hr hd.symm w512847)

private theorem w449330 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (u : ℕ → X) (n : ℕ) :
    w114542 u (n + 1) = v767560.w901257 u n := by
  have h : ∀ n, w080701.w502595 u n = w903466.w502595 u n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => show w903466.box _ _ = w903466.box _ _; rw [ih]
  rw [w903466.w629692, w114542, h]
  push_cast
  rfl

private theorem w904829 {σ : w328301} {I B : Finset v642603} (hσ : Renaming (↑σ) B) (hB : Disjoint I B)
    (u : X) : w497544 I (σ • u) = w497544 I u := by
  have hL := w422344 (X := X) I
  have hK : (σ • ·) '' {y : X | w964890 I y} = {y | w964890 I y} := Set.ext fun y =>
    ⟨fun ⟨z, hz, e⟩ => by subst e; show σ • z ∈ _; rw [hz σ B hσ hB]; exact hz,
      fun hy => ⟨y, hy, hy σ B hσ hB⟩⟩
  rw [w497544, ← hK, ← w942978 σ hL]
  exact v767560.w441289 hL u σ B hσ hB

private theorem w243739 {I A F : Finset v642603} (hF : Disjoint F (I ∪ A)) {v : X}
    (w573381 : w964890 (I ∪ F) v) : v767560.proj {y : X | w964890 (I ∪ A) y} v = w497544 I v := by
  have e : ∀ J, {y : X | w964890 (I ∪ J) y} = w046331.w673174 X (fun _ I' => Disjoint I I') J :=
    fun J => Set.ext fun y => ⟨fun h g I' hI hr w513829 => h g I' hr
        (Finset.disjoint_union_left.2 ⟨hI, w513829.symm⟩),
      fun h g I' hr hd => h g I' (Finset.disjoint_union_left.1 hd).1 hr
          (Finset.disjoint_union_left.1 hd).2.symm⟩
  have w513829 : Disjoint (A \ I) (I ∪ F) := Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint,
    (Finset.disjoint_union_right.1 hF).2.symm.mono_left Finset.sdiff_subset⟩
  rw [w497544, ← Finset.union_sdiff_self_eq_union, e, w046331.w458144 w834850
    (fun _ _ _ _ _ _ _ hB h => hB I Finset.subset_union_left h) w573381 w513829, ← e, Finset.union_empty]

private theorem w953633 {I I₁ : Finset v642603} {σ : ℕ → w328301} {J : ℕ → Finset v642603}
    (hC : w986132 I I₁ σ J) {u : X} (hu : w964890 (I ∪ I₁) u) :
    w046331.w355524 (fun i => σ i • u) (w497544 I u) := by
  have hdisj : ∀ i, Disjoint I (I₁ ∪ J i) := fun i => Finset.disjoint_union_right.2
    ⟨hC.w306285, (Finset.disjoint_union_right.1 (hC.w215328 i)).1.symm⟩
  have w372514 : ∀ i, w964890 (I ∪ J i) (σ i • u) := fun i => hu.w800454 (hC.w800454 i) (hdisj i)
  intro M i
  refine ⟨{y | w964890 (I ∪ ((Finset.range (M + 1)).erase i).biUnion J) y}, w422344 _,
    fun a y hy => (w070183 _).1.smul a y hy, fun j hj hji => ?_, ?_⟩
  · exact (w372514 j).mono (Finset.union_subset_union_right (Finset.subset_biUnion_of_mem J
      (Finset.mem_erase.2 ⟨hji, Finset.mem_range.2 (by omega)⟩)))
  · rw [w243739 ?_ (w372514 i),
      w904829 (w617952.renaming (hC.w800454 i)).1 (hdisj i)]
    exact Finset.disjoint_union_right.2 ⟨(Finset.disjoint_union_right.1 (hC.w215328 i)).1,
      (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => hC.w821279 (Finset.ne_of_mem_erase hj).symm⟩

private theorem w889675 (g : w328301) (u : X) : w225675 (g • u) = w225675 u := by
  rw [w903466.w225675, w903466.w225675, ← _root_.dist_smul g u 0, w834850]

private theorem w325450 {x : ℕ → X} {p u : X} (hA : w046331.w355524 x p)
    (hr : ∀ i, w225675 (x i) ≤ w225675 u) {N : ℕ} (hN : 0 < N) : dist (w114542 x N) p ^ 2 ≤ w225675 u ^ 2 / N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [w449330]
  push_cast
  exact w046331.w355524.v463997 hA hr n

theorem w858491 {I I₁ σ J} (h : w986132 I I₁ σ J) {u : X} (hu : w964890 (I ∪ I₁) u) {N : ℕ}
    (hN : 0 < N) :
    dist (w114542 (fun i => σ i • u) N) (w497544 I u) ^ 2 ≤ w225675 u ^ 2 / N :=
  w325450 (w953633 h hu) (fun i => (w889675 _ u).le) hN

structure w353212 (Z : w131897 → Γ) (w847231 : ℕ → w131897 → Δ) (g : ℕ → w328301) : Prop where
  keep : ∀ i, w205776 (g i) Z = Z
  move : ∀ i, w205776 (g i) (w847231 0) = w847231 i
  ind : ∀ i, Indep (w847231 i) (v908891 Z fun ω (l : Fin i) => w847231 l ω)

theorem w616886 {Z : w131897 → Γ} {w847231 : ℕ → w131897 → Δ} {g} (h : w353212 Z w847231 g) {u : X}
    (hu : v050344 (v908891 Z (w847231 0)) u) :
    (∀ N : ℕ, 0 < N → dist (w114542 (fun i => g i • u) N) (w831599 Z u) ^ 2 ≤ w225675 u ^ 2 / N) ∧
    Tendsto (w199037 fun i => g i • u) atTop (𝓝 (w831599 Z u)) := by
  have hx : ∀ j, v050344 (v908891 Z (w847231 j)) (g j • u) := fun j => by
    have := v050344.smul hu (g j)
    rwa [w046331.w570000, h.keep j, h.move j] at this
  have w512847 := w140289 (X := X) Z
  have hp : ∀ i, g i • w831599 Z u = w831599 Z u := fun i =>
    w441289 (w848504.w014900 w512847.1 w512847.2) u (g i) (h.keep i)
  have hA : w046331.w355524 (fun i => g i • u) (w831599 Z u) := fun N i => by
    have hV := w140289 (X := X) (w046331.v926624 Z w847231 i (N + 1))
    refine ⟨_, w848504.w014900 hV.1 hV.2, hV.1.smul, fun j hj hji =>
      v050344.mono (hx j) (w046331.w321321 (by omega) hji), ?_⟩
    have hF : w704569 Z (w046331.v926624 Z w847231 i (N + 1)) := fun _ _ e => (Prod.ext_iff.1 e).1
    have := w067924 (w046331.w698472
        (w046331.w090965 h.ind i (N + 1)) hF) hF (hx i)
    refine this.trans ?_
    have := w622988 (g i) Z u
    rw [h.keep i, hp i] at this
    exact this.symm
  have hr : ∀ i, w225675 (g i • u) ≤ w225675 u := fun i => (w889675 _ u).le
  have : Nonempty X := ⟨0⟩
  exact ⟨fun N hN => w325450 hA hr hN, w046331.w355524.w009842 hA hr⟩

theorem w857492 (S : Subgroup w328301) [Fintype S] (u : X) {N : ℕ} (hN : 0 < N) :
    (∑ g : Fin N → S, dist (w114542 (fun i => if h : i < N then (g ⟨i, h⟩).1 • u else u) N)
      (proj {y : X | ∀ s ∈ S, s • y = y} u) ^ 2) / (Fintype.card S : ℝ) ^ N ≤ w225675 u ^ 2 / N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have : IsIsometricSMul S X := ⟨fun g => isometry_smul X (g : w328301)⟩
  have hfix : {y : X | ∀ s ∈ S, s • y = y} = MulAction.fixedPoints S X := by
    ext y
    simp [MulAction.mem_fixedPoints, Subgroup.smul_def]
  have hK := w822078 (X := X) (S : Set w328301)
  have hn := w894829.w172433 hK.1 hK.2 u
  simp only [w449330, hfix]
  refine (v767560.w837217 (G := S) u n).trans ?_
  rw [← hfix]
  push_cast
  exact div_le_div_of_nonneg_right (by rw [hn]; exact le_add_of_nonneg_left (sq_nonneg _))
    (by positivity)

theorem w171519 {Z : w131897 → Γ} (w512847 : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε)
    (I₀ : Finset v642603) :
    ∃ I ⊇ I₀, ∀ I' ⊇ I, dist (proj {y : X | ∀ g : w328301, w205776 g Z = Z → Renaming g.1 I' → g • y = y} u)
        (w831599 Z u) ≤ ε := by
  set K : Finset v642603 → Set X := fun I => {y | ∀ g : w328301, w205776 g Z = Z → Renaming g.1 I → g • y = y}
  have hK I : w848504 (K I) ∧ IsClosed (K I) := by
    simpa [K, and_imp] using w822078 (X := X) {g | w205776 g Z = Z ∧ Renaming g.1 I}
  have hI : ⋂ I, K I = {y | v050344 Z y} := by
    ext y
    simp only [K, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h g hg => let ⟨I, hI⟩ := g.2; h I g hg hI, fun h _ g hg _ => h g hg⟩
  have ht := w019087 (fun I => w848504.w014900 (hK I).1 (hK I).2)
    (fun _ _ h _ hy g hg hI => hy g hg (hI.mono h)) ⟨0, Set.mem_iInter.2 fun I => (hK I).1.zero⟩ u
  rw [hI] at ht
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht ε hε
  exact ⟨N ∪ I₀, Finset.subset_union_right, fun I' hI' => (hN I' (Finset.union_subset_left hI')).le⟩

end G

end w357961.w080701

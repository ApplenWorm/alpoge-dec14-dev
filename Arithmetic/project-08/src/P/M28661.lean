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

private theorem w983534 (u : ℕ → X) (N : ℕ) : w502595 u N = w903466.w502595 u N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [w502595, w903466.w502595, ih]
private theorem w449330 (u : ℕ → X) (n : ℕ) : w114542 u (n + 1) = w901257 u n := by
  rw [w114542, w983534, w629692, Nat.cast_succ]

theorem w848504.w014900 {𝒦 : Set X} (h : w848504 𝒦) (hc : IsClosed 𝒦) : w248633 𝒦 :=
  ⟨hc, w051577 h.smul h.box, 0, h.zero⟩
theorem w848504.v911682 {𝒦 : Set X} (h : w848504 𝒦) : w848504 (closure 𝒦) :=
  ⟨subset_closure h.zero,
    fun c _ hx => map_mem_closure (w903466.v984805.comp (.prodMk_right c)) hx (h.smul c),
    fun _ hx _ hy => map_mem_closure₂ w327532 hx hy h.box⟩
theorem w142346 (u : X) : w848504 {x | 0 ≤ w530770 u x} ∧ IsClosed {x | 0 ≤ w530770 u x} :=
  ⟨⟨(w087532 u).ge, fun c x hx => (mul_nonneg c.2 hx).trans (w659468 c u x).ge,
    fun x hx y hy => (add_nonneg hx hy).trans (w828581 u x y)⟩,
    isClosed_le continuous_const (w491093.comp (.prodMk_right u))⟩
theorem w304560 {𝒦 : Set X} (h : w848504 𝒦) (hc : IsClosed 𝒦) (z : X) :
    proj 𝒦 z ∈ 𝒦 ∧ w530770 z (proj 𝒦 z) = w225675 (proj 𝒦 z) ^ 2 ∧ (∀ u ∈ 𝒦, w530770 z u ≤ w530770 (proj 𝒦 z) u) ∧
    (∀ u ∈ 𝒦, w530770 z u - w225675 u ^ 2 / 2 ≤ w225675 (proj 𝒦 z) ^ 2 / 2) ∧
    ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ w225675 (proj 𝒦 z) ^ 2 - (2 * w530770 z u - w225675 u ^ 2) := by
  obtain ⟨self, le⟩ := w303733 (h.w014900 hc) h.smul z
  have last : ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ w225675 (proj 𝒦 z) ^ 2 - (2 * w530770 z u - w225675 u ^ 2) := fun u hu => by
    rw [v758105, w044525 u]
    linarith [le u hu]
  exact ⟨w441289 (h.w014900 hc) z, self, le, fun u hu => by linarith [last u hu, sq_nonneg (dist u (proj 𝒦 z))], last⟩
theorem w394038 {𝒦 : Set X} (h : w848504 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, w530770 z u = w530770 z' u) :
    proj 𝒦 z = proj 𝒦 z' := by
  obtain ⟨mem, self, -, -, w305471⟩ := w304560 h hc z
  obtain ⟨mem', self', -, -, w040689⟩ := w304560 h hc z'
  have h₁ := w305471 _ mem'
  have h₂ := w040689 _ mem
  rw [e _ mem', self', dist_comm] at h₁
  rw [← e _ mem, self] at h₂
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))
theorem w270718 (u : ℕ → X) (N : ℕ) :
    (∀ z, (∑ i ∈ Finset.range (N + 1), w530770 (u i) z) / (N + 1) ≤ w530770 (w199037 u N) z) ∧
    (∑ i ∈ Finset.range (N + 1), dist (w199037 u N) (u i) ^ 2) / (N + 1) =
      (∑ i ∈ Finset.range (N + 1), w225675 (u i) ^ 2) / (N + 1) - w225675 (w199037 u N) ^ 2 ∧
    (∀ u' : ℕ → X, dist (w199037 u N) (w199037 u' N) ≤ (∑ i ∈ Finset.range (N + 1), dist (u i) (u' i)) / (N + 1)) ∧
    ∀ 𝒦 : Set X, w248633 𝒦 → (∀ i ≤ N, u i ∈ 𝒦) → w199037 u N ∈ 𝒦 := by
  have w₀ : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have w₁ : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  have mean : ∀ f : ℕ → ℝ, (∑ i ∈ Finset.range (N + 1), f i) / (N + 1) =
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * f i := fun f => by rw [← Finset.mul_sum]; ring
  obtain ⟨low, self⟩ := w142297 _ _ u w₀ w₁
  refine ⟨fun z => mean _ ▸ low z, ?_, fun u' => mean _ ▸ w822073 _ _ _ w₀ w₁ u',
    fun 𝒦 hK hu => w273300 _ _ _ w₀ w₁ hK fun i hi => hu i (by simpa [Nat.lt_succ_iff] using hi)⟩
  have expand : ∀ i, 1 / (N + 1 : ℝ) * dist (w199037 u N) (u i) ^ 2 = 1 / (N + 1 : ℝ) * w225675 (w199037 u N) ^ 2 +
      1 / (N + 1 : ℝ) * w225675 (u i) ^ 2 - 2 * (1 / (N + 1 : ℝ) * w530770 (u i) (w199037 u N)) := fun i => by
    rw [v758105, w044525]; ring
  rw [mean, mean, Finset.sum_congr rfl fun i _ => expand i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, w₁, ← Finset.mul_sum _ _ 2]
  change _ = w225675 (w199037 u N) ^ 2 at self
  change 1 * _ + _ - 2 * (∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * w530770 (u i) (w831868 _ _ u)) = _
  rw [self]; ring
theorem w172238 (z : X) (u : ℕ → X) (N : ℕ) : ∑ i ∈ Finset.range N, w530770 z (u i) ≤ w530770 z (w502595 u N) :=
  w983534 u N ▸ w903466.w172238 z u N
theorem w667358 {σ : Type} (z : X) (s : Finset σ) (u : σ → X) : ∑ i ∈ s, w530770 z (u i) ≤ w530770 z (w381257 s u) := by
  rw [← Finset.sum_map_toList, w381257]
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using (add_le_add_right ih _).trans (w828581 z _ _)
theorem w178317 (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
    dist (w114542 u N) (w114542 u' N) ≤ δ := by
  cases N with
  | zero => simpa [w114542, w502595] using h0
  | succ n =>
    rw [w449330, w449330]
    exact w042361 n fun i hi => h i (Nat.lt_succ_of_le hi)
theorem w848504.w381257 {𝒦 : Set X} (h : w848504 𝒦) {σ : Type} {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    w381257 s u ∈ 𝒦 := w046331.w821314 h.zero h.box fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)
theorem w121177 {σ : Type} (s : Finset σ) (u u' : σ → X) :
    dist (w381257 s u) (w381257 s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  rw [← Finset.sum_map_toList, w381257, w381257]
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using (w933315 _ _ _ _).trans (add_le_add_right ih _)
theorem w665105 {𝒦 : Set X} (h : w062227 𝒦) {σ : Type} [DecidableEq σ] {s : Finset σ} {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : w381257 (insert a s) u = u a ⊞₂ w381257 s u :=
  w046331.w092999 h ((Finset.toList_insert ha).map u) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)
theorem v224196 {w900721 w984073 w690982 : Set X} (h₀ : w848504 w900721) (c₀ : IsClosed w900721) (h₁ : w848504 w984073) (c₁ : IsClosed w984073)
    (h₂ : w848504 w690982) (c₂ : IsClosed w690982) (h : ∀ y ∈ w690982, proj w984073 y ∈ w900721) (u : X) :
    w225675 (proj w984073 u) ^ 2 + w225675 (proj w690982 u) ^ 2 ≤ w225675 u ^ 2 + w225675 (proj w900721 u) ^ 2 := by
  have four := w813468 (h₁.w014900 c₁) u (proj w690982 u)
  have w305471 := pow_le_pow_left₀ dist_nonneg (w655158 (h₀.w014900 c₀) u (h _ (w441289 (h₂.w014900 c₂) u))) 2
  rw [w046331.w728317 (h₁.w014900 c₁) h₁.smul, w046331.w728317 (h₂.w014900 c₂) h₂.smul] at four
  rw [w046331.w728317 (h₀.w014900 c₀) h₀.smul] at w305471
  linarith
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
def Eqv [Fintype Γ] (x : (w131897 → Γ) → X) : Prop := ∀ (g : w328301) (E : w131897 → Γ), w369767 E → g • x E = x (w205776 g E)
open Classical in
def w963006 (E₀ : w131897 → Γ) (y : X) (E : w131897 → Γ) : X := if h : ∃ g : w328301, w205776 g E₀ = E then h.choose • y else y

private theorem w660725 (B : w036615) (y : X) : B.w662836 y ↔ ∀ g : w328301, w046331.w906595 B.v910903 B.w511153 g → g • y = y := by
  constructor
  · intro h g hg
    obtain ⟨I', hI', hd⟩ := w046331.w761394.1 ((w046331.w631199 B.g g).1 hg)
    simpa using w046331.w805928 (h _ I' hI' hd)
  · intro h g I' hg hd
    refine w046331.w805928 (h _ ((w046331.w631199 B.g _).2 (w046331.w761394.2 ⟨I', ?_, hd⟩)))
    simpa [mul_assoc] using hg

theorem v050344.mono {Z : w131897 → Γ} {Z' : w131897 → Δ} {y : X} (h : v050344 Z y) (w512847 : w704569 Z Z') : v050344 Z' y :=
  fun g hg => h g (w046331.w948667 w512847 hg)
theorem v050344.smul {Z : w131897 → Γ} {y : X} (h : v050344 Z y) (g : w328301) : v050344 (w205776 g Z) (g • y) :=
  fun k hk => w046331.w805928 (h _ (by rw [w046331.w514767, w046331.w514767, hk, w046331.w455801]))
theorem w610132.v062926 {y : X} (h : w610132 y) (Z : w131897 → Γ) : v050344 Z y := fun g _ => h g
theorem v050344.w982659 {Z : w131897 → Γ} {y : X} (h : v050344 Z y) (w512847 : Loc Z) : w406324 y :=
  w512847.imp fun _ hI => h.mono (w046331.w945478 hI)
theorem v050344.w658189 {Z : w131897 → Γ} {y : X} (h : v050344 Z y) {I : Finset v642603} (w512847 : DependsOn Z (I : Set v642603)) :
    w964890 I y := fun g _ hg hd => h g (Renaming.w238273 hg hd.symm w512847)
theorem v050344.on {Z : w131897 → Γ} {y : X} (h : v050344 Z y) {B : w036615} (w512847 : B.w901580 Z) : B.w662836 y :=
  (w660725 B y).2 fun g hg => h g (w361524.2 fun ω => w512847 (hg.1 ω))
theorem w964890.mono {I J : Finset v642603} {y : X} (h : w964890 I y) (w513829 : I ⊆ J) : w964890 J y :=
  fun g I' hg hd => h g I' hg (hd.mono_left w513829)
theorem w964890.w800454 {I I₁ I₂ : Finset v642603} {y : X} (h : w964890 (I ∪ I₁) y) {g : w328301} (hg : w617952 g I₁ I₂)
    (hd : Disjoint I (I₁ ∪ I₂)) : w964890 (I ∪ I₂) (g • y) := fun k I' hk hI' => by
  obtain ⟨I'', hk', h₁, h₂⟩ := w046331.w497811 hg hk
  rw [Finset.disjoint_union_left] at hI'
  exact w046331.w805928 (h _ I'' hk' (Finset.disjoint_union_left.2 ⟨h₂ I hd hI'.1, (h₁ hI'.2.symm).symm⟩))
theorem w964890.renaming {I : Finset v642603} {y : X} (h : w964890 I y) {g : w328301} (hg : Renaming g.1 I) :
    w964890 I (g • y) := fun k I' hk hd => by
  rw [← mul_smul, ← w046331.w771767 hg hk hd, mul_smul, h k I' hk hd]
theorem w036615.w662836.w590214 {B : w036615} {y : X} (h : B.w662836 y) : w748083 y := by
  obtain ⟨J, w513829⟩ := B.g.2
  have := (w964890.mono h (Finset.subset_union_left (s₂ := J))).renaming (w513829.mono Finset.subset_union_right)
  exact ⟨_, smul_inv_smul B.g y ▸ this⟩
theorem v050344.w590214 {Z : w131897 → Γ} {y : X} (h : v050344 Z y) (w512847 : Loc Z) : w748083 y := w512847.imp fun _ hI => h.w658189 hI
theorem w036615.w381547 {B B' : w036615} (h : B.v910903 = B'.v910903) (h' : B.w511153 = B'.w511153) (y : X) : B.w662836 y ↔ B'.w662836 y := by
  rw [w660725, w660725, h, h']
theorem Eqv.v062926 [Fintype Γ] {x : (w131897 → Γ) → X} (h : Eqv x) {E : w131897 → Γ} (hE : w369767 E) : v050344 E (x E) :=
  fun g hg => by rw [h g E hE, hg]
theorem Eqv.comp [Fintype Γ] [Fintype Δ] {x : (w131897 → Δ) → X} (h : Eqv x) {f : Γ → Δ} (hf : v527728 f) :
    Eqv fun E : w131897 → Γ => x (f ∘ E) := fun g E hE => h g (f ∘ E) (hE.comp hf)
theorem w470654 {E₀ : w131897 → Γ} {y : X} (h : v050344 E₀ y) (g : w328301) : w963006 E₀ y (w205776 g E₀) = g • y := by
  have ex : ∃ k : w328301, w205776 k E₀ = w205776 g E₀ := ⟨g, rfl⟩
  have keep : w205776 (g⁻¹ * ex.choose) E₀ = E₀ := by rw [w046331.w514767, ex.choose_spec, w046331.w455801]
  rw [w963006, dite_eq_left ex, ← mul_inv_cancel_left g ex.choose, mul_smul, h _ keep]
theorem w621449 [Fintype Γ] {E₀ : w131897 → Γ} {y : X} (h₀ : w369767 E₀) (h : v050344 E₀ y) :
    Eqv (w963006 E₀ y) ∧ w963006 E₀ y E₀ = y := by
  refine ⟨fun g E hE => ?_, (w470654 h 1).trans (one_smul _ y)⟩
  obtain ⟨k, rfl⟩ := conj' h₀.1 hE.1 fun c => (h₀.2 c).trans (hE.2 c).symm
  rw [← w046331.w514767, w470654 h, w470654 h, mul_smul]

variable [MetricSpace X] [w903466 X] [v767560 X]
def w831599 (Z : w131897 → Γ) (u : X) : X := proj {y | v050344 Z y} u
def w962033 (u : X) : X := proj {y | w610132 y} u
def w497544 (I : Finset v642603) (u : X) : X := proj {y | w964890 I y} u
def w521195 (x : X) : Prop := ∀ p : X, w610132 p → w530770 x p ≤ 0

variable [IsIsometricSMul w328301 X] [SMulCommClass w328301 ℝ≥0 X]
theorem w834850 (g : w328301) : g • (0 : X) = 0 := by
  rw [← w903466.v720974 (0 : X), smul_comm, w903466.v720974, w903466.v720974]
theorem w497732 (g : w328301) (x y : X) : g • (x ⊞₂ y) = g • x ⊞₂ g • y :=
  w191633 (isometry_smul X g).lipschitzWith (fun a x => smul_comm g a x) (dist_smul g x y)
theorem w446982 (g : w328301) (x y : X) : w530770 (g • x) (g • y) = w530770 x y :=
  w723331 (isometry_smul X g) (w834850 g) x y
theorem w093033 (g : w328301) {σ : Type} (s : Finset σ) (u : σ → X) : g • w381257 s u = w381257 s fun i => g • u i := by
  rw [w381257, w381257]
  induction s.toList with
  | nil => exact w834850 g
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, w497732, ih]
theorem w942978 (g : w328301) {𝒦 : Set X} (h : w248633 𝒦) (u : X) : g • proj 𝒦 u = proj ((g • ·) '' 𝒦) (g • u) :=
  w179507 (isometry_smul X g) h u
theorem w822078 (S : Set w328301) : w848504 {y : X | ∀ g ∈ S, g • y = y} ∧ IsClosed {y : X | ∀ g ∈ S, g • y = y} := by
  refine ⟨⟨fun g _ => w834850 g, fun c x hx g hg => by rw [smul_comm, hx g hg],
    fun x hx y hy g hg => by rw [w497732, hx g hg, hy g hg]⟩, ?_⟩
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_eq (isometry_smul X g).continuous continuous_id
theorem w140289 (Z : w131897 → Γ) : w848504 {y : X | v050344 Z y} ∧ IsClosed {y : X | v050344 Z y} := w822078 {g | w205776 g Z = Z}
theorem w070370 : w848504 {y : X | w610132 y} ∧ IsClosed {y : X | w610132 y} := by
  simpa [w610132] using w822078 (X := X) Set.univ
theorem w070183 (I : Finset v642603) : w848504 {y : X | w964890 I y} ∧ IsClosed {y : X | w964890 I y} := by
  have e : {y : X | w964890 I y} = {y | ∀ g ∈ {g : w328301 | ∃ I', Renaming g.1 I' ∧ Disjoint I I'}, g • y = y} :=
    Set.ext fun y => ⟨fun h g ⟨I', hg, hd⟩ => h g I' hg hd, fun h g I' hg hd => h g ⟨I', hg, hd⟩⟩
  exact e ▸ w822078 _
theorem w607628 (B : w036615) : w848504 {y : X | B.w662836 y} ∧ IsClosed {y : X | B.w662836 y} := by
  simp only [w660725]
  exact w822078 {g | w046331.w906595 B.v910903 B.w511153 g}
private theorem w890222 (Z : w131897 → Γ) : w248633 {y : X | v050344 Z y} := (w140289 Z).1.w014900 (w140289 Z).2
private theorem w422344 (I : Finset v642603) : w248633 {y : X | w964890 I y} :=
  (w070183 I).1.w014900 (w070183 I).2
private theorem w960837 (g : w328301) (x : X) : w225675 (g • x) = w225675 x := by rw [w225675, w225675, ← dist_smul g x 0, w834850]
private theorem w745666 {g : w328301} {𝒦 : Set X} (h : w248633 𝒦) (hg : ∀ y ∈ 𝒦, g • y ∈ 𝒦)
    (hg' : ∀ y ∈ 𝒦, g⁻¹ • y ∈ 𝒦) (u : X) : g • proj 𝒦 u = proj 𝒦 (g • u) := by
  refine (w942978 g h u).trans (congrArg (proj · (g • u)) (Set.ext fun y => ⟨?_, fun hy => ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    exact hg x hx
  · exact ⟨_, hg' y hy, smul_inv_smul g y⟩
private theorem w143297 {g : w328301} {𝒦 : Set X} (h : w248633 𝒦) (hg : ∀ y ∈ 𝒦, g • y = y) (u : X) :
    proj 𝒦 (g • u) = proj 𝒦 u := by
  rw [← w745666 h (fun y hy => (hg y hy).symm ▸ hy)
    (fun y hy => (inv_smul_eq_iff.2 (hg y hy).symm).symm ▸ hy), hg _ (w441289 h u)]
theorem w622988 (g : w328301) (Z : w131897 → Γ) (u : X) : g • w831599 Z u = w831599 (w205776 g Z) (g • u) := by
  refine (w942978 g (w890222 Z) u).trans (congrArg (proj · (g • u)) (Set.ext fun y => ⟨?_, fun hy => ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    exact v050344.smul hx g
  · exact ⟨g⁻¹ • y, w046331.w455801 g Z ▸ v050344.smul hy g⁻¹, smul_inv_smul g y⟩
theorem w406459 (g : w328301) (u : X) : w962033 (g • u) = w962033 u ∧ g • w962033 u = w962033 u :=
  have cc := (w070370 (X := X)).1.w014900 w070370.2
  ⟨w143297 cc (fun _ hy => hy g) u, w441289 cc u g⟩
theorem w542026 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : w704569 Z Z') (h' : w704569 Z' Z) (u : X) : w831599 Z u = w831599 Z' u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy => v050344.mono hy h, fun hy => v050344.mono hy h'⟩)
theorem w487753 (c : Γ) (u : X) : w831599 (fun _ => c) u = w962033 u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy g => hy g rfl, fun hy => w610132.v062926 hy _⟩)
theorem w999140 (x : X) : w521195 x ↔ w962033 x = 0 := by
  obtain ⟨mem, self, le, -⟩ := w304560 (w070370 (X := X)).1 w070370.2 x
  refine ⟨fun h => ?_, fun h p hp => by simpa [show proj {y | w610132 y} x = 0 from h] using le p hp⟩
  exact w196176.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (self ▸ h _ mem) (sq_nonneg _)))
theorem w521195.g {x : X} (h : w521195 x) (g : w328301) : w521195 (g • x) :=
  fun p hp => by rw [← hp g, w446982]; exact h p hp
theorem w521195.smul {x : X} (h : w521195 x) (c : ℝ≥0) : w521195 (c • x) :=
  fun p hp => (w126598 c x p).trans_le (mul_nonpos_of_nonneg_of_nonpos c.2 (h p hp))
theorem w622094 : IsClosed {x : X | w521195 x} := by
  simp only [w521195, Set.ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_le (w491093.comp (.prodMk_left p)) continuous_const

structure w986132 (I I₁ : Finset v642603) (σ : ℕ → w328301) (J : ℕ → Finset v642603) : Prop where
  w306285 : Disjoint I I₁
  w800454 : ∀ i, w617952 (σ i) I₁ (J i)
  w215328 : ∀ i, Disjoint (J i) (I ∪ I₁)
  w821279 : Pairwise fun i i' => Disjoint (J i) (J i')
theorem w235487 {I I₁ : Finset v642603} (h : Disjoint I I₁) (I₀ : Finset v642603) :
    ∃ σ J, w986132 I I₁ σ J ∧ ∀ i, Disjoint (J i) I₀ := by
  obtain ⟨σ, J, w800454, w215328, w821279⟩ := w046331.w137082 I₁ (I ∪ I₀)
  simp only [Finset.disjoint_union_right] at w215328
  exact ⟨σ, J, ⟨h, w800454, fun i => Finset.disjoint_union_right.2 ⟨(w215328 i).2.1, (w215328 i).1⟩, w821279⟩,
    fun i => (w215328 i).2.2⟩
private theorem w080078 {g : w328301} {I : Finset v642603} (hg : Renaming g.1 I) (u : X) :
    g • w497544 I u = w497544 I (g • u) :=
  w745666 (w422344 I) (fun _ hy => w964890.renaming hy hg)
    (fun _ hy => w964890.renaming (g := g⁻¹) hy hg.v308409) u
private theorem w678890 {g : w328301} {I I' : Finset v642603} (hg : Renaming g.1 I') (hd : Disjoint I I') (u : X) :
    w497544 I (g • u) = w497544 I u := w143297 (w422344 I) (fun _ hy => hy g I' hg hd) u
private theorem w574158 {I I₁ I₂ : Finset v642603} {u : X} (hu : w964890 (I ∪ I₁) u)
    (h : Disjoint I₁ (I ∪ I₂)) : w497544 (I ∪ I₂) u = w497544 I u := by
  have w050415 : w046331.w444861 (fun _ I' => Disjoint I I') (I ∪ I₁) :=
    fun _ _ _ _ _ _ _ hB => hB I Finset.subset_union_left
  have set : ∀ J, {y : X | w964890 (I ∪ J) y} = w046331.w673174 X (fun _ I' => Disjoint I I') (J \ I) := fun J => by
    rw [← Finset.union_sdiff_self_eq_union]
    exact Set.ext fun y => ⟨fun hy g I' h₁ hg h₂ => hy g I' hg (Finset.disjoint_union_left.2 ⟨h₁, h₂.symm⟩),
      fun hy g I' hg hd => hy g I' (hd.mono_left Finset.subset_union_left) hg
        (hd.mono_left Finset.subset_union_right).symm⟩
  have off : Disjoint (I₂ \ I) (I ∪ I₁) := Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint,
    (h.mono_right (Finset.sdiff_subset.trans Finset.subset_union_right)).symm⟩
  have := set ∅
  rw [Finset.union_empty, Finset.empty_sdiff] at this
  rw [w497544, w497544, set, this, w046331.w458144 w834850 w050415 hu off]
private theorem w986132.w560302 {I I₁ σ J} (h : w986132 I I₁ σ J) {u : X} (hu : w964890 (I ∪ I₁) u) :
    w046331.w355524 (fun i => σ i • u) (w497544 I u) := fun N i => by
  have w215328 := fun j => Finset.disjoint_union_right.1 (h.w215328 j)
  have off : ∀ j, Disjoint I (I₁ ∪ J j) := fun j => Finset.disjoint_union_right.2 ⟨h.w306285, (w215328 j).1.symm⟩
  have w119464 : ∀ j, w964890 (I ∪ J j) (σ j • u) := fun j => hu.w800454 (h.w800454 j) (off j)
  let w433116 := ((Finset.range (N + 1)).erase i).biUnion J
  refine ⟨_, w422344 (I ∪ w433116), (w070183 _).1.smul, fun j hj hji => (w119464 j).mono
    (Finset.union_subset_union le_rfl (Finset.subset_biUnion_of_mem J (by simp [hji, hj]))), ?_⟩
  refine (w574158 (w119464 i) (Finset.disjoint_union_right.2 ⟨(w215328 i).1, ?_⟩)).trans
    (w678890 (h.w800454 i).renaming.1 (off i) u)
  exact (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => h.w821279 (Finset.ne_of_mem_erase hj).symm
private theorem w325450 {x : ℕ → X} {p : X} {r : ℝ} (h : w046331.w355524 x p) (hr : ∀ i, w225675 (x i) ≤ r) {N : ℕ}
    (hN : 0 < N) : dist (w114542 x N) p ^ 2 ≤ r ^ 2 / N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [w449330, Nat.cast_succ]
  exact h.v463997 hr n
theorem w149863 {I I₁ : Finset v642603} (hd : Disjoint I I₁) {Z : w131897 → Γ} {Z₁ : w131897 → Δ}
    (w512847 : DependsOn Z (I : Set v642603)) (w641926 : DependsOn Z₁ (I₁ : Set v642603)) {u : X} (hu : v050344 (v908891 Z Z₁) u) :
    w497544 I u = w831599 Z u := by
  refine (w260704 (w890222 Z) (w422344 I) (fun _ hy => v050344.w658189 hy w512847) fun g hg => ?_).symm
  obtain ⟨J, w513829⟩ := g.2
  obtain ⟨σ, I₁', w215328, hσ⟩ := w070184 I₁ (I ∪ J)
  simp only [Finset.disjoint_union_right] at w215328
  have off : Disjoint I (I₁ ∪ I₁') := Finset.disjoint_union_right.2 ⟨hd, w215328.2.1.symm⟩
  have w043798 : DependsOn (w205776 σ Z₁) (I₁' : Set v642603) := by
    simpa using hσ.v006956 (Finset.disjoint_empty_left _) (Z := Z₁) (by simpa using w641926)
  have fixed : g • σ • u = σ • u := hu.smul σ g (by
    rw [w046331.w570000 σ Z, w046331.w570000 g (w205776 σ Z), Renaming.w238273 hσ.renaming.1 off.symm w512847, hg,
      Renaming.w238273 w513829 w215328.2.2.symm w043798])
  have w119464 : w964890 (I ∪ I₁') (σ • u) := (hu.w658189 (w046331.w020749 w512847 w641926)).w800454 hσ off
  have e : w497544 I u = w497544 (I ∪ J) (σ • u) := by
    rw [w574158 w119464 (Finset.disjoint_union_right.2 w215328.2), w678890 hσ.renaming.1 off]
  change g • w497544 I u = w497544 I u
  rw [e, w080078 (w513829.mono Finset.subset_union_right), fixed]
theorem w222082 {I₁ : Finset v642603} {u : X} (hu : w964890 I₁ u) : w497544 ∅ u = w962033 u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy g => g.2.elim fun I hI => hy g I hI (Finset.disjoint_empty_left I),
    fun hy g _ _ _ => hy g⟩)
theorem w067924 {Z : w131897 → Γ} {Z' : w131897 → Δ} {E : w131897 → Θ} (h : w917932 Z Z' E) (hE : w704569 E Z) {u : X}
    (hu : v050344 Z' u) : w831599 Z u = w831599 E u := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨g, I₁, hd, keep, fn⟩ := h.w855205 hE hI
  have w769438 : v050344 (v908891 E (w886509 I₁)) (g • u) := (hu.smul g).mono fn
  have w731245 : v050344 (v908891 Z (w886509 I₁)) (g • u) :=
    w769438.mono fun _ _ e => Prod.ext (hE _ _ (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  refine smul_left_cancel g ?_
  rw [w622988, w622988, keep, w046331.w948667 hE keep, ← w149863 hd hI (w046331.w866709 I₁) w731245,
    w149863 hd (w046331.w601567 hE hI) (w046331.w866709 I₁) w769438]
theorem w821894 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {u : X} (hu : v050344 Z' u) : w831599 Z u = w962033 u :=
  (w067924 (w046331.w010826 h) (fun _ _ _ => rfl) hu).trans (w487753 () u)
theorem w699592 {I I₀ : Finset v642603} (hd : Disjoint I I₀) {Z : w131897 → Γ} (w512847 : DependsOn Z (I : Set v642603)) {u : X}
    (hu : w964890 I u) :
    proj {y : X | ∀ (g : w328301) (I' : Finset v642603), w205776 g Z = Z → Renaming g.1 I' → Disjoint I' I₀ → g • y = y} u =
      w831599 Z u := by
  have w050415 : w046331.w444861 (fun g _ => w205776 g Z = Z) I := fun σ g S _ _ hσ hS _ hg => by
    have keep := Renaming.w238273 hσ hS.symm w512847
    change w205776 σ⁻¹ (w205776 g (w205776 σ Z)) = Z
    rw [keep, show w205776 g Z = w205776 σ Z from hg.trans keep.symm, w046331.w455801]
  refine (w046331.w458144 w834850 w050415 hu hd.symm).trans (congrArg (proj · u) (Set.ext fun y => ?_))
  exact ⟨fun hy g hg => g.2.elim fun I' hI' => hy g I' hg hI' (Finset.disjoint_empty_right I'),
    fun hy g _ hg _ _ => hy g hg⟩
theorem w390182 {I : Finset v642603} {Z : w131897 → Γ} (w512847 : DependsOn Z (I : Set v642603)) (u : X) :
    w964890 I (w831599 Z u) := (w304560 (w140289 Z).1 (w140289 Z).2 u).1.w658189 w512847
theorem w858491 {I I₁ σ J} (h : w986132 I I₁ σ J) {u : X} (hu : w964890 (I ∪ I₁) u) {N : ℕ} (hN : 0 < N) :
    dist (w114542 (fun i => σ i • u) N) (w497544 I u) ^ 2 ≤ w225675 u ^ 2 / N :=
  w325450 (h.w560302 hu) (fun i => (w960837 (σ i) u).le) hN
structure w353212 (Z : w131897 → Γ) (w847231 : ℕ → w131897 → Δ) (g : ℕ → w328301) : Prop where
  keep : ∀ i, w205776 (g i) Z = Z
  move : ∀ i, w205776 (g i) (w847231 0) = w847231 i
  ind : ∀ i, Indep (w847231 i) (v908891 Z fun ω (l : Fin i) => w847231 l ω)
theorem w616886 {Z : w131897 → Γ} {w847231 : ℕ → w131897 → Δ} {g} (h : w353212 Z w847231 g) {u : X} (hu : v050344 (v908891 Z (w847231 0)) u) :
    (∀ N : ℕ, 0 < N → dist (w114542 (fun i => g i • u) N) (w831599 Z u) ^ 2 ≤ w225675 u ^ 2 / N) ∧
    Tendsto (w199037 fun i => g i • u) atTop (𝓝 (w831599 Z u)) := by
  have w560302 : w046331.w355524 (fun i => g i • u) (w831599 Z u) := fun N i => by
    have fix : ∀ j, v050344 (v908891 Z (w847231 j)) (g j • u) := fun j => by
      simpa only [w046331.w570000, h.keep, h.move] using hu.smul (g j)
    have fn : w704569 Z (w046331.v926624 Z w847231 i (N + 1)) := fun _ _ e => congrArg Prod.fst e
    refine ⟨_, w890222 (w046331.v926624 Z w847231 i (N + 1)), (w140289 _).1.smul,
      fun j hj hji => (fix j).mono (w046331.w321321 (Nat.lt_succ_of_le hj) hji), ?_⟩
    refine (w067924 (w046331.w698472 (w046331.w090965 h.ind i (N + 1)) fn) fn (fix i)).trans ?_
    exact w143297 (w890222 Z) (fun _ hy => hy _ (h.keep i)) u
  exact ⟨fun N hN => w325450 w560302 (fun i => (w960837 (g i) u).le) hN,
    w560302.w009842 fun i => (w960837 (g i) u).le⟩
theorem w857492 (S : Subgroup w328301) [Fintype S] (u : X) {N : ℕ} (hN : 0 < N) :
    (∑ g : Fin N → S, dist (w114542 (fun i => if h : i < N then (g ⟨i, h⟩).1 • u else u) N)
      (proj {y : X | ∀ s ∈ S, s • y = y} u) ^ 2) / (Fintype.card S : ℝ) ^ N ≤ w225675 u ^ 2 / N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have : IsIsometricSMul S X := ⟨fun s => isometry_smul X s.1⟩
  have e : {y : X | ∀ s ∈ S, s • y = y} = MulAction.fixedPoints S X :=
    Set.ext fun y => ⟨fun h s => h s.1 s.2, fun h s hs => h ⟨s, hs⟩⟩
  have cone := w822078 (X := X) (S : Set w328301)
  have w305471 := w655158 (cone.1.w014900 cone.2) u cone.1.zero
  simp only [w449330, e]
  refine (w837217 (G := S) u n).trans ?_
  rw [Nat.cast_succ, ← e]
  gcongr
  exact w305471
theorem w171519 {Z : w131897 → Γ} (w512847 : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) (I₀ : Finset v642603) :
    ∃ I ⊇ I₀, ∀ I' ⊇ I, dist (proj {y : X | ∀ g : w328301, w205776 g Z = Z → Renaming g.1 I' → g • y = y} u) (w831599 Z u) ≤ ε := by
  have cc : ∀ I : Finset v642603, w248633 {y : X | ∀ g : w328301, w205776 g Z = Z → Renaming g.1 I → g • y = y} := fun I => by
    have cone := w822078 (X := X) {g | w205776 g Z = Z ∧ Renaming g.1 I}
    simpa only [Set.mem_ofPred_eq, and_imp] using cone.1.w014900 cone.2
  have e : ⋂ I : Finset v642603, {y : X | ∀ g : w328301, w205776 g Z = Z → Renaming g.1 I → g • y = y} = {y | v050344 Z y} :=
    Set.ext fun y => Set.mem_iInter.trans ⟨fun h g hg => g.2.elim fun I hI => h I g hg hI, fun h _ g hg _ => h g hg⟩
  have lim := w019087 cc (fun _ _ hI _ hy g hg hr => hy g hg (hr.mono hI)) (e ▸ (w890222 Z).ne) u
  rw [e] at lim
  obtain ⟨I, hI⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 lim ε hε)
  exact ⟨I ∪ I₀, Finset.subset_union_right, fun I' hI' => (hI I' (Finset.subset_union_left.trans hI')).le⟩
end G

end w357961.w080701

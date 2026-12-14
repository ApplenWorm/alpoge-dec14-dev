module

public import P.M50273
public import P.M51411

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.v687446
open w903466 w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {α α' : M.F} (h : w560912.w880964 α α') {ϱ : ℕ}

def w512819 (ϱ f : ℕ) (x : w775528 (w143928.v254319 K p) M) (i : ℕ) : ℝ :=
  w476332 (fun n => (w231339 p h f 0 ϱ).z'.step n) (Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (w775528.w639134 (f + i) (0 : K) (w231339 p h (f + i) 0 ϱ) x)

theorem w293013 {I : Type} [Fintype I] {e c : w904492.v174840 M} {Γ Γ₀ Γ₁ : Set ℝ} (C : w289150 e α α' ϱ Γ I)
    (h₁ : w560912.w746031 e.z e.z' α) (h₂ : w560912.w746031 e.z e.z' α') {f i₀ i i' : ℕ} {τ : ℤ → ℝ}
    (hτ : ∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) (hc : w352155 e c fun m => w231339 p h (f + i) (τ m) ϱ) {X : w657597 M}
    (hX : X.w015542) (hXe : ∀ u : M.tov747052.w775052, (∀ S, w560912.w911999 e.z e.z' S → S.v945542 u ≤ S) →
      ∀ q, (X.b q).v945542 u ≤ X.b q)
    (g₀ : w623496 (p ^ (f + i₀)) 0 ⊆ Γ₀) (g₁ : ∀ k, w623496 (p ^ (f + i)) (τ (C.m k)) ⊆ Γ₁)
    (g' : w623496 (p ^ (f + i')) 0 ⊆ Γ) (s₀ : Γ₀ ⊆ Γ) (s₁ : Γ₁ ⊆ Γ) {δ₀ δ₁ β : ℝ} (hδ₀ : 2 / ((p ^ i : ℕ) : ℝ) ≤ δ₀)
    (hδ₁ : 2 / ((p ^ i' : ℕ) : ℝ) ≤ δ₁) (b₀ : val (C.E (C.v746011 Γ₀ δ₀)) ≤ β) (b₁ : val (C.E (C.v746011 Γ₁ δ₁)) ≤ β) :
    w919496.v560712 (w775528.w639134 (f + i') (0 : K) (w231339 p h (f + i') 0 ϱ) (w775528.gen (w143928.v254319 K p) f X hX))
      ((w231339 p h (f + i') 0 ϱ).w888118 Unit (w775528.w639134 (f + i) (0 : K) c (w775528.gen (w143928.v254319 K p) f X hX))) ≤
      (8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1)) * β +
        2 * (w512819 h ϱ f (w775528.gen (w143928.v254319 K p) f X hX) i' - w512819 h ϱ f (w775528.gen (w143928.v254319 K p) f X hX) i₀) := by
  have pos : ∀ n, 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos
  have hN : (1 : ℝ) ≤ p ^ f := by exact_mod_cast pos f
  have zero : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have w341874 := (w598410 p f i₀).trans g₀
  have hx := C.w679309 (p := p) f
  have w370594 := C.w477623 h h₁ h₂ f i₀ (g₀.trans s₀)
  have w177215 := C.w477623 h h₁ h₂ f i' g'
  have w044433 := C.w823807 h h₁ h₂ f zero (w341874.trans s₀)
  have rep := C.w721739 hc (f := fun m k => ⌊p ^ (f + i) * C.a k + τ m⌋) fun k =>
    C.w823807 h h₁ h₂ (f + i) (hτ _) ((g₁ k).trans s₁)
  obtain ⟨d, w749190⟩ := C.w823411 fun k =>
    (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + v219170 (p ^ i) (τ (C.m k)) (p ^ f * C.a k)
  have w305471 : w919496.v560712 (w775528.w639134 (f + i) (0 : K) d (w775528.gen (w143928.v254319 K p) f X hX))
      (w775528.w639134 (f + i) (0 : K) c (w775528.gen (w143928.v254319 K p) f X hX)) ≤ 4 * val (C.E (C.v746011 Γ₀ δ₀)) := by
    rw [w583168, w583168]
    refine C.w822391 w749190 rep (fun k hk => ?_) _ (by rw [w554659]; exact one_ne_zero)
    rw [← C.w386101 hN (pos i) (hτ _) w341874 hδ₀ hk]
    congr 1
    push_cast; ring
  have w403448 : C.w441683 C.m (C.w332864 (fun k => ⌊(p : ℝ) ^ f * C.a k⌋) (ϱ * p ^ f) (X.w324956 (w004295 (0 : K)) _)) :=
    w478601.w652548 fun m => w354074 X (by rw [C.w516006, Set.inter_self])
      (fun q => w166061.2 (hXe _ (C.w990904 m) q)) _ _
  have core := C.w571075 (x := fun k => ⌊(p : ℝ) ^ f * C.a k⌋) w403448
    (s := Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (c' := fun k => (p ^ i' : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + v219170 (p ^ i') 0 (p ^ f * C.a k))
    (fun k => Finset.mem_Icc.2 (abs_le.1 ((abs_neg _).trans_le (hx k))))
    (fun k l e => by simp only [e, add_le_add_iff_left])
    (C.w925762 hN (pos i) (pos i') (θ := τ) (θ' := fun _ => 0) (fun _ => zero)
      (fun k => by simpa only [Nat.cast_pow, ← pow_add] using g₁ k) hδ₁)
    (C.w925762 hN (pos i₀) (pos i) (θ := fun _ => 0) hτ
      (fun k => by simpa only [Nat.cast_pow, ← pow_add] using g₀) hδ₀)
  have steps : (fun n : ℤ => (w231339 p h f 0 ϱ).z'.step n) =
      fun n => C.E {k | n ≤ (-fun k => ⌊(p : ℝ) ^ f * C.a k⌋) k} := funext fun n => by
    simp only [(w044433 n).2, add_zero, Pi.neg_apply, ← Int.cast_neg, Int.cast_le]
  rw [← w478601.w297177 p hx f i₀ hX (fun k => w960225 (pos _) le_rfl _) w370594,
    ← w478601.w297177 p hx f i' hX (fun k => w960225 (pos _) le_rfl _) w177215,
    ← w478601.w297177 p hx f i hX (fun k => w960225 (pos _) (hτ _).1 _) w749190, ← steps] at core
  have card : ((Finset.Icc (-(ϱ * p ^ f : ℕ) : ℤ) (ϱ * p ^ f : ℕ)).card : ℝ) = 2 * (ϱ * p ^ f : ℕ) + 1 := by
    rw [Int.card_Icc, show ((ϱ * p ^ f : ℕ) : ℤ) + 1 - -(ϱ * p ^ f : ℕ) = (2 * (ϱ * p ^ f) + 1 : ℕ) by push_cast; ring,
      Int.toNat_natCast]
    push_cast; ring
  rw [card] at core
  rw [w177215.w888118, w512819, w512819]
  have L : (0 : ℝ) ≤ 2 * (ϱ * p ^ f : ℕ) + 1 := by positivity
  refine (w919496.w654087 _ _ _).trans ((add_le_add core ((C.w335195 _ _ _).trans w305471)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left b₀ L, mul_le_mul_of_nonneg_left b₁ L]

theorem w159170 (ϱ f : ℕ) {X : w657597 M} (hX : X.w015542) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ (e c : w904492.v174840 M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.tov747052.w775052, (∀ S, w560912.w911999 e.z e.z' S → S.v945542 u ≤ S) → ∀ q, (X.b q).v945542 u ≤ X.b q) →
      w560912.w746031 e.z e.z' α → w560912.w746031 e.z e.z' α' → w352155 e c (fun m => w231339 p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        w919496.v560712 (w775528.w639134 j' (0 : K) (w231339 p h j' 0 ϱ) (w775528.gen (w143928.v254319 K p) f X hX))
          ((w231339 p h j' 0 ϱ).w888118 Unit (w775528.w639134 j (0 : K) c (w775528.gen (w143928.v254319 K p) f X hX))) ≤ η := by
  have bdd : BddAbove (Set.range (w512819 h ϱ f (w775528.gen (w143928.v254319 K p) f X hX))) :=
    ⟨_, Set.forall_mem_range.2 fun _ => w198770 _ _ _⟩
  obtain ⟨i₀, hi₀⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ i, w512819 h ϱ f (w775528.gen (w143928.v254319 K p) f X hX) i)
    (show 0 < η / 4 by positivity))
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1) := ⟨_, rfl⟩
  have hL' : 0 < L := by rw [hL]; positivity
  have hβ : 0 < η / 2 / L := by positivity
  obtain ⟨δ₀, hδ₀, b₀⟩ := w171239 α α' ϱ (w333443 (w654653 p (f + i₀)) 0 _ _) hβ
  obtain ⟨i₁, hi₁⟩ := w853862 p hδ₀
  filter_upwards [eventually_ge_atTop (f + i₁)] with j hj e c τ hτ hXe h₁ h₂ hc
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hj)
  have fin : ∀ a b, ((⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, w623496 (p ^ (f + i)) (τ m)) ∩ Set.Icc a b).Finite := fun a b => by
    rw [Set.iUnion₂_inter]
    exact (Set.finite_Icc _ _).biUnion fun m _ => w333443 (w654653 p _) _ _ _
  obtain ⟨δ₁, hδ₁, b₁⟩ := w171239 α α' ϱ (fin _ _) hβ
  obtain ⟨i₂, hi₂⟩ := w853862 p hδ₁
  filter_upwards [eventually_ge_atTop (f + i₂)] with j' hj'
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hj')
  obtain ⟨I, _, ⟨C⟩⟩ := w196662 p h ϱ e h₁ h₂ (Γ := w623496 (p ^ (f + i')) 0 ∪ (w623496 (p ^ (f + i₀)) 0 ∪
    ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, w623496 (p ^ (f + i)) (τ m))) (by
      rw [Set.union_inter_distrib_right, Set.union_inter_distrib_right]
      exact (w333443 (w654653 p _) _ _ _).union ((w333443 (w654653 p _) _ _ _).union (fin _ _)))
  have s₀ := (Set.subset_union_left (s := w623496 (p ^ (f + i₀)) 0)).trans (Set.subset_union_right
    (s := w623496 (p ^ (f + i')) 0) (t := _ ∪ ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, w623496 (p ^ (f + i)) (τ m)))
  have s₁ := (Set.subset_union_right (s := w623496 (p ^ (f + i₀)) 0)).trans (Set.subset_union_right
    (s := w623496 (p ^ (f + i')) 0) (t := _ ∪ ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, w623496 (p ^ (f + i)) (τ m)))
  refine (w293013 h C h₁ h₂ hτ hc hX hXe subset_rfl
    (fun k => Set.subset_biUnion_of_mem (u := fun m => w623496 (p ^ (f + i)) (τ m)) (abs_le.1 (C.w206267 k)))
    Set.subset_union_left s₀ s₁ (hi₁ i (by omega)) (hi₂ i' (by omega)) (b₀ _ _ _ C s₀) (b₁ _ _ _ C s₁)).trans ?_
  rw [← hL, mul_div_cancel₀ _ hL'.ne']
  linarith [le_ciSup bdd i']
end w357961.w080701.v687446

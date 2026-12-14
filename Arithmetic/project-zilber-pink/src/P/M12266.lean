module

public import P.M50273
public import P.M51411

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.v687446
open w903466 w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {α α' : M.F} (h : w560912.w880964 α α') {ϱ : ℕ}

def w512819 (ϱ f : ℕ) (x : w775528 (w143928.v254319 K p) M) (i : ℕ) : ℝ :=
  w476332 (fun n => (w231339 p h f 0 ϱ).z'.step n) (Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (w775528.w639134 (f + i) (0 : K) (w231339 p h (f + i) 0 ϱ) x)

theorem w293013 {I : Type} [Fintype I] {e c : w904492.v174840 M} {Γ Γ₀ Γ₁ : Set ℝ}
    (C : w289150 e α α' ϱ Γ I) (h₁ : w560912.w746031 e.z e.z' α) (h₂ : w560912.w746031 e.z e.z' α')
    {f i₀ i i' : ℕ} {τ : ℤ → ℝ} (hτ : ∀ m, τ m ∈ Set.Ico (0 : ℝ) 1)
    (hc : w352155 e c fun m => w231339 p h (f + i) (τ m) ϱ) {X : w657597 M} (hX : X.w015542)
    (hXe : ∀ u : M.tov747052.w775052, (∀ S, w560912.w911999 e.z e.z' S → S.v945542 u ≤ S) →
      ∀ q, (X.b q).v945542 u ≤ X.b q)
    (g₀ : w623496 (p ^ (f + i₀)) 0 ⊆ Γ₀) (g₁ : ∀ k, w623496 (p ^ (f + i)) (τ (C.m k)) ⊆ Γ₁)
    (g' : w623496 (p ^ (f + i')) 0 ⊆ Γ) (s₀ : Γ₀ ⊆ Γ) (s₁ : Γ₁ ⊆ Γ) {δ₀ δ₁ β : ℝ}
    (hδ₀ : 2 / ((p ^ i : ℕ) : ℝ) ≤ δ₀) (hδ₁ : 2 / ((p ^ i' : ℕ) : ℝ) ≤ δ₁)
    (b₀ : val (C.E (C.v746011 Γ₀ δ₀)) ≤ β) (b₁ : val (C.E (C.v746011 Γ₁ δ₁)) ≤ β) :
    w919496.v560712 (w775528.w639134 (f + i') (0 : K) (w231339 p h (f + i') 0 ϱ) (w775528.gen (w143928.v254319 K p) f X hX))
      ((w231339 p h (f + i') 0 ϱ).w888118 Unit
        (w775528.w639134 (f + i) (0 : K) c (w775528.gen (w143928.v254319 K p) f X hX))) ≤
      (8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1)) * β +
        2 * (w512819 h ϱ f (w775528.gen (w143928.v254319 K p) f X hX) i' -
          w512819 h ϱ f (w775528.gen (w143928.v254319 K p) f X hX) i₀) := by
  have hN : (1 : ℝ) ≤ (p : ℝ) ^ f := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
  have hp : ∀ n, 0 < p ^ n := fun n => pow_pos (Fact.out : p.Prime).pos n
  have cast : ∀ n, (p : ℝ) ^ (f + n) = (p : ℝ) ^ f * ((p ^ n : ℕ) : ℝ) := fun n => by
    push_cast; ring
  let x : I → ℤ := fun k => ⌊(p : ℝ) ^ f * C.a k⌋
  let w₀ : I → ℤ := fun k => v219170 (p ^ i₀) 0 ((p : ℝ) ^ f * C.a k)
  let w : I → ℤ := fun k => v219170 (p ^ i) (τ (C.m k)) ((p : ℝ) ^ f * C.a k)
  let w' : I → ℤ := fun k => v219170 (p ^ i') 0 ((p : ℝ) ^ f * C.a k)
  have hx : ∀ k, |x k| ≤ (ϱ * p ^ f : ℕ) := C.w679309 (p := p) f
  have hY : C.w441683 C.m (C.w332864 x (ϱ * p ^ f) (X.w324956 (w004295 (0 : K)) _)) :=
    w478601.w652548 fun n => w354074 X (by rw [w478601.w516006, Set.inter_self])
      (fun q => w166061.2 (hXe _ (C.w990904 n) q)) _ _
  have r' := C.w477623 h h₁ h₂ f i' g'
  obtain ⟨c₂, hc₂⟩ := C.w823411 fun k => (p ^ i : ℕ) * x k + w k
  have e₀ := w478601.w297177 p (w := w₀) hx f i₀ hX (fun k => w960225 (hp i₀) le_rfl _)
    (C.w477623 h h₁ h₂ f i₀ (g₀.trans s₀))
  have e' := w478601.w297177 p (w := w') hx f i' hX (fun k => w960225 (hp i') le_rfl _) r'
  have e₂ := w478601.w297177 p (w := w) hx f i hX (fun k => w960225 (hp i) (hτ _).1 _) hc₂
  have w652731 := C.w721739 (f := fun m k => ⌊(p : ℝ) ^ (f + i) * C.a k + τ m⌋) hc fun k =>
      C.w823807 h h₁ h₂ (f + i) (hτ _) ((g₁ k).trans s₁)
  have w305471 := C.w822391 hc₂ w652731 (fun k hk =>
      (C.w386101 hN (hp i) (hτ _) ((w598410 p f i₀).trans g₀) hδ₀ hk).symm.trans
        (by congr 1; rw [cast]; ring)) (X.pull (w353012 K p i)) (γ := w004295 (0 : K))
    (by simp [w554659])
  simp only [← w583168 p f i hX, e₂] at w305471
  have w912417 : ∀ n : ℤ, (w231339 p h f 0 ϱ).z'.step n = C.E {k | n ≤ (-x) k} := fun n => by
    simpa [x, le_neg (a := n)] using (C.w823807 h h₁ h₂ f (θ := 0) ⟨le_rfl, one_pos⟩
      ((w598410 p f i').trans g')).w979995 (-n)
  have core := C.w571075 (w₀ := w₀) (w := w) (w' := w') hY
    (fun k => Finset.mem_Icc.2 (abs_le.1 ((abs_neg (x k)).trans_le (hx k))))
    (c' := fun k => (p ^ i' : ℕ) * x k + w' k)
    (fun k l e => by simp only [x] at e ⊢; simp only [e, add_le_add_iff_left])
    (C.w925762 hN (hp i) (hp i') (θ := τ) (θ' := fun _ => 0) (fun _ => ⟨le_rfl, one_pos⟩)
      (fun k => by rw [← cast]; exact g₁ k) hδ₁)
    (C.w925762 hN (hp i₀) (hp i) (Γ₀ := Γ₀) (θ := fun _ => 0) (θ' := τ) hτ
      (fun _ => by rw [← cast]; exact g₀) hδ₀)
  have hcard : ((Finset.Icc (-(ϱ * p ^ f : ℕ) : ℤ) (ϱ * p ^ f : ℕ)).card : ℝ) =
      2 * ((ϱ * p ^ f : ℕ) : ℝ) + 1 := by
    rw [Int.card_Icc]; norm_cast; omega
  rw [hcard] at core
  simp only [w512819, w912417]
  rw [r'.w888118, e', e₀]
  refine (w919496.w654087 _ _ _).trans
    ((add_le_add core ((C.w335195 _ _ _).trans w305471)).trans ?_)
  nlinarith [(by positivity : (0 : ℝ) ≤ (ϱ * p ^ f : ℕ))]

theorem w159170 (ϱ f : ℕ) {X : w657597 M} (hX : X.w015542) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ (e c : w904492.v174840 M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.tov747052.w775052, (∀ S, w560912.w911999 e.z e.z' S → S.v945542 u ≤ S) →
        ∀ q, (X.b q).v945542 u ≤ X.b q) →
      w560912.w746031 e.z e.z' α → w560912.w746031 e.z e.z' α' → w352155 e c (fun m => w231339 p h j (τ m) ϱ) →
        ∀ᶠ j' in atTop,
        w919496.v560712 (w775528.w639134 j' (0 : K) (w231339 p h j' 0 ϱ) (w775528.gen (w143928.v254319 K p) f X hX))
          ((w231339 p h j' 0 ϱ).w888118 Unit (w775528.w639134 j (0 : K) c (w775528.gen (w143928.v254319 K p) f X hX))) ≤
            η := by
  have w376869 : 0 < η / 8 := by positivity
  obtain ⟨i₀, hi₀⟩ := (frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop
    (f := w512819 h ϱ f (w775528.gen (w143928.v254319 K p) f X hX)) fun i => by
      unfold w512819 w476332; exact Finset.sum_nonneg fun n _ => w694147.w919790 _)
    (sub_lt_self _ w376869)).exists
  have ev := eventually_lt_of_limsup_lt (f := atTop) (lt_add_of_pos_right _ w376869)
    (isBoundedUnder_of (u := w512819 h ϱ f (w775528.gen (w143928.v254319 K p) f X hX))
      ⟨_, fun i => w198770 _ _ _⟩)
  obtain ⟨β, hβ, w326949⟩ := exists_pos_mul_lt (half_pos hη) (8 + 16 * (2 * ((ϱ * p ^ f : ℕ) : ℝ) + 1))
  have w111296 := w333443 (w654653 p (f + i₀)) 0 (-(ϱ : ℝ)) (ϱ + 1)
  obtain ⟨δ₀, hδ₀, hb₀⟩ := w171239 α α' ϱ w111296 hβ
  obtain ⟨i₁, hi₁⟩ := w853862 p hδ₀
  filter_upwards [eventually_ge_atTop (f + i₁)] with j hj e c τ hτ hXe h₁ h₂ hc
  obtain ⟨i, rfl⟩ : ∃ i, j = f + i := ⟨j - f, by omega⟩
  obtain ⟨Γ₁, w342715, g₁⟩ : ∃ Γ₁ : Set ℝ, (Γ₁ ∩ Set.Icc (-(ϱ : ℝ)) (ϱ + 1)).Finite ∧
      ∀ m : ℤ, |m| ≤ e.R → w623496 ((p : ℝ) ^ (f + i)) (τ m) ⊆ Γ₁ :=
    ⟨⋃ m ∈ Finset.Icc (-(e.R : ℤ)) e.R, w623496 ((p : ℝ) ^ (f + i)) (τ m), by
      rw [Set.iUnion₂_inter]
      exact (Finset.finite_toSet _).biUnion fun m _ => w333443 (w654653 p _) _ _ _,
      fun m hm => Set.subset_iUnion₂_of_subset m (Finset.mem_Icc.2 (abs_le.1 hm)) subset_rfl⟩
  obtain ⟨δ₁, hδ₁, hb₁⟩ := w171239 α α' ϱ w342715 hβ
  obtain ⟨i₂, hi₂⟩ := w853862 p hδ₁
  filter_upwards [eventually_ge_atTop (f + max i₂ i₀), (tendsto_sub_atTop_nat f).eventually ev]
    with j' hj' hu'
  obtain ⟨i', rfl⟩ : ∃ i', j' = f + i' := ⟨j' - f, by omega⟩
  simp only [Nat.add_sub_cancel_left] at hu'
  obtain ⟨I, _, ⟨C⟩⟩ := w196662 p h ϱ e h₁ h₂ (Γ := w623496 ((p : ℝ) ^ (f + i')) 0 ∪
    w623496 ((p : ℝ) ^ (f + i₀)) 0 ∪ Γ₁) (.subset (by
      simp only [Set.union_inter_distrib_right]
      exact ((w333443 (w654653 p _) 0 _ _).union w111296).union w342715)
        (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc le_rfl (by linarith))))
  refine (w293013 h C h₁ h₂ hτ hc hX hXe subset_rfl (fun k => g₁ _ (C.w206267 k))
    (fun _ ht => .inl (.inl ht)) (fun _ ht => .inl (.inr ht)) (fun _ ht => .inr ht)
    (hi₁ i (by omega)) (hi₂ i' (by omega)) (hb₀ e _ I C fun _ ht => .inl (.inr ht))
    (hb₁ e _ I C fun _ ht => .inr ht)).trans ?_
  linarith
end w357961.w080701.v687446

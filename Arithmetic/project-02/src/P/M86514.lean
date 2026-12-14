module

public import P.M05191
import P.M10131
import P.M20074

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {B : Type} [Fintype B] [DecidableEq B]

structure w974874 (B : Type) : Type 1 where
  A : Type
  C : Type
  J : Type
  [w853112 : Fintype A]
  [w757402 : DecidableEq A]
  [w512682 : Fintype C]
  [w024585 : DecidableEq C]
  [w352823 : Fintype J]
  [w122275 : DecidableEq J]
  node : A → B
  pos : A → v297605
  w263723 : A → Option C
  w120581 : C → B
  w392221 : J → A
  w522467 : J → C
  w555256 : J → v297605
  γ : J → ℝ
  pt : B → Bool

attribute [instance] w974874.w853112 w974874.w757402 w974874.w512682 w974874.w024585 w974874.w352823 w974874.w122275

namespace w974874
variable (D : w974874 B)

def v048733 (b : B) : Set v297605 := v746049 D.node D.pos b
def w860584 (j : D.J) : B := D.node (D.w392221 j)
def v725453 (j : D.J) : ℝ := dist (D.pos (D.w392221 j)) (D.w555256 j)
def w476309 (i : D.C) : ℝ := ∑ j with D.w522467 j = i, D.γ j
def w578634 (j : D.J) (t : ℝ) : v297605 := AffineMap.lineMap (D.pos (D.w392221 j)) (D.w555256 j) t
def w268908 (t : D.J → ℝ) (b : B) : Set v297605 :=
  D.pos '' {a | D.node a = b ∧ D.w263723 a = none} ∪ (fun j => D.w578634 j (t j)) '' {j | D.w860584 j = b}
def w433116 (i : D.C) : Set v297605 :=
  D.pos '' {a | D.node a = D.w120581 i ∧ D.w263723 a ≠ some i} ∪ D.w555256 '' {j | D.w522467 j = i}
def w834556 (a : D.A) : Prop := D.w263723 a ≠ none ∨ D.pt (D.node a) = true

structure w767388 (ε γ₀ : ℝ) : Prop where
  w069986 : Function.Surjective D.node
  w066481 : ∀ a i, D.w263723 a = some i → D.node a = D.w120581 i
  w434994 : ∀ j, D.w263723 (D.w392221 j) = some (D.w522467 j)
  w872708 : ∀ i, D.pt (D.w120581 i) = false
  w149532 : ∀ b, D.pt b = true → w772680 (D.v048733 b) = 0
  w839152 : ∀ j, D.w555256 j ∈ convexHull ℝ (D.v048733 (D.w860584 j))
  w799936 : ∀ j, 0 < D.v725453 j
  w549927 : ∀ j, 0 ≤ D.γ j
  w160781 : ∀ i, γ₀ ≤ D.w476309 i
  lin : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) → ∀ b,
    w772680 (D.v048733 b) - ∑ j with D.w860584 j = b, t j * D.γ j ≤ w772680 (D.w268908 t b)
  rem : ∀ i, w772680 (D.w433116 i) ≤ w772680 (D.v048733 (D.w120581 i)) - D.w476309 i
  small : ∑ i, w772680 (D.pos '' {a | D.w263723 a = some i}) ≤ ε
  w784104 : ∀ b, (∃ a, D.node a = b ∧ D.w834556 a) ∧ w772680 (D.v048733 b) - ε ≤ w772680 (D.pos '' {a | D.node a = b ∧ D.w834556 a})

end w974874

section w189428
open w038478
variable {K : B → Set v297605} {ε r γ₀ : ℝ} {P : B → Finset v297605}

private theorem w030447 (hC : w891917 K ε P r γ₀) (V : B → Finset v297605) :
    ∃ w263723 : (Σ b, V b) → Option (Σ b, P b),
      ∀ a i, w263723 a = some i ↔ a.1 = i.1 ∧ (a.2 : v297605) ∈ Metric.ball (i.2 : v297605) r := by
  classical
  refine ⟨fun a => if h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : v297605) ∈ Metric.ball (i.2 : v297605) r then some h.choose
    else none, fun a i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · beta_reduce at hi
    split_ifs at hi with h
    exact Option.some.inj hi ▸ h.choose_spec
  · have h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : v297605) ∈ Metric.ball (i.2 : v297605) r := ⟨i, hi⟩
    have huniq : ∀ i' : Σ b, P b, a.1 = i'.1 ∧ (a.2 : v297605) ∈ Metric.ball (i'.2 : v297605) r → i' = i := by
      obtain ⟨b, p, hp⟩ := i
      rintro ⟨b', p', hp'⟩ ⟨hb', hd'⟩
      obtain rfl : b = b' := hi.1.symm.trans hb'
      by_contra w713276
      have w965006 := hC.w560302 b p' hp' p hp fun hpp => w713276 (by subst hpp; rfl)
      linarith [dist_triangle_left p' p (a.2 : v297605), Metric.mem_ball.1 hd', Metric.mem_ball.1 hi.2]
    simp only [h, dite_true, huniq _ h.choose_spec]

private theorem w284972 (hC : w891917 K ε P r γ₀) (hε : 0 < ε) (hK : ∀ b, Bornology.IsBounded (K b))
    (V : B → Finset v297605) (w713276 : ∀ b, (V b).Nonempty) (w161318 : ∀ b, P b ⊆ V b) (hVK : ∀ b, (V b : Set v297605) ⊆ K b)
    (w365556 : ∀ b, w772680 (K b) - γ₀ ≤ w772680 (V b)) (hout : ∀ b, ∀ p ∈ P b, ∃ q ∈ V b, q ∉ Metric.ball p r) :
    ∃ D : w974874 B, D.w767388 ε γ₀ ∧ ∀ b, D.v048733 b = V b := by
  classical
  obtain ⟨w263723, hcap⟩ := w030447 hC V
  let pos : (Σ b, V b) → v297605 := fun a => a.2
  have w425901 : ∀ a : Σ b, V b, pos a ∈ K a.1 := fun a => hVK a.1 a.2.2
  have w363338 : ∀ b, pos '' {a | a.1 = b} = V b := fun b => Set.Subset.antisymm
    (by rintro _ ⟨a, rfl, rfl⟩; exact a.2.2) fun q hq => ⟨⟨b, q, hq⟩, rfl, rfl⟩
  have w018716 : Function.Surjective (Sigma.fst : (Σ b, V b) → B) := fun b => ⟨⟨b, _, (w713276 b).choose_spec⟩, rfl⟩
  have w169383 : ∀ (i : Σ b, P b) a, a ∈ w820286 Sigma.fst w263723 Sigma.fst i ↔
      a.1 = i.1 ∧ pos a ∉ Metric.ball (i.2 : v297605) r := fun i a =>
    and_congr_right fun ha => by simp only [ne_eq, hcap, ha, true_and, pos]
  choose k hk using fun b => w197682 pos (Set.toFinite {a : Σ b, V b | a.1 = b}) (w018716 b)
  choose x hx using fun i : Σ b, P b => w197682 pos (Set.toFinite (w820286 Sigma.fst w263723 Sigma.fst i)) <|
    let ⟨q, hq, w884245⟩ := hout i.1 i.2 i.2.2
    ⟨⟨i.1, q, hq⟩, (w169383 _ _).2 ⟨rfl, w884245⟩⟩
  have hM : w791470 Sigma.fst pos w263723 Sigma.fst k x := ⟨fun a i h => ((hcap a i).1 h).1, hk, hx⟩
  have := Pair.v327114 (node := Sigma.fst) (w263723 := w263723) (w120581 := Sigma.fst)
  let _ := Fintype.ofFinite (Pair Sigma.fst w263723 Sigma.fst)
  let D : w974874 B :=
    { A := Σ b, V b, C := Σ b, P b, J := Pair Sigma.fst w263723 Sigma.fst, node := Sigma.fst, pos := pos,
      w263723 := w263723, w120581 := Sigma.fst, w392221 := Pair.w392221, w522467 := Pair.w730013, w555256 := fun j => pos j.w139685,
      γ := fun j => j.v668546 pos k x, pt := fun b => decide (K b).Subsingleton }
  have hγ : ∀ i, D.w476309 i = w772680 (D.v048733 i.1) - w772680 (pos '' w820286 Sigma.fst w263723 Sigma.fst i) := hM.w793750
  have w167635 : ∀ b, (K b).Subsingleton → w772680 (D.v048733 b) = 0 := fun b hb => by
    obtain ⟨q, hq⟩ := w713276 b
    have hsub : (V b : Set v297605).Subsingleton := hb.anti (hVK b)
    exact (congrArg w772680 ((w363338 b).trans (hsub.eq_singleton_of_mem hq))).trans (w809100 q)
  have w817746 : ∀ b p (hp : p ∈ P b), D.w834556 ⟨b, p, w161318 b hp⟩ := fun b p hp => Or.inl <| by
    have : w263723 ⟨b, p, w161318 b hp⟩ = some ⟨b, p, hp⟩ := (hcap _ _).2 ⟨rfl, Metric.mem_ball_self hC.r_pos⟩
    exact this.trans_ne (Option.some_ne_none _)
  refine ⟨D, ⟨w018716, hM.w066481, Pair.w695425, fun i => ?_, fun b hb => w167635 b (of_decide_eq_true hb),
    fun j => ?_, fun j => ?_, hM.v508280, fun i => ?_, fun t _ b => hM.v957874 t b, fun i => ?_, ?_,
    fun b => ?_⟩, w363338⟩
  ·
    exact decide_eq_false fun hb => eq_empty_iff_forall_notMem.1 (hC.point i.1 hb) _ i.2.2
  ·
    exact subset_convexHull ℝ _ ⟨j.w139685, j.w824674.1.trans (hM.w395916 j).symm, rfl⟩
  ·
    refine dist_pos.2 fun heq => ((w169383 _ _).1 j.w824674).2 ?_
    exact (show pos j.w392221 = pos j.w139685 from heq) ▸ ((hcap _ _).1 j.w695425).2
  ·
    have w220781 : w772680 (pos '' w820286 Sigma.fst w263723 Sigma.fst i) ≤ w772680 (K i.1 \ Metric.ball i.2 r) := by
      refine w217900 ?_ ((hK i.1).subset Set.sdiff_subset)
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨((w169383 _ _).1 ha).1 ▸ w425901 a, ((w169383 _ _).1 ha).2⟩
    have hV : w772680 (D.v048733 i.1) = w772680 (V i.1) := congrArg w772680 (w363338 i.1)
    linarith [hγ i, hC.w938749 i.1 i.2 i.2.2, w365556 i.1]
  ·
    have w220781 : D.w433116 i = pos '' w820286 Sigma.fst w263723 Sigma.fst i := by
      refine Set.union_eq_self_of_subset_right ?_
      rintro _ ⟨j, rfl, rfl⟩
      exact ⟨j.w139685, j.w824674, rfl⟩
    rw [w220781, hγ, sub_sub_cancel]
  ·
    have w503241 : ∀ i : Σ b, P b, w772680 (pos '' {a | w263723 a = some i}) ≤ Real.pi * r := fun i => by
      have h := w268418 (K := pos '' {a | w263723 a = some i}) (K' := {(i.2 : v297605)})
        Bornology.isBounded_singleton hC.r_pos.le
        (by rintro _ ⟨a, ha, rfl⟩; exact ⟨_, rfl, (Metric.mem_ball.1 ((hcap a i).1 ha).2).le⟩)
      rwa [w809100, zero_add] at h
    refine (sum_le_card_nsmul univ _ _ fun i _ => w503241 i).trans ?_
    simpa using hC.small
  ·
    have w700477 : Bornology.IsBounded (pos '' {a | a.1 = b ∧ D.w834556 a}) := (Set.toFinite _).isBounded
    by_cases hb : (K b).Subsingleton
    · obtain ⟨a, rfl⟩ := w018716 b
      exact ⟨⟨a, rfl, Or.inr (decide_eq_true hb)⟩, by linarith [w167635 _ hb, w849396 w700477]⟩
    · obtain ⟨⟨p, hp⟩, w491845⟩ := hC.full b hb
      have h1 : w772680 (D.v048733 b) ≤ w772680 (K b) := w217900 ((w363338 b).subset.trans (hVK b)) (hK b)
      have h2 : w772680 (P b) ≤ w772680 (pos '' {a | a.1 = b ∧ D.w834556 a}) :=
        w217900 (fun q hq => ⟨⟨b, q, w161318 b hq⟩, ⟨rfl, w817746 b q hq⟩, rfl⟩) w700477
      exact ⟨⟨_, rfl, w817746 b p hp⟩, by linarith⟩

end w189428

theorem w137770 (K : B → Set v297605) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ γ₀ > 0, ∀ S : B → Finset v297605, (∀ b, (S b : Set v297605) ⊆ K b) →
      ∃ D : w974874 B, D.w767388 ε γ₀ ∧ ∀ b, (S b : Set v297605) ⊆ D.v048733 b ∧ D.v048733 b ⊆ K b := by
  have hK' : ∀ b, (K b).Nonempty ∧ IsCompact (K b) := fun b => ⟨(hK b).1, (hK b).2.1⟩
  obtain ⟨P, r, γ₀, hC⟩ := w038478.w067868 K hK' hε
  refine ⟨γ₀, hC.w104467, fun S hS => ?_⟩
  choose V w713276 w939350 w161318 hVK w365556 hout using hC.w663919 hK' S hS
  obtain ⟨D, hD, w363338⟩ := w284972 hC hε (fun b => (hK b).2.1.isBounded) V w713276 w161318 hVK w365556 hout
  exact ⟨D, hD, fun b => w363338 b ▸ ⟨coe_subset.2 (w939350 b), hVK b⟩⟩

end w357961.v174784

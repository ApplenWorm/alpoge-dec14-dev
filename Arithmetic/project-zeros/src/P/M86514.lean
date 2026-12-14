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
  w784104 : ∀ b, (∃ a, D.node a = b ∧ D.w834556 a) ∧
    w772680 (D.v048733 b) - ε ≤ w772680 (D.pos '' {a | D.node a = b ∧ D.w834556 a})

end w974874

section w189428
open w038478
variable {K : B → Set v297605} {ε r γ₀ : ℝ} {P : B → Finset v297605}

private theorem w030447 (hC : w891917 K ε P r γ₀) (V : B → Finset v297605) :
    ∃ w263723 : (Σ b, V b) → Option (Σ b, P b),
      ∀ a i, w263723 a = some i ↔ a.1 = i.1 ∧ (a.2 : v297605) ∈ Metric.ball (i.2 : v297605) r := by
  classical
  have uniq : ∀ (a : Σ b, V b) (i i' : Σ b, P b),
      a.1 = i.1 ∧ (a.2 : v297605) ∈ Metric.ball (i.2 : v297605) r →
      a.1 = i'.1 ∧ (a.2 : v297605) ∈ Metric.ball (i'.2 : v297605) r → i = i' := by
    rintro ⟨b, v⟩ ⟨c, p, hp⟩ ⟨c', q, hq⟩ ⟨rfl, h⟩ ⟨rfl, h'⟩
    rw [Metric.mem_ball] at h h'
    by_contra w713276
    have hpq : p ≠ q := fun e => w713276 (by subst e; rfl)
    linarith [hC.w560302 _ p hp q hq hpq, dist_triangle_left p q (v : v297605)]
  refine ⟨fun a => if h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : v297605) ∈ Metric.ball (i.2 : v297605) r
    then some h.choose else none, fun a i => ?_⟩
  dsimp only
  by_cases h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : v297605) ∈ Metric.ball (i.2 : v297605) r
  · rw [dif_pos h, Option.some_inj]
    exact ⟨fun e => (by subst e; exact h.choose_spec), fun hi => uniq a _ _ h.choose_spec hi⟩
  · rw [dif_neg h]
    exact ⟨fun e => (nomatch e), fun hi => (h ⟨i, hi⟩).elim⟩

private theorem w284972 (hC : w891917 K ε P r γ₀) (hε : 0 < ε)
    (hK : ∀ b, Bornology.IsBounded (K b)) (V : B → Finset v297605) (w713276 : ∀ b, (V b).Nonempty)
    (w161318 : ∀ b, P b ⊆ V b) (hVK : ∀ b, (V b : Set v297605) ⊆ K b)
    (w365556 : ∀ b, w772680 (K b) - γ₀ ≤ w772680 (V b))
    (hout : ∀ b, ∀ p ∈ P b, ∃ q ∈ V b, q ∉ Metric.ball p r) :
    ∃ D : w974874 B, D.w767388 ε γ₀ ∧ ∀ b, D.v048733 b = V b := by
  classical
  obtain ⟨w263723, hcap⟩ := w030447 hC V
  let pos : (Σ b, V b) → v297605 := fun a => a.2
  have w363338 : ∀ b, pos '' {a | a.1 = b} = V b := fun b => by
    ext q
    refine ⟨?_, fun hq => ⟨⟨b, q, hq⟩, rfl, rfl⟩⟩
    rintro ⟨⟨c, v, w573381⟩, rfl, rfl⟩
    exact w573381
  have w700477 : ∀ T, Bornology.IsBounded (pos '' T) := fun T => ((Set.toFinite T).image _).isBounded
  have w925635 : ∀ b, {a : Σ b, V b | a.1 = b}.Nonempty := fun b =>
    let ⟨v, w573381⟩ := w713276 b; ⟨⟨b, v, w573381⟩, rfl⟩
  have w817746 : ∀ b, ∀ p (hp : p ∈ P b), w263723 ⟨b, p, w161318 b hp⟩ ≠ none := fun b p hp => by
    rw [(hcap _ ⟨b, p, hp⟩).2 ⟨rfl, Metric.mem_ball_self hC.r_pos⟩]
    exact Option.some_ne_none _
  have w454521 : ∀ i : Σ b, P b, (w820286 Sigma.fst w263723 Sigma.fst i).Nonempty := fun i => by
    obtain ⟨q, hq, hqr⟩ := hout i.1 i.2 i.2.2
    exact ⟨⟨i.1, q, hq⟩, rfl, fun h => hqr ((hcap _ _).1 h).2⟩
  choose k hk using fun b => w197682 pos (Set.toFinite _) (w925635 b)
  choose x hx using fun i => w197682 pos (Set.toFinite _) (w454521 i)
  have hM : w791470 Sigma.fst pos w263723 Sigma.fst k x :=
    ⟨fun a i h => ((hcap a i).1 h).1, hk, hx⟩
  letI : Fintype (Pair (Sigma.fst : (Σ b, V b) → B) w263723 Sigma.fst) :=
    @Fintype.ofFinite _ Pair.v327114
  refine ⟨{
      A := (Σ b, V b), C := (Σ b, P b), J := Pair (Sigma.fst : (Σ b, V b) → B) w263723 Sigma.fst,
      node := Sigma.fst, pos := pos, w263723 := w263723, w120581 := Sigma.fst, w392221 := Pair.w392221,
      w522467 := Pair.w730013, w555256 := fun j => pos j.w139685, γ := fun j => j.v668546 pos k x,
      pt := fun b => decide (K b).Subsingleton },
    ⟨fun b => w925635 b, fun a i h => ((hcap a i).1 h).1, fun j => j.w695425, fun i =>
      decide_eq_false fun hs => Finset.ne_empty_of_mem i.2.2 (hC.point _ hs), fun b hb => ?_,
      fun j => subset_convexHull ℝ _ ⟨j.w139685, j.w824674.1.trans (hM.w395916 j).symm, rfl⟩, fun j => ?_,
      fun j => hM.v508280 j, fun i => ?_, fun t _ b => hM.v957874 t b, fun i => ?_, ?_,
      fun b => ?_⟩, fun b => w363338 b⟩
  · obtain ⟨v, w573381⟩ := w713276 b
    dsimp only [w974874.v048733, v746049]
    rw [w363338, ((of_decide_eq_true hb).anti (hVK b)).eq_singleton_of_mem w573381, w809100]
  · refine dist_pos.2 fun he => j.w824674.2 ((hcap _ _).2 ⟨j.w824674.1, ?_⟩)
    rw [← show (j.w392221.2 : v297605) = j.w139685.2 from he]
    exact ((hcap _ _).1 j.w695425).2
  · dsimp only [w974874.w476309]
    rw [hM.w793750 i, w363338]
    refine le_trans ?_ (sub_le_sub_left (w217900 ?_
      ((hK i.1).subset (Set.diff_subset (t := Metric.ball (i.2 : v297605) r)))) _)
    · linarith [w365556 i.1, hC.w938749 i.1 i.2 i.2.2]
    · rintro _ ⟨⟨c, v, w573381⟩, ⟨rfl, hc⟩, rfl⟩
      exact ⟨hVK _ w573381, fun hb => hc ((hcap _ _).2 ⟨rfl, hb⟩)⟩
  · dsimp only [w974874.w433116, w974874.v048733, w974874.w476309, v746049]
    rw [hM.w793750 i, sub_sub_cancel]
    refine (congrArg w772680 (Set.union_eq_left.2 ?_)).le
    rintro _ ⟨j, rfl, rfl⟩
    exact ⟨j.w139685, j.w824674, rfl⟩
  · refine (Finset.sum_le_sum (g := fun _ => Real.pi * r) fun i _ => ?_).trans
      (le_of_eq_of_le ?_ hC.small)
    · refine (w268418 (Bornology.isBounded_singleton (x := (i.2 : v297605))) hC.r_pos.le
        ?_).trans (by rw [w809100, zero_add])
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨_, rfl, (Metric.mem_ball.1 ((hcap a i).1 ha).2).le⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sigma, Fintype.card_coe,
        nsmul_eq_mul, Nat.cast_sum]
  · dsimp only [w974874.v048733, v746049]
    rw [w363338]
    by_cases hs : (K b).Subsingleton
    · obtain ⟨a, ha⟩ := w925635 b
      obtain ⟨v, w573381⟩ := w713276 b
      refine ⟨⟨a, ha, Or.inr (decide_eq_true (by subst ha; exact hs))⟩, ?_⟩
      rw [(hs.anti (hVK b)).eq_singleton_of_mem w573381, w809100]
      exact le_trans (by linarith) (w849396 (w700477 _))
    · obtain ⟨⟨p, hp⟩, w491845⟩ := hC.full b hs
      refine ⟨⟨⟨b, p, w161318 b hp⟩, rfl, Or.inl (w817746 b p hp)⟩,
        le_trans ?_ (w217900 (K := P b) (fun q hq => ?_) (w700477 _))⟩
      · linarith [w217900 (hVK b) (hK b)]
      · exact ⟨⟨b, q, w161318 b hq⟩, ⟨rfl, Or.inl (w817746 b q hq)⟩, rfl⟩

end w189428

theorem w137770 (K : B → Set v297605)
    (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ γ₀ > 0, ∀ S : B → Finset v297605, (∀ b, (S b : Set v297605) ⊆ K b) →
      ∃ D : w974874 B, D.w767388 ε γ₀ ∧ ∀ b, (S b : Set v297605) ⊆ D.v048733 b ∧ D.v048733 b ⊆ K b := by
  classical
  have hK' : ∀ b, (K b).Nonempty ∧ IsCompact (K b) := fun b => ⟨(hK b).1, (hK b).2.1⟩
  obtain ⟨P, r, γ₀, hC⟩ := w038478.w067868 K hK' hε
  refine ⟨γ₀, hC.w104467, fun S hS => ?_⟩
  choose V w713276 w939350 w161318 hVK w365556 hout using hC.w663919 hK' S hS
  obtain ⟨D, hD, w573381⟩ :=
    w284972 hC hε (fun b => (hK b).2.1.isBounded) V w713276 w161318 hVK w365556 hout
  exact ⟨D, hD, fun b => by rw [w573381]; exact ⟨Finset.coe_subset.2 (w939350 b), hVK b⟩⟩

end w357961.v174784

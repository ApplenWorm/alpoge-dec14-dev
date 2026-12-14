import P.M60356
import P.M33362

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : w322504.{0} (w702044 p)} {κ : ℝ} {X : w248723 m Ω κ}

def w684909 (O : w585063 X) (v : w844553 p) (j : ℕ) (y : Ω.F) : Prop :=
  X.Over {N | w858603 1 0 N} y ∧
    (y ⊞₂ X.ζ (v642264 (v663444 0) (m + 1 - j))) ⊞₂ X.ζ (v657442 (v663444 0)) =
        O.pt ((p : v608917 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (v657442 (v663444 0))

def w151472 (g : w234091 p m) (i : ℕ) : Prop := ∀ l, g.1 (v663444 l) = v663444 (Equiv.swap 0 i l)

end w439130.w906888.w565755.v084879

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444)

def w411148 : Prop := ∀ (L : Type) [w694147 L] (x y : w560912 L), w623087 x y 0 → x = y

def w829594 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ)
    (X : w248723 m Ω κ) (x y : Ω.F) (k : ℕ) (c : ℝ),
  k ≤ m + 1 → X.Over {N | w858603 1 0 N} x → X.Over {N | w858603 1 0 N} y →
  w623087 ((x ⊞₂ X.ζ (v642264 (v663444 0) k)) ⊞₂ X.ζ (v657442 (v663444 0)))
      ((y ⊞₂ X.ζ (v642264 (v663444 0) k)) ⊞₂ X.ζ (v657442 (v663444 0))) c → w623087 x y c

def w581356 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ)
    (X : w248723 m Ω κ) (𝒩 : Set (w943200 p m)) (x : ℕ → Ω.F) (y : Ω.F),
  (∀ D, X.Over 𝒩 (x D)) → w775657 p x y → X.Over 𝒩 y

def w200943 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : w844553 p), w 0 = 0 →
  ∃ u : List (w617383 p m × w702044 p), (∀ l ∈ u, l.1 0 = 0) ∧ (w658767 u).v341837 (m + 1) w

def w390160 : Prop := w521680 → w200943 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ)
    (Ω : w322504.{0} (w702044 p)) (κ : ℝ) (X : w248723 m Ω κ) (O : w585063 X) (w w' : w844553 p),
  w 0 = 0 → w' 0 = 0 → w.v341837 (m + 1) w' → O.pt w = O.pt w'

def w632659 : Prop := w521680 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ)
    (X : w248723 m Ω κ) (O : w585063 X) (a : w617383 p m) (j : ℕ),
  a 0 = 0 → w820074 a → j ≤ m + 1 → w684909 O (w018176 a) j (X.ζ (v642264 a j))

def w139229 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ)
    (X : w248723 m Ω κ) (O : w585063 X) (g : w234091 p m) (v : w844553 p) (j : ℕ) (y : Ω.F),
  v 0 = 0 → g.1 (v663444 0) = v663444 0 → v481252 g (hyp 1 0) = hyp 1 0 → w684909 O v j y →
      w684909 O (w988010 g v) j (X.a g • y)

def w460633 : Prop := w521680 → w829594 → w581356 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ)
    (Ω : w322504.{0} (w702044 p)) (κ : ℝ) (X : w248723 m Ω κ) (O : w585063 X) (a : ℕ) (t : (w702044 p)ˣ)
  (v : w844553 p) (j : ℕ) (y : Ω.F), a ≠ 0 → v 0 = 0 → j ≤ m + 1 → w684909 O v j y →
  ∃ y', w684909 O (v.update a (WittVector.teichmuller p (t : w702044 p) * v a)) j y' ∧
    w775657 p (fun D => w287216 ((X.w110838 a).tor p D (w717125 D t)) • y) y'

def w823575 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ)
    (X : w248723 m Ω κ) (g : w234091 p m) (i : ℕ) (a : w617383 p m) (j : ℕ),
  a 0 = 0 → a i = 0 → w151472 g i → X.a g • X.ζ (v642264 a j) = X.ζ (v642264 a j)

def w034603 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g s : w234091 p m) (i : ℕ), w151472 s i →
    g.1 (v663444 0) = v663444 0 →
  g.1 (v663444 i) = v663444 i → v481252 g (hyp 1 0) = hyp 1 0 → v481252 g (hyp 1 i) = hyp 1 i → s * g = g * s

def w050706 : Prop := w521680 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ)
    (X : w248723 m Ω κ) (s : w234091 p m) (i a : ℕ) (t : (w702044 p)ˣ) (y y' : Ω.F),
  w151472 s i → a ≠ 0 → a ≠ i → X.a s • y = y →
  w775657 p (fun D => w287216 ((X.w110838 a).tor p D (w717125 D t)) • y) y' → X.a s • y' = y'

def w920868 : Prop := w859223 → w434613 →
    ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Finset ℕ)
  (C : Set (w844553 p)),
  (∀ a : w617383 p m, w820074 a → (∀ f ∈ F, a f = 0) → w018176 a ∈ C) →
  (∀ v v' : w844553 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.v341837 (m + 1) v' →
      v' ∈ C) →
  (∀ (g : w234091 p m) (v : w844553 p), v ∈ C → (∀ f ∈ F, v f = 0) →
    (∀ f ∈ F, g.1 (v663444 f) = v663444 f ∧ v481252 g (hyp 1 f) = hyp 1 f) → w988010 g v ∈ C) →
  (∀ (a : ℕ) (t : (w702044 p)ˣ) (v : w844553 p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
    v.update a (WittVector.teichmuller p (t : w702044 p) * v a) ∈ C) →
  ∀ v : w844553 p, v.v522967 → (∀ f ∈ F, v f = 0) → v ∈ C

end w439130.w906888.w565755.v084879

end

end

noncomputable section
namespace w439130.w906888.w565755.v084879

def w568932 : Prop := w327954 → w200943

end w439130.w906888.w565755.v084879

end

noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem w214764 {v : w844553 p} {l : ℕ} (c : v608917 p) (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem w287567 {v v' : w844553 p} {n : ℕ} (c : v608917 p) (h : v.v341837 n v') :
    (c • v).v341837 n (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact Dvd.dvd.mul_left (h l) c

private theorem w217485 (v : w844553 p) : v (v.support.sup id + 1) = 0 := by
  by_contra h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h))

theorem w402841 (digits : w327954) (zero : w411148) (cancel : w829594)
    (w425569 : w581356)
    (w395860 : w568932) (w764469 : w390160) (base : w632659) (move : w139229) (w208618 : w460633)
    (w627614 : w823575) (w410614 : w034603) (w184041 : w050706) (w003193 : w920868) :
        w054904 := by
  intro lim w784294 w249014 p _ m Ω κ X _ ⟨O⟩
  have uniq : ∀ v j y y', w684909 O v j y → w684909 O v j y' → y = y' := fun v j y y' hy hy' =>
    zero _ y y' (cancel p m Ω κ X y y' (m + 1 - j) 0 (Nat.sub_le _ _) hy.1 hy'.1
      (by rw [hy.2, hy'.2]; exact w623087.v419109 _ le_rfl))
  let line : w844553 p → ℕ → Ω.F := fun v j => @Classical.epsilon Ω.F ⟨0⟩ (w684909 O v j)
  have w449207 : ∀ {v j y}, w684909 O v j y → line v j = y := fun {v j y} hy =>
    uniq v j _ y (@Classical.epsilon_spec Ω.F (w684909 O v j) ⟨y, hy⟩) hy
  have w050679 : ∀ v v' j, v 0 = 0 → v' 0 = 0 → v.v341837 (m + 1) v' →
      O.pt ((p : v608917 p) ^ (m + 1 - j) • v) = O.pt ((p : v608917 p) ^ (m + 1 - j) • v') :=
          fun v v' j h0 w918091 hc =>
    w764469 lim (w395860 digits) p m Ω κ X O _ _ (w214764 _ h0) (w214764 _ w918091)
            (w287567 _ hc)
  let C : ℕ → Set (w844553 p) := fun i =>
      {v | v 0 = 0 → v i = 0 → ∀ j ≤ m + 1, ∃ y, w684909 O v j y ∧
    ∀ s : w234091 p m, w151472 s i → X.a s • y = y}
  have w420738 : ∀ i (v : w844553 p), v.v522967 → v 0 = 0 → v i = 0 → v ∈ C i := by
    intro i v hu h0 hi
    have w042989 : (0 : ℕ) ∈ ({0, i} : Finset ℕ) := by simp
    have w049370 : i ∈ ({0, i} : Finset ℕ) := by simp
    refine w003193 w784294 w249014 p m {0, i} (C i) ?_ ?_ ?_ ?_ v hu ?_
    · intro a ha hF _ _ j hj
      exact ⟨X.ζ (v642264 a j), base lim p m Ω κ X O a j (hF 0 w042989) ha hj,
        fun s hs => w627614 p m Ω κ X s i a j (hF 0 w042989) (hF i w049370) hs⟩
    · intro v v' w573381 w498977 w080318 hc _ _ j hj
      obtain ⟨y, hy, hs⟩ := w573381 (w498977 0 w042989) (w498977 i w049370) j hj
      exact ⟨y, ⟨hy.1, by rw [hy.2, w050679 v v' j (w498977 0 w042989) (w080318 0 w042989) hc]⟩, hs⟩
    · intro g v w573381 w498977 hg _ _ j hj
      obtain ⟨y, hy, hs⟩ := w573381 (w498977 0 w042989) (w498977 i w049370) j hj
      refine ⟨X.a g • y, move p m Ω κ X O g v j y (w498977 0 w042989) (hg 0 w042989).1 (hg 0 w042989).2 hy,
          fun s hs' => ?_⟩
      rw [← mul_smul, ← map_mul, w410614 p m g s i hs' (hg 0 w042989).1 (hg i w049370).1 (hg 0 w042989).2 (hg i w049370).2,
          map_mul,
        mul_smul, hs s hs']
    · intro a t v w573381 w498977 ha _ _ j hj
      obtain ⟨y, hy, hs⟩ := w573381 (w498977 0 w042989) (w498977 i w049370) j hj
      have ha0 : a ≠ 0 := fun e => ha (e ▸ w042989)
      have hai : a ≠ i := fun e => ha (e ▸ w049370)
      obtain ⟨y', hy', ht⟩ := w208618 lim cancel w425569 p m Ω κ X O a t v j y ha0 (w498977 0 w042989) hj hy
      exact ⟨y', hy', fun s hs' => w184041 lim p m Ω κ X s i a t y y' hs' ha0 hai (hs s hs') ht⟩
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact h0
      · rw [Finset.mem_singleton.1 hf]; exact hi
  have good : ∀ v j, v 0 = 0 → v.v522967 → j ≤ m + 1 → w684909 O v j (line v j) := by
    intro v j h0 hu hj
    obtain ⟨y, hy, -⟩ := w420738 _ v hu h0 (w217485 v) h0 (w217485 v) j hj
    rw [w449207 hy]
    exact hy
  refine ⟨{
    tow585063 := O
    line := line
    congr := ?_
    int := ?_
    w685108 := ?_
    w237290 := ?_
    swap := ?_
    w119464 := ?_
    w391512 := ?_ }⟩
  · intro v v' j h0 w918091 hu hj hc
    have hg := good v j h0 hu hj
    exact (w449207 (y := line v j) ⟨hg.1, by rw [hg.2, w050679 v v' j h0 w918091 hc]⟩).symm
  · intro a j h0 ha hj
    exact w449207 (base lim p m Ω κ X O a j h0 ha hj)
  · intro g v j h0 hu hj hg0 hgh
    exact (w449207 (move p m Ω κ X O g v j _ h0 hg0 hgh (good v j h0 hu hj))).symm
  · intro a t v j ha h0 hu hj
    obtain ⟨y', hy', ht⟩ := w208618 lim cancel w425569 p m Ω κ X O a t v j _ ha h0 hj
        (good v j h0 hu hj)
    rw [w449207 hy']
    exact ht
  · intro g i v j h0 hi hu hj hg
    obtain ⟨y, hy, hs⟩ := w420738 i v hu h0 hi h0 hi j hj
    rw [w449207 hy]
    exact hs g hg
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).1
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).2

end w439130.w906888.w565755.v084879

end

noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w560388

theorem w335872 : w411148 := by
  intro L _ x y h
  obtain ⟨hxy, hyx⟩ := h
  ext a
  have h₁ := hxy a
  have h₂ := hyx a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end w439130.w906888.w565755.v084879

end

noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444)

namespace w829594

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : w322504.{0} (w702044 p)} {κ : ℝ} {X : w248723 m Ω κ}

theorem w929520 {N : w943200 p m} (h : w858603 1 0 N) : w735106 (Finsupp.single 0 1) N := by
  rcases h with ⟨-, le⟩ | ⟨-, mem⟩
  · simpa using w354077.w272689 (N' := ⊥) le bot_le 1
  · have line : v657442 (v663444 0) ≤ N := (Submodule.span_singleton_le_iff_mem _ _).2 mem
    have split : N = hyp 1 0 ⊓ N ⊔ v657442 (v663444 0) := by
      rw [sup_comm, ← sup_inf_assoc_of_le _ line,
          (w354077.w818459 (p := p) (m := m) 0).sup_eq_top,
        top_inf_eq]
    rw [split]
    exact w354077.w272689 inf_le_left le_rfl 1

theorem w607472 {x : Ω.F} (hx : X.Over {N | w858603 1 0 N} x) : (X.w110838 0).w746031 x := by
  have w990904 := hx Ω (v747052.Hom.v011996 Ω.tov747052) (w322504.w289513.v011996 Ω) (X.w110838 0) fun N hN =>
    X.w834862 hN.w207211 (w929520 hN)
  have w118672 : w169362 (w322504.w289513.v011996 Ω) x = x := w560912.ext rfl
  rwa [w118672] at w990904

theorem w645833 (k : ℕ) : (X.w110838 0).w746031 (X.ζ (v642264 (v663444 0) k)) := by
  have w475112 := w354077.w272689 (p := p) (m := m) (N := ⊥) bot_le
      (w354077.w803625 (v663444 0) k) 1
  rw [bot_sup_eq] at w475112
  exact X.w834862 (.inl (w616680 _ _)) w475112

end w829594

open w829594 in
theorem w294239 : w829594 := by
  intro p _ m Ω κ X x y k c hk hx hy h
  have hz : w560912.w880964 (X.ζ (v657442 (v663444 0))) (X.w110838 0).w807418 := X.w778701 0 ▸ (X.w110838 0).w224517
  have w382700 := (X.w110838 0).w224517.w867545 (w607472 hx) (w645833 k)
  have w729782 := (X.w110838 0).w224517.w867545 (w607472 hy) (w645833 k)
  rw [X.w778701 0] at w382700 w729782
  have w305471 := h.v193183 hz w382700 w729782
  have sup : (⊥ : w943200 p m) ⊔ v642264 (w080701.v099498 1 0) k = v642264 (v663444 0) k := bot_sup_eq _
  rw [← sup] at w305471
  have w918237 := w248723.w172310 (g := 1) (l := 0) hk Submodule.fg_bot bot_le hx hy w305471
  simpa [X.w727006.bot, w360789] using w918237

end w439130.w906888.w565755.v084879

end

section

open Filter Topology
noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w560388 w439130.w906888

variable {K : Type} [Field K] {M : w322504.{0} K}

private theorem w419695 (n : w816164 M) {ι : Type} (S : ι → M.Sub Unit)
    (h : ∀ i, n.w911999 (S i)) :
    n.w911999 (⨅ i, S i) := by
  obtain ⟨C, -, -, w990904⟩ := n.w957648
  refine (w990904 _).1 (w926188 fun E _ => ?_)
  refine le_iInf fun i => (v747052.Sub.w316784 _ (iInf_le S i)).trans ?_
  exact w737917 ((w990904 (S i)).2 (h i)) _

private theorem w556933 {L : Type} [w694147 L] (z : ℕ → w560912 L) (w : w560912 L) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (w305471 : ∀ D, w623087 (z D) w (e D)) (a : ℝ) :
    w.step a = ⨅ D, (z D).step (a - e D) := by
  refine le_antisymm (le_iInf fun D => (w305471 D).2 a) ?_
  rw [w.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨D, hD⟩ := (he.eventually (gt_mem_nhds (half_pos (sub_pos.2 (Set.mem_Iio.1 hb))))).exists
  refine (iInf_le _ D).trans (((w305471 D).1 (a - e D)).trans (w.anti ?_))
  linarith

private theorem w958312 {p : ℕ} (hp : 1 < p) (n : w816164 M) {z : ℕ → M.F} {w : M.F}
    (hz : ∀ D, n.w746031 (z D)) (lim : w775657 p z w) : n.w746031 w := by
  obtain ⟨c, hc⟩ := lim
  obtain ⟨D₀, w341762⟩ := eventually_atTop.1 hc
  have pos : (1 : ℝ) < p := by exact_mod_cast hp
  have he : Tendsto (fun D : ℕ => |c| / (p : ℝ) ^ (D + D₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt pos).comp
        (tendsto_add_atTop_nat D₀))
  have w305471 : ∀ D, w623087 (z (D + D₀)) w (|c| / (p : ℝ) ^ (D + D₀)) := fun D =>
    (w341762 _ (Nat.le_add_left D₀ D)).mono (div_le_div_of_nonneg_right (le_abs_self c) (by positivity))
  intro a
  rw [w556933 (fun D => z (D + D₀)) w _ he w305471 a]
  exact w419695 n _ fun D => hz (D + D₀) _

theorem w730641 : w581356 := by
  intro p _ m Ω κ X 𝒩 x y hx lim M Φ h n hn
  obtain ⟨c, hc⟩ := lim
  exact w958312 (Fact.out : p.Prime).one_lt n (fun D => hx D M Φ h n hn)
    ⟨c, hc.mono fun D hD => (w088271 h).2 hD⟩

end w439130.w906888.w565755.v084879

end

end

noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w560388 w439130.w906888 w439130.w906888.w565755
open w357961.w080701 (w702044 w617383 v663444)

namespace w568932

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem w924933 (u v : List (w617383 p m × w702044 p)) : w658767 (u ++ v) = w658767 u + w658767 v := by
  simp [w658767, List.map_append, List.sum_append]

theorem w604997 {ι : Type} (L : List ι) (f : ι → List (w617383 p m × w702044 p)) :
    w658767 (L.flatMap f) = (L.map fun i => w658767 (f i)).sum := by
  induction L with
  | nil => simp [w658767]
  | cons a L ih => simp [List.flatMap_cons, w924933, ih]

theorem w100388 (l c : ℕ) (hc : c < m + 1) :
    w018176 (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c) : w617383 p m) =
        Finsupp.single l ((p : v608917 p) ^ c) := by
  have hlt : p ^ c < p ^ (m + 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hc
  unfold w018176
  rw [Finsupp.mapRange_single, ← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_pow]

def w282259 (l : ℕ) (t : ℕ → w702044 p) (n : ℕ) : List (w617383 p m × w702044 p) :=
  (List.range n).map fun c => (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c), t c)

theorem w721719 (l : ℕ) (t : ℕ → w702044 p) (n : ℕ) (hn : n ≤ m + 1) :
    w658767 (w282259 (m := m) l t n) =
      Finsupp.single l (∑ c ∈ Finset.range n,
          (p : v608917 p) ^ c * WittVector.teichmuller p (t c)) := by
  induction n with
  | zero => simp [w282259, w658767]
  | succ n ih =>
    have hlast := w100388 (p := p) (m := m) l n (by omega)
    rw [w282259, List.range_succ, List.map_append, w924933, ← w282259, ih (by omega),
      Finset.sum_range_succ, Finsupp.single_add]
    simp only [w658767, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hlast, Finsupp.smul_single, smul_eq_mul, mul_comm]

end w568932

open w568932 in
theorem w794365 : w568932 := by
  intro hD p _ m w hw0
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => w282259 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, w282259,
        List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    have w308160 : l ≠ 0 := fun h => hl (h ▸ hw0)
    simp [w308160]
  · intro l
    rw [w604997, Finset.sum_map_toList w.support fun i =>
        w658767 (w282259 (m := m) i (t i) (m + 1))]
    simp only [w721719 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end w439130.w906888.w565755.v084879

end

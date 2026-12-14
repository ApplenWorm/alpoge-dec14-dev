module

public import P.M15065

@[expose] public section

open Filter Topology
noncomputable section
namespace w357961

namespace w919496
variable {L L' : Type*} [Lattice L] [w919496 L] [Lattice L'] [w919496 L']

theorem w969595 (a b : L) : rel a b ≤ v560712 a b := by linarith [w189959 a b, w858848 b a]

theorem w218940 (a b a' b' : L) : rel a b ≤ rel a' b' + v560712 a a' + v560712 b b' := by
  linarith [w668624 a a' b, w668624 a' b' b, w969595 a a', w969595 b' b, w640794 b b']

section Extend
variable {P : L → L' → Prop} (short : ∀ {a a' b b'}, P a a' → P b b' → rel a' b' ≤ rel a b)
  (dense : ∀ a, a ∈ v510590 {b | ∃ b', P b b'})
include short

theorem w855128 {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : v560712 a' b' ≤ v560712 a b := by
  rw [w189959, w189959]
  exact add_le_add (short ha hb) (short hb ha)

include dense

theorem w360215 (a : L) : ∃ c : L', ∀ x x', P x x' → v560712 c x' ≤ v560712 a x := by
  choose b hb w305471 using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := w645728 b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    linarith [w855128 short (hb' m) (hb' n), w654087 (b m) a (b n), w640794 (b m) a, w305471 m, w305471 n,
      hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (v560712 a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  linarith [w855128 short (hb' n) hx, w654087 c (b' n) x', w640794 c (b' n), w654087 (b n) a x,
    w640794 (b n) a, w305471 n]

theorem w553930 (val_eq : ∀ {a a'}, P a a' → val a' = val a) :
    ∃ f : L →o L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  choose f hf using w360215 short dense
  refine ⟨⟨f, fun a b hab => w427529 (le_of_forall_pos_le_add fun ε hε => ?_)⟩, fun a a' h =>
    w015167 (le_antisymm ((hf a a a' h).trans_eq (w445792 a)) (w678893 _ _)), fun a => ?_⟩
  · obtain ⟨x, ⟨x', hx⟩, w305471⟩ := dense a (ε / 4) (by positivity)
    obtain ⟨y, ⟨y', hy⟩, w040689⟩ := dense b (ε / 4) (by positivity)
    linarith [w218940 (f a) (f b) x' y', short hx hy, w218940 x y a b, w644840 hab, hf a x x' hx,
      hf b y y' hy, w640794 x a, w640794 y b]
  · refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, w305471⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (w318761 (f a) x')
    have h₂ := abs_le.1 (w318761 a x)
    change |val (f a) - val a| ≤ _
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
end Extend

theorem w454414 {s : Set L} (dense : ∀ a, a ∈ v510590 s) {f : L → ℝ} {c : ℝ}
    (hf : ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ b, v560712 a b < δ → f a ≤ f b + ε) (h : ∀ a ∈ s, f a ≤ c) (a : L) : f a ≤ c :=
  le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨δ, hδ, w305471⟩ := hf a ε hε
    obtain ⟨b, hb, hab⟩ := dense a δ hδ
    linarith [w305471 b hab, h b hb]

end w919496

namespace w694147
variable {L L' : Type*} [w694147 L] [w694147 L']

theorem w286926 {f : L → L'} (hf : Monotone f) (w573381 : ∀ a, val (f a) = val a) {x a b : L} (ha : a ≤ x) (hb : b ≤ x)
    (sum : val x ≤ val a + val b) (ind : Disjoint (f a) (f b)) : f x = f a ⊔ f b := by
  refine (w919496.w088851 (sup_le (hf ha) (hf hb)) ?_).symm
  have := w919496.w391512 (f a) (f b)
  rw [ind.eq_bot, val_bot, w573381, w573381] at this
  rw [w573381]
  linarith

end w694147

end w357961

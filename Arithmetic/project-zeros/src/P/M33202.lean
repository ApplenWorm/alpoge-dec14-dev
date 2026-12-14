module

public import P.M15065

@[expose] public section

open Filter Topology
noncomputable section
namespace w357961

namespace w919496
variable {L L' : Type*} [Lattice L] [w919496 L] [Lattice L'] [w919496 L']

theorem w969595 (a b : L) : rel a b ≤ v560712 a b := by
  linarith [w189959 a b, w858848 b a]

theorem w218940 (a b a' b' : L) : rel a b ≤ rel a' b' + v560712 a a' + v560712 b b' := by
  linarith [w668624 a a' b, w668624 a' b' b, w969595 a a', w969595 b' b,
    w640794 b' b]

section Extend
variable {P : L → L' → Prop} (short : ∀ {a a' b b'}, P a a' → P b b' → rel a' b' ≤ rel a b)
  (dense : ∀ a, a ∈ v510590 {b | ∃ b', P b b'})
include short

theorem w855128 {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : v560712 a' b' ≤ v560712 a b := by
  linarith [w189959 a b, w189959 a' b', short ha hb, short hb ha]

include dense

theorem w360215 (a : L) : ∃ c : L', ∀ x x', P x x' → v560712 c x' ≤ v560712 a x := by
  choose b hP hb using fun n : ℕ => dense a _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  choose b' hP using hP
  have w055743 : Tendsto (fun n => v560712 a (b n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => w678893 _ _) (fun n => (hb n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := w645728 b' fun ε hε => by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨k, fun m hm n hn => ?_⟩
    linarith [w855128 short (hP m) (hP n), w654087 (b m) a (b n), w640794 (b m) a, hb m,
      hb n, Nat.one_div_le_one_div (α := ℝ) hm, Nat.one_div_le_one_div (α := ℝ) hn]
  refine ⟨c, fun x x' hx =>
    ge_of_tendsto' (by simpa using (hc.add w055743).add_const (v560712 a x)) fun n => ?_⟩
  linarith [w654087 c (b' n) x', w640794 c (b' n), w855128 short (hP n) hx,
    w654087 (b n) a x, w640794 (b n) a]

theorem w553930 (val_eq : ∀ {a a'}, P a a' → val a' = val a) :
    ∃ f : L →o L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  choose g hg using w360215 short dense
  have w305471 : ∀ a {ε : ℝ}, 0 < ε → ∃ x x', P x x' ∧ v560712 a x < ε ∧ v560712 (g a) x' < ε := fun a ε hε => by
    obtain ⟨x, ⟨x', hx⟩, h⟩ := dense a ε hε
    exact ⟨x, x', hx, h, (hg a x x' hx).trans_lt h⟩
  have hrel : ∀ a b, rel (g a) (g b) ≤ rel a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, x', hx, h1, h2⟩ := w305471 a (by positivity : 0 < ε / 4)
    obtain ⟨y, y', hy, h3, h4⟩ := w305471 b (by positivity : 0 < ε / 4)
    linarith [w218940 (g a) (g b) x' y', short hx hy, w218940 x y a b, w640794 x a,
      w640794 y b]
  have w107972 : ∀ a, val (g a) = val a := fun a => sub_eq_zero.mp <| abs_nonpos_iff.mp <|
    le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨x, x', hx, h1, h2⟩ := w305471 a (by positivity : 0 < ε / 2)
      have e := w318761 (g a) x'
      rw [val_eq hx] at e
      linarith [abs_sub_le (val (g a)) (val x) (val a), abs_sub_comm (val x) (val a),
        w318761 a x]
  exact ⟨⟨g, fun a b h => w427529 ((hrel a b).trans (w644840 h).le)⟩, fun a a' ha =>
    w015167 (le_antisymm ((hg a a a' ha).trans (w445792 a).le) (w678893 _ _)), w107972⟩
end Extend

theorem w454414 {s : Set L} (dense : ∀ a, a ∈ v510590 s) {f : L → ℝ} {c : ℝ}
    (hf : ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ b, v560712 a b < δ → f a ≤ f b + ε) (h : ∀ a ∈ s, f a ≤ c)
    (a : L) : f a ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, w741467⟩ := hf a ε hε
  obtain ⟨b, hb, hab⟩ := dense a δ hδ
  linarith [w741467 b hab, h b hb]

end w919496

namespace w694147
variable {L L' : Type*} [w694147 L] [w694147 L']

theorem w286926 {f : L → L'} (hf : Monotone f) (w573381 : ∀ a, val (f a) = val a) {x a b : L}
    (ha : a ≤ x) (hb : b ≤ x) (sum : val x ≤ val a + val b) (ind : Disjoint (f a) (f b)) :
    f x = f a ⊔ f b := by
  refine (w919496.w088851 (sup_le (hf ha) (hf hb)) ?_).symm
  have hm := w919496.w391512 (f a) (f b)
  rw [disjoint_iff.mp ind, w694147.val_bot] at hm
  linarith [w573381 a, w573381 b, w573381 x]

end w694147

end w357961

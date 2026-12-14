module

public import P.M50206

@[expose] public section

open Filter Topology
noncomputable section
namespace w357961

namespace w919496
variable {L L' L'' : Type*} [Lattice L] [w919496 L] [Lattice L'] [w919496 L'] [Lattice L'']
  [w919496 L'']

private theorem w477174 {a b : L} (h : ∀ ε > 0, v560712 a b ≤ ε) : a = b :=
  letI := v424952 (L := L); eq_of_forall_dist_le h

private theorem w570256 (a b c d : L) : v560712 (a ⊓ b) (c ⊓ d) ≤ v560712 a c + v560712 b d := by
  linarith [w452387 a c b d, w678893 (a ⊔ b) (c ⊔ d)]

theorem w773081 {f : L → L'} (hf : Monotone f)
    (w573381 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) :
    v560712 (f a) (f b) ≤ v560712 a b := by
  unfold v560712
  linarith [w472769 (le_inf (hf inf_le_left) (hf inf_le_right) : f (a ⊓ b) ≤ f a ⊓ f b),
    w472769 (sup_le (hf le_sup_left) (hf le_sup_right) : f a ⊔ f b ≤ f (a ⊔ b)),
    w573381 (a ⊔ b) (a ⊓ b) (inf_le_left.trans le_sup_left)]

theorem w456796 {s : Set L} (dense : ∀ a, a ∈ v510590 s) {f g : L → L'}
    (hf : ∀ a b, v560712 (f a) (f b) ≤ v560712 a b)
    (hg : ∀ a b, v560712 (g a) (g b) ≤ v560712 a b) (h : ∀ a ∈ s, f a = g a) (a : L) : f a = g a := by
  refine w477174 fun ε hε => ?_
  obtain ⟨b, hb, hab⟩ := dense a (ε / 2) (by positivity)
  linarith [w654087 (f a) (f b) (g a), hf a b, (h b hb).symm ▸ hg b a, w640794 b a]

section Extend
variable {P : L → L' → Prop} (val_eq : ∀ {a a'}, P a a' → val a' = val a)
  (inf : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊓ b) (a' ⊓ b'))
  (dense : ∀ a, a ∈ v510590 {b | ∃ b', P b b'})
include val_eq inf

theorem w567535 {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') :
    v560712 a' b' = v560712 a b := by
  rw [w080976, w080976, val_eq ha, val_eq hb, val_eq (inf ha hb)]

include dense

theorem w959248 (a : L) : ∃ c : L', ∀ x x', P x x' → v560712 c x' ≤ v560712 a x := by
  choose y hy hd using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) (by positivity)
  choose y' hy using hy
  have ht : Tendsto (fun n : ℕ => v560712 a (y n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => w678893 _ _) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := w645728 y' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hε)))
    exact ⟨k, fun m hm n hn => by
      linarith [w567535 val_eq inf (hy m) (hy n), hk m hm, hk n hn,
        w654087 (y m) a (y n), w640794 (y m) a]⟩
  refine ⟨c, fun x x' hxx => ?_⟩
  simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds ((hc.add ht).add_const (v560712 a x))
    fun n => by linarith [w654087 c (y' n) x', w640794 c (y' n), w654087 (y n) a x,
      w567535    val_eq inf (hy n) hxx, w640794 (y n) a]

theorem v230108 : ∃ f : L → L', (∀ a a', P a a' → f a = a') ∧ (∀ a, val (f a) = val a) ∧
    ∀ a b, f (a ⊓ b) = f a ⊓ f b := by
  choose f hf using w959248 val_eq inf dense
  refine ⟨f, fun a a' h => ?_, fun a => ?_, fun a b => ?_⟩
  · exact w015167 (le_antisymm (by simpa [w445792] using hf a a a' h) (w678893 _ _))
  · refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨x, ⟨x', hx⟩, hax⟩ := dense a (ε / 2) (by positivity)
    rw [Real.dist_eq]
    linarith [val_eq hx ▸ w318761 (f a) x', abs_sub_le (val (f a)) (val x) (val a),
      w318761 x a, hf a x x' hx, w640794 x a]
  · refine w477174 fun ε hε => ?_
    obtain ⟨x, ⟨x', hx⟩, hax⟩ := dense a (ε / 4) (by positivity)
    obtain ⟨y, ⟨y', hy⟩, hby⟩ := dense b (ε / 4) (by positivity)
    linarith [hf (a ⊓ b) _ _ (inf hx hy), w570256 a b x y, hf a x x' hx, hf b y y' hy,
      w570256 (f a) (f b) x' y', w654087 (f (a ⊓ b)) (x' ⊓ y') (f a ⊓ f b),
      w640794 (x' ⊓ y') (f a ⊓ f b)]
end Extend
end w919496

end w357961

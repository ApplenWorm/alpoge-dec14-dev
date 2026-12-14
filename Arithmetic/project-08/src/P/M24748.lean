module

public import P.M47344
import P.M50206
import P.M95519

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w904492
namespace w362699
open w919496 w775528 w903466
variable {K : Type} [Field K] {Λ : w143928 K} {M : w322504.{0} K}

theorem w269186 {X I : Type*} [Nonempty I] {ρ : X → X → ℝ} (self : ∀ x, ρ x x = 0)
    (w881442 : ∀ x y w, ρ x w ≤ ρ x y + ρ y w) {g : I → X} {v : I → ℝ} (w573381 : ∀ i j, v i - v j ≤ ρ (g i) (g j)) :
    ∃ c : X → ℝ, (∀ i, c (g i) = v i) ∧ ∀ x y, c x - c y ≤ ρ x y := by
  have bdd : ∀ x, BddBelow (Set.range fun i => v i + ρ x (g i)) := fun x => by
    obtain ⟨j⟩ := ‹Nonempty I›
    exact ⟨v j - ρ (g j) x, Set.forall_mem_range.2 fun i => by linarith [w573381 j i, w881442 (g j) x (g i)]⟩
  refine ⟨fun x => ⨅ i, v i + ρ x (g i), fun j => le_antisymm ?_ (le_ciInf fun i => by linarith [w573381 j i]),
    fun x y => sub_le_comm.1 (le_ciInf fun i => ?_)⟩
  · exact (ciInf_le (bdd _) j).trans_eq (by rw [self, add_zero])
  · linarith [ciInf_le (bdd x) i, w881442 x y (g i)]

theorem w615577 {L : Type*} [Lattice L] [w919496 L] (x y w : L) : √(v560712 x w) ≤ √(v560712 x y) + √(v560712 y w) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, (w654087 x y w).trans ?_⟩
  rw [add_sq, Real.sq_sqrt (w678893 x y), Real.sq_sqrt (w678893 y w)]
  linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (v560712 x y))) (Real.sqrt_nonneg (v560712 y w))]

variable [Infinite K]

theorem w339002 {f g : ℕ} {𝔞 𝔟 : w657597 M} (ha : 𝔞.w015542) (hb : 𝔟.w015542) (s : OnePoint K) (z : M.F) :
    𝔞.w407179 Λ f s z - 𝔟.w407179 Λ g s z ≤ w225675 z * √(v560712 (gen Λ f 𝔞 ha) (gen Λ g 𝔟 hb)) := by
  obtain ⟨w367181, ha', w986238, -, w032096⟩ := v768555 (Λ := Λ) ha (le_max_left f g)
  obtain ⟨w359321, hb', w779527, -, w246440⟩ := v768555 (Λ := Λ) hb (le_max_right f g)
  rw [← w986238, ← w779527, ← w032096, ← w246440, w080976, ← w044243, w297597, w297597, w297597, w657597.w407179, w657597.w407179, ← sub_div,
    div_le_iff₀' (w430032 Λ _), ← mul_assoc, ← w889675]
  exact w657597.w253446 (v121621 _) _ _ ha' hb' _

def w266745 (s : OnePoint K) (z : M.F) (c : w775528 Λ M → ℝ) : Prop :=
  (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.w407179 Λ f s z) ∧ ∀ x y, c x - c y ≤ w225675 z * √(v560712 x y)

theorem w274474 (s : OnePoint K) (z : M.F) : ∃ c : w775528 Λ M → ℝ, w266745 s z c := by
  have : Nonempty (ℕ × {𝔟 : w657597 M // 𝔟.w015542}) := ⟨0, _, (w657597.w079396 ⊥).1⟩
  obtain ⟨c, ext, w994276⟩ := w269186 (ρ := fun x y : w775528 Λ M => w225675 z * √(v560712 x y))
    (fun x => by rw [w445792, Real.sqrt_zero, mul_zero])
    (fun x y w => (mul_le_mul_of_nonneg_left (w615577 x y w) (w603083 z)).trans_eq (mul_add ..))
    (g := fun i : ℕ × {𝔟 : w657597 M // 𝔟.w015542} => gen Λ i.1 i.2.1 i.2.2) (v := fun i => i.2.1.w407179 Λ i.1 s z)
    fun i j => w339002 i.2.2 j.2.2 s z
  exact ⟨c, fun f 𝔟 h => ext (f, ⟨𝔟, h⟩), w994276⟩

theorem w668078 {L : Type*} [Lattice L] [w919496 L] {c : L → ℝ} {C : ℝ}
    (w994276 : ∀ x y, c x - c y ≤ C * √(v560712 x y)) {u : ℕ → L} {x : L} (h : Tendsto (fun n => v560712 x (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => c (u n)) atTop (𝓝 (c x)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa using h.sqrt.const_mul C))
  exact abs_sub_le_iff.2 ⟨w640794 x (u n) ▸ w994276 _ _, w994276 _ _⟩

theorem w466224 {L : Type*} [Lattice L] [w919496 L] {u : ℕ → L} {x : L}
    (h : Tendsto (fun n => v560712 x (u n)) atTop (𝓝 0)) : Tendsto (fun n => val (u n)) atTop (𝓝 (val x)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => (w318761 _ _).trans_eq (w640794 _ x)) h)

theorem w717048 {x y : w775528 Λ M} (h : y ≤ x) : ∃ (f : ℕ → ℕ) (𝔞 𝔟 : ℕ → w657597 M) (ha : ∀ n, (𝔞 n).w015542)
    (hb : ∀ n, (𝔟 n).w015542), (∀ n, 𝔟 n ≤ 𝔞 n) ∧ Tendsto (fun n => v560712 x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) ∧
      Tendsto (fun n => v560712 y (gen Λ (f n) (𝔟 n) (hb n))) atTop (𝓝 0) := by
  choose f 𝔞 𝔟 ha hb w733626 ny using fun n : ℕ => w575954 x y (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨f, 𝔞, fun n => (𝔞 n).v467638 (𝔟 n), ha, fun n => (ha n).v467638 (hb n), fun n => w657597.v186788.2 fun _ => inf_le_left,
    squeeze_zero (fun _ => w678893 _ _) w733626 lim,
    squeeze_zero (fun _ => w678893 _ _) (fun n => ?_) (by simpa using lim.const_mul 2)⟩
  simpa only [inf_eq_right.2 h, one_div] using (w928978 (w733626 n) (ny n)).2

theorem w462592 (x : w775528 Λ M) : ∃ (f : ℕ → ℕ) (𝔞 : ℕ → w657597 M) (ha : ∀ n, (𝔞 n).w015542),
    Tendsto (fun n => v560712 x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) := by
  obtain ⟨f, 𝔞, -, ha, -, -, lim, -⟩ := w717048 (le_refl x)
  exact ⟨f, 𝔞, ha, lim⟩

section Level
omit [Infinite K]
variable (𝔟 : w657597 M) (f : ℕ) (s : OnePoint K)

theorem w825146 (z : M.F) : 𝔟.w407179 Λ 0 s z = 𝔟.v748064 (w004295 s) z := by
  simp [w657597.w407179, w143928.Q]

theorem w293214 (z : M.F) : 𝔟.w407179 (w143928.v122109 K) f s z = 𝔟.v748064 (w004295 s) z := by
  simp [w657597.w407179]

theorem w354632 : 𝔟.w407179 Λ f s 0 = 0 := by
  rw [w657597.w407179, w903466.v171606, w657597.w179061 (v121621 _), zero_div]

theorem w993252 (z : M.F) (a : ℝ) : 𝔟.w407179 Λ f s (z.v933416 a) = 𝔟.w407179 Λ f s z + a * 𝔟.v857391 := by
  have hQ := (w430032 Λ f).ne'
  have e : Λ.Q f • z.v933416 a = (Λ.Q f • z).v933416 (Λ.Q f * a) := w560912.ext (funext fun b => by
    rw [w560912.w328518, w560912.w927538 (Λ.w955518 f).ne', w560912.w927538 (Λ.w955518 f).ne', w560912.w328518, sub_div,
      mul_div_cancel_left₀ _ hQ])
  rw [w657597.w407179, w657597.w407179, e, w657597.w142629 (v121621 _), add_div, mul_assoc, mul_div_cancel_left₀ _ hQ]

theorem w425235 {w359321 : w657597 M} (h : w359321 ≤ 𝔟) {z z' : M.F} (hz : ∀ a, z.step a ≤ z'.step a) :
    𝔟.w407179 Λ f s z - w359321.w407179 Λ f s z ≤ 𝔟.w407179 Λ f s z' - w359321.w407179 Λ f s z' := by
  simp only [w657597.w407179, ← sub_div]
  refine div_le_div_of_nonneg_right (w657597.w499933 (v121621 _) _ _ h fun a => ?_) (w430032 Λ f).le
  rw [w560912.w927538 (Λ.w955518 f).ne', w560912.w927538 (Λ.w955518 f).ne']
  exact hz _

theorem w125893 : 𝔟.v892529 (w110438 (w004295 s)) = 𝔟.v892529 (v749107 s) := by
  rcases w585828 s with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, w657597.w407761 _ _ (neg_ne_zero.2 one_ne_zero)]

theorem w002588 {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.w407179 (w143928.v122109 K) f s z = w530770 (w560912.v777704 (𝔟.at (w143928.v122109 K) f s)) z := by
  rw [w293214, w657597.w460896 (v121621 _) _ h₀ h₁, w125893, w657597.at, w143928.w523187]
end Level

namespace w266745
variable {s : OnePoint K} {z z' : M.F} {c c' : w775528 Λ M → ℝ}

theorem v840176 (h : w266745 s z c) {x : w775528 Λ M} {f : ℕ → ℕ} {𝔞 : ℕ → w657597 M} {ha : ∀ n, (𝔞 n).w015542}
    (lim : Tendsto (fun n => v560712 x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0)) :
    Tendsto (fun n => (𝔞 n).w407179 Λ (f n) s z) atTop (𝓝 (c x)) := by
  simpa only [h.1] using w668078 h.2 lim

theorem w220534 (h : w266745 s z c) (S : M.Sub Unit) : c (w220534 Λ S) = w530770 (w560912.v777704 S) z := by
  rw [w082076, h.1, w825146, w657597.w058401 (v121621 _)]

theorem v665726 (h : w266745 s 0 c) (x : w775528 Λ M) : c x = 0 := by
  obtain ⟨f, 𝔞, ha, lim⟩ := w462592 x
  exact tendsto_nhds_unique (by simpa only [w354632] using h.v840176 lim) tendsto_const_nhds

theorem v933416 {a : ℝ} (h : w266745 s z c) (h' : w266745 s (z.v933416 a) c') (x : w775528 Λ M) :
    c' x = c x + a * val x := by
  obtain ⟨f, 𝔞, ha, lim⟩ := w462592 x
  refine tendsto_nhds_unique (h'.v840176 lim) ?_
  simpa only [w993252, w297597] using (h.v840176 lim).add ((w466224 lim).const_mul a)

theorem w898301 (h : w266745 s z c) (h' : w266745 s z' c') {x y : w775528 Λ M} (hxy : y ≤ x)
    (hz : ∀ a, z.step a ≤ z'.step a) : c x - c y ≤ c' x - c' y := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb, le, lx, ly⟩ := w717048 hxy
  exact le_of_tendsto_of_tendsto' ((h.v840176 lx).sub (h.v840176 ly)) ((h'.v840176 lx).sub (h'.v840176 ly))
    fun n => w425235 _ _ _ (le n) hz

theorem v225305 {c : w775528 (w143928.v122109 K) M → ℝ} (h : w266745 s z c) {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥) (x : w775528 (w143928.v122109 K) M) : c x = w530770 (w560912.v777704 (x.1 s)) z := by
  obtain ⟨f, 𝔞, ha, lim⟩ := w462592 x
  have w994276 : ∀ S T : M.Sub Unit, w530770 (w560912.v777704 S) z - w530770 (w560912.v777704 T) z ≤ w225675 z * √(v560712 S T) := fun S T => by
    rw [w044525 _ z, w044525 _ z, ← w560912.w403311, Real.sqrt_sq dist_nonneg]
    exact w000746 ..
  have fib : Tendsto (fun n => v560712 (x.1 s) ((𝔞 n).at (w143928.v122109 K) (f n) s)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => w678893 _ _) (fun n => (w898529 x (gen _ (f n) (𝔞 n) (ha n)) _).1 le_rfl s) lim
  refine tendsto_nhds_unique (h.v840176 lim) ?_
  simpa only [w002588 _ _ _ h₀ h₁] using w668078 (c := fun S => w530770 (w560912.v777704 S) z) w994276 fib
end w266745

end w362699
end w904492
end w357961

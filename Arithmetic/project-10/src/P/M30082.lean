module

public import P.M57330
import P.M50206

@[expose] public section

open Filter Topology
noncomputable section
namespace w357961
namespace w904492
namespace w191166
open w919496
variable {K : Type} [Field K] {Λ : w143928 K} {M : w322504.{0} K}

theorem w670664 (𝔟 : w657597 M) (f : ℕ) : (𝔟.pull Λ).at Λ (f + 1) = 𝔟.at Λ f := funext fun s => by
  rw [w657597.at, w657597.at, w657597.w776245 _ _ _ (w420380 _), ← w143928.w919103, w143928.w887152]

theorem w946673 {x : OnePoint K → M.Sub Unit} {f g : ℕ} {𝔟 : w657597 M} {ε : ℝ} (h : w623087 Λ x f 𝔟 ε)
    (hfg : f ≤ g) : ∃ 𝔠, w623087 Λ x g 𝔠 ε := by
  induction hfg with
  | refl => exact ⟨𝔟, h⟩
  | step _ ih =>
    obtain ⟨𝔠, hc⟩ := ih
    exact ⟨𝔠.pull Λ, (𝔠.w101167 Λ).2.1.2 hc.1, fun s => (w670664 𝔠 _).symm ▸ hc.2 s⟩

theorem w491642 (x y : w775528 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ f 𝔞 𝔟, w623087 Λ x.1 f 𝔞 ε ∧ w623087 Λ y.1 f 𝔟 ε := by
  obtain ⟨f, 𝔞, ha⟩ := x.2 ε hε
  obtain ⟨g, 𝔟, hb⟩ := y.2 ε hε
  obtain ⟨w367181, ha'⟩ := w946673 ha (le_max_left f g)
  obtain ⟨w359321, hb'⟩ := w946673 hb (le_max_right f g)
  exact ⟨_, w367181, w359321, ha', hb'⟩

theorem w782602 (𝔟 : w657597 M) (f : ℕ) (s : OnePoint K) : val (𝔟.at Λ f s) = 𝔟.v857391 := 𝔟.w453610 (w420380 _)

theorem w415611 (x : w775528 Λ M) (s : OnePoint K) : val (x.1 s) = x.v857391 := by
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨f, 𝔟, hb⟩ := x.2 _ (half_pos hε)
  have h₁ := abs_le.1 ((w318761 _ _).trans (hb.2 s))
  have h₂ := abs_le.1 ((w318761 _ _).trans (hb.2 OnePoint.infty))
  rw [w782602] at h₁ h₂
  rw [w775528.v857391, ← w322504.w230914, abs_le]
  constructor <;> linarith

theorem w866598 {g : OnePoint K → M.Sub Unit} (h : ∀ ε > 0, ∃ c : w775528 Λ M, ∀ s, v560712 (g s) (c.1 s) ≤ ε) :
    w738137 Λ g := fun ε hε => by
  obtain ⟨c, hc⟩ := h _ (half_pos hε)
  obtain ⟨f, 𝔟, hb⟩ := c.2 _ (half_pos hε)
  exact ⟨f, 𝔟, hb.1, fun s => by linarith [w654087 (g s) (c.1 s) (𝔟.at Λ f s), hc s, hb.2 s]⟩

theorem w145721 (c : ℕ → w775528 Λ M) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ m n s, v560712 ((c m).1 s) ((c n).1 s) ≤ δ m + δ n) : ∃ b : w775528 Λ M, ∀ n s, v560712 (b.1 s) ((c n).1 s) ≤ δ n := by
  have lim : ∀ s, ∃ b, Tendsto (fun n => v560712 ((c n).1 s) b) atTop (𝓝 0) := fun s => w645728 _ fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hδ.eventually_lt_const (half_pos hε))
    exact ⟨k, fun m hm n hn => by linarith [h m n s, hk m hm, hk n hn]⟩
  choose b hb using lim
  have w305471 : ∀ n s, v560712 (b s) ((c n).1 s) ≤ δ n := fun n s => by
    refine ge_of_tendsto' (by simpa using ((hb s).add hδ).add_const (δ n)) fun m => ?_
    linarith [w654087 (b s) ((c m).1 s) ((c n).1 s), w640794 (b s) ((c m).1 s), h m n s]
  refine ⟨⟨b, w866598 fun ε hε => ?_⟩, w305471⟩
  obtain ⟨n, hn⟩ := (hδ.eventually_lt_const hε).exists
  exact ⟨c n, fun s => (w305471 n s).trans hn.le⟩

theorem w570256 {L : Type*} [Lattice L] [w919496 L] (a b a' b' : L) :
    v560712 (a ⊓ a') (b ⊓ b') ≤ v560712 a b + v560712 a' b' := by
  linarith [w452387 a b a' b', w678893 (a ⊔ a') (b ⊔ b')]

theorem w665369 {L : Type*} [Lattice L] [w919496 L] (a b a' b' : L) :
    v560712 (a ⊔ a') (b ⊔ b') ≤ v560712 a b + v560712 a' b' := by
  linarith [w452387 a b a' b', w678893 (a ⊓ a') (b ⊓ b')]

theorem w623341 (f : ℕ) : Tendsto (Λ.v485831 f) cofinite cofinite :=
  (Function.LeftInverse.injective (Λ.w463702 f)).tendsto_cofinite

variable [Infinite K]

theorem w276809 {𝔞 𝔟 : w657597 M} (ha : 𝔞.w015542) (hb : 𝔟.w015542) (f : ℕ) :
    Tendsto (fun s => val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 (𝔞.v467638 𝔟).v857391) :=
  (w657597.v691101 ha hb).comp (w623341 f)

theorem w648048 (x y : w775528 Λ M) {c : ℝ} (h : ∀ᶠ s in cofinite, c ≤ val (x.1 s ⊓ y.1 s))
    (s : OnePoint K) : c ≤ val (x.1 s ⊓ y.1 s) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := w491642 x y (ε := ε / 4) (by positivity)
  have w305471 : ∀ t, |val (x.1 t ⊓ y.1 t) - val (𝔞.at Λ f t ⊓ 𝔟.at Λ f t)| ≤ ε / 2 := fun t => by
    linarith [w318761 (x.1 t ⊓ y.1 t) (𝔞.at Λ f t ⊓ 𝔟.at Λ f t),
      w570256 (x.1 t) (𝔞.at Λ f t) (y.1 t) (𝔟.at Λ f t), ha.2 t, hb.2 t]
  have h₁ : c - ε / 2 ≤ (𝔞.v467638 𝔟).v857391 :=
    ge_of_tendsto (w276809 (Λ := Λ) ha.1 hb.1 f)
      (h.mono fun t ht => by linarith [(abs_le.1 (w305471 t)).2])
  have h₂ : (𝔞.v467638 𝔟).v857391 ≤ val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) := w657597.w856078 𝔞 𝔟 (w420380 _)
  linarith [(abs_le.1 (w305471 s)).1]

theorem w315736 (x y : w775528 Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, rel (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : rel (x.1 s) (y.1 s) ≤ ε := by
  simp only [rel, w415611, sub_le_comm] at h ⊢
  exact w648048 x y h s

theorem w188658 (x y : w775528 Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, v560712 (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : v560712 (x.1 s) (y.1 s) ≤ ε := by
  simp only [w080976, w415611] at h ⊢
  linarith [w648048 x y (c := (x.v857391 + y.v857391 - ε) / 2) (h.mono fun t ht => by linarith) s]

theorem w668788 {x y : w775528 Λ M} {δ : OnePoint K → ℝ} (hδ : Tendsto δ cofinite (𝓝 0))
    (h : ∀ s, rel (x.1 s) (y.1 s) ≤ δ s) : x ≤ y := fun s =>
  w427529 (le_of_forall_pos_le_add fun ε hε => (zero_add ε).symm ▸
    w315736 x y ((hδ.eventually_lt_const hε).mono fun t ht => (h t).trans ht.le) s)

theorem w278811 {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : w775528 Λ M, ∀ᶠ s in cofinite, v560712 (c.1 s) (g s) ≤ ε) :
    ∃ c : w775528 Λ M, Tendsto (fun s => v560712 (c.1 s) (g s)) cofinite (𝓝 0) := by
  choose c hc using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨b, hb⟩ := w145721 c lim fun m n => w188658 _ _ <| by
    filter_upwards [hc m, hc n] with s hm hn
    linarith [w654087 ((c m).1 s) (g s) ((c n).1 s), w640794 (g s) ((c n).1 s)]
  refine ⟨b, tendsto_order.2 ⟨fun ε hε => .of_forall fun s => hε.trans_le (w678893 _ _), fun ε hε => ?_⟩⟩
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const (half_pos hε)).exists
  filter_upwards [hc n] with s hs
  linarith [w654087 (b.1 s) ((c n).1 s) (g s), hb n s]

end w191166
end w904492
end w357961

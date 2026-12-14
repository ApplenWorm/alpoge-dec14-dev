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
private theorem w420380 (s : OnePoint K) : v749107 s ≠ 0 := by
  induction s using OnePoint.rec <;> simp [v749107]

theorem w670664 (𝔟 : w657597 M) (f : ℕ) : (𝔟.pull Λ).at Λ (f + 1) = 𝔟.at Λ f := by
  funext s
  simp only [w657597.at]
  rw [𝔟.w776245 Λ _ (w420380 _)]
  congr 1
  induction s using OnePoint.rec <;>
    simp [v749107, w143928.v485831, -Function.iterate_succ, Function.iterate_succ_apply']

private theorem w279542 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : w657597 M} {ε : ℝ} (h : w623087 Λ x f 𝔟 ε) :
    w623087 Λ x (f + 1) (𝔟.pull Λ) ε :=
  ⟨(𝔟.w101167 Λ).2.1.2 h.1, fun s => by rw [w670664]; exact h.2 s⟩

theorem w946673 {x : OnePoint K → M.Sub Unit} {f g : ℕ} {𝔟 : w657597 M} {ε : ℝ} (h : w623087 Λ x f 𝔟 ε)
    (hfg : f ≤ g) : ∃ 𝔠, w623087 Λ x g 𝔠 ε := by
  induction g, hfg using Nat.le_induction with
  | base => exact ⟨𝔟, h⟩
  | succ g _ ih => obtain ⟨𝔠, w014629⟩ := ih; exact ⟨_, w279542 w014629⟩

theorem w491642 (x y : w775528 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ f 𝔞 𝔟, w623087 Λ x.1 f 𝔞 ε ∧ w623087 Λ y.1 f 𝔟 ε := by
  obtain ⟨⟨f, 𝔞, ha⟩, ⟨g, 𝔟, hb⟩⟩ := And.intro (x.2 ε hε) (y.2 ε hε)
  obtain ⟨⟨w367181, ha'⟩, ⟨w359321, hb'⟩⟩ :=
    And.intro (w946673 ha (le_max_left f g)) (w946673 hb (le_max_right f g))
  exact ⟨_, w367181, w359321, ha', hb'⟩

theorem w782602 (𝔟 : w657597 M) (f : ℕ) (s : OnePoint K) : val (𝔟.at Λ f s) = 𝔟.v857391 := 𝔟.w453610 (w420380 _)
theorem w415611 (x : w775528 Λ M) (s : OnePoint K) : val (x.1 s) = x.v857391 := by
  show val (x.1 s) = val (x.1 OnePoint.infty)
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨f, 𝔟, h⟩ := x.2 (ε / 2) (half_pos hε)
  have h1 := abs_le.1 ((w318761 (x.1 s) _).trans (h.2 s))
  have h2 := abs_le.1 ((w318761 (x.1 OnePoint.infty) _).trans (h.2 OnePoint.infty))
  rw [w782602] at h1 h2
  exact (Real.dist_eq _ _).le.trans (abs_le.2 ⟨by linarith, by linarith⟩)

theorem w866598 {g : OnePoint K → M.Sub Unit} (h : ∀ ε > 0, ∃ c : w775528 Λ M, ∀ s, v560712 (g s) (c.1 s) ≤ ε) :
    w738137 Λ g := by
  intro ε hε
  obtain ⟨c, hc⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨f, 𝔟, w028456⟩ := c.2 (ε / 2) (half_pos hε)
  exact ⟨f, 𝔟, w028456.1, fun s => (w654087 _ (c.1 s) _).trans (by linarith [hc s, w028456.2 s])⟩
theorem w145721 (c : ℕ → w775528 Λ M) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ m n s, v560712 ((c m).1 s) ((c n).1 s) ≤ δ m + δ n) :
    ∃ b : w775528 Λ M, ∀ n s, v560712 (b.1 s) ((c n).1 s) ≤ δ n := by
  have hC : ∀ ε > 0, ∃ k, ∀ n ≥ k, δ n < ε / 2 := fun ε hε =>
    eventually_atTop.1 (hδ.eventually (gt_mem_nhds (half_pos hε)))
  choose b hb using fun s => w645728 (fun n => (c n).1 s) fun ε hε => by
    obtain ⟨k, hk⟩ := hC ε hε
    exact ⟨k, fun m hm n hn => (h m n s).trans_lt (by linarith [hk m hm, hk n hn])⟩
  have key : ∀ n s, v560712 (b s) ((c n).1 s) ≤ δ n := fun n s => by
    have := ge_of_tendsto' ((hb s).add (hδ.add_const (δ n))) fun m =>
      (w654087 (b s) ((c m).1 s) ((c n).1 s)).trans (by rw [w640794 (b s)]; exact add_le_add le_rfl (h m n s))
    simpa using this
  refine ⟨⟨b, w866598 fun ε hε => ?_⟩, key⟩
  obtain ⟨k, hk⟩ := hC ε hε
  exact ⟨c k, fun s => (key k s).trans (by linarith [hk k le_rfl])⟩

theorem w570256 {L : Type*} [Lattice L] [w919496 L] (a b a' b' : L) :
    v560712 (a ⊓ a') (b ⊓ b') ≤ v560712 a b + v560712 a' b' := by
  linarith [w452387 a b a' b', w678893 (a ⊔ a') (b ⊔ b')]
theorem w665369 {L : Type*} [Lattice L] [w919496 L] (a b a' b' : L) :
    v560712 (a ⊔ a') (b ⊔ b') ≤ v560712 a b + v560712 a' b' := by
  linarith [w452387 a b a' b', w678893 (a ⊓ a') (b ⊓ b')]

theorem w623341 (f : ℕ) : Tendsto (Λ.v485831 f) cofinite cofinite :=
  Function.Injective.tendsto_cofinite (Option.map_injective (Λ.φ.symm.injective.iterate f))

variable [Infinite K]

theorem w276809 {𝔞 𝔟 : w657597 M} (ha : 𝔞.w015542) (hb : 𝔟.w015542) (f : ℕ) :
    Tendsto (fun s => val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 (𝔞.v467638 𝔟).v857391) :=
  (w657597.v691101 ha hb).comp (w623341 f)

theorem w648048 (x y : w775528 Λ M) {c : ℝ} (h : ∀ᶠ s in cofinite, c ≤ val (x.1 s ⊓ y.1 s))
    (s : OnePoint K) : c ≤ val (x.1 s ⊓ y.1 s) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := w491642 x y (show 0 < ε / 4 by positivity)
  have w305471 : ∀ t, |val (x.1 t ⊓ y.1 t) - val (𝔞.at Λ f t ⊓ 𝔟.at Λ f t)| ≤ ε / 2 := fun t =>
    (w318761 _ _).trans ((w570256 _ _ _ _).trans (by linarith [ha.2 t, hb.2 t]))
  have hrk : c - ε / 2 ≤ (𝔞.v467638 𝔟).v857391 := ge_of_tendsto (w276809 (Λ := Λ) ha.1 hb.1 f)
    (h.mono fun t ht => by linarith [(abs_le.1 (w305471 t)).2])
  have hs : (𝔞.v467638 𝔟).v857391 ≤ val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) := w657597.w856078 𝔞 𝔟 (w420380 _)
  linarith [(abs_le.1 (w305471 s)).1]

theorem w315736 (x y : w775528 Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, rel (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : rel (x.1 s) (y.1 s) ≤ ε := by
  have key : ∀ t, rel (x.1 t) (y.1 t) = x.v857391 - val (x.1 t ⊓ y.1 t) := fun t => by rw [w919496.rel, w415611]
  have := w648048 x y (c := x.v857391 - ε) (h.mono fun t ht => by linarith [key t]) s
  linarith [key s]

theorem w188658 (x y : w775528 Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, v560712 (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : v560712 (x.1 s) (y.1 s) ≤ ε := by
  have key : ∀ t, v560712 (x.1 t) (y.1 t) = x.v857391 + y.v857391 - 2 * val (x.1 t ⊓ y.1 t) := fun t => by
    rw [w080976, w415611, w415611]
  have := w648048 x y (c := (x.v857391 + y.v857391 - ε) / 2) (h.mono fun t ht => by linarith [key t]) s
  linarith [key s]

theorem w668788 {x y : w775528 Λ M} {δ : OnePoint K → ℝ} (hδ : Tendsto δ cofinite (𝓝 0))
    (h : ∀ s, rel (x.1 s) (y.1 s) ≤ δ s) : x ≤ y := fun s =>
  w427529 (le_of_forall_gt_imp_ge_of_dense fun _ hε =>
    w315736 x y ((hδ.eventually (eventually_le_nhds hε)).mono fun t ht => (h t).trans ht) s)

theorem w278811 {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : w775528 Λ M, ∀ᶠ s in cofinite, v560712 (c.1 s) (g s) ≤ ε) :
    ∃ c : w775528 Λ M, Tendsto (fun s => v560712 (c.1 s) (g s)) cofinite (𝓝 0) := by
  choose c hc using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨b, hb⟩ := w145721 c tendsto_one_div_add_atTop_nhds_zero_nat fun m n s => by
    show _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)
    exact w188658 _ _ (((hc m).and (hc n)).mono fun t ht =>
      (w654087 _ (g t) _).trans (by rw [w640794 (g t)]; linarith [ht.1, ht.2])) s
  refine ⟨b, tendsto_order.2 ⟨fun a ha => .of_forall fun s => ha.trans_le (w678893 _ _), fun a ha => ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos ha)
  exact (hc n).mono fun s hs => by
    have h1 : v560712 (b.1 s) ((c n).1 s) ≤ 1 / ((n : ℝ) + 1) := hb n s
    linarith [w654087 (b.1 s) ((c n).1 s) (g s)]

end w191166
end w904492
end w357961

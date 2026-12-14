module

public import P.M30082

@[expose] public section

open Filter Topology
noncomputable section
namespace w357961
namespace w904492
namespace w191166
open w919496
variable {K : Type} [Field K] {Λ : w143928 K} {M : w322504.{0} K}

theorem w093953 (S : M.Sub Unit) : w738137 Λ fun _ => S := by
  have e : (w657597.const S).at Λ 0 = fun _ => S := funext fun s => w657597.w166962 S _
  exact e ▸ w775528.w708718 (w657597.w079396 S).1 0

theorem w755407 : StrictMono (w775528.v857391 : w775528 Λ M → ℝ) := fun x y h => by
  have hle : x.v857391 ≤ y.v857391 := w472769 (h.le OnePoint.infty)
  refine hle.lt_of_ne fun e => h.ne (w775528.ext fun s => w088851 (h.le s) ?_)
  rw [w415611, w415611, e]

theorem w950412 {g : OnePoint K → M.Sub Unit} {a : ℕ → w775528 Λ M}
    (lim : ∀ s, Tendsto (fun n => (a n).v857391) atTop (𝓝 (val (g s))))
    (h : ∀ n s, v560712 (g s) ((a n).1 s) = |val (g s) - (a n).v857391|) : w738137 Λ g := w866598 fun ε hε => by
  have h₀ : Tendsto (fun n => |val (g OnePoint.infty) - (a n).v857391|) atTop (𝓝 0) := by
    simpa using ((lim OnePoint.infty).const_sub (val (g OnePoint.infty))).abs
  obtain ⟨n, hn⟩ := (h₀.eventually_lt_const hε).exists
  exact ⟨a n, fun s => by rw [h, tendsto_nhds_unique (lim s) (lim OnePoint.infty)]; exact hn.le⟩

theorem w599192 (a : ℕ → w775528 Λ M) (h : Monotone a) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => (a n).v857391) atTop (𝓝 b.v857391) := by
  have le : ∀ n s, (a n).1 s ≤ ⨆ n, (a n).1 s := fun n s => le_iSup (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).v857391) atTop (𝓝 (val (⨆ n, (a n).1 s))) := fun s => by
    simpa only [w415611] using w694147.w446637 (a := fun n => (a n).1 s) fun _ _ hmn => h hmn s
  refine ⟨⟨_, w950412 lim fun n s => ?_⟩, le, lim OnePoint.infty⟩
  rw [w640794, w217093 (le n s), ← w415611 (a n) s, abs_of_nonneg (sub_nonneg.2 (w472769 (le n s)))]

theorem w625916 (a : ℕ → w775528 Λ M) (h : Antitone a) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => (a n).v857391) atTop (𝓝 b.v857391) := by
  have le : ∀ n s, ⨅ n, (a n).1 s ≤ (a n).1 s := fun n s => iInf_le (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).v857391) atTop (𝓝 (val (⨅ n, (a n).1 s))) := fun s => by
    simpa only [w415611] using w694147.w630051 (a := fun n => (a n).1 s) fun _ _ hmn => h hmn s
  refine ⟨⟨_, w950412 lim fun n s => ?_⟩, le, lim OnePoint.infty⟩
  rw [w217093 (le n s), ← w415611 (a n) s, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (w472769 (le n s)))]

theorem w457514 {c : w775528 Λ M} {g : OnePoint K → M.Sub Unit}
    (h : Tendsto (fun s => v560712 (c.1 s) (g s)) cofinite (𝓝 0)) : Tendsto (fun s => val (g s)) cofinite (𝓝 c.v857391) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun s => by
    rw [Real.dist_eq, abs_sub_comm, ← w415611 c s]
    exact w318761 _ _) h)

private theorem w387477 {L : Type*} [Lattice L] [w919496 L] (a b : L) : rel a b ≤ v560712 a b := by
  linarith [w189959 a b, w858848 b a]

variable [Infinite K]

section w277282
variable {𝔞 𝔟 : w657597 M} (ha : 𝔞.w015542) (hb : 𝔟.w015542) (f : ℕ)
include ha hb

theorem w013203 :
    Tendsto (fun s => v560712 ((𝔞.v467638 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have le : ∀ s, (𝔞.v467638 𝔟).at Λ f s ≤ 𝔞.at Λ f s ⊓ 𝔟.at Λ f s := fun s =>
    le_inf (w657597.v422210 (w657597.v186788.2 fun _ => inf_le_left) _) (w657597.v422210 (w657597.v186788.2 fun _ => inf_le_right) _)
  simpa only [w217093 (le _), w782602, sub_self] using
    (w276809 (Λ := Λ) ha hb f).sub_const (𝔞.v467638 𝔟).v857391

theorem w217129 :
    Tendsto (fun s => v560712 ((𝔞.v769418 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have le : ∀ s, 𝔞.at Λ f s ⊔ 𝔟.at Λ f s ≤ (𝔞.v769418 𝔟).at Λ f s := fun s =>
    sup_le (w657597.v422210 w657597.w250546 _) (w657597.v422210 w657597.w850906 _)
  have e : ∀ s, v560712 ((𝔞.v769418 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.v467638 𝔟).v857391 := fun s => by
    have := w391512 (𝔞.at Λ f s) (𝔟.at Λ f s)
    rw [w782602, w782602] at this
    rw [w640794, w217093 (le s), w782602]
    linarith [w657597.w302757 ha hb]
  simpa only [e, sub_self] using (w276809 (Λ := Λ) ha hb f).sub_const (𝔞.v467638 𝔟).v857391
end w277282

theorem w843048 (x y : w775528 Λ M) : ∃ m : w775528 Λ M, Tendsto (fun s => v560712 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) :=
  w278811 fun ε hε => by
    obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := w491642 x y (ε := ε / 3) (by positivity)
    refine ⟨w775528.gen Λ f _ (ha.1.v467638 hb.1), ?_⟩
    filter_upwards [(w013203 (Λ := Λ) ha.1 hb.1 f).eventually_lt_const (u := ε / 3) (by positivity)] with s hs
    have h₁ := w654087 ((𝔞.v467638 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) (x.1 s ⊓ y.1 s)
    have h₂ := w570256 (x.1 s) (𝔞.at Λ f s) (y.1 s) (𝔟.at Λ f s)
    rw [w640794] at h₂
    exact h₁.trans (by linarith [ha.2 s, hb.2 s])

theorem w975088 (x y : w775528 Λ M) : ∃ j : w775528 Λ M, Tendsto (fun s => v560712 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) :=
  w278811 fun ε hε => by
    obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := w491642 x y (ε := ε / 3) (by positivity)
    refine ⟨w775528.gen Λ f _ (ha.1.v769418 hb.1), ?_⟩
    filter_upwards [(w217129 (Λ := Λ) ha.1 hb.1 f).eventually_lt_const (u := ε / 3) (by positivity)] with s hs
    have h₁ := w654087 ((𝔞.v769418 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) (x.1 s ⊔ y.1 s)
    have h₂ := w665369 (x.1 s) (𝔞.at Λ f s) (y.1 s) (𝔟.at Λ f s)
    rw [w640794] at h₂
    exact h₁.trans (by linarith [ha.2 s, hb.2 s])

theorem w799898 {x y m : w775528 Λ M} (h : Tendsto (fun s => v560712 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) :
    IsGLB {x, y} m := by
  refine ⟨fun z hz => w668788 h fun s => (w895721 _ ?_).trans (w387477 _ _),
    fun w hw => w668788 h fun s => ?_⟩
  · rcases hz with rfl | rfl
    exacts [inf_le_left, inf_le_right]
  · rw [w640794]
    exact (w473026 (le_inf (hw (by simp) s) (hw (by simp) s)) _).trans (w387477 _ _)

theorem w011238 {x y j : w775528 Λ M} (h : Tendsto (fun s => v560712 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0)) :
    IsLUB {x, y} j := by
  refine ⟨fun z hz => w668788 h fun s => ?_,
    fun w hw => w668788 h fun s => (w895721 _ ?_).trans (w387477 _ _)⟩
  · rw [w640794]
    refine (w473026 ?_ _).trans (w387477 _ _)
    rcases hz with rfl | rfl
    exacts [le_sup_left, le_sup_right]
  · exact sup_le (hw (by simp) s) (hw (by simp) s)

theorem w998249 {x y m : w775528 Λ M} (h : IsGLB {x, y} m) :
    Tendsto (fun s => v560712 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨m', hm⟩ := w843048 x y
  rwa [h.unique (w799898 hm)]

theorem w392098 {x y j : w775528 Λ M} (h : IsLUB {x, y} j) :
    Tendsto (fun s => v560712 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨j', hj⟩ := w975088 x y
  rwa [h.unique (w011238 hj)]

theorem w898197 {x y j m : w775528 Λ M} (hj : IsLUB {x, y} j) (hm : IsGLB {x, y} m) :
    j.v857391 + m.v857391 = x.v857391 + y.v857391 := by
  have h := (w457514 (w392098 hj)).add (w457514 (w998249 hm))
  simp only [w391512, w415611] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem v482028 (S : Set (w775528 Λ M)) : ∃ b, IsLUB S b := by
  choose j hj using fun x y : w775528 Λ M => (w975088 x y).imp fun _ => w011238
  choose m hm using fun x y : w775528 Λ M => (w843048 x y).imp fun _ => w799898
  let : Lattice (w775528 Λ M) :=
    { (inferInstance : PartialOrder (w775528 Λ M)) with
      sup := j
      le_sup_left := fun x y => (hj x y).1 (by simp)
      le_sup_right := fun x y => (hj x y).1 (by simp)
      sup_le := fun x y z hx hy => (hj x y).2 (by simp [upperBounds, hx, hy])
      inf := m
      inf_le_left := fun x y => (hm x y).1 (by simp)
      inf_le_right := fun x y => (hm x y).1 (by simp)
      le_inf := fun x y z hx hy => (hm y z).2 (by simp [lowerBounds, hx, hy]) }
  let : BoundedOrder (w775528 Λ M) :=
    { top := ⟨_, w093953 ⊤⟩, le_top := fun _ _ => le_top, bot := ⟨_, w093953 ⊥⟩, bot_le := fun _ _ => bot_le }
  let : w919496 (w775528 Λ M) :=
    ⟨w775528.v857391, fun x y => w898197 (hj x y) (hm x y), w755407, fun a h _ => w599192 a h, fun a h _ => w625916 a h⟩
  exact w865955 S

end w191166
end w904492
end w357961

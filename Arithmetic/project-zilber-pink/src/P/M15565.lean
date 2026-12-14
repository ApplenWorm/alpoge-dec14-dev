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

private theorem w572514 {L : Type*} [Lattice L] [w919496 L] {a b : L} (c : L) (h : a ≤ b) :
    rel a c ≤ v560712 c b := by
  linarith [w668624 a b c, w644840 h, w189959 b c, w640794 b c, w858848 c b]

private theorem w166846 {L : Type*} [Lattice L] [w919496 L] (a : L) {b c : L} (h : b ≤ c) :
    rel a c ≤ v560712 a b := by
  linarith [w668624 a b c, w644840 h, w189959 a b, w858848 b a]

theorem w093953 (S : M.Sub Unit) : w738137 Λ fun _ => S := fun ε hε =>
  ⟨0, w657597.const S, (w657597.w079396 S).1, fun s => by simp [w657597.at, w657597.w166962, w445792, hε.le]⟩

theorem w755407 : StrictMono (w775528.v857391 : w775528 Λ M → ℝ) := fun x y h => by
  have hle : ∀ s, x.1 s ≤ y.1 s := fun s => h.le s
  refine lt_of_le_of_ne ?_ fun he => h.ne (w775528.ext fun s => w088851 (hle s) ?_)
  · simpa only [w415611] using w472769 (hle OnePoint.infty)
  · rw [w415611, w415611, he]

theorem w950412 {g : OnePoint K → M.Sub Unit} {a : ℕ → w775528 Λ M}
    (lim : ∀ s, Tendsto (fun n => (a n).v857391) atTop (𝓝 (val (g s))))
    (h : ∀ n s, v560712 (g s) ((a n).1 s) = |val (g s) - (a n).v857391|) : w738137 Λ g := by
  have w573381 : ∀ s, val (g s) = val (g OnePoint.infty) := fun s => tendsto_nhds_unique (lim s) (lim _)
  refine w866598 fun ε hε => ?_
  obtain ⟨n, hn⟩ := ((lim OnePoint.infty).eventually (Metric.ball_mem_nhds _ hε)).exists
  have hn' := Metric.mem_ball.1 hn
  rw [Real.dist_eq] at hn'
  exact ⟨a n, fun s => by rw [h, w573381, abs_sub_comm]; exact hn'.le⟩

theorem w599192 (a : ℕ → w775528 Λ M) (h : Monotone a) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => (a n).v857391) atTop (𝓝 b.v857391) := by
  let g : OnePoint K → M.Sub Unit := fun s => ⨆ n, (a n).1 s
  have le : ∀ n s, (a n).1 s ≤ g s := fun n s => le_iSup (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).v857391) atTop (𝓝 (val (g s))) := fun s => by
    simpa only [w415611] using
      w694147.w446637 (fun m n hmn => h hmn s : Monotone fun n => (a n).1 s)
  let b : w775528 Λ M := ⟨g, w950412 lim fun n s => by
    rw [w640794, w217093 (le n s), w415611,
      abs_of_nonneg (sub_nonneg.2 (w415611 (a n) s ▸ w472769 (le n s)))]⟩
  exact ⟨b, fun n s => le n s, w415611 b OnePoint.infty ▸ lim _⟩

theorem w625916 (a : ℕ → w775528 Λ M) (h : Antitone a) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => (a n).v857391) atTop (𝓝 b.v857391) := by
  let g : OnePoint K → M.Sub Unit := fun s => ⨅ n, (a n).1 s
  have le : ∀ n s, g s ≤ (a n).1 s := fun n s => iInf_le (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).v857391) atTop (𝓝 (val (g s))) := fun s => by
    simpa only [w415611] using
      w694147.w630051 (fun m n hmn => h hmn s : Antitone fun n => (a n).1 s)
  let b : w775528 Λ M := ⟨g, w950412 lim fun n s => by
    rw [w217093 (le n s), w415611, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (w415611 (a n) s ▸ w472769 (le n s)))]⟩
  exact ⟨b, fun n s => le n s, w415611 b OnePoint.infty ▸ lim _⟩

theorem w457514 {c : w775528 Λ M} {g : OnePoint K → M.Sub Unit}
    (h : Tendsto (fun s => v560712 (c.1 s) (g s)) cofinite (𝓝 0)) : Tendsto (fun s => val (g s)) cofinite (𝓝 c.v857391) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h
  rw [Real.norm_eq_abs, ← w415611 c s, abs_sub_comm]
  exact w318761 _ _

variable [Infinite K]

section w277282
variable {𝔞 𝔟 : w657597 M} (ha : 𝔞.w015542) (hb : 𝔟.w015542) (f : ℕ)
include ha hb

theorem w013203 :
    Tendsto (fun s => v560712 ((𝔞.v467638 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have e : ∀ s, v560712 ((𝔞.v467638 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.v467638 𝔟).v857391 := fun s => by
    have hle : (𝔞.v467638 𝔟).at Λ f s ≤ 𝔞.at Λ f s ⊓ 𝔟.at Λ f s :=
      le_inf (w657597.v422210 (w657597.v186788.2 fun e => inf_le_left) _)
        (w657597.v422210 (w657597.v186788.2 fun e => inf_le_right) _)
    rw [w217093 hle, w782602]
  simp only [e]
  simpa using (w276809 ha hb f).sub_const (𝔞.v467638 𝔟).v857391

theorem w217129 :
    Tendsto (fun s => v560712 ((𝔞.v769418 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have e : ∀ s, v560712 ((𝔞.v769418 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.v467638 𝔟).v857391 := fun s => by
    have hle : 𝔞.at Λ f s ⊔ 𝔟.at Λ f s ≤ (𝔞.v769418 𝔟).at Λ f s :=
      sup_le (w657597.v422210 w657597.w250546 _) (w657597.v422210 w657597.w850906 _)
    rw [w640794, w217093 hle]
    linarith [w919496.w391512 (𝔞.at Λ f s) (𝔟.at Λ f s), w782602 (Λ := Λ) (𝔞.v769418 𝔟) f s,
      w782602 (Λ := Λ) 𝔞 f s, w782602 (Λ := Λ) 𝔟 f s, w657597.w302757 ha hb]
  simp only [e]
  simpa using (w276809 ha hb f).sub_const (𝔞.v467638 𝔟).v857391
end w277282

theorem w843048 (x y : w775528 Λ M) : ∃ m : w775528 Λ M, Tendsto (fun s => v560712 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  refine w278811 fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ⟨ha, ha'⟩, hb, hb'⟩ := w491642 x y (by positivity : 0 < ε / 3)
  refine ⟨w775528.gen Λ f _ (ha.v467638 hb), ?_⟩
  filter_upwards [(w013203 (Λ := Λ) ha hb f).eventually
    (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with s hs
  show v560712 ((𝔞.v467638 𝔟).at Λ f s) _ ≤ ε
  linarith [w654087 ((𝔞.v467638 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) (x.1 s ⊓ y.1 s), ha' s, hb' s,
    w570256 (𝔞.at Λ f s) (x.1 s) (𝔟.at Λ f s) (y.1 s), w640794 (x.1 s) (𝔞.at Λ f s),
    w640794 (y.1 s) (𝔟.at Λ f s), Set.mem_Iic.1 hs]

theorem w975088 (x y : w775528 Λ M) : ∃ j : w775528 Λ M, Tendsto (fun s => v560712 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  refine w278811 fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ⟨ha, ha'⟩, hb, hb'⟩ := w491642 x y (by positivity : 0 < ε / 3)
  refine ⟨w775528.gen Λ f _ (ha.v769418 hb), ?_⟩
  filter_upwards [(w217129 (Λ := Λ) ha hb f).eventually
    (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with s hs
  show v560712 ((𝔞.v769418 𝔟).at Λ f s) _ ≤ ε
  linarith [w654087 ((𝔞.v769418 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) (x.1 s ⊔ y.1 s), ha' s, hb' s,
    w665369 (𝔞.at Λ f s) (x.1 s) (𝔟.at Λ f s) (y.1 s), w640794 (x.1 s) (𝔞.at Λ f s),
    w640794 (y.1 s) (𝔟.at Λ f s), Set.mem_Iic.1 hs]

theorem w799898 {x y m : w775528 Λ M} (h : Tendsto (fun s => v560712 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) :
    IsGLB {x, y} m := by
  have hx : m ≤ x := w668788 h fun s => w166846 _ inf_le_left
  have hy : m ≤ y := w668788 h fun s => w166846 _ inf_le_right
  refine ⟨by rintro z (rfl | rfl) <;> assumption, fun w hw => w668788 h fun s => ?_⟩
  exact w572514 _ (le_inf (hw (Set.mem_insert _ _) s) (hw (Set.mem_insert_of_mem _ rfl) s))

theorem w011238 {x y j : w775528 Λ M} (h : Tendsto (fun s => v560712 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0)) :
    IsLUB {x, y} j := by
  have hx : x ≤ j := w668788 h fun s => w572514 _ le_sup_left
  have hy : y ≤ j := w668788 h fun s => w572514 _ le_sup_right
  refine ⟨by rintro z (rfl | rfl) <;> assumption, fun w hw => w668788 h fun s => ?_⟩
  exact w166846 _ (sup_le (hw (Set.mem_insert _ _) s) (hw (Set.mem_insert_of_mem _ rfl) s))

theorem w998249 {x y m : w775528 Λ M} (h : IsGLB {x, y} m) :
    Tendsto (fun s => v560712 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨m', hm'⟩ := w843048 x y
  rwa [h.unique (w799898 hm')]

theorem w392098 {x y j : w775528 Λ M} (h : IsLUB {x, y} j) :
    Tendsto (fun s => v560712 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨j', hj'⟩ := w975088 x y
  rwa [h.unique (w011238 hj')]

theorem w898197 {x y j m : w775528 Λ M} (hj : IsLUB {x, y} j) (hm : IsGLB {x, y} m) :
    j.v857391 + m.v857391 = x.v857391 + y.v857391 := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  refine tendsto_nhds_unique ((w457514 (w392098 hj)).add
    (w457514 (w998249 hm))) ?_
  simp only [w919496.w391512, w415611]
  exact tendsto_const_nhds

theorem v482028 (S : Set (w775528 Λ M)) : ∃ b, IsLUB S b := by
  let _ : Lattice (w775528 Λ M) :=
    { (inferInstance : PartialOrder (w775528 Λ M)) with
      sup := fun x y => (w975088 x y).choose
      inf := fun x y => (w843048 x y).choose
      le_sup_left := fun x y => (w011238 (w975088 x y).choose_spec).1 (Set.mem_insert _ _)
      le_sup_right := fun x y =>
        (w011238 (w975088 x y).choose_spec).1 (Set.mem_insert_of_mem _ rfl)
      sup_le := fun x y z hx hy =>
        (w011238 (w975088 x y).choose_spec).2 (by rintro w (rfl | rfl) <;> assumption)
      inf_le_left := fun x y => (w799898 (w843048 x y).choose_spec).1 (Set.mem_insert _ _)
      inf_le_right := fun x y =>
        (w799898 (w843048 x y).choose_spec).1 (Set.mem_insert_of_mem _ rfl)
      le_inf := fun x y z hy hz =>
        (w799898 (w843048 y z).choose_spec).2 (by rintro w (rfl | rfl) <;> assumption) }
  let _ : w919496 (w775528 Λ M) := ⟨w775528.v857391,
    fun a b => w898197 (w011238 (w975088 a b).choose_spec)
      (w799898 (w843048 a b).choose_spec),
    w755407, fun a h _ => w599192 a h, fun a h _ => w625916 a h⟩
  let _ : BoundedOrder (w775528 Λ M) :=
    { top := ⟨_, w093953 ⊤⟩, le_top := fun _ _ => le_top,
      bot := ⟨_, w093953 ⊥⟩, bot_le := fun _ _ => bot_le }
  exact w919496.w865955 S

end w191166
end w904492
end w357961

import P.M77963
import P.M93026
import P.M06671

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w276988.w006174
open w581521 w581521.w063846 Matrix Complex Metric Filter Topology K
open v783488 (w122178)
open v783488.w690583 (v957874)
variable {D : w063846} (c : w122178 D) {R b : ℕ}

def w754151 (g g' : Matrix (Fin c.N) (Fin c.N) ℂ) (h : g * g' = 1) : w122178 D :=
  have e : ∀ v, g *ᵥ g' *ᵥ v = v := fun v => by rw [mulVec_mulVec, h, one_mulVec]
  have e' : ∀ v, g' *ᵥ g *ᵥ v = v := fun v => by rw [mulVec_mulVec, mul_eq_one_comm.1 h, one_mulVec]
  have o : IsOpen (g.mulVec ⁻¹' c.Ω) := c.op.1.preimage (continuous_const.matrix_mulVec continuous_id)
  have a : AnalyticOnNhd ℝ (fun v => c.pt (g *ᵥ v)) (g.mulVec ⁻¹' c.Ω) := fun v m =>
    AnalyticAt.comp (g := c.pt) (f := g.mulVec) (c.w464246.1 _ m) (v957874 (g.mulVecLin.restrictScalars ℝ) v)
  { N := c.N
    B := c.B * g
    Ω := g.mulVec ⁻¹' c.Ω
    pt := fun v => c.pt (g *ᵥ v)
    cd := fun y => g' *ᵥ c.cd y
    op := ⟨o, c.op.2.1.linear_preimage (g.mulVecLin.restrictScalars ℝ),
      ((LinearMap.toContinuousLinearMap g'.mulVecLin).lipschitz.isBounded_image c.op.2.2.1).subset fun v m => ⟨_, m, e' v⟩,
      fun v w k => by
        rw [← mulVec_mulVec, ← mulVec_mulVec] at k
        rw [← e' v, c.op.2.2.2.1 k, e'], by rw [← Matrix.mul_assoc, c.op.2.2.2.2]⟩
    bij := ⟨fun v m => ⟨(c.bij.1 _ m).1, by rw [(c.bij.1 _ m).2, e']⟩, fun y m =>
      ⟨Set.mem_preimage.2 (Set.mem_of_eq_of_mem (e _) (c.bij.2 y m).1), by rw [e, (c.bij.2 y m).2.1], by rw [← mulVec_mulVec, e, (c.bij.2 y m).2.2]⟩⟩
    w464246 := ⟨a, (continuous_const.matrix_mulVec continuous_id).comp_continuousOn c.w464246.2⟩
    cr := fun v m => v783488.w690583.v054026 L.w764984 L.w926741 (c.B * g) (a v m).differentiableAt (mem_of_superset (o.mem_nhds m) fun x k =>
      ⟨(c.bij.1 _ k).1, by rw [← (c.bij.2 _ (c.bij.1 _ k).1).2.2, (c.bij.1 _ k).2, mulVec_mulVec]⟩)
    w499379 := fun γ k v m => AnalyticAt.comp (g := g'.mulVec) (v957874 g'.mulVecLin _)
      (AnalyticAt.comp (g := fun v => c.cd (v089970 γ (c.pt v))) (f := g.mulVec) (c.w499379 γ k _ m) (v957874 g.mulVecLin v)) }

theorem dim : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1

theorem w683317 (B : Matrix (Fin D.n) (Fin c.N) ℂ) (h : ∀ y ∈ D.X, ∃ v, B *ᵥ v = D.co D.y₀ y) :
    ∃ g g' : Matrix (Fin c.N) (Fin c.N) ℂ, g * g' = 1 ∧ c.B * g = B := by
  have t : (LinearMap.range B.mulVecLin).comap c.B.mulVecLin = ⊤ := Submodule.eq_top_of_nonempty_interior' _ ⟨_, mem_interior.2
    ⟨c.Ω, fun v m => (h _ (c.bij.1 v m).1).imp fun w e => e.trans ((c.bij.2 _ (c.bij.1 v m).1).2.2.symm.trans
      (congrArg _ (c.bij.1 v m).2)), c.op.1, (c.bij.2 _ v783488.w851393.w347119).1⟩⟩
  choose u hu using fun j => (t.ge (Submodule.mem_top (x := Pi.single j 1)) : ∃ w, B *ᵥ w = c.B *ᵥ Pi.single j 1)
  have e : B * (of u)ᵀ = c.B := Matrix.ext fun i j => (congrFun (hu j) i).trans (by simp)
  have i : IsUnit (of u)ᵀ := mulVec_injective_iff_isUnit.1 fun v w k => c.op.2.2.2.1 (by rw [← e, ← mulVec_mulVec, ← mulVec_mulVec, k])
  rw [isUnit_iff_isUnit_det] at i
  exact ⟨_, _, nonsing_inv_mul _ i, by rw [← e, mul_nonsing_inv_cancel_right _ _ i]⟩

theorem small (h : w224615 D R) : ∃ c : w122178 D, w436018 ℂ (A 106 R) c.B := by
  obtain ⟨c⟩ := w399875.w497977.w589918 D
  have := v783589.w175094.w975141 h.1
  have : w387423 (w975141 h.1) D 0 := ⟨h⟩
  have : w219439 (w975141 h.1) c.N 0 := ⟨(dim c).trans h.2.1.1⟩
  obtain ⟨B, m, a⟩ := (w577477 (w693945.w641148 h.1 (j := 100)) (o097893 (w975141 h.1) _ 100)
    (S := fun B : Matrix (Fin D.n) (Fin c.N) ℂ => ∀ y ∈ D.X, ∃ v, B *ᵥ v = D.co D.y₀ y) (w946645 (w975141 h.1) 100)
    fun y m => ⟨_, (c.bij.2 y m).2.2⟩).1
  obtain ⟨g, g', e, rfl⟩ := w683317 c B m
  rw [w693945.w400815] at a
  exact ⟨w754151 c g g' e, fun j => w693945.w400815 (j := 1) (k := 105) ▸ (v783589.w761550.2.2 _ _ (w693945.w641148 h.1)).2 fun i => a (j.1, j.2.1, i)⟩

def G (v : Fin c.N → ℂ) (y : w295602 D.n ℝ) : Prop := y ∈ D.X ∧ c.B *ᵥ v = D.co D.y₀ y
variable {c} {v : Fin c.N → ℂ} {y : w295602 D.n ℝ}
theorem G.v811181 (h : G c v y) : c.cd y = v := c.op.2.2.2.1 ((c.bij.2 y h.1).2.2.trans h.2.symm)
theorem G.v509008 (h : G c v y) : v ∈ c.Ω := h.v811181 ▸ (c.bij.2 y h.1).1
theorem G.v749107 (h : G c v y) : c.pt v = y := h.v811181 ▸ (c.bij.2 y h.1).2.1
theorem w394425 (h : y ∈ D.X) : G c (c.cd y) y := ⟨h, (c.bij.2 y h).2.2⟩
theorem w265655 (h : v ∈ c.Ω) : G c v (c.pt v) := by
  have := w394425 (c := c) (c.bij.1 v h).1
  rwa [(c.bij.1 v h).2] at this
theorem w506046 {s : Sc} {j : ℕ} (h : w436018 ℂ (s.v836415 j) c.B) : K.w779472 ℝ s c.B (j + 1) :=
  ⟨fun y => (K.w779472.v376620 (K := ℝ) (z := c.B y.1 y.2.1) (h (y.1, y.2.1, ()))).al y.2.2⟩
section
variable {s : Sc} {j k : ℕ} [w439279 w309952 s] [u : w387423 s D j] [K.w779472 ℝ s c.B k]
instance w869151 : w219439 s c.N j := ⟨(dim c).trans u.h.2.1.1⟩
theorem w708035 : w673381 w309952 s (fun _ (p : (Fin c.N → ℂ) × w295602 D.n ℝ) => G c p.1 p.2) (max j k + 70) :=
  (inferInstance : w673381 w309952 s (fun _ (p : (Fin c.N → ℂ) × w295602 D.n ℝ) => p.2 ∈ D.X ∧ c.B *ᵥ p.1 = D.co D.y₀ p.2) _).up'
instance w327731 {α : Type} [v405338 ℝ α] {f : α → Fin c.N → ℂ} {g : α → w295602 D.n ℝ} {i l : ℕ} [w299855 ℝ s f i] [w299855 ℝ s g l] :
    w673381 w309952 s (fun _ a => G c (f a) (g a)) (max (max j k + 70) (max i l) + 1) := w708035.comp₂ (S := fun _ => G c) α f g i l
end

theorem w994276 {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {f : E → E'} {K : Set E} (k : IsCompact K) (a : AnalyticOnNhd ℝ f K) : ∀ᶠ u : ℝ in atTop, ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ u * ‖x - y‖ := by
  obtain ⟨C, h⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact k (f := f) fun x m =>
    let ⟨C, t, ht, h⟩ := ((a x m).contDiffAt (n := 1)).exists_lipschitzOnWith
    ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, h⟩
  exact (eventually_ge_atTop (C : ℝ)).mono fun u l x m y m' =>
    (h.norm_sub_le m m').trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))
theorem w115587 (D : w063846) (t : ℝ) : IsCompact (D.X ∩ closedBall 0 t) :=
  (isCompact_closedBall 0 t).inter_left (L.w764984 _ D.L _ D.mem).2.2.2.1

variable (c)
theorem v994369 : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → ‖v‖ ≤ u :=
  let ⟨C, h⟩ := c.op.2.2.1.exists_norm_le
  (eventually_ge_atTop C).mono fun _ l v _ m => (h v m.v509008).trans l
theorem v357555 (t : ℝ) : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → (∀ w, (1 + t) * ‖w - v‖ < 1 → ∃ x, G c w x) → ‖y‖ ≤ u := by
  have s : (⋂ w ∈ c.Ωᶜ, {v | 1 ≤ (1 + t) * ‖w - v‖}) ⊆ c.Ω := fun v m => by_contra fun n => by
    have : 1 ≤ (1 + t) * ‖v - v‖ := Set.mem_iInter₂.1 m v n
    rw [sub_self, norm_zero, mul_zero] at this
    exact not_lt.2 this one_pos
  obtain ⟨C, h⟩ := (isCompact_of_isClosed_isBounded (isClosed_biInter fun w _ => isClosed_le continuous_const (by fun_prop))
    (c.op.2.2.1.subset s)).exists_bound_of_continuousOn (c.w464246.1.continuousOn.mono s)
  exact (eventually_ge_atTop C).mono fun u l v y m k => m.v749107 ▸ (h v (Set.mem_iInter₂.2 fun w n => not_lt.1 fun q =>
    (k w q).elim fun _ p => n p.v509008)).trans l
theorem e2 (t : ℝ) : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → ‖y‖ ≤ t → ∀ w, u * ‖w - v‖ ≤ 1 → ∃ x, G c w x ∧ ‖x - y‖ ≤ u * ‖w - v‖ := by
  have k := (w115587 D t).image_of_continuousOn (c.w464246.2.mono Set.inter_subset_left)
  obtain ⟨δ, δ0, s⟩ := k.exists_cthickening_subset_open c.op.1 (Set.image_subset_iff.2 fun y m => (c.bij.2 y m.1).1)
  filter_upwards [w994276 k.cthickening (c.w464246.1.mono s), eventually_ge_atTop δ⁻¹] with u h l v y m n w q
  have p : v ∈ c.cd '' (D.X ∩ closedBall 0 t) := ⟨y, ⟨m.1, mem_closedBall_zero_iff.2 n⟩, m.v811181⟩
  have p' := mem_cthickening_of_dist_le w v δ _ p (by
    rw [dist_eq_norm, ← inv_mul_le_one₀ δ0]; exact (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans q)
  exact ⟨_, w265655 (s p'), m.v749107 ▸ h w p' v (self_subset_cthickening _ p)⟩
theorem w694113 (t : ℝ) : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → ‖y‖ ≤ t → ∀ w x, G c w x → ‖w - v‖ ≤ u * ‖x - y‖ := by
  obtain ⟨F, -, hF⟩ := v783488.w309628.left c
  obtain ⟨C, hC⟩ := c.op.2.2.1.exists_norm_le
  filter_upwards [w994276 (w115587 D (t + 1)) (f := fun y => F (D.co D.y₀ y)) fun y m => AnalyticAt.comp (g := F)
    (v957874 (F.restrictScalars ℝ) _) (v783488.w690583.w360852 L.w764984 L.w926741 v783488.w851393.w347119 m.1), eventually_ge_atTop (C + C)] with u h l v y m n w x m'
  have k := (norm_sub_le w v).trans ((add_le_add (hC w m'.v509008) (hC v m.v509008)).trans l)
  rcases le_total ‖x‖ (t + 1) with q | q
  · have := h x ⟨m'.1, mem_closedBall_zero_iff.2 q⟩ y ⟨m.1, mem_closedBall_zero_iff.2 (by linarith)⟩
    rwa [hF _ m.1, hF _ m'.1, m.v811181, m'.v811181] at this
  · exact k.trans (le_mul_of_one_le_right ((norm_nonneg _).trans k) (by linarith [norm_sub_norm_le x y]))

section
variable {s : Sc} [w439279 w309952 s] [w387423 s D 0] [K.w779472 ℝ s c.B 1]
theorem v597811 : w580425 (s.v836415 99) fun u : ℝ => ∀ v y, G c v y → ‖v‖ ≤ u := w402775 s 99
theorem v560712 : w580425 (s.v836415 99) fun p : ℝ × ℝ => ∀ v y, G c v y → (∀ w, (1 + p.1) * ‖w - v‖ < 1 → ∃ x, G c w x) → ‖y‖ ≤ p.2 := w946645 s 99
theorem v720774 : w580425 (s.v836415 99) fun p : ℝ × ℝ => ∀ v y, G c v y → ‖y‖ ≤ p.1 → ∀ w, p.2 * ‖w - v‖ ≤ 1 → ∃ x, G c w x ∧ ‖x - y‖ ≤ p.2 * ‖w - v‖ :=
  w946645 s 99
theorem v922245 : w580425 (s.v836415 99) fun p : ℝ × ℝ => ∀ v y, G c v y → ‖y‖ ≤ p.1 → ∀ w x, G c w x → ‖w - v‖ ≤ p.2 * ‖x - y‖ := w946645 s 99
end

theorem v157470 (h : w224615 D R) (a : w436018 ℂ R c.B) (l : A 100 R ≤ b) : w151962 D b c := by
  have := v783589.w175094.w975141 h.1
  have : w387423 (w975141 h.1) D 0 := ⟨h⟩
  have := w506046 (s := w975141 h.1) (j := 0) a
  have B := w693945.w641148 h.1 (j := 99)
  have l' : A 1 (A 99 R) ≤ b := w693945.w400815.trans_le l
  refine ⟨w763140 a ((w693945.v381367 le_rfl).trans l), fun v ρ r s => ?_, fun y m => ⟨w765904 B (v597811 c (s := w975141 h.1)) (v994369 c) l' le_rfl _ y (w394425 m),
    fun w q => ?_, fun x m' => ?_⟩⟩
  · have w575353 := one_pos.trans_le r
    refine w258362 B (v560712 c (s := w975141 h.1)) (v357555 c) (fun t t' u t0 l k v y m n => k v y m fun w q => n w
      ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt q)) l' (sub_nonneg.2 r) (by rw [add_sub_cancel]) v _
      (w265655 (s (mem_ball_self (inv_pos.2 w575353)))) fun w q => ⟨_, w265655 (s ?_)⟩
    rw [add_sub_cancel] at q
    rwa [mem_ball_iff_norm, ← one_div, lt_div_iff₀' w575353]
  · obtain ⟨x, m', k⟩ := w258362 B (v720774 c (s := w975141 h.1)) (e2 c) (fun t t' u t0 l k v y m n => k v y m (n.trans l)) l' (norm_nonneg y)
      (u := v132842 b y) le_rfl _ y (w394425 m) le_rfl w (by rwa [mem_closedBall_iff_norm, ← one_div, le_div_iff₀' w338283] at q)
    exact ⟨m'.v509008, m'.v749107 ▸ k⟩
  · exact w258362 B (v922245 c (s := w975141 h.1)) (w694113 c) (fun t t' u t0 l k v y m n => k v y m (n.trans l)) l' (norm_nonneg y)
      (u := v132842 b y) le_rfl _ y (w394425 m) le_rfl _ x (w394425 m')

theorem w079856 (h : w224615 D R) (l : A 206 R ≤ b) : w443625 D R b :=
  ⟨(small h).imp fun c a => v157470 c (w899648 h (w693945.v381367 le_rfl)) a (w693945.w400815.trans_le l), fun c a => v157470 c h a ((w693945.up le_rfl).trans l)⟩
theorem w589918 {F : ℕ → ℕ} (g : w265480 F) : w832119 (w733626 F) := fun _ R _ h l => w079856 h ((w349825 g (n := 99) (by omega) R).trans l)

end w399838.w276988.w006174

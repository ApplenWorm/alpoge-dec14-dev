import P.M67108

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w873140
open w357961 w357961.w075803 E
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)

section w731238
variable {ι V : Type} {e : ℝ}

def w932840 (e : ℝ) (r : v922959 ι V) : v922959 ι V :=
  { r with
    θ := (1 - e) * r.θ - e
    γ := (1 - e) * r.γ + e
    pl := r.pl.map fun f => ⟨f.ϖ, (1 - e) * f.g, f.P.map (w300223 e)⟩ }

theorem w559550 (o : V) (r : v922959 ι V) : (w932840 e r).K o = (r.K o).map (w300223 e) := by
  unfold v922959.K w689164.map
  rw [w689164.w362030, List.map_map]
  refine congrArg _ ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
  show _ ⊓ w689164.atom (w667447.t o {f.ϖ} ((1 - e) * f.g + ((1 - e) * r.θ - e))) =
    _ ⊓ w689164.atom (w667447.t o {f.ϖ} ((1 - e) * (f.g + r.θ) - e))
  rw [mul_add, add_sub_assoc]
  rfl

theorem w010178 {θ k : ℝ} (he : 0 ≤ e) (w681963 : e ≤ 1 / 4) (h : 2 * e ≤ θ) (h' : θ ≤ k) :
    0 ≤ (1 - e) * θ - e ∧ (1 - e) * θ - e ≤ k := ⟨by nlinarith, by nlinarith⟩

theorem w524253 {k : ℕ} {A : Set V} (he : 0 ≤ e) (w681963 : e ≤ 1 / 4) (hk : 1 ≤ k) {x : w689164 (w667447 ι V)}
    (h : x.v783589 fun a => a.v364617 k ∧ a.w231743 A) (h' : x.v783589 (w714560 (2 * e))) :
    (x.map (w300223 e)).v783589 fun a => a.v364617 k ∧ a.w231743 A := by
  induction x with
  | atom a =>
    cases a with
    | t z T θ => exact ⟨⟨h.1.1, w010178 he w681963 h' h.1.2.2⟩, h.2⟩
    | c ω γ =>
      have w456038 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      obtain ⟨⟨h₁, h₂, h₃, h₄⟩, -⟩ := h
      exact ⟨⟨h₁, h₂, by nlinarith, by nlinarith⟩, trivial⟩
  | sup x y ih ih' => exact ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
  | inf x y ih ih' => exact ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
end w731238

@[reducible] def w405816 (e : ℝ) (T : w673368) : w673368 := { T with rules := T.rules.map (w932840 e) }

variable {T : w673368} {w441847 : T.V → ℝ} {e : ℝ}

theorem w995255 (wf : T.v855993) (he : 0 ≤ e) (w681963 : e ≤ 1 / 4) (sp : w522312 T w441847 e) : (w405816 e T).v855993 := by
  refine ⟨wf.card, wf.ne, wf.dep, wf.tau, wf.zero, ?_, fun r' hr' => ?_⟩
  · refine le_trans (le_of_eq (congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun r _ => ?_)))) wf.size
    exact (congrArg w756867 (w559550 T.o r)).trans (w935253 _ _)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    obtain ⟨h₁, h₂, h₃⟩ := wf.rule r hr
    obtain ⟨-, -, s₁, s₂⟩ := sp r hr
    refine ⟨⟨h₁.1, w010178 he w681963 s₁ h₁.2.2⟩, ?_, fun f' hf' => ?_⟩
    · rw [w559550]
      exact w524253 he w681963 wf.card.2.2 h₂ s₂
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
      exact ⟨(h₃ f hf).1, mul_nonneg (by linarith) (h₃ f hf).2⟩

theorem w407216 {Q q : ℕ} {J : ℝ} {y : T.V → T.ι → ℤ} {a : T.V → T.ι → ℕ} (h : w077423 T Q J q y a) :
    w077423 (w405816 e T) Q J q y a := by
  refine ⟨h.zero, h.adm, h.small, fun r' hr' => ?_, fun r' hr' => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    exact h.wt r hr
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    refine ⟨fun f' hf' => ?_, List.pairwise_map.2 (h.w031609 r hr).2⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
    exact (h.w031609 r hr).1 f hf

theorem w106077 {len : w689164 (w667447 T.ι T.V) → w689164 (w667447 T.ι T.V) → ℝ} {dp : T.V → T.ι → ℝ} {F η η' : ℝ}
    (he : 0 ≤ e) (w681963 : e ≤ 1 / 4) (hF : 0 ≤ F) (hη : F * η ≤ (1 - e) * η')
    (pos : ∀ x x', 0 ≤ F * len (w689164.map (w300223 e) x) (w689164.map (w300223 e) x'))
    (h : w903476 (w405816 e T) (fun v => (1 - e) * w441847 v - e) len dp 0 η) :
    w903476 T w441847 (fun x x' => F * len (x.map (w300223 e)) (x'.map (w300223 e))) dp (2 * e) η' := by
  intro r hr
  have h₀ := h _ (List.mem_map.2 ⟨r, hr, rfl⟩)
  rw [w559550] at h₀
  have h₁ : ((w932840 e r).pl.map fun f => dp r.z f.ϖ * f.g).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => mul_left_comm _ _ _))
  have h₂ : F * ((w932840 e r).pl.map fun f => dp r.z f.ϖ * f.g * (len ((v466245 w441847 r).map (w300223 e)) f.P +
      len ((v466245 w441847 r).map (w300223 e)) (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g * (F * len ((v466245 w441847 r).map (w300223 e)) (f.P.map (w300223 e)) +
        F * len ((v466245 w441847 r).map (w300223 e)) (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
    simp only [Function.comp]
    ring
  have h₃ := mul_le_mul_of_nonneg_left h₀ hF
  have h₄ := pos (v466245 w441847 r) (r.K T.o)
  change F * ((((w932840 e r).pl.map fun f => dp r.z f.ϖ * f.g).sum - ((1 - e) * r.γ + e) - 0) *
    len ((v466245 w441847 r).map (w300223 e)) ((r.K T.o).map (w300223 e))) ≤ _ at h₃
  rw [mul_add, h₁, mul_left_comm] at h₃
  refine le_of_mul_le_mul_left (a := 1 - e) ?_ (by linarith)
  rw [mul_add]
  refine le_trans ?_ (h₃.trans (add_le_add h₂.le hη))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) h₄

theorem w763049 : w861263 := by
  intro hD L hL T w441847 c E wf hτ hc hE sp J w513829 M hM w354958
  obtain ⟨s, w975141, w108701, w114542, sF, w727006⟩ := hD T.dep T.n c E wf.ne wf.dep hc hE
  have w421781 : 4 ≤ w885786 c T.n E := by
    have pos : 0 < w885786 c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold w693083 at w513829 ⊢
  generalize w885786 c T.n E = F at *
  have w608183 : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have w681963 : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) w608183
  generalize (1 : ℝ) / E = e at *
  have w450000 : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have w677179 : (4 : ℝ) ≤ F := by exact_mod_cast w421781
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have w507001 : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have w387038 : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have w847787 : 0 ≤ J := (Nat.cast_nonneg _).trans w513829
  obtain ⟨q, hq, w780477, w423175, hy⟩ := hL (w405816 e T) (fun v => (1 - e) * w441847 v - e) s ((T.k + 1) * F ^ 2) J
    ⟨w995255 wf he w681963 sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km), w975141.trans w387038, w108701, w114542,
      sF.trans (mul_le_mul_of_nonneg_right w387038 s.w161285.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact w010178 he w681963 (sp r hr).1 (sp r hr).2.1)
    w513829 M hM (w354958.trans (mul_le_mul_of_nonneg_right (by linarith) w847787))
  refine ⟨q, hq, w780477, w423175, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, w729626, ex, un, w499361, w764768, rules⟩ := hy y a (w407216 hV)
  have σ1 : 1 ≤ σ := by linarith
  have w314287 := s.w161285
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ w499361) w314287.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) w114542
  refine ⟨p, hp, (1 - e) * (s.N * σ), w729626, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans w499361).trans ((le_self_pow₀ σ1 (by norm_num)).trans w764768)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans w764768
  · have law := w727006 p W ζ σ X y' T.k wf.card.2.2 ex un w499361 w764768
    refine ⟨_, law, w106077 he w681963 (by linarith) ?_ law.nonneg (rules y' hy')⟩
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) w450000, ← mul_assoc, mul_comm (F : ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)

end w439130.w873140

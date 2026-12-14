import P.M85176
import P.M71608
import P.M76206

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w027281
open w581521 w581521.L Matrix w581521.w632733.K w581521.w569026.w725121 Filter Topology
open w810138 (w478944)
open W (w039537 w093127 v200799)
section
variable {κ κ' : Type} {a a' a'' : κ → ℂ} {b b' c c' : κ' → ℂ}
theorem w603763 : w478944 a a' → w478944 a' a := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem v749107 : w478944 a a' → w478944 a' a'' → w478944 a a'' := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ => ⟨t * s, mul_ne_zero h' h, by rw [e', e, smul_smul]⟩
theorem w153357 (h : w478944 a a') (n : a ≠ 0) : a' ≠ 0 := let ⟨_, h, e⟩ := h; e ▸ smul_ne_zero h n
theorem w416847 (n : a ≠ 0) (n' : a' ≠ 0) (h : ∀ i j, a i * a' j = a j * a' i) : w478944 a a' := by
  obtain ⟨i, hi : a i ≠ 0⟩ := Function.ne_iff.1 n
  have e : a' = (a' i / a i) • a := funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]; linear_combination h i j
  exact ⟨_, fun z => n' (by rw [e, z, zero_smul]), e⟩
theorem w166263 (n : v458770 a b c ≠ 0) (h : w478944 (v458770 a b c) (v458770 a' b' c')) : w478944 a a' ∧ w478944 b b' ∧ w478944 c c' := by
  obtain ⟨⟨i, j, k⟩, u : a i * (b j * c k) ≠ 0⟩ := Function.ne_iff.1 n
  obtain ⟨t, t0, e⟩ := h
  replace e : ∀ i j k, a' i * (b' j * c' k) = t * (a i * (b j * c k)) := fun i j k => congrFun e (i, j, k)
  have v := (e i j k).trans_ne (mul_ne_zero t0 u)
  simp only [mul_ne_zero_iff] at u v
  obtain ⟨⟨u1, w780697, w991243⟩, v1, v2, v3⟩ := And.intro u v
  refine ⟨⟨t * (b j * c k) / (b' j * c' k), by positivity, funext fun l => ?_⟩, ⟨t * (a i * c k) / (a' i * c' k), by positivity,
    funext fun l => ?_⟩, t * (a i * b j) / (a' i * b' j), by positivity, funext fun l => ?_⟩ <;>
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  exacts [by linear_combination e l j k, by linear_combination e i l k, by linear_combination e i j l]
variable [Fintype κ] [Fintype κ']
theorem v558972 {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C) (h : ∀ i, ‖a i‖ * t ≤ C) : ‖a‖ * t ≤ C := by
  have e : ∀ x : ℝ, x * t = ‖t‖ * x := fun x => by rw [Real.norm_of_nonneg ht, mul_comm]
  rw [e, ← norm_smul]
  exact (pi_norm_le_iff_of_nonneg hC).2 fun i => (norm_smul t (a i)).trans_le (e _ ▸ h i)
theorem w729319 : ‖a‖ * (‖b‖ * ‖c‖) ≤ ‖v458770 a b c‖ := by
  refine v558972 (by positivity) (norm_nonneg _) fun i => ?_
  rw [mul_left_comm]
  refine v558972 (by positivity) (norm_nonneg _) fun j => ?_
  rw [← mul_assoc, mul_comm]
  refine v558972 (by positivity) (norm_nonneg _) fun k => le_of_eq_of_le ?_ (norm_le_pi_norm (v458770 a b c) (i, j, k))
  simp only [v458770, norm_mul]; ring
theorem w019012 [DecidableEq κ'] (i : κ') : v458770 a (Pi.single i 1) (Pi.single i 1) ⬝ᵥ v458770 a' b c = (a ⬝ᵥ a') * (b i * c i) := by
  rw [dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => (Finset.sum_eq_single (i, i) (fun p _ h => ?_) (by simp)).trans (by simp [v458770, mul_assoc])
  obtain h | h := not_and_or.1 (mt Prod.ext_iff.2 h) <;> simp [v458770, Pi.single_eq_of_ne h]
end
variable {D : w063846} {x y : w295602 D.n ℝ} {α : w427199 D.n ℚ} {M M' w w' r Δ : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ}
theorem w938093 (E : v200799 D M w z Δ) (p : 0 < M') (d : M ∣ M') : w407988 D M' w z :=
  ⟨fun i => w414554 (E.w357546 i) d, fun k f h => w569026.w544176.w091202 (E.int M' k f p h)⟩
theorem w554012 {κ κ' : Type} [Fintype κ] [Fintype κ'] {a : w295602 D.n ℝ → κ → ℂ} {b c : w295602 D.n ℝ → κ' → ℂ} (p : 0 < w) (ha : w407988 D M w a)
    (hb : w407988 D M w' b) (hc : w407988 D M w' c) : w407988 D M (w + (w' + w')) fun x => v458770 (a x) (b x) (c x) := by
  refine ⟨fun i => w186267 (ha.1 _) (w186267 (hb.1 _) (hc.1 _)), fun k f h => ?_⟩
  obtain ⟨⟨C₁, h1⟩, ⟨C₂, h2⟩, C₃, h3⟩ := And.intro (ha.2 _ _ (w638585 h w)) (And.intro (hb.2 _ _ (w638585 h w')) (hc.2 _ _ (w638585 h w')))
  refine ⟨|C₁| * (|C₂| * |C₃|) + 1, fun y hy => le_of_pow_le_pow_left₀ (n := w + (w' + w')) (by omega) (by positivity) ?_⟩
  have u : ∀ {s C t : ℝ}, s ≤ C * t → 0 ≤ t → s ≤ |C| * t := fun h t => h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) t)
  have w456038 := u (h1 y hy) (by positivity)
  have w475049 := u (h2 y hy) (by positivity)
  have w303567 := u (h3 y hy) (by positivity)
  rw [norm_pow] at w456038 w475049 w303567
  rw [mul_pow, ← pow_mul, mul_comm k, pow_add ‖f y‖, pow_add ‖f y‖]
  generalize (w + (w' + w')) * k = n at w456038 w475049 w303567
  calc _ ≤ |C₁| * ‖a y‖ ^ n * (|C₂| * ‖b y‖ ^ n * (|C₃| * ‖c y‖ ^ n)) := by gcongr
    _ = |C₁| * (|C₂| * |C₃|) * (‖a y‖ * (‖b y‖ * ‖c y‖)) ^ n := by ring
    _ ≤ _ := mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) (by omega)))
      (pow_le_pow_left₀ (by positivity) w729319 n) (by positivity) (by positivity)
theorem w224873 {V : Type} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V} {p : ℂ → Prop} (h : ¬p 1) {u : V} (e : T u = u)
    (m : u ∈ ⨆ l, ⨆ _ : p l, T.eigenspace l) : u = 0 := by
  have l : (⨆ l, ⨆ _ : p l, T.eigenspace l) ≤ ⨆ l, ⨆ _ : l ≠ 1, T.eigenspace l := biSup_mono fun l a b => h (b ▸ a)
  exact Submodule.disjoint_def.1 (T.eigenspaces_iSupIndep 1) u (Module.End.mem_eigenspace_iff.2 (e.trans (one_smul _ _).symm)) (l m)
theorem w252406 {v : w295602 D.n ℝ} (hy : y ∈ D.X) (vp : v ∈ D.pp y) : D.pm y *ᵥ v337716 v = (2 : ℂ)⁻¹ • (Complex.I • v337716 (ad D.L ℝ y *ᵥ v) + v337716 v) := by
  have e : v337716 (-v) = -v337716 v := funext fun _ => Complex.ofReal_neg _
  rw [w063846.pm, w063846.w046811, w108612, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ← w801708, ← w801708, w769347 hy vp, e, sub_neg_eq_add]
theorem w383868 (gp : w926680.v508713) (N : w625294 D y α) (hy : y ∈ D.X) (hx : x ∈ D.X) (e : w039537 α x = x) : x = y := by
  obtain ⟨g1, g2, w731638, O, π, -, p1, le⟩ := N
  obtain ⟨v, vp, ex, h⟩ := ((gp D).2.2.2.2 y hy).2.2.1 x hx
  replace h : w343542 α *ᵥ v = v := h (w343542 α) ((gp D).2.2.1 (w343542 α) g2).1 e w731638
  have h2 : w343542 α *ᵥ ad D.L ℝ y *ᵥ v = ad D.L ℝ y *ᵥ v := by
    rw [mulVec_mulVec, w381899 g1.1.2.2, show w343542 α *ᵥ y = y from w731638, ← mulVec_mulVec, h]
  have m := le (LinearMap.mem_range_self _ (v337716 v))
  rw [mulVecLin_apply, w252406 hy vp] at m
  generalize ad D.L ℝ y *ᵥ v = u at h2 m
  have k : ∀ a, w343542 α *ᵥ a = a → (w240050.v083616 D α).mulVecLin (v337716 a) = v337716 a := fun a h => (w801708 (w343542 α) a).symm.trans (congrArg v337716 h)
  have z := w224873 (fun a => p1.ne (a.symm.trans (map_one _))) (by rw [map_smul, map_add, map_smul, k u h2, k v h]) m
  have v0 : v = 0 := funext fun i => by
    have : Complex.I * (u i : ℂ) + (v i : ℂ) = 0 := congrFun ((smul_eq_zero.1 z).resolve_left (by norm_num)) i
    simpa using congrArg Complex.re this
  rw [ex, v0, w611040, NormedSpace.exp_zero, one_mulVec]

theorem w217597 : w383473 := fun w059037 gp w795022 w953442 D M w r z z' Δ M₁ w₁ r₁ z₁ Δ₁ α y hy E E₁ N w269440 dl w044465 => by
  classical
  obtain ⟨-, M0, d3, w579066, -⟩ := E₁.pos
  have w398810 := w554012 w579066 (w938093 E₁ M0 dvd_rfl) (w938093 E M0 w269440) dl
  obtain ⟨nz, -, w511571⟩ := w795022 D M₁ _ _ _ M0 d3 (by omega) w398810
  obtain ⟨β, hβ⟩ := (w059037 D).1
  obtain ⟨cd, c⟩ := w632733.K.ex w059037 hβ
  have w166225 : ∀ {M}, 3 ∣ M → D.w499190 M ≤ D.w499190 3 := fun d =>
    Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  refine ⟨w398810, fun p₁ p w087246 q => ?_⟩
  obtain ⟨a, a0, w845117⟩ := E₁.w030417 y hy
  obtain ⟨i, hi : p i ≠ 0⟩ := Function.ne_iff.1 (w153357 q (w096560 E hy))
  have n0 : 0 < ‖(a ⬝ᵥ p₁) * (p i * p i)‖ := norm_pos_iff.2 (mul_ne_zero (by
    obtain ⟨s, s0, rfl⟩ := w087246
    rw [dotProduct_smul]; exact mul_ne_zero s0 a0) (mul_ne_zero hi hi))
  obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt n0 ‖v458770 p₁ p p‖
  obtain ⟨K, w456038, w475049, w303567⟩ := w845117 ε ε0
  have U : ∀ᶠ x in 𝓝 y, x ∈ D.X → ∀ γ ∈ D.w499190 3, w039537 α x = v089970 γ x → γ = 1 := ((continuous_id.prodMk
    (continuous_const.matrix_mulVec continuous_id : Continuous (w039537 α))).tendsto' y (y, y) (Prod.ext rfl N.2.2.1)).eventually (w953442 D y hy)
  have V := w475049.eventually_forall_of_forall_eventually (x₀ := (p₁, p)) (P := fun q x => x ∈ D.X → w478944 (z₁ x) q.1 → ∃ γ ∈ D.w499190 M₁,
      v089970 γ x ∈ D.X → ∀ γ' ∈ D.w499190 3, w039537 α (v089970 γ x) = v089970 γ' (v089970 γ x) → γ' = 1) fun x hx => by
    by_cases h : w478944 (z₁ x) p₁
    · obtain ⟨γ, g, e⟩ := E₁.sep x (w456038 hx) y hy (v749107 h (w603763 w087246))
      exact (((continuous_const.matrix_mulVec continuous_snd : Continuous fun t : _ × _ => v089970 γ t.2).tendsto' ((p₁, p), x) y e.symm).eventually U).mono
        fun t u _ _ => ⟨γ, g, u⟩
    · obtain ⟨j, l, ne⟩ : ∃ j l, z₁ x j * p₁ l - z₁ x l * p₁ j ≠ 0 := by_contra fun n =>
        h (w416847 (w096560 E₁ (w456038 hx)) (w153357 w087246 (w096560 E₁ hy)) fun j l => by_contra fun m => n ⟨j, l, sub_ne_zero.2 m⟩)
      have w130284 : ∀ j l, ContinuousWithinAt (fun t : ((Fin r₁ → ℂ) × (Fin r → ℂ)) × w295602 D.n ℝ => z₁ t.2 j * t.1.1 l) {t | t.2 ∈ D.X} ((p₁, p), x) :=
        fun j l => ContinuousWithinAt.mul (f := fun t : _ × _ => z₁ t.2 j) (g := fun t : ((Fin r₁ → ℂ) × _) × _ => t.1.1 l)
          (ContinuousWithinAt.comp (g := fun x => z₁ x j) (f := Prod.snd) (x := ((p₁, p), x)) (c.v046139 (E₁.w357546 j).1.1 x (w456038 hx))
            continuousWithinAt_snd fun _ => id) (Continuous.continuousWithinAt (by fun_prop))
      refine (eventually_nhdsWithin_iff.1 (((w130284 j l).sub (w130284 l j)).tendsto.eventually_ne ne)).mono fun t u m ⟨s, _, e⟩ => (u m ?_).elim
      change z₁ t.2 j * t.1.1 l - z₁ t.2 l * t.1.1 j = 0
      rw [show t.1.1 = s • z₁ t.2 from e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  have W : ∀ᶠ t : (Fin r₁ → ℂ) × (Fin r → ℂ) in 𝓝 (p₁, p), ‖v458770 t.1 t.2 t.2‖ * ε < ‖(a ⬝ᵥ t.1) * (t.2 i * t.2 i)‖ :=
    (isOpen_lt (f := fun t : (Fin r₁ → ℂ) × (Fin r → ℂ) => ‖v458770 t.1 t.2 t.2‖ * ε) (g := fun t => ‖(a ⬝ᵥ t.1) * (t.2 i * t.2 i)‖)
      (by unfold v458770; fun_prop) (by fun_prop)).mem_nhds hε
  filter_upwards [V, W] with t v u w283547
  obtain ⟨x, hx, pa⟩ := w511571 (v458770 a (Pi.single i 1) (Pi.single i 1)) _ ε K w456038 w475049 (fun x hx => by
    rw [w019012, norm_mul, norm_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left w729319 ε0.le)
    rw [← mul_assoc ε]
    gcongr
    exacts [w303567 x hx, norm_le_pi_norm _ i, norm_le_pi_norm _ i]) w283547 (by rwa [w019012, mul_comm ε])
  obtain ⟨γ, g, v⟩ := v x hx (w456038 hx) (w166263 (nz x (w456038 hx)) pa).1
  have m := w964983.P.w893910 (v905798 (w166225 d3 g)) (w456038 hx)
  have e : v458770 _ _ _ = D.w825404 (γ.1.map Int.cast) x ^ _ • v458770 _ _ _ := funext fun o => (w398810.1 o).2 γ g x (w456038 hx)
  obtain ⟨w747348, w583709, w462446⟩ := w166263 (nz _ m) (v749107 (w603763 ⟨_, fun h => nz _ m (by rw [e, h, zero_smul]), e⟩) pa)
  obtain ⟨γ', g', e'⟩ := E.sep _ m _ (N.1.1.2.2.2 _ m) (v749107 w583709 (w603763 (v749107 (w044465 _ m) w462446)))
  have := w383868 gp N hy m (by rw [show w039537 α _ = _ from e', v m γ' (w166225 E.pos.2.2.1 g') e']; exact (congrArg (· *ᵥ _) w533388).trans (one_mulVec _))
  exact this ▸ ⟨w747348, w583709⟩

end w399838.w561525.w027281

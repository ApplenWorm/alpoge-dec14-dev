import P.M12611
import P.M10764
import P.M75138
import P.M99357
import P.M81738
import P.M88026
import P.M90482

set_option autoImplicit false
noncomputable section
namespace w399838.F
open w581521 w581521.v568754 Matrix MvPolynomial
open w810138.F (w357546)
open w299695 (w981314 w042895)
open w299695.w747705.K (w409063)
open v805736.w446365 (w844588 v748001)
variable {D : w063846} {M : ℕ} {Γ : Subgroup (w473129 D.n)}

theorem w610785 (f : w409063) {A κ : Type} [Fintype κ] {X Y : Set A} {θ : A → κ → ℂ} {𝒯} (m : w810138.F.v827334 X θ 𝒯) (h : w810138.F.w989219 X (w357546 θ) Y)
    {w : ℕ} (k : ∀ c : Fin (w + 2) → κ, ∃ P e, P ≠ 0 ∧ IsHomogeneous P e ∧ ∀ τ ∈ Y, eval (θ τ ∘ c) P = 0) : w810138.F.dim X (w357546 θ) Y ≤ w := by
  obtain ⟨τ, hτ⟩ := h.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (m.ne τ (w299695.w035694.w253824 h.1 hτ))
  rw [(f.w602140 A κ X θ 𝒯 m).2 Y c h ⟨τ, hτ, hc⟩]
  by_contra! l
  obtain ⟨j, hj⟩ := ((f.w294458 κ _ (((f.w227671 A κ X θ 𝒯 m).2 c).1 Y h ⟨τ, hτ, hc⟩).1).1 (w + 1)).1 l
  obtain ⟨P, e, p0, p1, p2⟩ := k (Fin.cons c j)
  have t : ∀ x : Fin (w + 2) → ℂ, x 0 ≠ 0 → aeval (fun i : Fin (w + 1) => x i.succ / x 0)
      (aeval (Fin.cons 1 MvPolynomial.X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) = (x 0)⁻¹ ^ e * eval x P := fun x z => by
    rw [comp_aeval_apply, ← w299695.v286093.w119904 p1, aeval_eq_eval]
    exact congrArg (eval · P) (funext (Fin.cases (by simp [z]) fun i => by simp [div_eq_inv_mul]))
  rw [hj (aeval (Fin.cons 1 MvPolynomial.X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) (mem_vanishingIdeal_iff.2 (by
    rintro _ ⟨σ, s, rfl⟩
    rw [aeval_rename]
    exact (t (θ σ ∘ Fin.cons c j) s.2).trans (by rw [p2 σ s.1, mul_zero])))] at t
  refine mul_ne_zero p0 (X_ne_zero 0) (MvPolynomial.funext fun x => ?_)
  by_cases z : x 0 = 0
  · simp [z]
  · simpa [z] using t x z
theorem w225675 (lv : w581521.F.w249175) : ∀ γ ∈ D.w499190 1, ∀ s ∈ D.w499190 M, γ * s * γ⁻¹ ∈ D.w499190 M := fun γ g s h => by
  obtain ⟨a, c⟩ := ((lv D M).1 s).1 h
  refine ((lv D M).1 _).2 ⟨v905798 lv (mul_mem (mul_mem g (((lv D 1).1 s).2 ⟨a, fun _ _ => one_dvd _⟩)) (inv_mem g)), fun i j => ?_⟩
  rw [show (γ * s * γ⁻¹).1 - 1 = γ.1 * (s.1 - 1) * γ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl, mul_apply]
  refine Finset.dvd_sum fun _ _ => Dvd.dvd.mul_right ?_ _
  rw [mul_apply]; exact Finset.dvd_sum fun _ _ => (c _ _).mul_left _
theorem w511153 (lv : w581521.F.w249175) (w899098 : w950072) (ho : w444342) (w603763 : w812411) (M0 : 0 < M) {𝓕} (n : w810138.F.w937705 D.X 𝓕)
    (cl : ∀ W, w810138.F.v556251 D.X 𝓕 W ↔ w810138.F.v556251 D.X D.w414667 W ∧ w059429 (D.w499190 M) W = W) (l : D.w499190 M ≤ Γ) (a : Γ ≤ D.w499190 1) :
    v748001 (fun γ : Γ => v089970 γ.1) ((D.w499190 M).subgroupOf Γ) D.X 𝓕 (w296653 D Γ) :=
  ⟨fun x u => ⟨v286093.v834731 x, fun γ _ => ⟨w893910 lv (a γ.2) u, fun _ _ => v286093.w963817 _ _ x⟩⟩,
    ⟨fun z => ((w899098 D).1 M M0).2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right a z)⟩, n.empty, n.union, fun W h γ => by
      obtain ⟨h1, h2⟩ := w844588.1 ((cl W).1 h).1
      refine (cl _).2 ⟨w844588.2 ⟨Set.forall_mem_image.2 fun x u => w893910 lv (a γ.2) (h1 u), fun x u n => ?_⟩,
        (w992061 (w225675 lv) (a γ.2) W).symm.trans (congrArg _ ((cl W).1 h).2)⟩
      obtain ⟨f, w747348, w583709, w462446⟩ := h2 _ (w893910 lv (a γ⁻¹.2) u) fun v => n ⟨_, v, w303234 γ.1⁻¹ x⟩
      exact ⟨_, w112835 ho (v905798 lv (a γ⁻¹.2)) w747348, w583709, Set.forall_mem_image.2 fun y v =>
        (congrArg f (w303234 γ.1 y)).trans (w462446 y v)⟩,
    fun W h s u => w341202.1 ((cl W).1 h).2 s.1 u, fun W => ((w603763 D Γ a).2.1 W).trans (by
      rw [w415444]
      exact and_congr_left fun e => ((cl W).trans (and_iff_left (w341202.2 fun γ u => w341202.1 e γ (l u)))).symm)⟩
theorem w873203 (lv : w581521.F.w249175) (w599009 : w581521.F.w997614) (l : D.w499190 M ≤ Γ) {PP c} {b ω : ℝ} (re : w889363 D M PP c) (w222901 : ∀ P ∈ PP, w509102 D P c b)
    {S N} (h : w707236 D M S N) (o : b * N ^ 2 ≤ ω) : w571007 D.L D.y₀ Γ ω (w059429 Γ S) := by
  obtain ⟨U, y, a, d, rfl⟩ := h
  obtain ⟨γ, g, P, hP, r⟩ := re y a.1
  obtain ⟨n, e, -⟩ := v286093.v159054 lv w599009 (v905798 lv g) (v286093.w115923 a)
  obtain ⟨v, v1, v2⟩ := w222901 P hP _ _ N r n (v286093.w497516 (v905798 lv g) d)
  rw [← (w405687 ⟨n.1, n.2.1, v286093.w035153 a.2.2⟩).2] at e
  generalize U.map (w430843 γ).mulVecLin = U' at n e v2
  have s : ∀ j, w684624 (Pi.single j 1 : w295602 D.n ℤ) = Pi.single j 1 := fun j => funext fun i => by simp [w684624, Pi.single_apply]
  have : Submodule.span ℚ (w684624 '' Set.range fun j => v *ᵥ Pi.single j 1) = U' := by
    have le : Submodule.span ℚ (w684624 '' Set.range fun j => v *ᵥ Pi.single j 1) ≤ U' := Submodule.span_le.2 (by
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact (v2 _).1)
    refine le.antisymm fun x m => (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d.1.ne' : (N : ℚ) ≠ 0)).1 ?_
    have t : ∑ j, x j • w684624 (v *ᵥ Pi.single j 1) ∈ Submodule.span ℚ (w684624 '' Set.range fun j => v *ᵥ Pi.single j 1) :=
      sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
    refine Set.mem_of_eq_of_mem (sub_eq_zero.1 (v286093.w458269 n (sub_mem (U'.smul_mem _ m) (le t)) fun z u => ?_)) t
    rw [show (N : ℚ) • x = ∑ j, x j • (N : ℚ) • w684624 (Pi.single j 1) by
      simp only [s, smul_comm (x _), ← Finset.smul_sum, ← pi_eq_sum_univ'], ← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [← smul_sub, smul_dotProduct, (v2 _).2 z u, smul_zero]
  subst this
  refine ⟨_, ?_, n.2.1, (w573963 l _).trans (.trans (Set.Subset.antisymm ?_ ?_) (congrArg (w059429 Γ) e))⟩
  · rintro _ ⟨j, rfl⟩ i
    simpa using (v1 i j).trans o
  · rintro _ ⟨δ, h, x, b, rfl⟩
    exact ⟨δ * γ⁻¹, mul_mem h (inv_mem (l g)), _, ⟨x, b, rfl⟩, by rw [← v286093.w963817, inv_mul_cancel_right]⟩
  · rintro _ ⟨δ, h, _, ⟨x, b, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem h (l g), x, b, (v286093.w963817 _ _ _).symm⟩
open IntermediateField in
theorem w839828 {d : ℕ} {K : IntermediateField ℚ ℂ} (h : v715206 d K) {ζ : ℂ} (a : IsAlgebraic ℚ ζ) : ∃ d' K', v715206 d' K' ∧ ζ ∈ K' ∧ K ≤ K' := by
  obtain ⟨m, t, K₀, a1, a2, -, rfl⟩ := h
  have := adjoin.finiteDimensional (a.isIntegral.tower_top (A := adjoin ℚ (Set.range t)))
  exact ⟨_, _, ⟨m, t, K₀ ⊔ adjoin _ {ζ}, a1, finiteDimensional_sup _ _, le_rfl, rfl⟩,
    (le_sup_right : _ ≤ K₀ ⊔ _) (mem_adjoin_simple_self _ ζ), fun _ u => (le_sup_left : K₀ ≤ _) u⟩
theorem w772277 {κ ι : Type} {K : Subfield ℂ} {δ : ℕ} {P : MvPolynomial ι ℂ} (h : w042895 K δ P) (c : ι → κ) : w042895 K δ (rename c P) := by
  obtain ⟨⟨k, a, b⟩, e⟩ := h
  obtain ⟨Q, rfl⟩ : P ∈ (map K.subtype).range := mem_range_map_iff_coeffs_subset.2 fun x u => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 u
    exact ⟨⟨_, e m⟩, rfl⟩
  exact ⟨⟨k, a, b.rename_isHomogeneous⟩, fun m => by rw [← map_rename, coeff_map]; exact Subtype.property _⟩

open w299695.w619051 w299695.w035694 w299695.w747705.K in
theorem v761929 (f : w409063) (lv : w581521.F.w249175) (w599009 : w581521.F.w997614) (w959335 : w288750) (w899098 : w950072) (ho : w444342) (w603763 : w812411) (fr : w846000) (w557745 : w559914) : w662694 := by
  intro D M κ _ θ 𝒯 M0 w654583 B ζ b C w276667 w217862 w996675 hX hb hm Γ l g V hV
  classical
  have w245098 := B.model
  have hno := (f.w602140 _ _ _ _ _ w245098).1
  have c := w511153 lv w899098 ho w603763 M0 hno (w959335 D M κ θ 𝒯 M0 w654583 B) l g
  have e : v556251 D.L D.y₀ Γ = w810138.F.v556251 D.X (w296653 D Γ) := funext fun W => propext (fr D Γ g W)
  have w459056 : w989219 D.L D.y₀ Γ = w810138.F.w989219 D.X (w296653 D Γ) := by unfold w989219; rw [e]; rfl
  have w228463 : w061664 D.L D.y₀ Γ = w810138.F.w061664 D.X (w296653 D Γ) (w733592 D.L D.y₀ Γ) := by
    unfold w061664 w316019 dim v043199; rw [w459056]; rfl
  rw [e] at hV
  rw [w228463]
  refine ⟨?_, fun δ d e K he hK hζ w469651 => ?_⟩
  · obtain ⟨δ, d, K, k, 𝒢, a, h⟩ := w299695.w836453 hno ((c.cl V).1 hV).1
    obtain ⟨d', K', k', z, le⟩ := w839828 k w276667
    exact ⟨δ, d', K', k', z, 𝒢, fun P u => ⟨(a P u).1, fun m => le ((a P u).2 m)⟩, h⟩
  have hK' : w299695.w747705.w280918 d K.toSubfield := by
    obtain ⟨r, t, K₀, a1, a2, a3, rfl⟩ := hK
    exact ⟨r, t, a1, fun i => K₀.algebraMap_mem ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, K₀, a2, a3, subset_rfl⟩
  obtain ⟨u, -, w780697, w991243, u4, w801816, w287050⟩ := v027228 (M := 1) hb (by omega) hm
  have w055743 : 0 < b := by omega
  have hnum := fun e (he : 0 < e) => w992543 (C := b * C (δ + 1) (2 * (8 * e * b)) * b) (c := C (δ + 1) (16 * b * e) + 1) w055743 he hK'.v585129
    one_pos (Nat.succ_pos _) (by
      rw [show 2 * (8 * e * b) = 16 * b * e by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul w780697 w780697) (Nat.le_succ _)) (by omega) u4 w801816
  have hO := fun e (he : 0 < e) => w557745 D M κ θ 𝒯 M0 w654583 B b C (δ + 1) (8 * e * b) w996675 (by positivity)
  obtain ⟨d₀, n₀, a1, -, a3, w560602, w531508⟩ := hnum e he
  obtain ⟨d₁, -, -, w583709, w462446, -⟩ := hnum 1 one_pos
  have w810971 := w064531 f w245098 w217862 one_pos hζ hK' w469651 w055743 hX (hO e he) a3 a1 w560602
  have hfin : {W | w810138.F.w061664 D.X (w357546 θ) (w979849 D M) V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) + 1)
    have := w810971 s fun W hW => h1 hW
    omega
  have hq := fun W' => w085200 (W' := W') c.cl f.w398042 hno c.act c.w590779 (w060384 := w979849 D M) (w203621 := w733592 D.L D.y₀ Γ) (by
      rintro _ ⟨U, a, b, rfl⟩ γ -
      obtain ⟨U', a', e⟩ := w459572 lv (g γ.2) a
      exact ⟨U', a', e ▸ b.image _, (w992061 (w225675 lv) (g γ.2) _).trans (congrArg _ e)⟩)
    (fun S => by simpa only [w415444] using w927567 l S) (f.w913482 _ _ _ _ _ _ _ _ _ w245098 w217862).1 hV
  have hsub : {W | w810138.F.w061664 D.X (w296653 D Γ) (w733592 D.L D.y₀ Γ) V W} ⊆ _ '' {W | w810138.F.w061664 D.X (w357546 θ) (w979849 D M) V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, _, w868403 he (w531508.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (w191868 w287050 (Nat.succ_pos _)) _))), ?_, fun W' hW' => ⟨?_, ?_⟩⟩
  · refine ((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (w810971 _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · obtain ⟨s, hs⟩ : ∃ s : Finset (Set (w295602 D.n ℝ)), ∀ W, W ∈ s ↔ w810138.F.w061664 D.X (w357546 θ) (w979849 D M) V W ∧
        w810138.F.dim D.X (w357546 θ) W = w810138.F.dim D.X (w296653 D Γ) W' :=
      ⟨hfin.toFinset.filter _, fun W => Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
    choose Q w087246 w105579 w358612 using fun j : Fin (w810138.F.dim D.X (w296653 D Γ) W' + 2) → κ => show ∃ Q, Q ≠ 0 ∧ w042895 K.toSubfield
        (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) * ((Fintype.card κ + 1) * (1 * d₀) + 1)) Q ∧ ∀ τ ∈ W', eval (θ τ ∘ j) Q = 0 by
      choose! P p1 p2 w042049 using fun W hW => (w970654 f w245098 w217862 one_pos hζ hK' w469651 w055743 hX (hO e he) a3 ((hs W).1 hW).1 ((hs W).1 hW).2).1 j
      choose! k w456038 w475049 using fun W hW => (p2 W hW).1
      refine ⟨∏ W ∈ s, P W, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, (Finset.sum_le_card_nsmul _ _ _ w456038).trans (Nat.mul_le_mul_right _
        (w810971 s fun W hW => ((hs W).1 hW).1)), IsHomogeneous.prod s P k w475049⟩,
        w299695.v286093.w788659 (K := K.toSubfield) s P fun W hW => (p2 W hW).2⟩, fun τ hτ => ?_⟩
      obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
      rw [map_prod]
      exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (w042049 W ((hs W).2 ⟨h1, h3⟩) τ h2)
    refine ⟨_, ⟨Set.range fun j => rename j (Q j), Set.forall_mem_range.2 fun j => w772277 (w105579 j) j, rfl⟩, ?_⟩
    rw [v005280, w459056]
    refine ⟨⟨hW'.1, fun τ h => ⟨w253824 hW'.1.1 h, Set.forall_mem_range.2 fun j => (eval_rename _ _ _).trans (w358612 j τ h)⟩⟩,
      fun Y' ⟨w223984, y2⟩ le => by_contra fun z => ?_⟩
    have := w487861 c.cl f.w398042 hno c.act c.w590779 hW'.1 w223984 ⟨le, z⟩
    obtain ⟨Y, y, rfl⟩ := w338638 c.cl f.w398042 hno c.act c.w590779 w223984
    have d1 := w221617 c.cl f.w398042 hno c.act c.w590779 ((c.cl W').1 hW'.1.1).2.le
    have w582664 : Y ⊆ w810138.F.v609327 (fun γ : Γ => v089970 γ.1) ⊤ Y := fun τ h => ⟨1, trivial, τ, h, (v286093.v834731 τ).symm⟩
    have d2 := w152397 c.cl f.w398042 hno c.act c.w590779 y
    rw [w810138.F.dim, w221617 c.cl f.w398042 hno c.act c.w590779 ((c.cl _).1 w223984.1).2.le] at d2
    exact ((congrArg sSup d1).trans_lt (this.trans_eq d2)).not_ge (w610785 (w := w810138.F.dim D.X (w296653 D Γ) W') f w245098 y fun j => let ⟨k, _, h⟩ := (w105579 j).1; ⟨_, k, w087246 j, h, fun τ h =>
      (eval_rename _ _ _).symm.trans ((y2 (w582664 h)).2 _ ⟨j, rfl⟩)⟩)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, w911673⟩ := (w970654 f w245098 w217862 one_pos hζ hK' w469651 w055743 hX (hO 1 one_pos) w462446 h1 rfl).2
    obtain ⟨-, PP, c, -, re, w222901⟩ := w996675
    refine ⟨_, w415444 Γ _ ▸ h3 _ h4, w873203 lv w599009 l re (fun P h => (w222901 P h).1) w911673 ?_⟩
    exact_mod_cast (w409990 w055743 hK'.v585129 (Nat.succ_pos _) w780697 (by omega) w583709 h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (w191868 w287050 (Nat.succ_pos _))) _)

theorem w616672 {κ : Type} {θ : w295602 D.n ℝ → κ → ℂ} {r a k : ℕ} {θ' : Fin r → w196953 D.L D.y₀ → ℂ} {ζ C C'} (t : w534253 D θ θ' ζ a)
    (h : w617510 D M θ ζ C k) (le : ∀ δ e, (a + 1) * C (a * δ) e ≤ C' δ e) : v475981 D.L D.y₀ θ' M ζ C' k := fun Γ l g V hV => by
  obtain ⟨⟨δ, d, K, a1, a2, a3⟩, h⟩ := h Γ l g V hV
  refine ⟨⟨_, d, K, a1, a2, (t K a2 δ V).2 a3⟩, fun δ d e K e0 k z c => ?_⟩
  obtain ⟨w379032, ω, o, n, h⟩ := h _ d e K e0 k z ((t K z δ V).1 c)
  have o' : (((a + 1) * ω : ℕ) : ℝ) ≤ C' δ e * (d : ℝ) ^ (1 / (e : ℝ)) := by
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left o (by positivity)).trans ?_
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le δ e)) (by positivity)
  refine ⟨w379032, (Nat.cast_le.2 (n.trans (Nat.le_mul_of_pos_left _ a.succ_pos))).trans o', fun W u => ?_⟩
  obtain ⟨⟨Z, w617143, w020316⟩, S, s, A, s1, s2⟩ := h W u
  obtain ⟨𝒢, g1, g2⟩ := (t K z ω Z).2 w617143
  refine ⟨⟨Z, ⟨𝒢, fun P u => ⟨(g1 P u).1.trans ((Nat.cast_le.2 (Nat.mul_le_mul_right _ a.le_succ)).trans o'), (g1 P u).2⟩, g2⟩, w020316⟩,
    S, s, A, fun x u i => (s1 x u i).trans ?_, s2⟩
  exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ a.succ_pos).trans (le δ 1))) _
theorem w332822 (fr : w662694) (re : w958894) (w222901 : w112019) (sp : w007567) (w040329 : w894720) (cn : w279450) (w457948 : w937554) {S : w911996} (h : w650551 S) :
    v419420 := fun n L J M _ m _ M0 w654583 _ => by
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : w063846, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J := ⟨⟨n, L, J, m⟩, rfl, .rfl, .rfl⟩
  subst e e'
  obtain ⟨B, z⟩ := (S.C D).base M M0 w654583
  have s₀ := sp S D M M0 w654583 _ (IntermediateField.mem_adjoin_simple_self ℚ _)
  obtain ⟨R, r, a, θ, ζ, z', w097175, t⟩ := w457948 D M _ _ _ M0 w654583 B (s₀.sub _ s₀.top).2 _ z
  obtain ⟨c, PP, c0, re⟩ := re D M M0
  choose l w222901 using fun P => w222901 D P c c0
  choose C cn using fun P => cn D M _ _ _ M0 w654583 B P c c0
  obtain ⟨b₀, w040329⟩ := w040329 S h D M M0 w654583
  obtain ⟨b, hb⟩ : ∃ b, 16 + PP.card + ∑ P ∈ PP, ⌈l P⌉₊ + b₀ + (S.C D).r M ≤ b := ⟨_, le_rfl⟩
  refine ⟨R, r, θ, ζ, _, _, w097175, w616672 t (fr D M _ _ _ M0 w654583 B ζ b (fun δ e => ∑ P ∈ PP, C P δ e) ?_ (sp S D M M0 w654583 ζ z')
    ⟨by omega, PP, c, by omega, re, fun P u => ⟨fun U y N a1 a2 a3 => (w222901 P U y N a1 a2 a3).imp fun v k => ⟨fun i j => (k.1 i j).trans
      (mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans (Nat.cast_le.2 ?_)) (by positivity)), k.2⟩,
      fun δ e V e0 v T s w t1 a1 a2 => cn P δ e V e0 v T s w t1 a1 ((mul_le_mul_of_nonneg_right (Nat.cast_le.2
        (Finset.single_le_sum (f := fun P => C P δ e) (fun _ _ => Nat.zero_le _) u)) (by positivity)).trans_lt a2)⟩⟩
    (w040329 b (by omega)) (by omega) (by rw [Fintype.card_fin]; omega)) fun _ _ => le_rfl⟩
  · obtain ⟨P, p0, -, p⟩ := w097175.alg
    by_contra k
    exact p0 (algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2
      fun a => k ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 a)) P p)
  · have := Finset.single_le_sum (f := fun P => ⌈l P⌉₊) (fun _ _ => Nat.zero_le _) u
    omega

end w399838.F

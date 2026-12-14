import P.M99086
import P.M12206
import P.M10160
import P.M95820

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.w688618
open Matrix w581521.w380013 w581521.w380013.w559729 w581521.w380013.K w581521.L w581521.w438664.Q Filter Topology
open w933418 (w940399 v159054 v083616)
open Lie (v298013)
variable {D : w063846} {C : D.v410370} {s : w681938} {E : w196953 s D} {q c : w427199 s.s.N ℂ} {x y : w295602 D.n ℝ} {Z a z : w295602 s.s.N ℂ} {Λ : w476069.v574918 s.l}
  {U : w508236 D.n} {t : w295602 D.n ℤ} {N M : ℕ} {θ : w427199 D.n ℚ} {K : IntermediateField ℚ ℂ} {g : w933418.w132440 C s.s K N} {ξ : g.R →+* ℂ}
  {σ : ℂ ≃+* ℂ} {u : ℕ → w427199 D.n ℤ}

theorem w547644 (f : FiniteDimensional ℚ K) (on : g.w662836 ξ y E) (h : ∀ r, σ (ξ r) = ξ r) : ∀ b ∈ K, σ b = b := fun b m => by
  have : NumberField K := ⟨⟩
  obtain ⟨p, r, -, e⟩ := IsFractionRing.div_surjective (NumberField.RingOfIntegers K) (⟨b, m⟩ : K)
  have k := (g.all ξ).1 ⟨y, E, on⟩
  rw [show b = ξ (g.o p) / ξ (g.o r) by rw [k, k]; exact congrArg Subtype.val e.symm, map_div₀, h, h]
theorem w538610 (on : g.w662836 ξ y E) (h : ∀ r, σ (ξ r) = ξ r) (e : σ (C.ζ 3) = C.ζ 3) : ∃ u, C.w180751 σ y y u := by
  obtain ⟨⟨x, u, m, c⟩, k⟩ := (C.ex 3 σ three_pos dvd_rfl e).imp_left (· y (w009536 on).1)
  obtain ⟨w223984, x1, r, w575353, k⟩ := k y x u m c
  have n := (w394260 on).1
  have n' := mul_ne_zero w575353 (σ.map_ne_zero_iff.2 n)
  obtain ⟨γ, l, rfl⟩ := ((w462446 C).sep x x1 y w223984).1 ⟨_, div_ne_zero n n', funext fun b => by
    rw [k, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← (g.fr _ _ _ on).2.2.1 b, map_mul, h, mul_left_comm r,
      mul_left_comm, div_mul_cancel₀ _ n']⟩
  exact ⟨_, ((w234091.v674970 D (w234091.w964141 C) σ _ x u m).2.2.1 γ l).1⟩
theorem w954977 {w} (a : v298013 s.H.L q) (f : w925180 s.H s.μ q) (h : w433119 s (q * E) (q *ᵥ Z) w) : w433119 s E Z w := by
  refine ⟨a.1.mul_left_cancel (((show SemiconjBy _ _ _ from a.2 Z).pow_right 3).eq.trans (by rw [h.1, zero_mul, mul_zero])),
    h.2.mono fun z p => w568379.1 ?_⟩
  have := w020202 (w568379.2 p) (w860305 (v599770 a)).1 (v165967 f (w433939 (v599770 a)))
  rwa [← mulVec_smul, ← mulVec_neg, ← Matrix.mul_assoc _ q, show ex s.H _ * q = q * ex s.H (-(z • Z)) by
    rw [ex, ex, mul_add, mul_add, add_mul, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, pow_two, pow_two, ← mul_assoc, a.2,
      mul_assoc _ q, a.2, mul_assoc], ← Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (w433939 (v599770 a))] at this
theorem w223773 (σ : ℂ ≃+* ℂ) (h : w135607 s.H s.μ Λ Z) : w135607 s.H s.μ Λ (σ ∘ Z) := fun i e => h i (σ.map_ne_zero_iff.1 e)
theorem w220865 (σ : ℂ ≃+* ℂ) (h : w599387 s Λ a) : w599387 s Λ (σ ∘ a) := fun Z l i w e => h _ (w223773 σ.symm l) i w fun k => e (by
  have := congrFun (w045393 σ.toRingHom (ex s.H (-(σ.symm ∘ Z))) a) i
  rw [(w113447 s).w477719, show σ.toRingHom ∘ (-(σ.symm ∘ Z)) = -Z from funext fun j => by simp] at this
  exact this.trans ((congrArg σ k).trans (map_zero σ)))
theorem w590365 {S : w911996} (w391106 : w573373) (w753228 : w234091.w706953) (m : (S.C D).w180751 σ y y u) (T : D.v970510 U y) (M0 : 0 < M) (w654583 : 3 ∣ M) :
    w810138.F.w373349 ((S.C D).w202300 σ u M) (w059429 (D.w499190 M) (D.v460018 U y)) ⊆ w059429 (D.w499190 M) (D.v460018 U y) := by
  obtain ⟨U', -, w032096, rk, -, h⟩ := (w391106 S D σ y y u m).2.2 U T
  obtain ⟨⟨u', w, -⟩, -, -, k⟩ := w234091.v674970 D (w234091.w964141 _) σ y y u m
  obtain rfl : U = U' := Submodule.eq_of_le_of_finrank_le (inf_eq_left.1 (Submodule.eq_of_le_of_finrank_le inf_le_left
    (w234091.k D u u' w _ _ (inf_idem U ▸ ((w234091.k D u u' w _ _ (w753228 D _ σ y u U m T)).2.1 _ _ w032096).1 :)).1)) rk.le
  rintro z ⟨_, ⟨β, b, x, n, rfl⟩, r⟩
  obtain ⟨x', n', v, mv, h⟩ := h x n
  obtain ⟨γ, l, e, c⟩ := h M M0
  obtain ⟨x₁, n₁, rfl⟩ := e.ge n'
  have := ((w234091.v674970 D (w234091.w964141 _) σ _ _ v mv).2.2.1 _ (inv_mem l)).1
  rw [← w964983.P.w963817, inv_mul_cancel, w964983.P.v834731] at this
  obtain ⟨δ, d, _, rfl, rfl⟩ := ((k M x x₁ M0 w654583 ⟨_, this, by
    simpa only [Units.inv_mul_cancel_left] using w204442 γ⁻¹.1 c⟩).2 _ z r).1 ⟨β, b, x, rfl, rfl⟩
  exact ⟨δ, d, _, n₁, rfl⟩
theorem w317149 (w485162 : F.w814132) (w599009 : F.w997614) (w331580 : F.w410663) (T : D.v970510 U y) {B : Set (w295602 D.n ℝ)} (m : y ∈ B)
    (h : ∀ M, 0 < M → ∃ γ ∈ D.w499190 M, B ⊆ v089970 γ '' D.v460018 U y) : B ⊆ D.v460018 U y := by
  have f := (w331580 D U y T.1).1 {y} (Set.singleton_subset_iff.2 T.1.1) isCompact_singleton
  obtain ⟨Y, r⟩ : ∃ Y, ∀ M, 0 < M → ∃ γ ∈ D.w499190 M, B ⊆ Y ∧ v089970 γ '' D.v460018 U y = Y := by
    by_contra! c
    choose M p k using c
    obtain ⟨γ, l, b⟩ := h _ (Finset.prod_pos fun a (_ : a ∈ f.toFinset) => p a)
    exact k _ γ (w912113 (Finset.dvd_prod_of_mem _ (f.mem_toFinset.2 ⟨⟨γ, (w257436.1 l).1, rfl⟩, y, b m, rfl⟩)) l) b rfl
  have k := fun {M γ} (l : γ ∈ D.w499190 M) => w599009 D D _ U y (w285445 (w316940 l)) T.1
  simp only [show ∀ γ : w473129 D.n, (w343542 (w430843 γ)).mulVec = v089970 γ from fun γ => funext (w149260 γ)] at k
  obtain ⟨δ, d, b, rfl⟩ := r 1 one_pos
  have c : v743419 (fun _ => 1) U (U.map (w430843 δ).mulVecLin) := fun M p v n => by
    obtain ⟨γ, l, -, e⟩ := r M p
    exact ⟨γ.1 *ᵥ v, ((w485162 D _ _).2 ((k l).2.2.2.2 T)).2.2 _ _ (k d).1 ((k l).2.1.symm.trans (e.trans (k d).2.1)).le
      ⟨_, n, (w234091.w680328 _ _).symm⟩, w234091.w983224 (w234091.w125699 (w257436.1 l).2) v⟩
  rw [(k d).2.1, ← Submodule.eq_of_le_of_finrank_le (fun v n => w234091.w690374.1 (by
    simpa [w234091.w762015] using (w234091.w304861 (.const 1)).1 c _ (w234091.w690374.2 n))) (Submodule.finrank_map_le _ U)] at b
  exact fun v n => ⟨(b n).1, sub_sub_sub_cancel_right v y _ ▸ sub_mem (b n).2 (b m).2⟩

theorem w703078 (w391106 : w573373) (w753228 : w234091.w706953) (w654577 : w700457) (w412269 : w655437) (w959335 : w288750) (w485162 : F.w814132) (w599009 : F.w997614) (w331580 : F.w410663) (ta : w635800)
    (ln : w314186) (w059037 : w972990) (w338389 : w988332) (w648733 : w144233) (gt : w470008) (kt : w758099) (w246440 : w127046) (S : w911996) : w673791 S := by
  intro D G w996693 g hg ξ y E U t σ on ge hσ z hz
  have w733344 := G.w672876.2.2.2
  have p := w009536 (s := G.tow681938) on
  obtain ⟨q, w087246, w105579, Λ, A⟩ := w648733 D _ E y p U t ge
  have w087246 := w550488 w087246
  refine (w731518 gt A w087246.1).2 ⟨?_, ?_⟩
  · obtain ⟨θ, N, -, T⟩ := (ta D).choose_spec y p.1 t (∑ i, (t i).natAbs) (fun i => by
      rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (t i).natAbs) (by simp) (Finset.mem_univ i)) (v505063 ge)
    obtain ⟨f, c, -, -, e, k⟩ := w456816 T p (v505063 ge)
    have hK := w547644 w733344.fin.2.1 on hσ
    obtain ⟨u, m⟩ := w538610 on hσ (hK _ w733344.fin.2.2)
    obtain ⟨u', w, -⟩ := (w234091.v674970 D (w234091.w964141 _) σ y y u m).1
    obtain ⟨Q, rfl⟩ := Algebra.adjoin_singleton_eq_range_aeval ℚ (ad D.L ℚ (w684624 t)) ▸ T.2.1
    have w351761 : σ.toRingHom.comp ξ = ξ := RingHom.ext hσ
    have := v745273 p (e.symm.trans (w733344.w670872 g hg g hg σ N _ _ ξ ξ y y E E E E u u c hK T.1 m (f.symm ▸ m) ((w234091.w265582 D u u' w).2.2.2 _ _ Q
      ((w234091.w265582 D u u' w).1 _ _ ⟨1, t, t, one_pos, by simp, by simp, fun N p i => w654577 D _ σ y u m t (v505063 ge) N i p⟩).2.2.2.2.1)
      on (f.symm ▸ on) (w351761.symm ▸ on) (f.symm ▸ w351761.symm ▸ on) e))
    have h := (k z).1 ((w731518 gt A w087246.1).1 hz).1
    rw [sub_mulVec, sub_eq_zero, one_mulVec] at h
    rw [k, sub_mulVec, sub_eq_zero, one_mulVec, this]
    exact (w045393 σ.toRingHom c z).trans (congrArg _ h)
  have hτ : ∀ r, σ.symm (ξ r) = ξ r := fun r => σ.symm_apply_eq.2 (hσ r).symm
  have ζ := w547644 w733344.fin.2.1 on hτ _ w733344.fin.2.2
  obtain ⟨u, m⟩ := w538610 on hτ ζ
  obtain ⟨V, -, T, e⟩ := (w485162 D U y).1 (w115923 ge.1)
  obtain ⟨f1, -, f2⟩ := w338389 D _ U t y Λ _ A
  have r1 := w179757 w087246 σ.symm.toRingHom
  have r2 := w384863 w105579 σ.symm.toRingHom
  have w080042 := w045393 σ.symm.toRingHom q
  generalize q.map σ.symm.toRingHom = r at r1 r2 w080042
  have p' := w020202 p r1.1 r2
  have i : ∀ v : w295602 G.s.N ℂ, σ.symm.toRingHom ∘ σ ∘ v = v := fun v => funext fun j => σ.symm_apply_apply _
  have w384715 : w559729 G.tow681938 Λ (r * E) ⊆ D.v460018 U y := e ▸ w317149 w485162 w599009 w331580 T ⟨0, fun _ b => (b rfl).elim, p'⟩ fun M M0 => by
    have M0 : 0 < 3 * M := by omega
    have w654583 := dvd_mul_right 3 M
    have b := ((S.C D).base _ M0 w654583).1
    refine (w059037 D _ _ y p' Λ (3 * M) V y T.1 fun Z w' l L' => ?_).imp fun γ => .imp_left fun h => w912113 (dvd_mul_left M 3) h
    obtain ⟨w, L⟩ := ((ln D _ _ y A.2.1).2.2.2.2 _ (w671267 (w223773 σ l))).1
    have v : q *ᵥ q⁻¹ *ᵥ (σ ∘ Z) = σ ∘ Z := by rw [mulVec_mulVec, mul_nonsing_inv _ (w433939 w087246), one_mulVec]
    exact (w246440 D _ _ _ _ g ξ y E _ u _ _ _ w w' w996693 M0 w654583 on hτ ζ m ((w959335 D _ _ _ _ M0 w654583 b _).1 (w412269 D _ _ _ _ M0 w654583 b V y T.1).1.1)
      (w954977 w087246.1 w105579 (v.symm ▸ L)) (w954977 r1.1 r2 (((w080042 _).trans ((congrArg _ v).trans (i Z))).symm ▸ L')) (L.2.mono fun z h =>
        ⟨1, one_mem _, _, e.ge (f1 ⟨_, w952639 (w223773 σ l) z, h⟩), (w964983.P.v834731 _).symm⟩)).mono fun z h => w590365 w391106 w753228 m T M0 w654583 h
  have := w220865 σ (kt G.tow681938 Λ (q * r⁻¹) {Z | w135607 G.H G.μ Λ Z ∧ ∃ Z', w135607 G.H G.μ Λ Z' ∧ w925180 G.H G.μ (ex G.H (-Z') * (q * r⁻¹) * ex G.H Z)}
    (w939312 w087246 (w860305 r1)).1 (fun _ h => h) (fun P h Z l => ?_) (r *ᵥ z) (by
      rw [mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ (w433939 r1)]; exact (w424625 A w087246.1).1 hz))
  · rw [← i z, w080042] at this
    exact (funext fun j => σ.apply_symm_apply _ : σ ∘ σ.symm.toRingHom ∘ (q *ᵥ σ ∘ z) = _) ▸ this
  obtain ⟨⟨w, L⟩, o⟩ := (ln D _ _ y p').2.2.2.2 _ (w671267 l)
  have := congrFun ((AnalyticOnNhd.eval_linearMap (LinearMap.toSpanSingleton ℂ _ Z) P).eq_of_eventuallyEq analyticOnNhd_const
    ((L.2.and ((tendsto_nhdsWithin_iff.2 ⟨tendsto_sub_nhds_zero_iff.1 ((o w L).2.trans_tendsto tendsto_id), L.2.mono fun z h =>
      w384715 ⟨_, w952639 l z, h⟩⟩).eventually f2)).mono fun z ⟨b, Z', l', b'⟩ => h (z • Z) ⟨w952639 l z, Z', l', ?_⟩)) 1
  · simpa using this
  obtain ⟨f, -, k, v⟩ := w443893 (w568379.2 b) (w568379.2 b')
  rwa [← mul_assoc, v745273 p (q := ex G.H (-Z') * q) (c := f * ex G.H (-(z • Z)) * r) (by simp only [Matrix.mul_assoc]; exact v),
    mul_nonsing_inv_cancel_right _ _ (w433939 r1), mul_assoc, (w113447 _).w881410 (w952639 l z), mul_one]

end w581521.w438664.w688618

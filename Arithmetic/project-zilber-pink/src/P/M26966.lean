import P.M55184
import P.M31695
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w172155
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274 w177209)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w527224 (v574918 v657442 w977481 w590911 w385141 w488775 v074912 w965520 v132272 w364621 w080832 v782116 w617739 w046834 v163401 w849500 w383030 v166931 w892296 w239502)
variable {g r M m n : ℕ}
open w810138.w527224.R (w671177 w187736 w665481 w984732 w266338)

theorem w125827 (l : w326116) {K : Set (w300491 (g + r))} (h : K ⊆ w982834 g r) (hK : IsCompact K) : ∃ B, ∀ T ∈ K, w488775 B (w779923 T) := by
  have c1 : ∀ a j, Continuous fun T : w300491 (g + r) => w073643 T a j := by
    rintro (a | a) j
    exacts [continuous_apply_apply a j, continuous_const]
  have c2 : Continuous (w676138 (g := g) (r := r)) := continuous_matrix (by
    rintro a (j | j)
    · exact c1 a j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [w676138, fromCols_apply_inr, of_apply, Fin.addCases_left]; exact (c1 _ _).star
      · simp only [w676138, fromCols_apply_inr, of_apply, Fin.addCases_right]; exact continuous_const)
  have w915672 : ContinuousOn (w779923 (g := g) (r := r)) K := fun T hT => ((c2.continuousAt.mul continuousAt_const).mul
    (ContinuousAt.comp (f := w676138) (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (l.w751528 g r T (h hT)).1)) c2.continuousAt)).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (E := w613553 (g + r) → w613553 (g + r) → ℂ) (f := fun T => w779923 T) w915672
  exact ⟨B, fun T hT i j => ((norm_le_pi_norm (w779923 T i) j).trans
    (norm_le_pi_norm (G := fun _ => w613553 (g + r) → ℂ) (w779923 T) i)).trans (hB T hT)⟩
theorem w874739 (w123711 : w486896) (l : w326116) {𝒯 : Finset (Finset (w529675 g M))} (w841755 : w521616 g r M 𝒯) (hq : ∀ U, U ∈ 𝒯 ↔ w590911 U)
    {U : Finset (w247873 g r M)} (hU : w161086 U) {c₀ : w529675 g M} {β : ℂ → w300491 (g + r)} {B : ℝ}
    (h : ∀ᶠ t : ℝ in atTop, β (t * I) ∈ w982834 g r ∧ (∀ c, ‖F.v343061 (w228282.co M) (none, c₀) (β (t * I)) c‖ ≤ B) ∧
      ∃ x : ℂ, ‖x‖ ≤ B ∧ x * ∏ c ∈ U, F.v343061 (w228282.co M) (none, c₀) (β (t * I)) c = 1) : w593665 β := by
  obtain ⟨K, w456038, w475049, w303567⟩ := w841755.proper (closedBall 0 B ∩ {x | 1 ≤ B * ‖∏ c ∈ U, x c‖})
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))) fun x hx => by
      have : ∀ c ∈ U, x c ≠ 0 := Finset.prod_ne_zero_iff.1 fun e => by
        have := hx.2
        rw [Set.mem_setOf_eq, e, norm_zero, mul_zero] at this
        linarith
      obtain ⟨⟨U₀, u1, w780697⟩, w991243⟩ := hU
      exact ⟨⟨U₀, (hq _).2 u1, Finset.prod_ne_zero_iff.2 fun c hc => this _ (w780697 c hc)⟩,
        fun o => (w991243 o).imp fun c hc => this _ hc⟩
  obtain ⟨B', hB⟩ := w125827 l w456038 w475049
  refine ⟨B', (h.mono fun t ⟨h1, h2, x, h3, h4⟩ => ?_).frequently⟩
  have e : (w228282.co M (β (t * I)) (none, c₀))⁻¹ • w228282.co M (β (t * I)) = F.v343061 (w228282.co M) (none, c₀) (β (t * I)) :=
    funext fun c => (div_eq_inv_mul _ _).symm
  obtain ⟨γ, g1, T', g2, w731638⟩ := w303567 _ h1 (w228282.co M (β (t * I)) (none, c₀))⁻¹ (by
    rw [e]
    exact ⟨mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h3)).2 h2), by
      rw [Set.mem_setOf_eq, ← norm_one (α := ℂ), ← h4, norm_mul]
      exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)⟩)
  refine ⟨γ⁻¹, w208700 l (w822929 l g1), ?_⟩
  rw [w731638, w303234 w123711 l (w822929 l g1) (w456038 g2)]
  exact hB _ g2
theorem w879945 (w747348 : w971503) {β : ℂ → w300491 (g + r)} {b : w300491 (g + r)} (h : w113782 β b) (y : w613553 (g + r) → ℚ) :
    Tendsto (fun t : ℝ => v956908 (β (t * I)) y) atTop (𝓝 (v956908 b y)) :=
  (((w747348 g r).1 _ h.1).2.2.1 y).continuousAt.tendsto.comp h.2
theorem w063876 (w747348 : w971503) {𝒯 : Finset (Finset (w529675 g M))} (w841755 : w521616 g r M 𝒯) {c₀ : w529675 g M} {β : ℂ → w300491 (g + r)}
    {b : w300491 (g + r)} (hb : w113782 β b) {x : ℝ → w247873 g r M → ℂ} {a : w247873 g r M → ℂ}
    (hx : ∀ c, Tendsto (fun t => x t c) atTop (𝓝 (a c))) (h : ∀ᶠ t : ℝ in atTop, w228282.co M (β (t * I)) (none, c₀) ≠ 0 ∧
      ∀ c, x t c = F.v343061 (w228282.co M) (none, c₀) (β (t * I)) c) :
    w228282.co M b (none, c₀) ≠ 0 ∧ ∀ c, w228282.co M b c = w228282.co M b (none, c₀) * a c := by
  have h1 : ∀ c, w228282.co M b c = w228282.co M b (none, c₀) * a c := fun c =>
    tendsto_nhds_unique_of_eventuallyEq (w879945 w747348 hb _) ((w879945 w747348 hb _).mul (hx c)) (h.mono fun t ht => by
      change w228282.co M _ c = w228282.co M _ (none, c₀) * x t c
      rw [ht.2, F.v343061, mul_div_cancel₀ _ ht.1])
  refine ⟨fun h0 => ?_, h1⟩
  obtain ⟨c, hc⟩ := (w841755.off _ hb.1).2 none
  exact hc (by rw [h1, h0, zero_mul])
theorem w787987 (w123711 : w486896) (l : w326116) (w008945 : 64 ∣ M) {𝒯 : Finset (Finset (w529675 g M))} (w841755 : w521616 g r M 𝒯) {T T' : w300491 (g + r)}
    (h : T ∈ w982834 g r) (h' : T' ∈ w982834 g r) (e : w478944 (w228282.co M T) (w228282.co M T')) : ∃ κ, v568754 M κ ∧ T' = v089970 κ.1 T := by
  obtain ⟨γ, hγ, e⟩ := w841755.sep _ h _ h' e
  have d : 32 ∣ 2 * M := Dvd.dvd.mul_left (Dvd.dvd.trans (by norm_num) w008945) 2
  rcases (w841755.w602365 γ hγ).1 with c | ⟨rfl, c⟩
  · exact ⟨γ, ⟨hγ, w994896.w217210.v873494 c d⟩, e⟩
  let ε : w467740 (g + 0) := ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩
  have q : v886128 ε.1 = -1 := by ext i j; simp [ε, v886128, one_apply]
  have a : ∀ x, v089970 ε.1 x = x := fun x => by rw [(w123711.f.w586532 _).1, q]; exact ((w123711.f.w586532 _).2.2.1 x).2
  have i : w419489 ε := fun j => j.elim0
  refine ⟨γ * ε, ⟨mul_mem hγ ((w841755.mem ε).2 ⟨i, fun x _ => ⟨1, one_ne_zero, by rw [a, one_smul]⟩⟩), ?_⟩,
    by rw [w963817 w123711 l i (w822929 l hγ) h, a, e]⟩
  have : w769232 (γ * ε).1 = -w769232 γ.1 := by rw [Submonoid.coe_mul, show ε.1 = -1 from rfl, mul_neg, mul_one]; rfl
  rw [this]
  exact w994896.w545402.2 (by rw [map_neg, w994896.w545402.1 (w994896.w217210.v873494 c d), map_neg, neg_neg])

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : w611616 g r M m} {c₀ : w529675 g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
  {c Y : ℕ} {w275744 : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (w467740 (w354531 g r))}
  {ρ : Bool → Γ →* w467740 (g + r)} {C' X Z N : ℕ} {t : w642718 g r M} {S : Fin m → ℂ} {ev : w377109 T →+* ℂ} {s : ℝ} {y : Fin n → ℂ}
  {β : ℂ → v996760 (w354531 g r) (Fin m)}
theorem w602113 (D : w063846 I C' t S X Z T ξ ev N) (C : w351293 I c₀ T ξ c Y w275744 𝒮 Γ ρ) (B : v782116 𝒮 s y β) (i : Fin m) :
    w849500 s y fun u => (β u).2 i :=
  w671177.2 ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => (w764637 D C (B.2 u hu)).2.1 i⟩
theorem w684834 (w747348 : w971503) (pu : w810138.w527224.w840114) {𝒯 : Finset (Finset (w529675 g M))} (w841755 : w521616 g r M 𝒯) (D : w063846 I C' t S X Z T ξ ev N)
    (C : w351293 I c₀ T ξ c Y w275744 𝒮 Γ ρ) (B : v782116 𝒮 s y β) : ∃ a : Fin m → ℂ,
    (∀ i, Tendsto (fun x : ℝ => (β (x * Complex.I)).2 i) atTop (𝓝 (a i))) ∧ ∀ j b, w113782 (fun u => w210497 j (β u).1) b →
      w228282.co M b (none, c₀) ≠ 0 ∧ ∀ k, w228282.co M b k = w228282.co M b (none, c₀) * a (cond j (I.u' k) (I.u k)) := by
  choose a ha using fun j => w187736 pu (w602113 D C B j)
  exact ⟨a, ha, fun j b hb => w063876 w747348 w841755 hb (fun k => ha _)
    ((w984732.eventually w266338).mono fun x hx => (w418002 C j (B.2 _ hx)).2)⟩
end

theorem w676553 (w123711 : w486896) (l : w326116) (w747348 : w971503) (hM : w701186) (pu : w810138.w527224.w840114) : w578065 := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C' t S X Z T ξ ev N c Y w275744 𝒮 Γ ρ s y k β w443008 R D C P i
  refine ⟨w602113 D C (P.w059037 i), fun ⟨q, hq, hz⟩ => ?_⟩
  obtain ⟨c', 𝒯, w113447, hT⟩ := lw.2.1 g (.inl rfl)
  have w841755 := hM g r M c' 𝒯 w113447
  obtain ⟨a, ha, lc⟩ := w684834 w747348 pu w841755 D C (P.w059037 i)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (w665481 hz hq)
  have pt : ∀ᶠ x : ℝ in atTop, (w617739 s y (x * Complex.I), β i (x * Complex.I)) ∈ 𝒮 :=
    (w984732.eventually w266338).mono fun x hx => (P.w059037 i).2 _ hx
  have ty : ∀ᶠ x : ℝ in atTop, Is I C' X (β i (x * Complex.I)).2 t := pt.mono fun x hx => (w764637 D C hx).1
  rcases t with ⟨U, c₁⟩ | ⟨Z₀, o, c₁⟩
  · have w236842 : ∀ᶠ x : ℝ in atTop, ∀ j, ‖(β i (x * Complex.I)).2 j‖ ≤ ‖a‖ + 1 :=
      (((tendsto_pi_nhds.2 ha).norm).eventually_le_const (lt_add_one ‖a‖)).mono fun x hx j =>
        (norm_le_pi_norm _ j).trans hx
    have ex : ∀ j, ∃ b, w113782 (fun u => w210497 j (β i u).1) b := fun j => (P.lim i j).1 (w874739 w123711 l w841755 hT D.ty.1 (c₀ := c₀)
      (((pt.and ty).and w236842).mono fun x ⟨⟨p, q⟩, w⟩ => by
        obtain ⟨p1, -, w042049⟩ := w418002 C j p
        refine ⟨p1, fun c => (congrArg norm (w042049 c)).symm.trans_le (w _), _, w (cond j I.χ' I.χ),
          (congrArg _ (Finset.prod_congr rfl fun c _ => (w042049 c).symm)).trans ?_⟩
        cases j
        exacts [q.2.1, q.2.2.1]))
    obtain ⟨b, hb⟩ := ex false
    obtain ⟨b', hb'⟩ := ex true
    obtain ⟨e1, e2⟩ := lc _ b hb
    obtain ⟨f1, f2⟩ := lc _ b' hb'
    have w694113 : ∀ c, a (I.u c) = a (I.u' c) := fun c => by
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).sub (ha (I.u' c))) ((ha I.z).mul (ha (I.ρ c)))
        (ty.mono fun x hx => hx.2.2.2.2 c)
      rwa [z0, zero_mul, sub_eq_zero] at this
    obtain ⟨κ, w456038, w475049⟩ := w787987 w123711 l lw.1 w841755 hb.1 hb'.1 ⟨_, div_ne_zero f1 e1, funext fun c => by
      rw [Pi.smul_apply, smul_eq_mul, e2 c, f2 c, cond_false, cond_true, w694113, ← mul_assoc, div_mul_cancel₀ _ e1]⟩
    exact ⟨κ, w456038, b, hb, w475049 ▸ hb'⟩
  · refine ⟨1, fun h1 => ?_⟩
    obtain ⟨b, hb, tb⟩ := (P.lim i true).2 h1
    obtain ⟨-, w802905, -, -, -, -, -, -, ⟨b₀, hb₀⟩, -⟩ := D.ty
    obtain ⟨U, u1, w780697⟩ := w113447.base.w344779 b hb
    obtain ⟨c, w991243, u4⟩ := ((hT U).1 u1).2 b₀
    have e0 : a (I.u (none, c)) = 0 := by
      by_cases w512847 : (none, c) ∈ Z₀
      · exact tendsto_nhds_unique_of_eventuallyEq (ha _) tendsto_const_nhds (ty.mono fun x hx => hx.2.2.2.2.2.1 _ w512847)
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u (none, c))).pow (o (none, c₁)))
        (((ha I.z).pow (o (none, c))).mul (ha (I.ρ (none, c)))) (ty.mono fun x hx => (hx.2.2.2.2.2.2.1 _ w512847).1)
      rwa [z0, zero_pow ((hb₀ c u4).resolve_left w512847).ne', zero_mul, pow_eq_zero_iff w802905.ne'] at this
    have w110838 : ∀ c, Tendsto (fun x : ℝ => w814753 M (v918804 (w210497 true (β i (x * Complex.I)).1)) c) atTop (𝓝 (w814753 M b c)) := fun c =>
      ((w113447.base.w499379 c).continuousOn b hb).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨tb, pt.mono fun x hx => (w418002 C true hx).1.2⟩)
    have := tendsto_nhds_unique_of_eventuallyEq (w110838 c) ((w110838 c₀).mul (ha (I.u (none, c)))) ((pt.and ty).mono fun x hx => by
      obtain ⟨p1, p2, w042049⟩ := w418002 C true hx.1
      have e := fun c => (((w747348 g r).1 _ p1).2.2.2 M (none, c)).2
      change w814753 M _ c = w814753 M _ c₀ * _
      rw [← hx.2.2.2.2.2.1, show (β i (x * Complex.I)).2 (I.u' (none, c)) = _ from w042049 _, ← e c, ← e c₀, F.v343061,
        mul_div_cancel₀ _ p2])
    rw [e0, mul_zero] at this
    exact Finset.prod_ne_zero_iff.1 w780697 c w991243 this
end w228282.w642562.w172155

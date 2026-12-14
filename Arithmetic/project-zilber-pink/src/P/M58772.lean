import P.M98873
import P.M04895
import P.M12715
import P.M13423

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w566471
open Matrix Module w581521.L w581521.w063846
open w810138 (w478944)

variable {D : w063846} {y : w295602 D.n ℝ}

theorem w349090 {α : w427199 D.n ℚ} (h : D.v463352 D α) (m : ℕ) : D.v463352 D (α ^ m) := by
  have u : IsUnit α := mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h.1.trans (finrank_fin_fun ℚ).symm)))
  refine ⟨(rank_of_isUnit _ (u.pow m)).trans (Fintype.card_fin _), rfl, ?_⟩
  induction m with
  | zero => exact ⟨fun x => by simp, fun x hx => by
      rw [pow_zero, show (1 : w427199 D.n ℚ).map _ = 1 from w261683, one_mulVec]; exact hx⟩
  | succ m ih =>
    rw [pow_succ']
    refine ⟨w954675.mul h.2.2.1 ih.1, fun x hx => ?_⟩
    rw [show (α * α ^ m).map _ = _ from w932100 α _, ← mulVec_mulVec]
    exact h.2.2.2 _ (ih.2 x hx)

theorem w786718 {α : w427199 D.n ℚ} (h : w343542 α *ᵥ y = y) (m : ℕ) : w343542 (α ^ m) *ᵥ y = y := by
  induction m with
  | zero => rw [pow_zero, w261683, one_mulVec]
  | succ m ih => rw [pow_succ', w932100, ← mulVec_mulVec, ih, h]

theorem w365551 {T : w494702 D} {σ u} {α β : w427199 D.n ℚ} (h : w369767 T T σ u u α β) (m : ℕ) : w369767 T T σ u u (α ^ m) (β ^ m) := by
  induction m with
  | zero => exact fun M a => ⟨M, a, fun x x' b => by rwa [pow_zero, pow_zero, w261683, one_mulVec, one_mulVec]⟩
  | succ m ih =>
    intro M a
    obtain ⟨M', b, c⟩ := h M a
    obtain ⟨M'', d, e⟩ := ih M' b
    refine ⟨M'', d, fun x x' f => ?_⟩
    rw [pow_succ', pow_succ', w932100, w932100, ← mulVec_mulVec, ← mulVec_mulVec]
    exact c _ _ (e x x' f)

open Complex in
theorem w722384 (y : w295602 D.n ℝ) (a : w295602 D.n ℚ) :
    ((ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) * D.pm y).trace = 2⁻¹ * (I * (v027078 D y (w729349 a) : ℝ)) := by
  have e1 : (ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) = ad D.L ℂ (v337716 (w729349 a)) := Matrix.ext fun i j => by
    simp [ad, v337716, w729349, Matrix.sum_apply]
  have e2 : ((v027078 D y (w729349 a) : ℝ) : ℂ) = (ad D.L ℂ (v337716 (w729349 a)) * D.w046811 y).trace := by
    rw [w046811, trace_mul_comm, ← w891079]
    simp [v027078, v337716, w825663, mulVec, dotProduct]
  have w694113 : (ad D.L ℂ (v337716 (w729349 a)) * D.w046811 y ^ 2).trace = 0 := by
    obtain ⟨K', k⟩ : ∃ K', w825663 D.L ℂ * K' = 1 := ⟨_, mul_nonsing_inv _ (w084195 (R := ℂ) D.mem).isUnit⟩
    have a1 := w003932 (L := D.L) (v337716 (w729349 a))
    have a2 := w003932 (L := D.L) (v337716 y)
    rw [w046811, sq]
    generalize ad D.L ℂ (v337716 (w729349 a)) = A, ad D.L ℂ (v337716 y) = Y, w825663 D.L ℂ = K at *
    have : (A * (Y * Y))ᵀ = -(K * (Y * Y * A) * K') := by
      rw [← mul_one _ᵀ, ← k, transpose_mul, transpose_mul, mul_assoc, ← mul_assoc Aᵀ, a1, mul_assoc, neg_mul, mul_neg,
        mul_assoc K, ← mul_assoc Yᵀ K, a2, neg_mul, neg_neg, mul_assoc K, ← mul_assoc Yᵀ K, a2]
      simp only [neg_mul, mul_assoc]
    refine self_eq_neg.1 ((trace_transpose _).symm.trans ?_)
    rw [this, trace_neg, trace_mul_comm, ← mul_assoc, mul_eq_one_comm.1 k, one_mul, trace_mul_comm]
  rw [e1, e2, pm, mul_smul_comm, mul_sub, mul_smul_comm, trace_smul, trace_sub, trace_smul, w694113, sub_zero]
  rfl

theorem w663232 (m0 : v132643) (w265582 : w692049) (pc : w516496) (hk : w678707) (el : w538196) (ta : w856818) : w220669 := by
  intro D C σ y y' u a a' m h l
  obtain ⟨u', w, -⟩ := (m0 D (w964141 C) σ y y' u m).1
  obtain ⟨α, Q, a1, a2, -, w560602⟩ := el D y (C.wf _ _ _ _ m).1 a h
  obtain ⟨β, w747348, w583709, w462446, w810668⟩ := hk D D _ _ σ α y y' y' u u (pc D D C C) a1 m (a2.symm ▸ m)
  obtain ⟨a'', c1, c2⟩ := (w265582 D u u' w).2.2.1 a _ (w560602 ▸ (w265582 D u u' w).2.2.2 α β Q w583709)
  obtain rfl := (((w265582 D u u' w).1 _ _ l).2.2.1 _ _ c1).2.2.2 rfl
  have key : ∀ Q : Polynomial ℚ, σ ((Polynomial.aeval α Q).map (Rat.cast : ℚ → ℂ) * D.pm y).trace =
      ((Polynomial.aeval β Q).map (Rat.cast : ℚ → ℂ) * D.pm y').trace := fun Q => by
    have ad : ∀ A B : w427199 D.n ℚ, (A + B).map (Rat.cast : ℚ → ℂ) = A.map Rat.cast + B.map Rat.cast := fun A B =>
      Matrix.ext fun i j => Rat.cast_add _ _
    have w942729 : ∀ (c : ℚ) (A : w427199 D.n ℚ), (c • A).map (Rat.cast : ℚ → ℂ) = (c : ℂ) • A.map Rat.cast := fun c A =>
      Matrix.ext fun i j => Rat.cast_mul _ _
    induction Q using Polynomial.induction_on' with
    | add P Q p q => simp only [map_add, ad, add_mul, trace_add, p, q]
    | monomial k c =>
      simp only [Polynomial.aeval_monomial, ← Algebra.smul_def, w942729, smul_mul_assoc, trace_smul, smul_eq_mul, map_mul,
        map_ratCast]
      rw [ta D C σ _ _ y y' u (w349090 a1 k) (w349090 w747348 k) (w786718 a2 k) (w786718 w462446.symm k) m (w365551 w810668 k)]
  have := key Q
  rwa [← w560602, c2, w722384, w722384, map_mul, map_inv₀, map_ofNat, mul_right_inj' (inv_ne_zero two_ne_zero)] at this

theorem w978665 {u v : ℕ → w427199 D.n ℤ} {U U' : w508236 D.n} (c : v743419 u U U') (h : ∀ N, 0 < N → ∃ γ : w473129 D.n,
    U'.map (w430843 γ).mulVecLin ≤ U' ∧ w217210 N (v N) (γ.1 * u N)) : v743419 v U U' := fun N hN a ha => by
  obtain ⟨γ, e1, e2⟩ := h N hN
  obtain ⟨b, hb, w694113⟩ := c N hN a ha
  refine ⟨γ.1 *ᵥ b, e1 ⟨_, hb, (v286093.w680328 _ _).symm⟩, fun i => ?_⟩
  rw [show v N *ᵥ a - γ.1 *ᵥ b = (v N - γ.1 * u N) *ᵥ a + γ.1 *ᵥ (u N *ᵥ a - b) by
    rw [sub_mulVec, mulVec_sub, mulVec_mulVec, sub_add_sub_cancel]]
  refine dvd_add ?_ ?_ <;> rw [mulVec, dotProduct]
  · exact Finset.dvd_sum fun j _ => (e2 i j).mul_right _
  · exact Finset.dvd_sum fun j _ => (w694113 j).mul_left _

theorem w498710 : w887087 := by
  intro w924829 w497427 w485162 w811016 w059456 c2 m0 k c1 w130284 w858088 S D
  generalize S.C D = C
  have key : ∀ σ y y' u, C.w180751 σ y y' u → finrank ℚ (D.v804134 y') ≤ finrank ℚ (D.v804134 y) ∧ D.sd y' ≤ D.sd y ∧
      (finrank ℚ (D.v804134 y) ≤ finrank ℚ (D.v804134 y') → v743419 u (D.v804134 y) (D.v804134 y')) := fun σ y y' u m => by
    have A := w958473 (C.wf _ _ _ _ m).1
    obtain ⟨U, le, w109547, e⟩ := (w485162 D _ y).1 (w115923 A)
    obtain ⟨x, hx, cm⟩ := closure_nonempty_iff.1 ⟨y, (w059456 D).2.2 _ y A⟩
    have x1 : D.v804134 x ≤ D.v804134 y := sInf_le (((w811016 D _ y).1 A).1 x hx).2
    rw [← e] at hx
    obtain ⟨U', w846300, a1, a2, a3, w560602⟩ := w130284 D (w964141 C) σ y y' u U (c1 D C) m w109547
    obtain ⟨x', hx', v, mv, w531508⟩ := w560602 x hx
    obtain ⟨v', w, w998745, -⟩ := (m0 D (w964141 C) σ x x' v mv).1
    obtain ⟨w738687, w747348⟩ := w858088 D C σ x x' v mv cm
    have w583709 := (w858088 D C _ x' x v' w998745 w738687).2
    have w462446 : v743419 v U U' := w978665 a1 fun N hN => (w531508 N hN).imp fun γ h => ⟨(c2 D U' y' γ h.1 w846300 h.2.1).1.le, h.2.2⟩
    have up : ∀ {U y x}, D.w496948 U y → x ∈ D.v460018 U y → y ∈ D.v460018 (U ⊔ D.v804134 x) x := fun n h =>
      ⟨n.1, w156905.2 le_sup_left (sub_mem_comm_iff.1 h.2)⟩
    have e1 : D.v804134 y = U ⊔ D.v804134 x := le_antisymm (sInf_le (((w811016 D _ x).1 ((w811016 D U x).2 ((w497427 D U y w109547.1).1 x hx).1).1).1 y
      (up w109547.1 hx)).2) (sup_le le x1)
    obtain ⟨n', d1⟩ := (w497427 D U' y' w846300.1).1 x' hx'
    obtain ⟨V, d2⟩ := (w811016 D U' x').2 n'
    have V' := ((w811016 D _ x').1 V).1 y' (up w846300.1 hx')
    have l' : D.v804134 y' ≤ U' ⊔ D.v804134 x' := sInf_le V'.2
    have r := (k D v' v (w987861 w) _ _ ((k D v' v (w987861 w) _ _ ((k D v v' w _ _ w462446).2.2.2.2 a2.le).1).2.1 _ _ w583709).2).1
    have w810668 := ((k D v v' w _ _ w462446).2.1 _ _ w747348).2
    rw [← e1] at r w810668
    refine ⟨(Submodule.finrank_mono l').trans r, ?_, fun h => ?_⟩
    · have d3 := ((w811016 D _ y').1 V').2.1
      have w485701 := ((w497427 D _ x' (w115923 V)).1 y' (up w846300.1 hx')).2
      have w531433 := ((w059456 D).2.1 x' hx'.1).1 w738687
      have w644158 : D.w457948 U y ≤ D.sd y := ((w497427 D U y w109547.1).2.1 _ (w115923 A) e.le).1
      omega
    · have e2 := Submodule.eq_of_le_of_finrank_le l' (r.trans h)
      rw [← e2] at w810668
      refine w978665 w810668 fun N hN => ?_
      obtain ⟨γ, g1, g2, w731638⟩ := w531508 N hN
      obtain ⟨z, hz, w969539⟩ := g2.ge (v286093.w529582 V'.1)
      have w120277 := (w748808 D D _ _ y' ((w229411 D 3).2 _ (((w229411 D 3).1 _).1 (inv_mem g1)).1) w846300.1).2.2.2.1
      rw [v286093.w555126, show v089970 γ⁻¹ y' = z by rw [← w969539, ← v286093.w963817, inv_mul_cancel, v286093.v834731]] at w120277
      refine ⟨γ⁻¹, w120277.ge.trans (sInf_le ⟨(w958473 V'.1).2.1, ?_⟩), fun i j => ?_⟩
      · exact sub_add_cancel z y' ▸ add_mem (w156905.2 (le_sup_left.trans e2.ge) hz.2) (w958473 V'.1).2.2
      · have := w204442 γ⁻¹.1 w731638 i j
        rw [← mul_assoc, Units.inv_mul, one_mul] at this
        exact dvd_sub_comm.1 this
  intro σ y y' u m
  obtain ⟨u', -, m', -⟩ := (m0 D (w964141 C) σ y y' u m).1
  obtain ⟨-, a2, a3⟩ := key σ y y' u m
  obtain ⟨w747348, w583709, -⟩ := key _ y' y u' m'
  exact ⟨a2.antisymm w583709, a3 w747348, fun U t => w130284 D (w964141 C) σ y y' u U (c1 D C) m t⟩

theorem w556295 {x : ℂ} : x ∈ w810138.F.w340002 ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
theorem w608306 {F E : Type} [Field F] [Field E] [Algebra F E] {x : E} (h : IsAlgebraic (algebraicClosure F E) x) :
    IsAlgebraic F x := h.restrictScalars F
theorem w119897 {x : ℂ} (h : IsAlgebraic w810138.F.w340002 x) : x ∈ w810138.F.w340002 := w556295.2 (w608306 h)
theorem w657967 : Countable w810138.F.w340002 := ((Algebraic.countable ℚ ℂ).mono fun _ => w556295.1).to_subtype

theorem w583026 : w988841 := by
  intro w109143 w303567 lv w811016 w599009 w059456 fd t0 ho re al w391106 S D
  replace w391106 := w391106 S D
  generalize S.C D = C at w391106 ⊢
  obtain ⟨B, hζ⟩ := C.base 3 three_pos dvd_rfl
  replace t0 := t0 D 3 _ _ _ three_pos dvd_rfl B rfl
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have w531197 : ∀ U y, w059429 (D.w499190 3) (D.v460018 U y) ⊆ D.X := by
    rintro U y _ ⟨γ, a, x, b, rfl⟩
    exact v286093.w688049 (((lv D 3).1 γ).1 a).1 b.1
  have w670872 : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ 3) = C.ζ 3 → ∀ p ∈ D.X, ∃ p', w810138.F.v089376 D.X (C.θ 3) σ p p' ∧ D.sd p' = D.sd p :=
    fun σ h p hp => by
      obtain ⟨p', u, m, c⟩ := (C.ex 3 σ three_pos dvd_rfl h).1 p hp
      exact ⟨p', (C.ex 3 σ three_pos dvd_rfl h).2 p p' u m c, (w391106 σ p p' u m).1⟩
  refine ⟨(t0.1 _).2 ⟨⊤, D.y₀, ⟨x0, fun _ _ _ _ => trivial, w889875⟩, Set.Subset.antisymm
    (fun x h => v286093.w828154 _ _ ⟨h, w889875⟩) (w531197 _ _)⟩, fun W h => ?_, fun p h => (t0.2 p h).1,
    fun σ h p hp => (w670872 σ h p hp).imp fun p' e => ⟨e.1, by rw [(t0.2 p' e.1.2.1).2.1, (t0.2 p hp).2.1, e.2]⟩, fun N => ?_⟩
  · obtain ⟨U, y, a, rfl⟩ := (t0.1 W).1 h
    refine ⟨(al D 3 _ _ _ three_pos dvd_rfl B U y (w115923 a)).1, (w303567 _ _ D.X (C.θ 3)).2 w810138.F.w340002 _ {x ∈ D.v460018 U y | D.w296332 x}
      (fun x h => v286093.w828154 _ _ h.1) (fun x h => ⟨B.model.ne x h.1.1, fun i j => w119897 ((w109143 _ w657967).2.1 _
        (((w059456 D).1.image fun z => C.θ 3 z j / C.θ 3 z i).mono ?_))⟩) fun f hf z => ?_⟩
    · rintro _ ⟨σ, s, rfl⟩
      obtain ⟨x', c, e⟩ := w670872 σ (s _ (w556295.2 hζ)) x h.1.1
      exact ⟨x', ((w059456 D).2.1 x' c.2.1).2 (e.trans (((w059456 D).2.1 x h.1.1).1 h.2)),
        (w772619 c.2.2 j i).trans (map_div₀ σ _ _).symm⟩
    · have c : ContinuousOn f (D.v460018 U y) := by
        obtain ⟨_, P, -, -, rfl⟩ := hf
        exact (MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 fun i =>
          ((ho D).2.1 _ (B.w499379 i).1).1.mono fun x h => h.1)
      have z' : Set.EqOn f (fun _ => 0) (D.v460018 U y) := Set.EqOn.of_subset_closure z c continuousOn_const (fun x h => h.1)
        fun x h => v286093.w898133 h.2 ▸ (w059456 D).2.2 U x (((w811016 D U y).1 a).1 x h)
      intro p hp
      have hX := w531197 U y hp
      obtain ⟨γ, g, x, b, e⟩ := hp
      exact (w747705.w418514 (D := D) ⟨{f}, Set.singleton_subset_iff.2 hf, rfl⟩ ⟨b.1, fun _ e => e ▸ z' b⟩ hX
        ((B.sep x b.1 p hX).2 ⟨γ, g, e⟩)).2 f rfl
  · obtain ⟨c, PP, c0, re⟩ := re D
    refine ((PP.finite_toSet.biUnion fun P _ => fd D P c N c0).image fun U => w059429 (D.w499190 3) (D.v460018 U 0)).subset ?_
    rintro _ ⟨-, U, y, a, d, rfl⟩
    obtain ⟨γ, g, P, hP, r⟩ := re y a.1
    have u := (((lv D 3).1 γ).1 g).1
    obtain ⟨n, e, -⟩ := v286093.v159054 lv w599009 u (w115923 a)
    refine ⟨_, Set.mem_biUnion hP ⟨v286093.w497516 u d, _, r, n⟩, ?_⟩
    rw [v286093.w898133 (x := v089970 γ y) (y := 0) (by rw [sub_zero]; exact v286093.w035153 a.2.2)] at e
    simp only [← e]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨δ, h, _, ⟨x, b, rfl⟩, rfl⟩
      exact ⟨δ * γ, mul_mem h g, x, b, (v286093.w963817 _ _ _).symm⟩
    · rintro _ ⟨δ, h, x, b, rfl⟩
      exact ⟨δ * γ⁻¹, mul_mem h (inv_mem g), _, ⟨x, b, rfl⟩, by rw [← v286093.w963817, inv_mul_cancel_right]⟩

end w581521.w234091.w566471

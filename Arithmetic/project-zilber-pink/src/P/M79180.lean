import P.M63997
import P.M71771
import P.M68241
import P.M78096
import P.M70550
import P.M08397

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w209888.w771673
open MvPolynomial hiding funext
open Matrix Complex Filter Topology Metric w581521.Z.v080436 w581521.w240050.K
open w581521.L (w656176 w764984 w926741 w229411)
open w581521.w234091 (w912113 w303234)
open w581521.w964983 (w731612 w379299)
open w581521.w964983.P (w902096 w963817)
open w581521.v783488 (w122178)
open w581521.w240050 (v276258)
open w581521.W (v200799)
open w810138.F (w357546 v343061 w255389)
variable {D : w063846} {M w r Δ k : ℕ} {x y : w295602 D.n ℝ} {V : w508236 D.n} {z : w295602 D.n ℝ → Fin r → ℂ} {f F : w295602 D.n ℝ → ℂ} {g : w427199 D.n ℝ}
  {B : Set (w295602 D.n ℝ)} {β β' γ : w473129 D.n}

theorem w553629 (h : D.v893965 B x) (g : γ ∈ D.w499190 3) (b : β ∈ D.w499190 3) (m : v089970 γ x ∈ v089970 β '' B) : v089970 β '' B = v089970 γ '' B := by
  obtain ⟨y, n, e⟩ := m
  rw [← mul_inv_cancel_left β γ, L.w963817, h.2 _ (mul_mem (inv_mem b) g) (by rwa [w963817, ← e, w303234])]
theorem w609825 : IsClosed (D.v460018 V y) := (w764984 _ _ _ D.mem).2.2.2.1.inter
  ((w398963 V).closed_of_finiteDimensional.preimage (continuous_sub_right y))
theorem w096560 (E : v200799 D 3 w z Δ) (m : y ∈ D.X) : z y ≠ 0 := fun e => (E.w030417 y m).elim fun a h => h.1 (by rw [e, dotProduct_zero])
theorem w736190 (E : v200799 D 3 w z Δ) (M0 : 0 < M) (h : D.w387038 M (w * k) f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k :=
  let ⟨_, a, b, c⟩ := E.int M k f M0 h
  (w712661 a fun m => (b m).1).imp fun _ e => ⟨e.1, fun y m => e.2 _ _ (w096560 E m) (c y m)⟩
theorem v807956 (w331580 : w581521.F.w410663) (h : D.w496948 V y) (ge : D.v893965 (D.v460018 V y) x) :
    ∀ᶠ x' in 𝓝 x, x' ∈ w059429 (D.w499190 3) (D.v460018 V y) → x' ∈ D.v460018 V y := by
  have fin := ((w331580 D V y h).1 _ Set.inter_subset_right ((isCompact_closedBall x 1).inter_right
    (w764984 _ _ _ D.mem).2.2.2.1)).subset (Set.sep_subset _ fun Y => IsClosed Y ∧ x ∉ Y)
  filter_upwards [closedBall_mem_nhds x one_pos, (eventually_all_finite fin).2 fun Y m =>
    m.2.1.isOpen_compl.eventually_mem m.2.2] with _ a b ⟨γ, u, x', m, e⟩
  by_contra n
  obtain ⟨U, -, c⟩ := w731930 u h
  refine b (v089970 γ '' D.v460018 V y) ⟨⟨⟨γ, (((w229411 D 3).1 γ).1 u).1, rfl⟩, _, ⟨x', m, e.symm⟩, a, e ▸ w308752 u m.1⟩,
    c ▸ w609825, fun s => n ?_⟩ ⟨x', m, e.symm⟩
  exact ((w553629 ge (one_mem _) u (by rwa [w964983.P.v834731])).trans (L.v834731 _)).le ⟨x', m, e.symm⟩
theorem w939442 (red : w883958) (w665339 : w581521.F.w194522) (w590779 : w581521.F.w078834) (w497427 : w581521.F.w973823) (w925231 : w006228) (al : w655437) (h : D.w496948 V y) :
    ∃ j, ∃ χ ∈ v208596 D (D.w499190 3) j, (∃ x ∈ D.v460018 V y, χ x ≠ 0) ∧ ∀ x ∈ D.v460018 V y, χ x ≠ 0 → D.v893965 (D.v460018 V y) x := by
  obtain ⟨y₀, -, ge⟩ := w590779 D V y _ h isOpen_univ ⟨y, trivial, w250030 h.1⟩
  obtain ⟨c, PP, c0, red⟩ := red D
  have fin := (PP.finite_toSet.biUnion fun P _ => w665339 D P c V y c0 h).subset
    (Set.sep_subset _ fun Y => ∃ β ∈ D.w499190 3, Y = v089970 β '' D.v460018 V y)
  obtain ⟨j, χ, a, b, e⟩ := v207764 (w779923 D (D.w499190 3)) (y := y₀) (((fin.prod fin).subset (Set.sep_subset _ fun p => p.1 ≠ p.2 ∧
      (p.1 ∩ p.2).Nonempty)).image fun p => w059429 (D.w499190 3) (p.1 ∩ p.2)) (by
    rintro _ ⟨⟨_, _⟩, ⟨⟨⟨-, β, u, rfl⟩, -, β', u', rfl⟩, ne, x, m, m'⟩, rfl⟩
    have n : y₀ ∉ w059429 (D.w499190 3) (v089970 β '' D.v460018 V y ∩ v089970 β' '' D.v460018 V y) := fun ⟨γ, v, x', s, e⟩ => ne
      ((w553629 ge (inv_mem v) u (by rw [e, w303234]; exact s.1)).trans
        (w553629 ge (inv_mem v) u' (by rw [e, w303234]; exact s.2)).symm)
    obtain ⟨U, a, e⟩ := w731930 u h
    obtain ⟨U', a', e'⟩ := w731930 u' h
    dsimp only at m m' ⊢
    rw [e] at m
    rw [e'] at m'
    rw [e, e', ← v286093.w898133 m.2, ← v286093.w898133 m'.2, show D.v460018 U x ∩ D.v460018 U' x = D.v460018 (U ⊓ U') x from Set.ext fun s => by
      simp only [w063846.v460018, L.w442435, Set.mem_inter_iff, Set.mem_setOf_eq, Submodule.mem_inf]; tauto] at n ⊢
    exact w959885 w925231 al three_pos dvd_rfl (L.w733777 ((w497427 D _ _ a).1 x m).1 ((w497427 D _ _ a').1 x m').1) ge.1.1 n)
  refine ⟨j, χ, a, ⟨y₀, ge.1, e⟩, fun x m n => ⟨m, fun γ u s => by_contra fun ne => n (b x ?_)⟩⟩
  obtain ⟨β, v, P, p, q⟩ := red x m.1
  have k : ∀ β' ∈ D.w499190 3, v089970 β x ∈ v089970 β' '' D.v460018 V y → v089970 β' '' D.v460018 V y ∈ {Y ∈ ⋃ P ∈ (PP : Set (w473129 D.n)),
      D.w537560 (D.v460018 V y) {x | D.v035323 P c x} | ∃ β ∈ D.w499190 3, Y = v089970 β '' D.v460018 V y} := fun β' v' t =>
    ⟨Set.mem_biUnion p ⟨⟨β', (((w229411 D 3).1 β').1 v').1, rfl⟩, _, t, q⟩, β', v', rfl⟩
  have t : v089970 β x ∈ v089970 (β * γ⁻¹) '' D.v460018 V y := ⟨_, s, by rw [w963817, w303234]⟩
  refine ⟨_, ⟨(_, _), ⟨⟨k β v ⟨x, m, rfl⟩, k _ (mul_mem v (inv_mem u)) t⟩, fun e => ne ?_, _, ⟨x, m, rfl⟩, t⟩, rfl⟩,
    β⁻¹, inv_mem v, _, ⟨⟨x, m, rfl⟩, t⟩, (w303234 β x).symm⟩
  have : v089970 (γ * β⁻¹) '' (v089970 β '' D.v460018 V y) = v089970 (γ * β⁻¹) '' (v089970 (β * γ⁻¹) '' D.v460018 V y) := congrArg _ e
  rwa [← L.w963817, ← L.w963817, inv_mul_cancel_right, show γ * β⁻¹ * (β * γ⁻¹) = 1 by group, L.v834731] at this

theorem w897563 (cn : w731612) (w541791 : w964983.w383603) (c : w122178 D) (E : v200799 D 3 w z Δ) (M0 : 0 < M) (a : D.w498032) (w425014 : w379299 D g)
    (fx : ∀ j, g *ᵥ w729349 (w684624 (a.N j)) = w729349 (w684624 (a.N j))) {k' f'} (w450000 : 0 < k') (h' : D.w387038 M k' f') (lo : w964983.w135607 a k' f')
    (h : D.w387038 M (w * k) f) : ∃ C : ℝ, ∀ x ∈ a.set, ‖v276258 D g (w * k) f x‖ ≤ C * ‖z x‖ ^ k := by
  have w067778 := a.w115587.1.image (continuous_const.matrix_mulVec continuous_id : Continuous (g *ᵥ ·))
  have kX : (g *ᵥ ·) '' a.K ⊆ D.X := Set.image_subset_iff.2 fun x m => w425014.2 x (a.w115587.2 m)
  obtain ⟨η, w512593, O, -, w121353, -, ext⟩ := w541791 D M a _ M0 w067778 kX
  obtain ⟨Θ, w464246, e, -⟩ := ext _ f h
  obtain ⟨C₁, h1⟩ := ((isCompact_closedBall 0 1).prod (w067778.image_of_continuousOn (((L.w172982 D).1 _ w964983.P.w350410).1.mono kX))
    ).exists_bound_of_continuousOn (w464246.continuousOn.mono (Set.prod_mono (closedBall_subset_ball
      (Real.one_lt_exp_iff.2 (by positivity))) w121353))
  obtain ⟨C₂, h2⟩ := a.w115587.1.exists_bound_of_continuousOn (((w964983.P.w054161 c (w964983.P.w006277 cn (g.map ofReal)).1).mono
    a.w115587.2).inv₀ fun x m => (w692588 cn w425014 (a.w115587.2 m)).1)
  obtain ⟨C₃, w915672, h3⟩ := w736190 E M0 (mul_comm k' w ▸ w638585 h' w)
  obtain ⟨ε, ε0, lo⟩ := lo
  refine ⟨C₁ * (C₂ ^ (w * k) * (C₃ / ε ^ w + 1) ^ k), ?_⟩
  rintro x ⟨t, t0, x₀, m, tr⟩
  have m0 := a.w115587.2 m
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  have w712124 := w964983.Y.w038680 L.w337615 a fun j => I * t j
  have aG := Z.w384949.w731153 w425014.1
  have cm : g.map ofReal * D.e2 (a.w366591 fun j => I * t j) = D.e2 (a.w366591 fun j => I * t j) * g.map ofReal := by
    have := Z.w384949.w505297 aG (mul_nonsing_inv _ aG.1) (a.w366591 fun j => I * t j)
    rw [show g.map ofReal *ᵥ a.w366591 (fun j => I * t j) = a.w366591 fun j => I * t j by
      rw [w063846.w498032.w366591, mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mulVec_smul, show (fun i => (a.N j i : ℂ)) = v337716 (w729349 (w684624 (a.N j))) from funext fun i => by simp [v337716, w729349, w684624],
        ← L.w801708, fx]] at this
    exact (nonsing_inv_mul_cancel_right _ _ aG.1).symm.trans (congrArg (· * _) ((mul_assoc _ _ _).trans this.symm))
  have t1 := (w964983.Y.w354353 L.w337615 m0 w712124 tr aG).1 (Z.w384949.w104969 w425014 tr.1)
  have w630743 := ((cn D).1 _ w712124 _ m0 _ tr).2.1 (g.map ofReal)
  rw [cm] at t1 w630743
  rw [(w692588 cn w425014 m0).2] at w630743
  have e1 := e _ (w425014.2 _ m0) (w121353 ⟨_, ⟨x₀, m, rfl⟩, rfl⟩) _ _ (fun j => (neg_lt_zero.2 w512593).trans_le (im j))
    ((w964983.Y.w354353 L.w337615 m0 aG (Z.w384949.w104969 w425014 m0) w712124).2 t1)
  have w747348 := h1 (fun j => w810138.ex (I * t j / (2 * M)), D.co D.y₀ (g *ᵥ x₀)) ⟨mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (Z.w856118.w092495 M (t j)).trans_le (Real.exp_le_one_iff.2
      (neg_nonpos.2 (by have := t0 j; positivity)))), _, ⟨x₀, m, rfl⟩, rfl⟩
  have w462446 := (pow_le_pow_left₀ (by positivity) (lo x₀ m _ x im tr) w).trans ((norm_pow _ _).ge.trans (h3 x tr.1))
  have w810668 : ‖D.w825404 (D.e2 (a.w366591 fun j => I * t j)) x₀‖ ^ w ≤ (C₃ / ε ^ w + 1) * ‖z x‖ := by
    have p : 0 ≤ C₃ / ε ^ w := by positivity
    refine le_of_pow_le_pow_left₀ w450000.ne' (by positivity) ?_
    rw [mul_pow, ← le_div_iff₀' (by positivity), pow_right_comm, mul_div_right_comm] at w462446
    rw [mul_pow]
    exact w462446.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_left p) w450000.ne')) (by positivity))
  unfold v276258
  rw [← e1, mul_div_assoc, ← div_pow, (div_eq_div_iff (w692588 cn w425014 tr.1).1 (w692588 cn w425014 m0).1).2 (w630743.trans (mul_comm _ _)),
    div_eq_inv_mul, norm_mul, norm_pow, norm_mul, mul_pow, mul_assoc, mul_assoc, ← mul_pow (C₃ / ε ^ w + 1), pow_mul ‖D.w825404 _ x₀‖]
  exact mul_le_mul w747348 (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h2 x₀ m) _) (pow_le_pow_left₀ (by positivity) w810668 k)
    (by positivity) (pow_nonneg ((norm_nonneg _).trans (h2 x₀ m)) _)) (by positivity) ((norm_nonneg _).trans w747348)

def v528738 (M w k : ℕ) (z : w295602 D.n ℝ → Fin r → ℂ) (B : Set (w295602 D.n ℝ)) (F : w295602 D.n ℝ → ℂ) : Prop := F ∈ D.w414667 ∧
  (∀ γ ∈ D.w499190 M, v089970 γ '' B = B → ∀ y ∈ D.X, F (v089970 γ y) = D.w825404 (γ.1.map Int.cast) y ^ (w * k) * F y) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, D.v893965 B x → ‖F x‖ ≤ C * ‖z x‖ ^ k
theorem w086941 (cn : w731612) (w541791 : w964983.w383603) (w144888 : w964983.Y.w330994) (w592866 : w964983.w067304) (c : w122178 D) (E : v200799 D 3 w z Δ) (M0 : 0 < M) (w654583 : 3 ∣ M)
    (n : D.w496948 V y) (w425014 : w379299 D g) (fx : ∀ v ∈ w398963 V, g *ᵥ v = v)
    (cm : ∀ γ ∈ D.w499190 3, v089970 γ '' D.v460018 V y = D.v460018 V y → g * w656176 ℝ γ = w656176 ℝ γ * g) (h : D.w387038 M (w * k) f) :
    v528738 M w k z (D.v460018 V y) (v276258 D g (w * k) f) := by
  have law := fun γ (u : γ ∈ D.w499190 M) s x (m : x ∈ D.X) => w453855 cn w425014 w425014 u (cm γ (w912113 w654583 u) s) (h.2 γ u) m
  obtain ⟨𝒞, fin, w511153, lo⟩ := w144888 D M V y M0 n
  choose! C hC using fun a (m : a ∈ 𝒞) => show ∃ C : ℝ, ∀ x ∈ a.set, ‖v276258 D g (w * k) f x‖ ≤ C * ‖z x‖ ^ k from
    let ⟨_, b, _, _, w450000, h', l⟩ := lo a m; w897563 cn w541791 c E M0 a w425014 (fun j => fx _ (L.w663332 (b j))) w450000 h' l h
  obtain ⟨C₀, h0⟩ := (fin.image C).bddAbove
  refine ⟨w719392 cn w764984 w926741 c w425014 h.1, law, max C₀ 0, le_max_right _ _, fun x ge => ?_⟩
  obtain ⟨γ, u, a, m, s⟩ := w511153 x ge.1
  have b := (hC a m _ s).trans (mul_le_mul_of_nonneg_right ((h0 ⟨a, m, rfl⟩).trans (le_max_left _ 0)) (by positivity))
  obtain ⟨t, -, x₀, m0, tr⟩ := s
  obtain ⟨_, _, -, -, w592866, -⟩ := w592866 D a V y n (lo a m).2.1
  rw [law γ u (ge.2 γ (w912113 w654583 u) (w592866 _ _ _ ((lo a m).1 m0) tr)) x ge.1.1, show z (v089970 γ x) = D.w825404 (γ.1.map Int.cast) x ^ w • z x from
    funext fun i => (E.w357546 i).2 γ (w912113 w654583 u) x ge.1.1, norm_mul, norm_smul, mul_pow, pow_mul, norm_pow, mul_left_comm] at b
  exact le_of_mul_le_mul_left b (pow_pos (norm_pos_iff.2 (pow_ne_zero _
    (w964983.P.w733844 cn (((w229411 D M).1 γ).1 u).1 ge.1.1).1)) k)

theorem w233927 (w457948 : v783488.v824674) (w384715 : Z.w496632) (ry : Z.w521597) (ib : Z.w063370) (w475049 : w810138.F.v952115) (w925231 : w006228) (al : w655437) (w331580 : w581521.F.w410663)
    (c : w122178 D) (E : v200799 D 3 w z Δ) (M0 : 0 < M) (w654583 : 3 ∣ M) (n : D.w496948 V y) (ir : w669487 (v208596 D (D.w499190 M)) (D.v460018 V y)) {j χ y₀}
    (c1 : χ ∈ v208596 D (D.w499190 M) j) (w253539 : y₀ ∈ D.v460018 V y) (c2 : χ y₀ ≠ 0) (w915672 : ∀ x ∈ D.v460018 V y, χ x ≠ 0 → D.v893965 (D.v460018 V y) x)
    (h : v528738 M w k z (D.v460018 V y) F) : ∃ j, ∃ H ∈ v208596 D (D.w499190 M) j, ∃ G ∈ v208596 D (D.w499190 M) (j + w * k), (∃ x ∈ D.v460018 V y, H x ≠ 0) ∧
      ∃ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic ∧ ∀ x ∈ D.v460018 V y, H x ≠ 0 → G x = F x * H x ∧
        ∀ t : ℂ, P.eval₂ (eval (t • z x)) (t ^ k * F x) = 0 := by
  obtain ⟨_, θ, 𝒯, b⟩ := w925231 D M M0 w654583
  obtain ⟨K, G⟩ := w161120 b
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero G.w457948.2.1.ne'
  obtain ⟨-, -, -, -, w499379⟩ := w457948 D c
  obtain ⟨hF, law, C, C0, w236842⟩ := h
  have w034423 : D.v460018 V y ⊆ D.X := fun _ a => a.1
  have lc := fun x => v807956 (x := x) w331580 n
  have w743629 := (al D M _ θ 𝒯 M0 w654583 b V y n).1
  generalize D.v460018 V y = B at *
  have w733844 : ∀ i, (z · i) ∈ v208596 D (D.w499190 M) w := fun i => w618240 (w912113 w654583) (E.w357546 i)
  have w589363 := G.w457948.2.2
  obtain ⟨c₀, n0⟩ := Function.ne_iff.1 (b.model.ne _ (w034423 w253539))
  obtain ⟨i₀, n1⟩ := Function.ne_iff.1 (w096560 E (w034423 w253539))
  obtain ⟨T, hT, w570428⟩ := b.model.w344779 _ (w034423 w253539)
  obtain ⟨⟨pr, hz, -⟩, w475049⟩ := ((w475049 _ _ _ θ 𝒯 b.model).2 c₀).imp (fun a => a _ w743629 ⟨y₀, w884074 w253539, n0⟩) fun a =>
    (a (w255389 θ c₀ (w059429 (D.w499190 M) B)) (vanishingIdeal_anti_mono (Set.image_mono fun x m => ⟨(w278335.1 w743629.1).1 m.1, m.2⟩))).1
  rw [hz] at w475049
  have w954871 : ∀ x ∈ B, θ x c₀ ≠ 0 → v343061 θ c₀ x ∈ zeroLocus ℂ (w255389 θ c₀ (w059429 (D.w499190 M) B)) := fun x m a p q =>
    q _ ⟨x, ⟨w884074 m, a⟩, rfl⟩
  have toP : ∀ j, ∀ f ∈ v208596 D (D.w499190 M) ((K + 1) * j), ∃ p : MvPolynomial _ ℂ, p.IsHomogeneous j ∧
      ∀ x ∈ D.X, eval (v343061 θ c₀ x) p = (θ x c₀)⁻¹ ^ j * f x := fun j f a =>
    (G.full j f a).imp fun p q => ⟨q.1, fun x m => by rw [w489201, w615984 q.1, q.2 x m]⟩
  obtain ⟨p, -, hp⟩ := toP j _ (mul_comm j (K + 1) ▸ w857491 G.w779923 c1 (K + 1))
  choose A a1 a2 using fun i => toP w _ (mul G.w779923 (w857491 G.w779923 (w733844 i₀) K) (w733844 i) (by ring))
  obtain ⟨l, hl⟩ : ∃ l : w295602 D.n ℝ → ℂ, ∀ x, l x = (θ x c₀)⁻¹ ^ w * z x i₀ ^ K := ⟨_, fun _ => rfl⟩
  replace a2 : ∀ x ∈ D.X, (fun i => eval (v343061 θ c₀ x) (A i)) = l x • z x := fun x m => funext fun i => by
    rw [a2 i x m, ← mul_assoc, ← hl]; rfl
  have w715738 : ∀ u ∈ zeroLocus ℂ (w255389 θ c₀ (w059429 (D.w499190 M) B)), eval u (p * ∏ i ∈ T, MvPolynomial.X i) ≠ 0 →
      ∃ x, D.v893965 B x ∧ θ x c₀ ≠ 0 ∧ v343061 θ c₀ x = u := fun u m a => by
    simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff] at a
    obtain ⟨_, ⟨γ, v, x, s, rfl⟩, e, rfl⟩ := w475049 u m ⟨T, hT, a.2⟩
    have q := w031811 b v (w034423 s)
    rw [w849590 q, hp x (w034423 s)] at a
    exact ⟨x, w915672 x s (ne_zero_pow K.succ_ne_zero (right_ne_zero_of_mul a.1)), (w854379 q c₀).1 e, (w849590 q).symm⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : _ → ℂ, ∀ x, D.v893965 B x → θ x c₀ ≠ 0 → ∀ x' ∈ B, θ x' c₀ ≠ 0 → v343061 θ c₀ x' = v343061 θ c₀ x →
      Φ (v343061 θ c₀ x) = l x' ^ k * F x' := by
    choose! σ s1 s2 w624511 using fun u (h : ∃ x, D.v893965 B x ∧ θ x c₀ ≠ 0 ∧ v343061 θ c₀ x = u) => h
    refine ⟨fun u => l (σ u) ^ k * F (σ u), fun x a a' x' m m' e => ?_⟩
    have t1 := s1 _ ⟨x, a, a', rfl⟩
    obtain ⟨γ, v, rfl⟩ := (b.sep _ (w034423 t1.1) _ (w034423 m)).1 (w416847 (s2 _ ⟨x, a, a', rfl⟩) m'
      (congrFun (e.trans (w624511 _ ⟨x, a, a', rfl⟩).symm)))
    beta_reduce
    generalize σ (v343061 θ c₀ x) = s at *
    have e1 : θ (v089970 γ s) c₀ = _ * θ s c₀ := (w589363 c₀).2 γ v s (w034423 t1.1)
    have e2 : z (v089970 γ s) i₀ = _ * z s i₀ := (w733844 i₀).2 γ v s (w034423 t1.1)
    have w847787 := ne_zero_pow K.succ_ne_zero (left_ne_zero_of_mul (e1.symm.trans_ne m'))
    rw [law γ v (t1.2 γ (w912113 w654583 v) m) s (w034423 t1.1), ← mul_assoc, pow_mul, ← mul_pow, hl, hl, e1, e2]
    generalize D.w825404 (γ.1.map Int.cast) s = J at w847787
    congr 2
    rw [mul_inv, mul_pow, mul_pow, inv_pow (J ^ (K + 1)), pow_right_comm J (K + 1), pow_succ (J ^ w)]
    have := pow_ne_zero w w847787
    generalize J ^ w = J' at this
    field_simp
  have w612395 : ∀ x, D.v893965 B x → θ x c₀ ≠ 0 → ‖Φ (v343061 θ c₀ x)‖ ≤ C * ‖fun i => eval (v343061 θ c₀ x) (A i)‖ ^ k := fun x a a' => by
    rw [hΦ x a a' x a.1 a' rfl, a2 x (w034423 a.1), norm_mul, norm_pow, norm_smul, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (w236842 x a) (by positivity)
  obtain ⟨C', hC'⟩ := w387021 a1
  obtain ⟨α, β, w564077, hβ⟩ := ry _ _ (p * ∏ i ∈ T, MvPolynomial.X i) Φ (w * k) (C * C' ^ k) pr (fun q => by
      have : eval (v343061 θ c₀ y₀) (p * ∏ i ∈ T, MvPolynomial.X i) = 0 := w954871 y₀ w253539 n0 _ q
      simp only [map_mul, map_prod, eval_X, hp _ (w034423 w253539)] at this
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero n0)) (pow_ne_zero _ c2)) (Finset.prod_ne_zero_iff.2 fun i s =>
        div_ne_zero (Finset.prod_ne_zero_iff.1 w570428 i s) n0) this) fun u m a => by
    obtain ⟨x, s1, s2, rfl⟩ := w715738 u m a
    refine ⟨(w612395 x s1 s2).trans (by
      rw [mul_assoc, pow_mul, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC' _) k) C0), ?_⟩
    obtain ⟨v, mv, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = x := ⟨_, (c.bij.2 x (w034423 s1.1)).1, (c.bij.2 x (w034423 s1.1)).2.1⟩
    obtain ⟨ψ, p1, p2, w042049⟩ := w384715 D M _ θ 𝒯 M0 w654583 b c c₀ v mv s2
    have w464246 := fun f (o : D.w750543 f) => (w499379 f).1 o v mv
    have t := p1.continuousAt.tendsto
    rw [p2.self_of_nhds] at t
    refine ⟨fun u => l (c.pt (ψ u)) ^ k * F (c.pt (ψ u)), AnalyticAt.comp_of_eq (g := fun v => l (c.pt v) ^ k * F (c.pt v))
      (by simp only [hl]; exact (((((w464246 _ (w589363 c₀).1.1).inv s2).pow w).mul ((w464246 _ (w733844 i₀).1.1).pow K)).pow k).mul (w464246 _ hF.1))
      p1 p2.self_of_nhds, ?_⟩
    filter_upwards [w042049, (continuous_eval _).continuousAt.eventually_ne a, t.eventually (c.op.1.eventually_mem mv),
      t.eventually ((w464246 _ (w589363 c₀).1.1).continuousAt.eventually_ne s2),
      ((c.w464246.1 v mv).continuousAt.tendsto.comp t).eventually (lc _ s1)] with u w087246 w105579 w358612 w862949 w343697 w330112
    obtain ⟨x, r1, r2, rfl⟩ := w715738 u w330112 w105579
    have e := w087246 ⟨x, w034423 r1.1, r2, rfl⟩
    obtain ⟨γ, o, e'⟩ := (b.sep _ (w034423 r1.1) _ (c.bij.1 _ w358612).1).1 (w416847 r2 w862949 (congrFun e))
    exact hΦ x r1 r2 _ (w343697 ⟨γ, w912113 w654583 o, x, r1.1, e'⟩) w862949 e
  obtain ⟨Q, w087246, w105579⟩ := w642268 (a := α) (k := k) ib pr w564077 A C0 fun u m a => by
    obtain ⟨x, s1, s2, rfl⟩ := w715738 u m (hβ u m a).1
    exact (hβ _ m a).2 ▸ w612395 x s1 s2
  obtain ⟨w027302, fa, w747348, w583709⟩ := w575453 G.w779923 w589363 c₀ α
  obtain ⟨w219439, fb, w462446, w810668⟩ := w575453 G.w779923 w589363 c₀ β
  have hH := mul G.w779923 (w857491 G.w779923 (w589363 c₀) (w027302 + 1)) (w857491 G.w779923 (w733844 i₀) (K * k + 1)) rfl
  refine ⟨_, _, mul G.w779923 w462446 hH rfl, _, mul G.w779923 w747348 (mul G.w779923 (w857491 G.w779923 (w589363 c₀) (w219439 + 1 + w * k)) (w733844 i₀) rfl) (by ring),
    by_contra fun s => (ir.2 _ _ _ w462446 _ hH fun x m => by_contra fun e => s ⟨x, m, e⟩).elim (fun e => w564077 ?_)
      fun e => mul_ne_zero (pow_ne_zero _ n0) (pow_ne_zero _ n1) (e y₀ w253539), Q, w087246, fun x m a => ?_⟩
  · rintro _ ⟨x, ⟨m, a⟩, rfl⟩
    exact (mul_eq_zero.1 ((w810668 x a).symm.trans (w054268 w462446 w034423 e x m))).resolve_left (pow_ne_zero _ a)
  obtain ⟨w802905, w538570, w179563⟩ := (mul_ne_zero_iff.1 a).imp_right mul_ne_zero_iff.1
  replace w538570 := ne_zero_pow (Nat.succ_ne_zero _) w538570
  replace w179563 := ne_zero_pow (Nat.succ_ne_zero _) w179563
  replace w802905 := right_ne_zero_of_mul ((w810668 x w538570).symm.trans_ne w802905)
  obtain ⟨w575353, e⟩ := hβ _ (w954871 x m w538570) w802905
  obtain ⟨x', r1, r2, w080042⟩ := w715738 _ (w954871 x m w538570) w575353
  replace e := ((hΦ x' r1 r2 x m w538570 w080042.symm).symm.trans (congrArg Φ w080042)).trans e
  have w702372 : l x ≠ 0 := (hl x).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero w538570)) (pow_ne_zero _ w179563))
  refine ⟨?_, fun t => ?_⟩
  · beta_reduce
    rw [w583709 x w538570, w810668 x w538570, ← (eq_div_iff w802905).1 e, hl, mul_pow, ← pow_mul, ← pow_mul, inv_pow, pow_add _ _ (w * k)]
    have := pow_ne_zero (w * k) w538570
    generalize θ x c₀ ^ (w * k) = s at this
    field_simp
    ring
  · have := w105579 _ (w954871 x m w538570) w802905 (t / l x)
    rwa [← e, a2 x (w034423 m), smul_smul, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ w702372] at this

theorem w749342 (cn : w731612) (ch : v783488.w832119) (w457948 : v783488.v824674) (w541791 : w964983.w383603) (w144888 : w964983.Y.w330994) (w592866 : w964983.w067304) (red : w883958) (w925231 : w006228) (al : w655437)
    (w924829 : w581521.F.w311857) (w497427 : w581521.F.w973823) (w485162 : w581521.F.w814132) (c2 : w581521.F.w171972) (w665339 : w581521.F.w194522) (w331580 : w581521.F.w410663) (w590779 : w581521.F.w078834) (ex : w234091.w903891) (w475049 : w810138.F.v952115)
    (w384715 : Z.w496632) (ry : Z.w521597) (ib : Z.w063370) (dg : w969794) (ind : w226838) : w432984 := by
  intro D w r z Δ M V y y₁ d E M0 w654583 n m dl
  classical
  obtain ⟨c, -⟩ := ch D
  have z0 : ∀ Y ∈ w398963 (D.w481399 V), ∀ v ∈ w398963 V, ad D.L ℝ Y *ᵥ v = 0 := fun Y a v b => by
    rw [L.w605519, L.w796401.1 a v b, neg_zero]
  have e0 : ∀ v ∈ w398963 V, ad D.L ℝ y₁ *ᵥ v = ad D.L ℝ y *ᵥ v := fun v b => sub_eq_zero.1 (by
    rw [← sub_mulVec, ← L.w550753, z0 _ m.2 v b])
  have n1 : D.w496948 V y₁ := ⟨m.1, n.2.1, fun x a => by rw [e0 _ (L.w663332 a)]; exact n.2.2 x a⟩
  have w450000 : ∀ {y y₁}, D.w496948 V y → (∀ v ∈ w398963 V, ad D.L ℝ y₁ *ᵥ v = ad D.L ℝ y *ᵥ v) → w398963 V ⊓ D.pp y ≤ w398963 V ⊓ D.pp y₁ :=
    fun n e v a => ⟨a.1, neg_mem_iff.1 ⟨_, (e _ (L.w922871 n.2.2 v a.1)).trans (L.w769347 n.1 a.2)⟩⟩
  have em : D.w457948 V y = D.w457948 V y₁ := by rw [w063846.w457948, w063846.w457948, (w450000 n e0).antisymm (w450000 n1 fun v b => (e0 v b).symm)]
  obtain ⟨Y, w590009, w916073⟩ := (ex D _ y₁ ((w497427 D _ y (w924829 D V y n).2.2.2.1).1 y₁ m).1 y).1 ⟨n.1, by
    rw [← neg_sub]; exact neg_mem m.2⟩
  have w425014 : w379299 D (NormedSpace.exp (ad D.L ℝ Y)) := L.w445618 D Y
  have fx : ∀ v ∈ w398963 V, NormedSpace.exp (ad D.L ℝ Y) *ᵥ v = v := fun v b => by
    rw [(N.w303720.w638194.1 _ _).1 0 v ((z0 Y w590009 v b).trans (zero_smul ℝ v).symm), Real.exp_zero, one_smul]
  have cm : ∀ γ ∈ D.w499190 3, v089970 γ '' D.v460018 V y₁ = D.v460018 V y₁ →
      NormedSpace.exp (ad D.L ℝ Y) * w656176 ℝ γ = w656176 ℝ γ * NormedSpace.exp (ad D.L ℝ Y) := fun γ u s => by
    obtain ⟨V₀, le, t, e⟩ := (w485162 D V y₁).1 n1
    have a := L.w787498 (((w229411 D 3).1 γ).1 u).1 Y
    rw [show w656176 ℝ γ *ᵥ Y = Y from (L.w934931 (W := LinearMap.eqLocus (w656176 ℝ γ).mulVecLin .id)).2 (fun v b =>
      (congrArg (· *ᵥ w729349 v) (w555126 γ)).symm.trans ((L.w506176 _ v).trans (congrArg w729349 ((c2 D V₀ y₁ γ u t (by rwa [e])).2 v
        (L.w860166.2 fun x q => L.w860166.1 b x (le q)))))) w590009] at a
    exact (Commute.exp_right a).symm
  generalize NormedSpace.exp (ad D.L ℝ Y) = g at w916073 w425014 fx cm
  have ir := (w924829 D V y₁ n1).2.2.2.2.2.2.2.1
  have w518053 : w669487 (v208596 D (D.w499190 M)) _ := w753831 ir ⟨_, w250030 m.1⟩
  obtain ⟨j, χ, c1, ⟨y₀, w253539, w915672⟩, w905775⟩ := w939442 red w665339 w590779 w497427 w925231 al n1
  obtain ⟨δ, -, le, -, -, last⟩ := w592189 dg ind w924829 E ⟨M0, w654583, le_rfl, w912113 w654583⟩ n1 dl
  obtain ⟨-, -, -, w579066, wd⟩ := E.pos
  refine fun k => w322209 (w254685 (w779923 D _) (w753831 (w924829 D V y n).2.2.2.2.2.2.2.1 ⟨_, w250030 n.1⟩) w579066
    (m := δ * (k + 1) ^ D.w457948 V y₁) fun f hf => ?_) subset_rfl subset_rfl (em ▸ Nat.mul_le_mul_right _ (le.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))))
  have w086941 := fun i => w086941 cn w541791 w144888 w592866 c E M0 w654583 n1 w425014 fx cm (hf i)
  choose j H h1 G h2 h3 P h4 h5 using fun i => w233927 w457948 w384715 ry ib w475049 w925231 al w331580 c E M0 w654583 n1 w518053 (w618240 (w912113 w654583) c1) w253539 w915672 w905775 (w086941 i)
  have hH := v227210 (w779923 D _) Finset.univ fun i _ => h1 i
  have H0 : ∀ s : Finset _, ¬ ∀ x ∈ D.v460018 V y₁, ∏ i ∈ s, H i x = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun a => one_ne_zero (a y₀ w253539)
    | insert i s b ih =>
      simp only [Finset.prod_insert b]
      exact fun a => (w518053.2 _ _ _ (h1 i) _ (v227210 (w779923 D _) s fun i _ => h1 i) a).elim
        (fun a => (h3 i).elim fun x q => q.2 (a x q.1)) ih
  have e1 : ∀ i, ∀ x ∈ D.v460018 V y₁, ∏ i, H i x ≠ 0 → G i x * ∏ l ∈ Finset.univ.erase i, H l x =
      v276258 D g (w * k) (f i) x * ∏ i, H i x := fun i x q a => by
    rw [(h5 i x q (Finset.prod_ne_zero_iff.1 a i (Finset.mem_univ _))).1, mul_assoc,
      Finset.mul_prod_erase _ (fun l => H l x) (Finset.mem_univ i)]
  obtain ⟨a, a0, ha⟩ := last k _ (fun i x => G i x * ∏ l ∈ Finset.univ.erase i, H l x) _ hH
    (by_contra fun s => H0 _ fun x q => by_contra fun e => s ⟨x, q, e⟩) fun i => ⟨mul (w779923 D _) (h2 i)
      (v227210 (w779923 D _) _ fun l _ => h1 l) (by rw [add_right_comm, Finset.add_sum_erase _ j (Finset.mem_univ i)]), P i, h4 i,
      fun x q t s => by
        beta_reduce
        rw [e1 i x q s, ← mul_assoc, mul_div_cancel_right₀ _ s]
        exact (h5 i x q (Finset.prod_ne_zero_iff.1 s i (Finset.mem_univ _))).2 t⟩
  have e2 := (ir _ _ (w964983.P.w473002 Finset.univ fun i => (w902096 D).smul_mem (w086941 i).1 (a i)).1 hH.1.1 fun x q =>
    (eq_or_ne (∏ i, H i x) 0).elim (mul_eq_zero_of_right _) fun s => (Finset.sum_mul _ _ _).trans
      ((Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).trans (congrArg _ (e1 i x q s).symm)).trans (ha x q))).resolve_right (H0 _)
  refine ⟨a, a0, fun x q => ?_⟩
  have u := w425014.1.1
  have w087246 := ((cn D).2.1 g w425014).1.2 x q.1
  have w694113 : g *ᵥ g⁻¹ *ᵥ x = x := by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  have := e2 (g⁻¹ *ᵥ x) ⟨w087246, by
    rw [mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u) (show g *ᵥ (g⁻¹ *ᵥ x - y₁) = g *ᵥ (x - y) by
      rw [fx _ q.2, mulVec_sub, w694113, ← w916073])]
    exact q.2⟩
  simp only [Pi.smul_apply, smul_eq_mul, v276258, w694113, mul_div_assoc', ← Finset.sum_div] at this
  exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ (w692588 cn w425014 w087246).1)

end w581521.w209888.w771673

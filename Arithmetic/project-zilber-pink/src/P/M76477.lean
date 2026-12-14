import P.M65708
import P.M81660
import P.M40387
import P.M41786
import P.M95035
import P.M42312

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w926680.w682902
open Matrix MvPolynomial Filter Topology w581521.w964983.P w581521.L
open w581521.w624951 (w123946)
open w581521.w624951.P (w556295)
open w581521.v783488 (w122178)
open w581521.v783488.w851393 (w206181)
open w810138.F (w340002 v343061)
open W (v699051 v200799 w241030 v413262 w381933)
variable {D : w063846} {M k k' : ℕ} {f f' : w295602 D.n ℝ → ℂ}

theorem w441847 (p : 0 < M) (d : 3 ∣ M) : w816164 D (D.w499190 M) ((D.w499190 M).relIndex (D.w499190 3)) := by
  have : NeZero M := ⟨p.ne'⟩
  let ψ : w427199 D.n ℤ →+* w427199 D.n (ZMod M) := (Int.castRingHom (ZMod M)).mapMatrix
  have : Finite (w427199 D.n (ZMod M)) := inferInstanceAs (Finite (Fin D.n → Fin D.n → ZMod M))
  have le : ((Units.map ψ.toMonoidHom).comp (D.w499190 3).subtype).ker ≤ (D.w499190 M).subgroupOf (D.w499190 3) := fun γ h => by
    have z : ψ (γ.1.1 - 1) = 0 := by rw [map_sub, map_one, sub_eq_zero]; exact congrArg Units.val h
    exact Subgroup.subset_closure ⟨w206181 γ.2, fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 (congrFun₂ z i j)⟩
  exact ⟨Subgroup.closure_mono fun γ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩,
    Nat.pos_of_ne_zero (Subgroup.finiteIndex_of_le le).index_ne_zero, le_rfl⟩
theorem w186267 (h : D.w387038 M k f) (h' : D.w387038 M k' f') : D.w387038 M (k + k') fun y => f y * f' y :=
  ⟨(w902096 D).mul_mem h.1 h'.1, fun γ m y hy => by
    beta_reduce
    rw [h.2 γ m y hy, h'.2 γ m y hy, pow_add, mul_mul_mul_comm]⟩
theorem w673240 (h : D.w387038 M k f) (h' : D.w387038 M k f') : D.w387038 M k fun y => f y - f' y :=
  ⟨(w902096 D).sub_mem h.1 h'.1, fun γ m y hy => by
    beta_reduce
    rw [h.2 γ m y hy, h'.2 γ m y hy, mul_sub]⟩
theorem w638585 (h : D.w387038 M k f) (a : ℕ) : D.w387038 M (k * a) fun y => f y ^ a :=
  ⟨(w902096 D).pow_mem h.1 a, fun γ m y hy => by
    beta_reduce
    rw [h.2 γ m y hy, mul_pow, pow_mul]⟩
theorem w485950 {r : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ} (s : Span D D.X (D.w387038 M k) z) :
    D.w387038 M k f ↔ ∃ f' ∈ Submodule.span ℂ (Set.range fun i y => z y i), Set.EqOn f f' D.X := by
  refine ⟨fun h => ?_, fun ⟨f', m, e⟩ => ?_⟩
  · obtain ⟨b, hb⟩ := s.2 f h
    exact ⟨_, (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨b, rfl⟩, fun y hy => (hb y hy).trans (Finset.sum_apply y _ fun i => b i • fun y => z y i).symm⟩
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
  refine ⟨w887782 (sum_mem (S := w902096 D) fun i _ => (w902096 D).smul_mem (s.1 i).1 (b i)) e, fun γ m y hy => ?_⟩
  rw [e hy, e (w893910 (w206181 m) hy), Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (congrArg (b i * ·) ((s.1 i).2 γ m y hy)).trans (mul_left_comm _ _ _)
theorem w059456 : F.w406020 := w377192 w764984 w926741
theorem w034392 : D.X ⊆ closure {x | D.w296332 x} := fun x hx =>
  closure_mono (fun _ => And.right) ((w059456 D).2.2 ⊤ x ⟨hx, fun _ _ _ _ => trivial, w889875⟩)
theorem v840495 {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {x : w295602 D.n ℝ} {i : κ} (n : θ x i ≠ 0) {Q : MvPolynomial κ ℂ}
    (q : Q.IsHomogeneous k) : eval (θ x) Q = θ x i ^ k * eval (v343061 θ i x) Q :=
  (congrArg (eval · Q) (show θ x = θ x i • v343061 θ i x from _root_.funext fun _ => (mul_div_cancel₀ _ n).symm)).trans (w406886.w145791 q _ _)

theorem w025625 (w244205 : w558388) (c : w122178 D) (b : w524132 D) {w r Δ g e : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ} (E : v200799 D M w z Δ) (w488112 : ∀ y ∈ D.X, z y ≠ 0)
    {A : Set _} {B : ℝ} (w302158 : w241030 D M (2 * w) A) (hA : ∀ y ∈ A, D.sd y = 0 ∧ v413262 B (z y)) {κ ι : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ}
    (wt : v568754.w654877 D M θ k) (al : ∀ x, D.w296332 x → ∃ i, θ x i ≠ 0 ∧ ∀ j, w123946 (v343061 θ i x j)) {G : ι → w295602 D.n ℝ → ℂ} (g1 : ∀ J, D.w387038 M g (G J))
    (g2 : ∀ y ∈ D.X, ∃ J, G J y ≠ 0) (w731638 : ∀ x, D.w296332 x → ∀ I J, w123946 (G I x / G J x)) (w574703 : w + g = k * e) :
    ∃ P : Fin r → MvPolynomial κ ℂ, (∀ i, (P i).IsHomogeneous e ∧ ∀ μ, IsAlgebraic ℚ ((P i).coeff μ)) ∧
      (∃ y ∈ D.X, ∃ i, eval (θ y) (P i) ≠ 0) ∧ ∀ y ∈ D.X, ∃ s : ℂ, (fun i => eval (θ y) (P i)) = s • z y := by
  choose P p1 p2 using fun i J => (wt.2 e _).1 (w574703 ▸ w186267 (E.w357546 i) (g1 J))
  obtain ⟨x₀, x0⟩ := closure_nonempty_iff.1 ⟨_, w034392 (w350410 (D := D))⟩
  obtain ⟨i₀, n1⟩ := Function.ne_iff.1 (w488112 x₀ x0.1)
  obtain ⟨J₀, w570428⟩ := g2 x₀ x0.1
  obtain ⟨c₀, w074350, w809400⟩ := al x₀ x0
  obtain ⟨l, Λ, l1, w079641, w166225⟩ := w624951.P.proj κ (right_ne_zero_of_mul (((p2 i₀ J₀ x₀ x0.1).trans (v840495 w074350 (p1 i₀ J₀))).symm.trans_ne
    (mul_ne_zero n1 w570428)))
  have w087246 := fun i J => (w166225 (P i J)).1 e (p1 i J)
  have key : ∀ x, D.w296332 x → ∀ i I j J α β, w123946 α → w123946 β → z x i * G I x * α = z x j * G J x * β →
      eval (θ x) (map w340002.subtype (Λ (P i I))) * α = eval (θ x) (map w340002.subtype (Λ (P j J))) * β := fun x h i I j J α β a a' u => by
    obtain ⟨t, t1, t2⟩ := al x h
    rw [p2 i I x h.1, p2 j J x h.1, v840495 t1 (p1 i I), v840495 t1 (p1 j J), mul_assoc, mul_assoc] at u
    rw [v840495 t1 (w087246 i I), v840495 t1 (w087246 j J), mul_assoc, mul_assoc, (w166225 _).2 _ t2, (w166225 _).2 _ t2, ← w079641 _ _ a, ← w079641 _ _ a',
      mul_left_cancel₀ (pow_ne_zero _ t1) u]
  have w888237 : eval (θ x₀) (map w340002.subtype (Λ (P i₀ J₀))) ≠ 0 := by
    rw [v840495 w074350 (w087246 _ _), (w166225 _).2 _ w809400, l1, mul_one]; exact pow_ne_zero _ w074350
  have w105579 : ∀ i μ, IsAlgebraic ℚ ((map w340002.subtype (Λ (P i J₀))).coeff μ) := fun i μ => by
    rw [coeff_map]; exact w556295.1 (Subtype.prop _)
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin r → ι → MvPolynomial κ ℂ, ∀ i J, map w340002.subtype (Λ (P i J)) = Q i J := ⟨_, fun _ _ => rfl⟩
  simp only [hQ] at w087246 w105579 key w888237
  have w733864 : ∀ i J, D.w387038 M (w + g) fun y => eval (θ y) (Q i J) := fun i J => w574703 ▸ (wt.2 e _).2 ⟨_, w087246 i J, fun _ _ => rfl⟩
  have : Nonempty ι := ⟨J₀⟩
  choose! τ hτ using g2
  have con : ∀ i I J, Set.EqOn (fun x => eval (θ x) (Q i I) * G J x) (fun x => eval (θ x) (Q i J) * G I x) D.X := fun i I J =>
    Set.EqOn.of_subset_closure (s := {x | D.w296332 x}) (fun x h => by
      have := key x h i I i J _ _ (w731638 x h J (τ x)) (w731638 x h I (τ x)) (by ring)
      rwa [mul_div_assoc', mul_div_assoc', div_left_inj' (hτ x h.1)] at this) (w054161 c (w186267 (w733864 i I) (g1 J)).1.1)
      (w054161 c (w186267 (w733864 i J) (g1 I)).1.1) (fun _ q => q.1) w034392
  obtain ⟨u, hu⟩ : ∃ u : Fin r → w295602 D.n ℝ → ℂ, ∀ i J, ∀ y ∈ D.X, eval (θ y) (Q i J) = u i y * G J y :=
    ⟨fun i y => eval (θ y) (Q i (τ y)) / G (τ y) y, fun i J y hy => by
      rw [div_mul_eq_mul_div, eq_div_iff (hτ y hy)]; exact con i J (τ y) hy⟩
  have w338389 : ∀ i, D.w387038 M w (u i) := fun i => w484330.1 (w244205 D _ _ w g _ _ _ E.pos.1 b (w441847 E.pos.2.1 E.pos.2.2.1) (w484330.2 (w733864 i J₀))
    (w484330.2 (g1 J₀)) ⟨x₀, x0.1, w570428⟩ ((w733708 c).2 fun v w573381 => by
      have n := hτ _ (c.bij.1 v w573381).1
      have a := w899827 c (g1 (τ (c.pt v))).1.1 v w573381
      exact (((w899827 c (w733864 i (τ (c.pt v))).1.1 v w573381).div a n).congr (((a.continuousAt.eventually_ne n).and
        (c.op.1.eventually_mem w573381)).mono fun v' m => (div_eq_iff m.1).2
          (hu i _ _ (c.bij.1 v' m.2).1))).differentiableAt.differentiableWithinAt) (hu i J₀))
  refine ⟨fun i => Q i J₀, fun i => ⟨w087246 i J₀, w105579 i⟩, ⟨x₀, x0.1, i₀, w888237⟩, fun y hy => ?_⟩
  obtain ⟨j, n⟩ := Function.ne_iff.1 (w488112 y hy)
  refine ⟨u j y * G J₀ y / z y j, _root_.funext fun i => ?_⟩
  have par := w302158.2 _ (two_mul w).ge _ (w673240 (w186267 (w338389 i) (E.w357546 j)) (w186267 (w338389 j) (E.w357546 i))) (fun x m => by
    obtain ⟨a1, -, s, s0, a2⟩ := hA x m
    have hx := w302158.1 m
    have := key x (((w059456 D).2.1 x hx).2 a1) i (τ x) j (τ x) _ _ ((a2 j).1.isAlgebraic.extendScalars Int.cast_injective)
      ((a2 i).1.isAlgebraic.extendScalars Int.cast_injective) (by ring)
    rw [hu _ _ x hx, hu _ _ x hx] at this
    exact mul_left_cancel₀ (mul_ne_zero (hτ x hx) s0) (by linear_combination this)) y hy
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, hu _ _ y hy]
  linear_combination G J₀ y * par

theorem w846178 (a2 : w810138.F.w410957) (w858088 : F.w600746) (w130284 : v783488.w832119) (wo : v783488.w580855) (w732350 : w234091.w563233) (pc : w234091.w516496) (hk : w234091.w678707) (w244205 : w558388) (S : w911996) : w486546 S :=
  fun D M w r z Δ A B b E sp w302158 hA => by
  generalize S.C D = C
  obtain ⟨-, p, d, w579066, -⟩ := E.pos
  obtain ⟨c, -⟩ := w130284 D
  have w924829 := w442372 w764984 w926741 w172982 w337615
  have wz := w234091.Ab.w649753 w764984 w926741 w924829
  have bs := (C.base M p d).1
  obtain ⟨k, wt⟩ := bs.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero wt.1.ne'
  obtain ⟨a, a0, ha⟩ := w624951.P.w619114 c a2 w229411 w924829 w059456 w858088 wo wz w732350 pc hk p d wt
  obtain ⟨⟨β, hβ⟩, -⟩ := w632733.w377580.w159904 w764984 w926741 w130284 D
  have al : ∀ x, D.w296332 x → ∃ i, C.θ M x i ≠ 0 ∧ ∀ j, w123946 (v343061 (C.θ M) i x j) := fun x h => (Function.ne_iff.1 (bs.model.ne x h.1)).imp
    fun i n => ⟨n, w624951.P.w224887 a2 w059456 w858088 pc hk p d h ((w229411 D 1).2 1 (w206181 (D.w499190 1).one_mem)) i⟩
  have w357546 : ∀ i, D.w387038 M (k + 1) fun y => C.θ M y i := fun i =>
    mul_one (k + 1) ▸ (wt.2 1 _).2 ⟨X i, isHomogeneous_X ℂ i, fun y _ => (eval_X i).symm⟩
  refine ⟨w579066, fun f => w485950 sp, w * (1 + k * (c.N + 1)), w025625 w244205 c b E (fun y hy n => ?_) w302158 hA wt al
    (G := fun (J : Fin (c.N + 1) → _) y => w234091.v778588 c (fun i x => C.θ M x (J i)) y ^ (k * w))
    (fun J => w638585 (wo D c M _ (fun i x => C.θ M x (J i)) fun i => w357546 _) _) (fun y hy => ?_) (fun x h I J => ?_) (by ring)⟩
  · obtain ⟨J, w513829⟩ := E.w729444 β hβ y hy
    exact w513829 (det_eq_zero_of_column_eq_zero 0 fun j => congrFun n (J j))
  · have : ∃ J : Fin (c.N + 1) → _, w234091.v778588 c (fun i x => C.θ M x (J i)) y ≠ 0 := by
      first | exact (wz D M _ _ _ p d bs c y hy).2 | exact (wz D M _ _ _ bs c y hy).2 | exact (wz D M _ _ _ p bs c y hy).2
    exact this.imp fun J n => pow_ne_zero _ n
  obtain ⟨i, n, t⟩ := al x h
  obtain ⟨Q, w087246, w105579, w358612⟩ := ha I
  obtain ⟨Q', r1, r2, w080042⟩ := ha J
  have ev : ∀ Q : MvPolynomial _ ℂ, (∀ ν, w123946 (Q.coeff ν)) → eval (v343061 (C.θ M) i x) Q ∈ w340002 := fun Q h => by
    rw [eval_eq]
    exact sum_mem fun ν _ => mul_mem (w556295.2 (h ν)) (prod_mem fun j _ => pow_mem (w556295.2 (t j)) _)
  rw [← div_pow]
  refine (IsAlgebraic.of_pow wt.1 ?_).pow _
  rw [div_pow, w358612 x h.1, w080042 x h.1, mul_div_mul_left _ _ a0, v840495 n w087246, v840495 n r1, mul_div_mul_left _ _ (pow_ne_zero _ n)]
  exact w556295.1 (div_mem (ev Q w105579) (ev Q' r2))

end w581521.w926680.w682902

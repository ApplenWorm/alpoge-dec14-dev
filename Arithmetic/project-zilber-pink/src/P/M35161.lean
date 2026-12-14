import P.M82571
import P.M67588
import P.M06449
import P.M08156
import P.M70898
import P.M74890

set_option autoImplicit false
noncomputable section
namespace w399838.w424436.w284653
open w581521 Matrix Finset w060607 K K.P Module IntermediateField
open w581521.Lie (w296332)
open w581521.Top (w559729)
open w581521.LT.M (w032377)

section
variable {s : K.Sc} {i j : ℕ} {x y : ℂ}
theorem up (h : w123946 (s.v836415 i) x) (l : i ≤ j := by omega) : w123946 (s.v836415 j) x := w758391 h (s.up l)
theorem v665522 (h : w123946 (s.v836415 j) x) (h' : w123946 (s.v836415 j) y) : w123946 (s.v836415 (j + 1)) (x * y) := w758391 (w722621 h h' (v224196 (s.w774495 j))) (s.v512875 j 4)
theorem v132842 (h : w123946 (s.v836415 j) x) (h' : w123946 (s.v836415 j) y) : w123946 (s.v836415 (j + 1)) (x + y) := w758391 (w467931 h h' (v224196 (s.w774495 j))) (s.v512875 j 4)
theorem w942729 {ι : Type} {t : Finset ι} {f : ι → ℂ} (c : #t ≤ s.v836415 j) (h : ∀ a ∈ t, w123946 (s.v836415 j) (f a)) : w123946 (s.v836415 (j + 1)) (∑ a ∈ t, f a) :=
  w758391 (w430289 c h) (s.v512875 j 4)
theorem w476996 {c : ℤ} (h : |c| ≤ s.v836415 j) : w123946 (s.v836415 j) (c : ℂ) := w511838 h (v224196 (s.w774495 j))
theorem o153732 {c : ℕ} (h : c ≤ s.v836415 j) : w123946 (s.v836415 j) (c : ℂ) := Int.cast_natCast (R := ℂ) c ▸ w476996 (by simpa using h)
theorem w802905 : w123946 (s.v836415 j) (1 : ℂ) := Nat.cast_one (R := ℂ) ▸ o153732 (v224196 (s.w774495 j))
theorem w012489 : w123946 (s.v836415 j) (0 : ℂ) := w031921 (v224196 (s.w774495 j))
theorem w582664 (h : w123946 (s.v836415 j) x) (h' : w123946 (s.v836415 j) y) : w123946 (s.v836415 (j + 2)) (x - y) := by
  simpa [sub_eq_add_neg] using v132842 (up h) (v665522 (w476996 (c := -1) (by simpa using v224196 (s.w774495 j) (k := 1))) h')
theorem v512875 {R : ℕ} (h : w123946 R x) : w123946 R (star x) := w174985 (starRingEnd ℂ) h
theorem w877684 {n : ℕ} (h : w123946 (s.v836415 j) x) (c : n ≤ s.v836415 j) : w123946 (s.v836415 (j + 1)) (x ^ n) := by
  simpa using w758391 (w924825 (s := range n) (f := fun _ => x) ((card_range n).trans_le c) fun _ _ => h) (s.v512875 j 4)
end
variable {F G : Sc} {R : ℕ} {E : w559729}
theorem fin (h : w961495 F G) (b : w524132 R) (j : ℕ) (l : j ≤ 99 := by omega) : (w601798 h.1 b).v836415 j ≤ G R := ((w601798 h.1 b).up l).trans (h.2 R)
theorem v799560 (g : w265480 F) (R : ℕ) : A 1 R ≤ F R := w349825 g (j := 1) (n := 1) (by omega) R
theorem v785579.up {R' : ℕ} (h : v785579 R E) (l : R ≤ R') : v785579 R' E := h.trans (adjoin.mono _ _ _ fun _ a => ⟨a.1, w758391 a.2 l⟩)

theorem gen (b : w524132 R) (h : v785579 R E) : ∃ ζ, w123946 (A 1 R) ζ ∧ IsIntegral ℤ ζ ∧ adjoin ℚ {ζ} = E ∧ FiniteDimensional ℚ E ∧
    finrank ℚ E ≤ A 1 R := by
  obtain ⟨-, -, ζ, w617143, w020316, w209388, -, w574720⟩ := w669762.w072276 w891315.w085240 R {z ∈ E | w123946 R z} b fun _ => And.right
  rw [show adjoin ℚ {z ∈ E | w123946 R z} = E from le_antisymm (adjoin_le_iff.2 fun _ => And.left) h] at w209388 w574720
  have : FiniteDimensional ℚ E := w209388 ▸ adjoin.finiteDimensional w020316.tower_top
  have := NumberField.of_module_finite ℚ E
  exact ⟨ζ, w617143, w020316, w209388, inferInstance, w574720.1⟩
theorem w627920 [FiniteDimensional ℚ E] (β : Basis (Fin (finrank ℚ E)) ℚ E) : ∃ K : w032377 E, K.d = finrank ℚ E ∧ ∀ k, ∃ j, K.a k = β j := by
  choose s hs using fun φ : E →ₐ[ℚ] ℂ =>
    (w810138.F.w094303 E.toSubfield (finBasis ℚ E).equivFun.injective.countable).1 φ.toRingHom
  replace hs : ∀ φ (x : E), s φ x = φ x := hs
  let o := Fintype.equivFinOfCardEq (AlgHom.card ℚ E ℂ)
  have tr : ∀ x : E, ∑ t, s (o.symm t) x = (Algebra.trace ℚ E x : ℚ) := fun x => by
    simp only [hs]
    exact (o.symm.sum_comp fun φ => φ x).trans (trace_eq_sum_embeddings ℂ).symm
  refine ⟨⟨_, fun t => s (o.symm t), fun k => β k, fun k => β.traceDual k, fun k => ⟨(β k).2, (β.traceDual k).2⟩, fun σ =>
    ⟨o (σ.toRingHom.toRatAlgHom.comp E.val), fun x m => ?_⟩, fun x m => ⟨_, tr ⟨x, m⟩⟩, fun k l => ?_⟩, rfl, fun k => ⟨k, rfl⟩⟩
  · rw [o.symm_apply_apply]; exact (hs (σ.toRingHom.toRatAlgHom.comp E.val) ⟨x, m⟩).symm
  · simp only [← map_mul]
    refine (tr (β.traceDual k * β l)).trans ?_
    rw [β.trace_traceDual_mul]
    simp [apply_ite, eq_comm]
theorem w615588 {X : ℕ} (K : w032377 E) (d : K.d ≤ X) (a : w734571 X K.a) (b : w734571 X K.b) (re : ∀ t, ∀ x ∈ E, (K.s t x).im = 0) (ε : Fin K.d → ℝ)
    (e : ∀ t, |ε t| = 1) : ∃ q : Fin K.d → ℤ, (∀ k, |q k| ≤ (w857491 (w857491 X) : ℕ)) ∧ ∀ t, 0 < ε t * (K.s t (∑ k, q k * K.a k)).re := by
  obtain ⟨c, h⟩ := K.w326403 re ε
  have w962180 : ∀ t z, w123946 X z → ‖K.s t z‖ ≤ X + 1 := fun t z u => (w891315.w085240 X _ (w174985 (K.s t).toRingHom u)).1
  have dX : (K.d : ℝ) ≤ X := Nat.cast_le.2 d
  have w214124 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have sl : ∀ f : Fin K.d → ℝ, (∀ k, f k ≤ X + 1) → ∑ k, f k ≤ X * (X + 1) := fun f u =>
    (sum_le_card_nsmul _ _ _ fun k _ => u k).trans (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; gcongr)
  have w246440 : ∀ k, |c k| ≤ X * (X + 1) := fun k => by
    have : (c k : ℂ) = ∑ t, K.s t (K.b k) * ε t := by
      simp only [← h, mul_sum, mul_left_comm _ (c _ : ℂ)]
      rw [sum_comm]
      simp [← mul_sum, K.du]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, this]
    exact (norm_sum_le _ _).trans (sl _ fun t => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, e, mul_one]; exact w962180 t _ (b k))
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = X * (X + 1) + 1 := ⟨_, rfl⟩
  have w314287 : 0 < N := by rw [hN]; positivity
  refine ⟨fun k => round (N * c k), fun k => ?_, fun t => ?_⟩
  · have u : N ≤ w857491 X := le_trans (by rw [hN]; push_cast; nlinarith) (Nat.cast_le.2 (v032406 X))
    have v : ((w857491 X : ℝ) + 2) * (w857491 X + 2) ≤ w857491 (w857491 X) := by exact_mod_cast v032406 (w857491 X)
    have w := abs_sub_abs_le_abs_sub (round (N * c k) : ℝ) (N * c k)
    rw [abs_sub_comm, abs_mul, abs_of_pos w314287] at w
    have := abs_sub_round (N * c k)
    have := mul_le_mul u ((w246440 k).trans (by linarith : _ ≤ (w857491 X : ℝ))) (abs_nonneg _) (by positivity)
    refine (Int.cast_le (R := ℝ)).1 ?_
    push_cast
    nlinarith
  · have u : (K.s t (∑ k, (round (N * c k) : ℤ) * K.a k)).re = N * ε t - ∑ k, (N * c k - round (N * c k)) * (K.s t (K.a k)).re := by
      have := congrArg Complex.re (h t)
      simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.ofReal_re] at this
      simp [← this, mul_sum, sub_mul, mul_assoc]
    have v : |∑ k, (N * c k - round (N * c k)) * (K.s t (K.a k)).re| ≤ X * (X + 1) := (abs_sum_le_sum_abs _ _).trans (sl _ fun k => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))).trans
        ((Complex.abs_re_le_norm _).trans (w962180 t _ (a k))))
    rw [u]
    obtain ⟨v1, v2⟩ := abs_le.1 v
    rcases eq_or_eq_neg_of_abs_eq (e t) with q | q <;> rw [q] <;> linarith

section
variable (g : w265480 F) (lin : w013658 F) (b : w524132 R) {j : ℕ} (h : v785579 ((w601798 g b).v836415 j) E)
include lin h
theorem w537204 : ∃ K : w032377 E, K.d ≤ (w601798 g b).v836415 (j + 3) ∧ w734571 ((w601798 g b).v836415 (j + 3)) K.a ∧ w734571 ((w601798 g b).v836415 (j + 3)) K.b := by
  classical
  obtain ⟨ζ, w617143, w020316, rfl, _, w574720⟩ := gen ((w601798 g b).w774495 j) h
  have l : A 1 ((w601798 g b).v836415 j) ≤ (w601798 g b).v836415 (j + 1) := (v799560 g _).trans ((w601798 g b).v639272 j).ge
  let p := adjoin.powerBasis (K := ℚ) w020316.tower_top
  obtain ⟨K, d, a⟩ := w627920 (p.basis.reindex (finCongr p.finrank.symm))
  replace d := d.le.trans (w574720.trans l)
  replace a : w734571 ((w601798 g b).v836415 (j + 2)) K.a := fun k => by
    obtain ⟨i, e⟩ := a k
    rw [e, Basis.reindex_apply, p.basis_eq_pow]
    exact (congrArg _ (IntermediateField.coe_pow _ _ _)).mpr (w877684 (w758391 w617143 l) (i.2.le.trans (w574720.trans l)))
  refine ⟨K, d.trans (w601798 g b).up, fun k => up (a k), fun k => ?_⟩
  obtain ⟨y, w223984, y2, -⟩ := ((lin _ _ _ (of fun l t => K.s t (K.a l)) (fun l => if l = k then 1 else 0) ⊤ ((w601798 g b).w774495 (j + 2))
    ((Fintype.card_fin _).trans_le (d.trans (w601798 g b).up)) (fun l t => w174985 (K.s t).toRingHom (a l))
    fun l => by dsimp only; split_ifs; exacts [w802905, w012489]).1 fun _ => ⟨trivial, fun _ => trivial⟩).2 (fun t => K.s t (K.b k))
    (funext fun l => K.symm.du l k)
  have e : ∑ l, (∑ u, K.s u (K.a l) * y u) * K.s k (K.b l) = y k := K.symm.v957874 y k
  replace w223984 : ∀ l, ∑ u, K.s u (K.a l) * y u = if l = k then 1 else 0 := congrFun w223984
  simp only [w223984, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at e
  exact ((w601798 g b).v639272 (j + 2)).symm ▸ w661304 (K.s k).toRingHom (e.symm ▸ y2 k :)
theorem w524161 (K : w032377 E) (w : Fin K.d → ℝ) (re : ∀ t, ∀ x ∈ E, (K.s t x).im = 0) (n : ∀ t, w t ≠ 0) :
    ∃ x ∈ E, w123946 ((w601798 g b).v836415 (j + 6)) x ∧ ∀ t, 0 < w t * (K.s t x).re := by
  obtain ⟨K', d, a, a'⟩ := w537204 g lin b h
  choose c hc using fun t => K.w511153 (K'.s t)
  obtain ⟨q, w087246, w105579⟩ := w615588 K' d a a' (fun t x m => hc t x m ▸ re _ x m) (fun t => w (c t) / |w (c t)|) fun t => by
    rw [abs_div, abs_abs, div_self (abs_ne_zero.2 (n _))]
  have m : ∑ k, q k * K'.a k ∈ E := sum_mem fun k _ => mul_mem (intCast_mem E _) (K'.mem k).1
  refine ⟨_, m, w942729 (by simpa using d.trans (w601798 g b).up) fun k _ => v665522 (w476996 ((w087246 k).trans (Int.ofNat_le.2 ((w601798 g b).v512875 _ 2))))
    (up (a k)), fun t => ?_⟩
  obtain ⟨u, e⟩ := K'.w511153 (K.s t)
  obtain rfl : t = c u := w032377.w145165 fun x v => (e x v).trans (hc u x v)
  have := w105579 u
  rwa [hc u _ m, div_mul_eq_mul_div, div_pos_iff_of_pos_right (abs_pos.2 (n _))] at this
variable (cm : w296332 E)
include cm
theorem w072722 (E' : w559729) (e : ∀ x, x ∈ E' ↔ x ∈ E ∧ star x = x) : v785579 ((w601798 g b).v836415 (j + 4)) E' := fun x m => by
  obtain ⟨K, -, a, -⟩ := w537204 g lin b h
  obtain ⟨q, -, u⟩ := K.exp ((e x).1 m).1
  have : x = ∑ k, (q k / 2 : ℚ) * (K.a k + star (K.a k)) := by
    have v := congrArg star u
    rw [((e x).1 m).2] at v
    simp only [star_sum, star_mul', star_ratCast] at v
    simp only [Rat.cast_div, Rat.cast_ofNat, div_mul_eq_mul_div, ← sum_div, mul_add, sum_add_distrib, u, v]
    ring
  rw [this]
  exact sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem _ _) (subset_adjoin _ _ ⟨(e _).2 ⟨add_mem (K.mem k).1
    (LT.A.w110118 cm (K.mem k).1), by rw [star_add, star_star, add_comm]⟩, v132842 (a k) (v512875 (a k))⟩)
theorem w031609 : ∃ θ ∈ E, w123946 ((w601798 g b).v836415 (j + 7)) θ ∧ IsIntegral ℤ θ ∧ star θ = θ ∧ (∀ σ ρ : w509195, σ θ = ρ θ → LT.A.v921748 E σ ρ) ∧
    ∃ T : Finset w509195, #T ≤ (w601798 g b).v836415 (j + 7) ∧ (∀ ρ : w509195, ∃ σ ∈ T, σ θ = ρ θ) ∧ ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ := by
  classical
  have := cm.1
  obtain ⟨E', -, e⟩ := LT.M.w330254 E
  have h' := w072722 g lin b h cm E' e
  obtain ⟨K, d, -⟩ := w537204 g lin b h'
  obtain ⟨θ, w617143, w020316, w209388, -⟩ := gen ((w601798 g b).w774495 _) h'
  have m : θ ∈ E' := w209388 ▸ mem_adjoin_simple_self ℚ θ
  have k : ∀ σ ρ : w509195, σ θ = ρ θ → ∀ x ∈ E', σ x = ρ x := fun σ ρ u => (w209388.ge.trans (adjoin_simple_le_iff.2 u) :
    E' ≤ (σ.toRingHom.eqLocusField ρ.toRingHom).toIntermediateField fun q => (map_ratCast σ q).trans (map_ratCast ρ q).symm)
  refine ⟨θ, ((e θ).1 m).1, up (w758391 w617143 ((v799560 g _).trans ((w601798 g b).v639272 _).ge)), w020316, ((e θ).1 m).2,
    fun σ ρ u x v w => k σ ρ u x ((e x).2 ⟨v, w⟩), univ.image K.s, card_image_le.trans (by simpa using d),
    fun ρ => (K.w511153 ρ).elim fun t u => ⟨_, mem_image_of_mem _ (mem_univ t), (u θ m).symm⟩, fun σ u ρ v w => ?_⟩
  obtain ⟨⟨t, -, rfl⟩, t', -, rfl⟩ := And.intro (mem_image.1 u) (mem_image.1 v)
  exact congrArg _ (w032377.w145165 (k _ _ w))
theorem v418731 : ∃ α ∈ E, w123946 ((w601798 g b).v836415 (j + 9)) α ∧ star α = -α ∧ ∀ σ τ : w509195, σ α = τ α → ∀ x ∈ E, σ x = τ x := by
  classical
  obtain ⟨K, d, a, -⟩ := w537204 g lin b h
  obtain ⟨θ, w507880, w742904, -, w321930, w823182, -⟩ := w031609 g lin b h cm
  have w942729 := fun x => LT.A.w110118 cm (a := x)
  obtain ⟨δ, d0, d1, d2, d3⟩ : ∃ δ ≠ 0, δ ∈ E ∧ star δ = -δ ∧ w123946 ((w601798 g b).v836415 (j + 5)) δ := by
    obtain ⟨x, m, n⟩ := cm.2.1
    obtain ⟨q, -, rfl⟩ := K.exp m
    obtain ⟨k, u⟩ := not_forall.1 fun u : ∀ k, K.a k - star (K.a k) = 0 => n (Complex.conj_eq_iff_im.1 (show star _ = _ by
      simp only [star_sum, star_mul', star_ratCast, ← sub_eq_zero.1 (u _)]))
    exact ⟨_, u, sub_mem (K.mem k).1 (w942729 _ (K.mem k).1), by simp, w582664 (a k) (v512875 (a k))⟩
  obtain ⟨_, u, v⟩ := exists_mem_notMem_of_card_lt_card (t := (range (K.d * K.d + 1)).image (Nat.cast : ℕ → ℂ))
    (s := univ.image fun p : Fin K.d × Fin K.d => (K.s p.1 δ * K.s p.1 θ - K.s p.2 δ * K.s p.2 θ) / (K.s p.2 δ - K.s p.1 δ))
    (card_image_le.trans_lt (by simp [card_image_of_injective _ Nat.cast_injective]))
  obtain ⟨N, n, rfl⟩ := mem_image.1 u
  refine ⟨δ * (θ + N), mul_mem d1 (add_mem w507880 (_root_.natCast_mem E N)), v665522 (up d3) (v132842 w742904 (o153732 ((Nat.lt_succ_iff.1 (mem_range.1 n)).trans
    ((v904578 d d).trans (((w601798 g b).v512875 _ 1).trans (w601798 g b).up))))), by simp [d2, w321930], fun σ τ e x m => ?_⟩
  simp only [map_mul, map_add, map_natCast] at e
  have e1 : τ δ = σ δ := by_contra fun z => by
    obtain ⟨⟨t, p⟩, t', p'⟩ := And.intro (K.w511153 σ) (K.w511153 τ)
    refine v (mem_image.2 ⟨(t, t'), mem_univ _, ?_⟩)
    rw [← p δ d1, ← p θ w507880, ← p' δ d1, ← p' θ w507880, div_eq_iff (sub_ne_zero.2 z)]
    linear_combination e
  have z := (map_ne_zero σ).2 d0
  have p := w823182 σ τ (add_right_cancel (mul_left_cancel₀ z (e1 ▸ e)))
  have p1 := p _ (add_mem m (w942729 x m)) (by rw [star_add, star_star, add_comm])
  have p2 := p _ (mul_mem d1 (sub_mem m (w942729 x m))) (by rw [star_mul', star_sub, star_star, d2]; ring)
  simp only [map_mul, map_add, map_sub, e1] at p1 p2
  linear_combination (p1 + mul_left_cancel₀ z p2) / 2
end

theorem w446546 (h : w961495 F G) (lin : w013658 F) : w705646 G := fun R E b u => by
  obtain ⟨-, -, -, -, f, d⟩ := gen b u
  replace u : v785579 ((w601798 h.1 b).v836415 0) E := u
  refine ⟨f, d.trans ((v799560 h.1 R).trans (fin h b 1)), (w537204 h.1 lin b u).imp fun K k => ⟨k.1.trans (fin h b _), fun i => w758391 (k.2.1 i) (fin h b _),
    fun i => w758391 (k.2.2 i) (fin h b _)⟩, fun K w p q => (w524161 h.1 lin b u K w p q).imp fun x k => ⟨k.1, w758391 k.2.1 (fin h b _), k.2.2⟩,
    fun cm => ⟨fun E' e => v785579.up (w072722 h.1 lin b u cm E' e) (fin h b _), (v418731 h.1 lin b u cm).imp fun x k => ⟨k.1, w758391 k.2.1 (fin h b _), k.2.2⟩,
      (w031609 h.1 lin b u cm).imp fun x ⟨w456038, w475049, w303567, w824431, w353047, T, w629055, w839076⟩ => ⟨w456038, w758391 w475049 (fin h b _), w303567, w824431, w353047, T, w629055.trans (fin h b _), w839076⟩⟩⟩

theorem w657628 : w061410 := fun R E K ι _ _ b u v => by
  let o := (Fintype.equivFin (ι × Fin K.d)).symm
  refine ⟨of fun p j => if p = (o j).1 then K.a (o j).2 else 0, of fun j p => if p = (o j).1 then K.b (o j).2 else 0,
    ⟨fun p j => ?_, fun j p => ?_, fun t u => Matrix.ext fun p q => (o.sum_comp fun j => K.s t (if p = j.1 then K.a j.2 else 0) *
      K.s u (if q = j.1 then K.b j.2 else 0)).trans ?_, Matrix.ext fun j l => ?_⟩, fun p j => ?_, fun j p => ?_⟩
  · rw [of_apply]; split_ifs; exacts [(K.mem _).1, zero_mem _]
  · rw [of_apply]; split_ifs; exacts [(K.mem _).2, zero_mem _]
  · by_cases d : q = p <;> simp [Fintype.sum_prod_type_right, apply_ite (K.s _), d, K.w141970] <;> split_ifs <;>
      simp_all [one_apply]
  · rw [one_apply, if_congr (o.apply_eq_iff_eq.symm.trans Prod.ext_iff) rfl rfl]
    by_cases d : (o l).1 = (o j).1 <;> simp [Matrix.sum_apply, mul_apply, apply_ite (K.s _), d, K.du, @eq_comm _ (o j).1 (o l).1]
  · rw [of_apply]; split_ifs; exacts [u _, w031921 (v224196 b)]
  · rw [of_apply]; split_ifs; exacts [v _, w031921 (v224196 b)]
end w399838.w424436.w284653

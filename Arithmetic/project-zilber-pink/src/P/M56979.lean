import P.M82925
import P.M83796
import P.M92253

set_option autoImplicit false

noncomputable section
namespace w581521.w243304.w269095
open Polynomial w581521.w397618 w581521.w397618.w534253 w581521.v132643 w581521.w964983.P
open w933418 (v159054 v083616 w277309)
open G (v549765 mk w541791 w408523 w795995)

variable {T : w534253} {D : w063846} (o : w057085 T D) (m : T.w558391) {F F' : T.X → ℂ} {j : ℕ} {y : w295602 D.n ℝ}

theorem w609506 {f : ℕ → w295602 D.n ℝ → ℂ} (h : ∀ i, f i ∈ D.w414667) (s : Finset ℕ) :
    ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, ∑ i ∈ s, ‖f i y‖ + 1 ≤ C * (1 + ‖y‖) ^ k := by
  choose C k b using fun i => (h i).2
  refine ⟨∑ i ∈ s, |C i| + 1, ∑ i ∈ s, k i, fun y hy => ?_⟩
  rw [add_mul, one_mul, Finset.sum_mul]
  exact add_le_add (Finset.sum_le_sum fun i hi => (b i y hy).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (w964983.P.v207317 y)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)) (by positivity) (abs_nonneg _))) (one_le_pow₀ (w964983.P.v207317 y))

theorem w781586 (x : T.X) : o.pr x ∈ D.X :=
  o.im.1.le ⟨x, rfl⟩

theorem v989340 (x : T.X) : ∃ s : ℂˣ, x = s • o.sec (o.pr x) :=
  (o.im.2 _ _).1 (o.sc _ (w781586 o x)).1

theorem w641678 (a : w954675 j F) (b : w954675 j F') (e : ∀ y ∈ D.X, F (o.sec y) = F' (o.sec y)) (x : T.X) : F x = F' x := by
  obtain ⟨s, k⟩ := v989340 o x
  rw [k, a, b, e _ (w781586 o x)]

theorem w361730 (a : w954675 j F) (g : T.G) : w954675 j fun x => F (g • x) := fun s x => by
  simp only [T.w067924]; exact a s _

theorem w862544 (g : T.G) : D.Hom D (o.mat g) :=
  ((o.inj.2 _).1 ⟨g, rfl⟩).elim fun _ h => h.2.1

theorem v008408 (a : w954675 j F) (g : T.G) (h : y ∈ D.X) : D.w825404 (v083616 (o.mat g)) y ^ (T.k * j) ≠ 0 ∧
    F (o.sec (v159054 (o.mat g) y)) = D.w825404 (v083616 (o.mat g)) y ^ (T.k * j) * F (g • o.sec y) := by
  obtain ⟨s, e, k⟩ := (o.sc y h).2 g
  rw [e, a, pow_mul, ← k]
  exact ⟨pow_ne_zero _ s.ne_zero, rfl⟩

theorem v663616 {γ : w473129 D.n} {g : T.G} (e : o.mat g = w277309 γ.1) : v083616 (o.mat g) = w964983.v930430 D γ ∧ ∀ y, v159054 (o.mat g) y = v089970 γ y :=
  e ▸ ⟨Matrix.ext fun _ _ => Rat.cast_intCast _, congrFun (v286093.w555126 γ)⟩

def w951878 (x : T.X) : (v549765 D)[X] →ₐ[ℂ] ℂ := aevalTower (G.ev ⟨_, w781586 o x⟩) (v989340 o x).choose.1
include m

theorem w745930 (s : ℂˣ) (h : y ∈ D.X) (P : (v549765 D)[X]) : w951878 o (s • o.sec y) P = P.eval₂ (G.ev ⟨y, h⟩ : v549765 D →+* ℂ) s.1 := by
  have e : o.pr (s • o.sec y) = y := ((o.im.2 _ _).2 ⟨s, rfl⟩).symm.trans (o.sc y h).1
  obtain ⟨I, n, -⟩ := m.w729444 (o.sec y)
  have k := congrArg (T.ev · (m.z (I 0))) ((v989340 o (s • o.sec y)).choose_spec.trans (congrArg (_ • o.sec ·) e))
  exact congrArg₂ (fun (a : D.X) b => P.eval₂ (G.ev a : v549765 D →+* ℂ) b) (Subtype.ext e) (mul_right_cancel₀
    (left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne n)) (by simpa only [m.w617143 (I 0) _ (o.sec y), pow_one] using k.symm))

theorem w516604 (a : v549765 D) : w954675 j (w951878 o · (monomial j a)) ∧ ∀ y (h : y ∈ D.X), w951878 o (o.sec y) (monomial j a) = a.1 ⟨y, h⟩ := by
  refine ⟨fun s x => ?_, fun y h => ?_⟩
  · obtain ⟨t, k⟩ := v989340 o x
    rw [k, smul_smul]
    simp only [w745930 o m _ (w781586 o x), eval₂_monomial, Units.val_mul]
    ring
  · have := w745930 o m 1 h (monomial j a)
    rwa [one_smul, eval₂_monomial, Units.val_one, one_pow, mul_one] at this

theorem mono (a : w954675 j F) (b : (fun y => F (o.sec y)) ∈ D.w414667) : ∃ P, ∀ x, w951878 o x P = F x :=
  ⟨_, w641678 o (w516604 o m (mk b)).1 a (w516604 o m (mk b)).2⟩

theorem w196746 (P : (v549765 D)[X]) : (fun y => w951878 o (o.sec y) P) ∈ D.w414667 :=
  w887782 (w408523 (P.eval 1)) fun y h => by
    have := w745930 o m 1 h P
    rw [one_smul, Units.val_one, eval₂_at_one] at this
    exact this.trans (w795995 _ h).symm

theorem w453479 (P Q : (v549765 D)[X]) (e : ∀ x, w951878 o x P = w951878 o x Q) : P = Q :=
  Polynomial.ext fun n => Subtype.ext (funext fun y => by
    have := eq_of_infinite_eval_eq (P.map (G.ev y : v549765 D →+* ℂ)) (Q.map _) ((Set.finite_singleton 0).infinite_compl.mono
      fun s (z : s ≠ 0) => (eval_map _ _).trans (((w745930 o m (.mk0 s z) y.2 P).symm.trans ((e _).trans
        (w745930 o m (.mk0 s z) y.2 Q))).trans (eval_map _ _).symm))
    exact (coeff_map _ n).symm.trans ((congrArg (coeff · n) this).trans (coeff_map _ n)))

theorem v133105 (f : T.R) : ∃ P, ∀ x, w951878 o x P = T.ev x f := by
  obtain ⟨N, g, a, rfl⟩ := T.w779923 f
  choose P e using fun j => (T.w955998 (g j)).elim fun A k => ((o.op A).1 k.1).elim fun M t => mono o m (a j)
    ((o.w357546 M j (fun y => T.ev (o.sec y) (g j)) t.1).2 ⟨1, 1, fun _ => g j, fun _ => ⟨a j, fun b γ u v => k.2 b (t.2 b γ u v)⟩,
      fun y _ => by simp⟩).1
  exact ⟨∑ j ∈ Finset.range N, P j, fun x => by simp [e]⟩

variable (Y : G.w947202) {C : D.v410370} {M : ℕ} (p : 0 < M) (i : Is o 1 C M m)
include Y in
theorem w754151 (g : T.G) (P : (v549765 D)[X]) : ∃ Q, ∀ x, w951878 o x Q = w951878 o (g⁻¹ • x) P := by
  obtain ⟨c, -⟩ := Y.w130284 D
  induction P using Polynomial.induction_on' with
  | add _ _ a b => exact ⟨a.choose + b.choose, fun x => by rw [map_add, map_add, a.choose_spec, b.choose_spec]⟩
  | monomial j a =>
    refine mono o m (w361730 (w516604 o m a).1 g⁻¹) (w887782 (G.w783427 c c Y.hc Y.ce (w862544 o g⁻¹) (mul_mem (S := Subalgebra ℂ _)
      (s := w902096 D) (pow_mem (w006277 Y.cn (v083616 (o.mat g))) (T.k * j)) (w196746 o m (monomial j a)))) fun y h => ?_)
    have := (v008408 o (w361730 (w516604 o m (j := j) a).1 g⁻¹) g (y := v159054 (o.mat g⁻¹) y) ((w862544 o g⁻¹).2 y h)).2
    rw [← G.w354353, ← map_mul, mul_inv_cancel, map_one, G.w221738] at this
    simp only [inv_smul_smul] at this
    exact this

include i

theorem w571597 (g : T.G) : g ∈ m.Γ ↔ ∃ γ ∈ D.w499190 M, o.mat g = w277309 γ.1 := by
  simpa only [Matrix.one_mul, Matrix.mul_one] using i.w499190 g

include p in
theorem v034729 (a : w954675 j F) (b : (fun y => F (o.sec y)) ∈ D.w414667) (k : ∀ g ∈ m.Γ, ∀ x, F (g • x) = F x) :
    ∃ (l : ℕ) (c : Fin l → ℂ) (b : Fin l → T.R), ∀ x, F x = ∑ i, c i * T.ev x (b i) := by
  obtain ⟨l, c, g, g1, g2⟩ := (o.w357546 M j _ p).1 ⟨b, fun γ u y h => by
    obtain ⟨g, e⟩ := (o.inj.2 (w277309 γ.1)).2 (G.w813652.v475459 (β := w277309 γ⁻¹.1) ⟨(G.w287438 u).2.2, (G.w287438 (inv_mem u)).2.2,
      by rw [← G.w418333, inv_mul_cancel]; exact L.w533388, by rw [← G.w418333, mul_inv_cancel]; exact L.w533388⟩)
    have := (v008408 o a g h).2
    rwa [(v663616 o e).1, (v663616 o e).2, k g ((w571597 o m i g).2 ⟨γ, u, e⟩)] at this⟩
  exact ⟨l, c, g, w641678 o a (fun s x => by simp only [fun i => (g1 i).1 s x, Finset.mul_sum, mul_left_comm]) g2⟩

include Y in
theorem w603763 {A : Subgroup T.G} (l : A ≤ m.Γ) (x : T.X) {g : T.G} (u : g ∈ m.Γ) (n : g ∉ A) :
    ∃ P, (∀ a ∈ A, ∀ y, w951878 o (a • y) P = w951878 o y P) ∧ w951878 o (g • x) P ≠ w951878 o x P := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (w473129 D.n), ∀ γ, γ ∈ Λ ↔ γ ∈ D.w499190 M ∧ ∃ a ∈ A, o.mat a = w277309 γ.1 :=
    ⟨D.w499190 M ⊓ (A.map o.mat.toHomUnits).comap (Units.map (Int.castRingHom ℚ).mapMatrix.toMonoidHom), fun γ =>
      and_congr_right' (exists_congr fun a => and_congr_right' Units.ext_iff)⟩
  obtain ⟨b, -, s⟩ := Y.w603763 D Λ fun γ h => w234091.w912113 (one_dvd M) ((hΛ γ).1 h).1
  obtain ⟨f, q, f1, w085608⟩ := s _ (w781586 o (g • x)) {o.pr x} (Set.singleton_subset_iff.2 (w781586 o x)) (Set.finite_singleton _) (by
    rintro ⟨γ, h, _, rfl, e⟩
    obtain ⟨-, a, v, w⟩ := (hΛ γ).1 h
    obtain ⟨t, k⟩ := (o.im.2 _ _).1 (e.trans (((v663616 o w).2 _).symm.trans (o.eqv a x).symm))
    exact n (inv_mul_eq_one.1 (m.free _ (mul_mem (inv_mem u) (l v)) x t (by rw [mul_smul, k, T.w067924, inv_smul_smul])) ▸ v))
  obtain ⟨w, -, r, -⟩ := id q
  obtain ⟨e1, e2⟩ := w516604 o m (j := w) (mk (b q) ^ T.k)
  replace e2 : ∀ y ∈ D.X, w951878 o (o.sec y) (monomial w (mk (b q) ^ T.k)) = f y ^ T.k := e2
  have v : ∀ x, w951878 o x (monomial w (mk (b q) ^ T.k)) = 0 ↔ f (o.pr x) = 0 := fun x => by
    obtain ⟨t, k⟩ := v989340 o x
    rw [show w951878 o x _ = t.1 ^ w * f (o.pr x) ^ T.k from
      ((congrArg (w951878 o · _) k).trans (e1 t _)).trans (congrArg _ (e2 _ (w781586 o x)))]
    simp [T.kpos.ne']
  refine ⟨_, fun a h => w641678 o (w361730 e1 a) e1 fun y t => ?_, fun z => f1 ((v _).1 (z.trans ((v x).2 (w085608 _ rfl))))⟩
  obtain ⟨γ, c, e⟩ := (w571597 o m i a).1 (l h)
  obtain ⟨z, k⟩ := v008408 o e1 a t
  refine mul_left_cancel₀ z (k.symm.trans ?_)
  rw [e2 (v159054 (o.mat a) y) ((w862544 o a).2 y t), e2 y t, (v663616 o e).1, (v663616 o e).2, r γ ((hΛ γ).2 ⟨c, a, h, e⟩) y t]
  ring

def v102653 (w344810 : w120082) : w679305 m where
  H := (v549765 D)[X]
  dom := have := G.v202846 Y (D := D); inferInstance
  w225675 := have := G.v202846 Y (D := D); have := G.w225675 (Y.w130284 D).choose Y w344810; inferInstance
  ev := w951878 o
  inj := w453479 o m
  w779923 P := ⟨_, _, fun j => (w516604 o m (P.coeff j)).1, P.as_sum_range⟩
  inc := v133105 o m
  w754151 := w754151 o m Y
  full _ P a := v034729 o m p i a (w196746 o m P)
  w603763 _ l x _ := w603763 o m Y i l x

omit o m p i in
theorem w677825 (Y : G.w947202) (w344810 : w120082) : w594545 := fun D C M T o m p _ i => by
  obtain ⟨h, e1, e2⟩ : ∃ h : w679305 m, (∀ P, (fun y => h.ev (o.sec y) P) ∈ D.w414667) ∧
      ∀ j F, w954675 j F → (fun y => F (o.sec y)) ∈ D.w414667 → ∃ P, ∀ x, h.ev x P = F x :=
    ⟨v102653 o m Y p i w344810, w196746 o m, fun _ _ => mono o m⟩
  refine ⟨h.w731930, h.w457948, h.ext, h.v745273 o.can.1, fun j F a => ⟨fun ⟨f, e⟩ => ⟨(w887782 (e1 f.1) fun y _ => (e _).symm).1,
    _, monic_X_sub_C f, fun y => by simp [e]⟩, fun ⟨b, P, p1, p2⟩ => ?_⟩⟩
  obtain ⟨c, k, g⟩ := w609506 (fun l => e1 (P.coeff l).1) (Finset.range P.natDegree)
  obtain ⟨Q, q⟩ := e2 j F a ⟨b, c, k, fun y t => by
    have := G.v485831 (p1.map (h.w731930.ev (o.sec y) : h.w731930.R →+* ℂ)) (a := F (o.sec y)) (b := 1)
      (by rw [scaleRoots_one, eval_map]; exact p2 _)
    rw [p1.natDegree_map, norm_one, mul_one, Finset.sum_congr rfl fun l _ => congrArg norm (coeff_map _ l)] at this
    exact this.trans (g y t)⟩
  exact ⟨⟨Q, isIntegral_trans (A := h.w765278) _ ⟨P, p1, h.inj _ _ fun x => (hom_eval₂ (R := h.w765278) P _ (h.ev x : h.H →+* ℂ) Q).trans
    (((congrArg (P.eval₂ _) (q x)).trans (p2 x)).trans (map_zero _).symm)⟩⟩, q⟩

end w581521.w243304.w269095

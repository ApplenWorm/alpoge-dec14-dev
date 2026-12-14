import P.M97992
import P.M01950
import P.M60517

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w701186
open w581521.w234091 hiding k
open Matrix w581521.L w581521.w234091.v747052 w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v974137.T
open w581521.w933418 (w940399 v159054 w015331 v921748 w605271 w151962)
variable {Fs : ℕ → ℕ} {w886607 : w911996} {T : w534253} {m : T.w558391} {j l : ℕ} {f f' : T.R}

section
open MvPolynomial (aeval monomial)
def w988684 (m : T.w558391) (j : ℕ) (f : T.R) : Prop := ∃ μ : m.κ →₀ ℕ, (μ.sum fun _ e => e) ≤ j ∧ f = aeval m.z (monomial μ (1 : w340002))
theorem w107750 (i : m.κ) : w988684 m 1 (m.z i) := ⟨.single i 1, by simp, (MvPolynomial.aeval_X _ _).symm⟩
theorem w952067 : w988684 m 0 1 := ⟨0, by simp, by simp⟩
theorem w988684.mul : w988684 m j f → w988684 m l f' → w988684 m (j + l) (f * f') := fun ⟨μ, a, b⟩ ⟨ν, c, d⟩ =>
  ⟨μ + ν, (Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl).trans_le (add_le_add a c), by
    rw [b, d, ← map_mul, MvPolynomial.monomial_mul, one_mul]⟩
theorem w988684.pow (h : w988684 m j f) (n : ℕ) : w988684 m (j * n) (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact w952067
  | succ n i => rw [pow_succ]; exact i.mul h
theorem w374770 {a r : ℕ} (e : m.κ ≃ (Fin (a + 1) → Fin r)) (A : Finset (Fin r)) (i : Fin r) : w988684 m r (v665522 e A i) := by
  have : w988684 m A.card (∏ l ∈ A, m.z (v122109 e l i)) := by
    induction A using Finset.cons_induction with
    | empty => exact w952067
    | cons a A h u => rw [Finset.prod_cons, Finset.card_cons, mul_comm]; exact u.mul (w107750 _)
  have := this.mul ((w107750 (v122109 e i i)).pow (r - A.card))
  rwa [one_mul, Nat.add_sub_cancel' ((Finset.card_le_univ A).trans_eq (Fintype.card_fin r))] at this
theorem w229669 {σ K : Type} [Field K] {R : ℕ} (b : 65536 ≤ R) {c : ℤ} (u : |c| ≤ 1) {μ : σ →₀ ℕ} (l : (μ.sum fun _ e => e) ≤ R) :
    w399838.v071449 R (monomial μ (c : K)) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_monomial_le _ _).trans l, fun ν => ?_⟩
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  exacts [w399838.M.w436009 b u, w399838.w060607.w031921 (w399838.K.P.v224196 b)]
theorem w988684.v657442 (h : w988684 m j f) {R : ℕ} (l : j ≤ R) (b : 65536 ≤ R) (c : ℤ) (u : |c| ≤ 1) (e : f' = c * f) : w399838.M.w467740 m R f' := by
  obtain ⟨μ, v, w⟩ := h
  refine ⟨_, w229669 b u (v.trans l), ?_⟩
  rw [e, w, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul, map_intCast]
theorem w988684.sf (h : w988684 m j f) {R : ℕ} (l : j ≤ R) (b : 65536 ≤ R) : w399838.M.v785579 m R f := by
  refine ⟨_, Polynomial.monic_X_sub_C f, (Polynomial.natDegree_X_sub_C_le f).trans (by omega), fun i => ?_, by simp⟩
  rcases i with _ | _ | i
  · exact h.v657442 l b (-1) (by simp) (by simp)
  · exact w952067.v657442 R.zero_le b 1 (by simp) (by simp)
  · exact h.v657442 l b 0 (by simp) (by simp [Polynomial.coeff_X])
end

theorem w585929 (w779923 : w399838.w265480 Fs) (w375114 : w675701) (w059037 : w992922) (w845117 : w399838.M.w415626 Fs w886607) (dep : w399838.w276988.w355539 Fs w886607) (fin : w399838.Z.w383877 Fs)
    (w099518 : w399838.M.w342847 Fs w886607) (w124419 : w399838.M.w830746 Fs) (w791763 : w399838.M.w675701 Fs) : w399838.M.w726542 (w399838.w733626 Fs) w886607 := by
  intro D C w608293 w164545 s0
  have ch := w779923.v157470 s0.1
  obtain ⟨T, o, m, z⟩ := w845117.w731930 w164545 s0 w399838.M.w043570
  have is := z.is
  have m0 := z.v388347.1
  obtain ⟨w747348, w583709, w462446, w810668, -⟩ := w059037 T D D o 1 C m (w578897 D) is
  obtain ⟨a, e, v, -⟩ := is.w644741
  replace v : ∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ 3 (v749107 o 1 x) (e i j) := v
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨q, ql, q0, hd⟩ : w399838.w276988.w680671 w608293 (Fs w608293) C := by rw [w164545]; exact dep D w608293 _ s0 le_rfl
  obtain ⟨c, c0, hd⟩ : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ D.X, ∃ α, H.w802580 D q α ∧
      c * H.w987572 D (C.θ 3) (C.𝒯 3) y ≤ H.w987572 D (C.θ 3) (C.𝒯 3) (H.v481252 D α y) ^ 2 := by
    have p : (0 : ℝ) < Fs w608293 := Nat.cast_pos.2 (by omega)
    exact ⟨_, inv_pos.2 p, fun y h => (hd 2 (by omega) y h).imp fun _ k => ⟨k.1, (inv_mul_le_iff₀ p).2 k.2⟩⟩
  obtain ⟨M, n, 𝒜, w110838, -, f1, sq, f2⟩ := fin D (Fs w608293) _ z.sd le_rfl q ql q0
  choose d hk using fun i => w535198 (f1.2.1.choose_spec.2 i).1.1
  choose g hg using fun i => w462446 _ _ (hk i)
  choose c₁ c1 c2 using fun t : Fin (n + 1) × m.κ => w208799 m (w230087 (g := g t.1) (m.w617143 t.2))
  have w253539 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨j₀, -⟩ := Function.ne_iff.1 (B.model.ne _ w253539)
  obtain ⟨A₀, a0, -⟩ := B.model.w344779 _ w253539
  haveI : Nonempty (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) := ⟨0, ⟨A₀, a0⟩, j₀⟩
  have key := fun t : C.𝒯 3 × Fin (C.r 3) => w375114 T m (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) _ _ (fun i => T.ρ (g i.1)⁻¹ (v665522 e i.2.1 i.2.2) ^ 2)
    ((∑ t, c₁ t) ^ (C.r 3 * 2) * (C.𝒯 3).card ^ 2 / c) (Nat.mul_pos j₀.pos two_pos) (by
      simpa only [one_mul, mul_two] using w288762 (w258739 e t.1 t.2) (w524589 (m.w617143 (v122109 e t.2 t.2)) (C.r 3)))
    (fun i => w524589 (w230087 (w258739 _ _ _)) 2) fun x => by
      obtain ⟨β, k, l⟩ := hd _ (w583709 x).1
      obtain ⟨i, δ, dl, rfl⟩ := f2 β k
      obtain ⟨j, n, u⟩ := w834386 nnnormHom (B.model.ne _ (w583709 x).1)
      obtain ⟨j', n', u'⟩ := w834386 nnnormHom (B.model.ne _ (w583709 (g i • x)).1)
      obtain ⟨A, k', w382937⟩ := (C.𝒯 3).exists_max_image (fun A => ‖∏ l ∈ A, C.θ 3 (v749107 o 1 (g i • x)) l / C.θ 3 (v749107 o 1 (g i • x)) j'‖) ⟨_, a0⟩
      rw [w487786 _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩ n u] at l
      replace l := l.trans_eq (congrArg (· ^ 2) (w487786 _ ((B.sep _ (w583709 (g i • x)).1 _ (k.1.2.2.2 _ (w583709 x).1)).2
        ⟨δ, dl, (w354353 _ _ _).trans (by rw [w810668 _ _ x (hg i)]; exact w149260 _ _)⟩) n' u'))
      have l1 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => norm_nonneg _) t.1.2) c0.le).trans (l.trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_le_card_nsmul _ _ _ w382937) 2))
      have w079641 := (c2 (i, v122109 e j j) (g i • x) _ (w687568 (v _) n' nnnormHom u').1).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun t _ => c1 t) (Finset.mem_univ _)) (norm_nonneg _))
      have w166225 : ‖T.ev x (v665522 e t.1 t.2)‖ ≤ ‖T.ev x (m.z (v122109 e j j))‖ ^ C.r 3 * ‖∏ k ∈ t.1.1, C.θ 3 (v749107 o 1 x) k / C.θ 3 (v749107 o 1 x) j‖ := by
        exact_mod_cast (w687568 (v x) n nnnormHom u).2 t.1 t.2
      have w285968 : ‖_‖ ≤ ‖T.ev x (m.z (v122109 e j j))‖ := (w687568 (v x) n nnnormHom u).1 (v122109 e t.2 t.2)
      have s0 := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => c1 t
      refine .trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (i, ⟨A, k'⟩, j')) (by positivity))
      rw [T.w231077] at w079641
      rw [← le_div_iff₀' c0, nsmul_eq_mul] at l1
      rw [map_mul, map_pow, map_pow, w001073, inv_inv, w390467 (v _) n', div_self n', one_pow, mul_one, norm_mul, norm_pow, norm_pow, norm_mul,
        norm_pow]
      refine (mul_le_mul (w166225.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) w079641 _) l1 (norm_nonneg _) (by positivity)))
        (pow_le_pow_left₀ (norm_nonneg _) (w285968.trans w079641) _) (by positivity) (by positivity)).trans_eq ?_
      ring
  have w648733 := fun i => (w124419 T m (Fs (Fs (Fs w608293))) m0.up).1 m (g i) m0.up
    ((w099518 (Fs (Fs w608293)) T D D o 1 3 m z.w857745.up).1 D 1 3 m (g i) _ z.w857745.up (sq i) (hg i).symm)
  have w575353 := f1.1
  have r1 : C.r 3 ≤ Fs w608293 := le_trans (by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.le_self_pow a.succ_ne_zero _) m0.2.1
  have r2 := ((Finset.card_le_univ (C.𝒯 3)).trans_eq (by rw [Fintype.card_finset, Fintype.card_fin])).trans
    (w779923.pow (Fs w608293) (a := 2) (c := C.r 3))
  have w080042 := w779923.mul (Fs w608293) (a := C.r 3) (c := 2)
  have w773159 := w779923.mul (Fs (Fs (Fs w608293))) (a := n + 1) (by omega) (w779923.mul (Fs (Fs w608293)) r2 (c := C.r 3))
  have w126696 := w779923.v236714 (Fs (Fs (Fs w608293))) (a := (Fs (Fs (Fs w608293))))
  replace key := fun t : C.𝒯 3 × Fin (C.r 3) => w791763 T m (Fs (Fs (Fs (Fs w608293)))) m0.up (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) _
    (fun i => T.ρ (g i.1)⁻¹ (v665522 e i.2.1 i.2.2) ^ 2) (by simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using w773159)
    (((w374770 e t.1 t.2).mul ((w107750 (v122109 e t.2 t.2)).pow (C.r 3))).sf (by omega) (by omega))
    (fun i => by rw [← map_pow]; exact (w648733 i.1).2.1 _ (((w374770 e _ _).pow 2).sf (by omega) (by omega))) _ rfl (key t)
  refine ⟨(Fs (Fs (Fs w608293))).factorial, by omega, Nat.factorial_pos _, w399838.M.w770691 (w399838.M.w283471 (w399838.M.w858985 key) (w399838.M.w858985 fun i => (w648733 i).2.2.2)) ?_⟩
  rintro p V - - ⟨k, iso⟩ h y hy _ ⟨j, n, u, A, hA, rfl⟩
  obtain ⟨x, rfl, w617143⟩ : ∃ x, v749107 o 1 x = y ∧ T.ev x (m.z (v122109 e j j)) = 1 := by
    obtain ⟨x, rfl, -⟩ := w747348 y hy
    exact ⟨(Units.mk0 _ (w140450 (v x) n))⁻¹ • x, w199244 _ _, by simp [w395293, w140450 (v x) n]⟩
  obtain ⟨⟨i, A', l⟩, k⟩ := k (⟨A, hA⟩, j) x
  obtain ⟨j', n', u'⟩ := w834386 V.valuation.toMonoidWithZeroHom (B.model.ne _ (w583709 (g i • x)).1)
  refine ⟨𝒜 i, ∏ l ∈ A'.1, C.θ 3 (v749107 o 1 (g i • x)) l / C.θ 3 (v749107 o 1 (g i • x)) j', w399838.M.w453312 w779923 (w399838.M.w899648 s0) (sq i) (hk i), ?_⟩
  rw [← w810668 _ _ x (hg i), ← (w583709 _).2.2.2, ← (w583709 _).2.2.2]
  refine ⟨⟨j', n', fun l => (V.valuation_le_one_iff _).1 (u' l), _, A'.2, rfl⟩, ?_, fun ⟨s, t⟩ => ⟨s, ((iso i).2 _).1 (T.w067924 _ _ _ ▸ t)⟩⟩
  have w011396 := (V.valuation_le_one_iff _).2 (w263381 (fun i => by rw [w157449 (v x) n, w617143, one_mul]; exact prod_mem fun _ _ => u _)
    (((iso i).1 (T.ρ (g i)⁻¹ (m.z (v122109 e j' j')))).1 (by rw [v074746]; exact m.w152723 bot_le (m.w643224 V _))))
  rw [w001073, inv_inv] at w011396
  rw [map_mul, map_pow, w390467 (v x) n, w617143, div_self n, one_pow, one_pow, one_mul, mul_one, mul_one, map_pow, map_pow, w001073, inv_inv] at k
  exact k.trans (pow_le_pow_left₀ zero_le (((w687568 (v _) n' V.valuation.toMonoidWithZeroHom u').2 _ _).trans
    (mul_le_of_le_one_left' (pow_le_one' w011396 _))) 2)
end w581521.w701186

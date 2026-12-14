import P.M04220
import P.M32153
import P.M06192
import P.M59406
import P.M09645

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 NumberField w439130.w906888 w439130.w906888.v602443 v747052.Sub

namespace w125030

section Graph
variable {K : Type} [Field K] {M : w322504.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem w118069 (t : Matrix κ ι K) (Λ : M.Sub κ) :
    w982506.v076777 t Λ = (Λ.v663963 t).map (Matrix.fromRows (1 : Matrix ι ι K) t) := by
  refine w998530 fun x => ?_
  rw [w982506.v714250]
  simp only [v501117, v205885, w668979, v834731]
  constructor
  · rintro ⟨hx, e⟩
    refine ⟨fun i => x (.inl i), e ▸ hx, ?_⟩
    funext j
    cases j with
    | inl i => rfl
    | inr k => exact congrFun e k
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, rfl⟩

end Graph

variable (A : v166225) (q : Nat.Primes) {n : A.X q}

theorem w740316 {ι : Type} [Fintype ι] (n : A.X q) : A.B.w689796 q (⊥ : A.M.Sub ι) n = 0 := by
  rw [w585747.w689796, w514021.v262492.w848103.w422231, v556251.w753899 n.pt.2]

theorem w349116 {ι : Type} [Fintype ι] (hn : (A.v132842 q).w907786 n = 0) : A.B.w689796 q (⊤ : A.M.Sub ι) n = 0 := by
  have w907786 : (A.v132842 q).T.tow738040.w907786 n.pt.1 = 0 := hn
  rw [w585747.w689796, w514021.v262492.w848103.w557385, v556251.w034898 n.pt.2, w907786, mul_zero]

theorem w880946 {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X q) :
    A.B.w689796 q (S.w530411 S' : A.M.Sub (ι ⊕ κ)) n = A.B.w689796 q S n + A.B.w689796 q S' n := by
  rw [w585747.w689796, A.B.w789482, v556251.w375942 (A.B.w087250 q S).1 (A.B.w087250 q S').1 n.pt.2]
  rfl

theorem w899396 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) (n : A.X q) :
    A.B.w689796 q (S.map (w837720 A.F t)) n = A.B.w689796 q S n := by
  rw [w585747.w689796, w237942.w164430.w115016 A q h S, v556251.w056119 h (A.B.w087250 q S).1 n.pt.2]
  rfl

theorem w421272 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) (n : A.X q) : A.B.w689796 q T n = A.B.w689796 q S n := by
  classical
  have act : ∀ x : ι → A.M.W, v089970 A.M.W (w223589 A.F e) x = fun k => x (e.symm k) :=
    w216599 e.symm _ (fun k => by simp [w223589]) fun k i hi => by
      simp only [w223589, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  have eq : T = S.map (w837720 A.F (w223589 ℤ e)) := by
    rw [w886869]
    refine w998530 fun x => (h x).trans ?_
    constructor
    · exact fun hx => ⟨_, hx, by simp [act]⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [act] using hy
  rw [eq, w899396 A q (w535430 e)]

theorem w700728 {ι : Type} [Fintype ι] [IsEmpty ι] (S : A.M.Sub ι) (n : A.X q) : A.B.w689796 q S n = 0 := by
  have eq : S = ⊥ := w998530 fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S.1.zero_mem⟩
  rw [eq, w740316]

theorem w728014 {ι : Type} [Fintype ι] (n : A.X q) (J : Type) [Fintype J] :
    ∀ S : J → A.M.Sub ι, A.B.w689796 q (v747052.Sub.v361912 S : A.M.Sub (ι × J)) n = ∑ j, A.B.w689796 q (S j) n := by
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ S : J → A.M.Sub ι, A.B.w689796 q (v747052.Sub.v361912 S : A.M.Sub (ι × J)) n = ∑ j, A.B.w689796 q (S j) n)
    ?_ ?_ ?_ J
  · intro J J' _ e ih S
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _]
    refine w421272 A q ((Equiv.refl ι).prodCongr e) _ (fun x => ?_) n
    rw [v089462, v089462]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S => (w700728 A q _ n).trans Finset.sum_empty.symm
  · intro J _ ih S
    rw [Fintype.sum_option, ← ih, ← w880946]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine w421272 A q e _ (fun x => ?_) n
    rw [v089462, w509559, v089462, Option.forall]
    rfl

theorem w419325 {ι : Type} [Fintype ι] (U : ι → A.M.Sub Unit) (n : A.X q) :
    A.B.w689796 q (w904492.w264436 U) n = ∑ j, A.B.w689796 q (U j) n := by
  rw [← w728014 A q n ι U]
  refine w421272 A q (Equiv.uniqueProd ι Unit) _ (fun x => ?_) n
  rw [v089462, w904492.w380618]
  rfl

variable {A q} {k : ℕ} (E : A.B.w494126 k)

theorem w075876 (hn : (A.v132842 q).w907786 n = 0) :
    A.B.w689796 q (w982506.lam E.z E.R) n = ∑ v, (A.v132842 q).b (E.z v) n := by
  rw [w982506.lam, w419325 A q (fun i : w982506.w775258 E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ))),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [w237942.w443116.w308600 q (E.int v) hn,
    w237942.w443116.w954041 (E.R v) fun a => A.B.w689796 q ((E.z v).step a) n, Finset.sum_range]

theorem w621608 : A.B.tow058570.v968609 (w982506.lam E.z E.R) := by
  rw [w982506.lam, w904492.w264436, ← Finset.inf_univ_eq_iInf]
  exact v747052.v968609.v592613 _ fun i _ => ((E.fin i.1).2 _).comap _

theorem w652003 (hn : (A.v132842 q).w907786 n = 0) {e : ℕ} (he : 2 * E.w492462 ≤ e) :
    ∑ v, (A.v132842 q).b (E.z v) n - (A.B.w546686 q (w982506.v388986 (w982506.co E.w858857 E.R e))
      ((⊤ : A.M.Sub (Fin e)).w530411 (w982506.lam E.z E.R))).toReal ≤ A.B.w689796 q (E.w915440 e) n := by
  classical
  set co := w982506.co E.w858857 E.R e
  set Λ := w982506.lam E.z E.R
  set S : A.M.Sub (Fin e ⊕ w982506.w775258 E.R) := (⊤ : A.M.Sub (Fin e)).w530411 Λ
  set t := w982506.v388986 co
  have word : A.B.tow058570.v968609 S :=
    v747052.v968609.w530411 (v747052.v968609.top _) (w621608 E)
  have fin : A.B.w546686 q t S ≠ ∞ := w237942.w860690.w892656 A q (A.dg.summable t S word)
  have hK : (A.v132842 q).T.v229830 ((A.B.w199037 q S) ⊓ v747052.Sub.v663963 t ⊥) := by
    rw [← w514021.v262492.w848103.w178566]
    exact (A.B.w087250 q _).1
  have law := v556251.w626198 t (A.B.w087250 q S).1 hK (A.B.w087250 q (S.map (w837720 A.F t))).1
    (w514021.v262492.w848103.w348801 A q t S) fin n.pt.2
  rw [← w514021.v262492.w848103.w178566] at law
  change A.B.w689796 q S n ≤ A.B.w689796 q _ n + A.B.w689796 q (S.map (w837720 A.F t)) n + (A.B.w546686 q t S).toReal at law
  have w373349 : S.map (w837720 A.F t) = ⊤ := by
    rw [w982506.w464356]
    exact w982506.w030946 _ _ (w982506.w027688 E.tov999155 E.cast E.one he)
  have split : Matrix.fromCols (1 : Matrix (Fin e) (Fin e) ℤ) (0 : Matrix (Fin e) (w982506.w775258 E.R) ℤ) *
      Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co = 1 := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  have cast : w837720 A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co) =
      Matrix.fromRows 1 (w837720 A.F co) := by
    ext (i | i) j <;> simp [w837720, Matrix.one_apply]
  have ker : S ⊓ v747052.Sub.v663963 (w837720 A.F t) ⊥ = (E.w915440 e).map (w837720 A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co)) := by
    rw [w982506.w464356, cast, w982506.w344192 E.tov999155 E.cast E.one e]
    exact w118069 _ _
  rw [ker, w899396 A q split, w373349, w349116 A q hn, add_zero] at law
  rw [w880946, w349116 A q hn, zero_add, w075876 E hn] at law
  linarith

end w125030

open w125030 in
theorem w291195 : w125030 := by
  intro A k E q n hn
  have hL : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hneg : ∀ v, -A.w781854 q n (E.z v) = -A.D (E.z v) + Real.log q * (A.v132842 q).b (E.z v) n := fun v => by
    rw [v166225.w781854]
    ring
  simp only [hneg, Finset.sum_add_distrib, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos E.w492462 with hR | hR
  · have w666257 : ∀ v, E.R v = 0 := fun v =>
      Nat.eq_zero_of_le_zero (hR ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    have hD : ∀ v, A.D (E.z v) = 0 := fun v => by
      have := w514021.w018014.w135169 A (E.z v) (E.int v)
      rw [w666257 v] at this
      simpa using this
    have hb : ∀ v, (A.v132842 q).b (E.z v) n = 0 := fun v => by
      have := w237942.w443116.w308600 q (E.int v) hn
      rw [w666257 v] at this
      simpa using this
    simp only [hD, hb, neg_zero, Finset.sum_const_zero, mul_zero, add_zero, hR, Nat.cast_zero]
    rw [w653858, hR, mul_zero, w514021.w018014.w769495, w700728 A q]
    simp
  · have w868153 := w514021.w768958 A E (2 * E.w492462) {q} hR (by omega)
    rw [Finset.sum_singleton] at w868153
    have twist := w652003 E hn (le_refl (2 * E.w492462))
    have w463900 := w237942.w897541.w628857 E.H E.w492462 hR
    have hsq : 0 ≤ (E.w492462 : ℝ) ^ 2 := sq_nonneg _
    have w641148 := mul_nonneg hsq w463900
    have w731930 := mul_le_mul_of_nonneg_left twist hL
    rw [w653858]
    nlinarith

end w439130.w906888.w682013.v992012

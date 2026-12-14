import P.M85428
import P.M68218
import P.M04477

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w906888
open w439130.w000119.w851393 (w039448)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem w549669 (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K)
    (v : Fin q) : (w207692 p K r m g₀ θ v).coeff 0 ∈ w271546 p (w049505 r m) K 1 (q / p ^ m) := by
  have hu : ∀ l, (w317477 p (w049505 r m) K l).coeff 0 ∈ w271546 p (w049505 r m) K 1 (1 / p ^ m) :=
      fun l => by
    simpa using w439130.w000119.w851393.w685179.w605954 (ω := 1) m l rfl 0 (Nat.zero_le m)
  have hf : ∀ u ∈ Finset.univ.erase v, (w317477 p (w049505 r m) K w667447.v198511).coeff 0 -
      C ((θ u).coeff 0) * (w317477 p (w049505 r m) K w667447.w136368).coeff 0 ∈ w271546 p (w049505 r m) K 1
          (1 / p ^ m) :=
    fun u _ => sub_mem (hu _)
      (by simpa using w294710 (w439130.w000119.w851393.w685179.w879107 ((θ u).coeff 0)) (hu _))
  have w728137 := w439130.w000119.w851393.w538738.w285005 (Finset.univ.erase v) _
      (fun _ => 1) _ hf
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul] at w728137
  rw [← WittVector.constantCoeff_apply]
  simp only [w207692, map_mul, map_prod, map_sub, WittVector.constantCoeff_apply,
      WittVector.map_coeff]
  refine w439130.w000119.w851393.w685179.w579604 ?_
    (w294710 (w439130.w000119.w851393.w685179.w879107 (g₀.coeff 0)) w728137)
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have w527694 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [zero_add, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hcard w527694.le

theorem w590686 (hP : w787366) (hH : w453764) : w068351 := by
  intro p _ K _ r m k q g₀ θ v ρ j₀ c' Y w P N₀ D Λ Γ hw hG w106157 hN w732115 hΛ hΓ hx0 hx1 w642418
  set y := w207692 p K r m g₀ θ v with hy
  set c := y.coeff 0 ^ (m + 1) with hc
  set x : w300491 p (Fin 2) (v129527 K (w049505 r m)) :=
    ![WittVector.teichmuller p c * w317477 p (w049505 r m) K w667447.w136368,
      WittVector.map C (θ v) * (WittVector.teichmuller p c * w317477 p (w049505 r m) K w667447.w136368) +
          Y * w] with hx
  set e : w300491 p (Fin 2) (v129527 K (w049505 r m)) :=
      ![0, WittVector.map C c' * w479220 p K r m ρ j₀ * w] with he
  have w269974 : c ^ N₀ * ev K _ (w454515 p K r m) P = ev K _ (x + e) P := by
    rw [← w039448 p K (w158898 2 (m + 1)) _ (w454515 p K r m) c N₀ P w106157]
    refine congrArg (fun f => f P) (w480998 (K := K) (dep := w158898 2 (m + 1))
      (z := fun l => WittVector.teichmuller p c * w454515 p K r m l) (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, w454515, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := hP p K r m q g₀ θ v w hw
      rw [hG, ← hy, ← hc] at hs
      simp only [x, e, w454515, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show w158898 2 (m + 1) 1 = m + 1 from rfl, hs]
      exact congrArg (WittVector.truncate (m + 1)) (by ring)
  have w462571 : y.coeff 0 ^ (p ^ m * ((m + 1) * D)) = c ^ (p ^ m * D - N₀) * c ^ N₀ := by
    rw [← pow_add, Nat.sub_add_cancel hN, hc, ← pow_mul]
    ring_nf
  have w539582 := hH p K r m k ρ j₀ c' P x w D Λ Γ
    (w439130.w000119.w851393.w068351.w265441 w106157 hN) w732115 hΛ hΓ
    (by intro i; fin_cases i; exacts [hx0, hx1]) w642418
  have w744135 : c ^ (p ^ m * D - N₀) ∈ w271546 p (w049505 r m) K 1 ((m + 1) * q * D) := by
    have h1 := w539713 (w539713 (w549669 r m q g₀ θ v) (m + 1)) (p ^ m * D - N₀)
    refine w439130.w000119.w851393.w685179.w579604 ?_ h1
    have w527694 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hE : ((p ^ m * D - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast Nat.sub_le _ _
    have w745764 : ((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m ≤ D := by
      rw [div_le_iff₀ w527694]; linarith
    calc ((p ^ m * D - N₀ : ℕ) : ℝ) * ((m + 1 : ℕ) * (q / (p : ℝ) ^ m))
        = (m + 1) * q * (((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m) := by push_cast; ring
      _ ≤ (m + 1) * q * D := mul_le_mul_of_nonneg_left w745764 (by positivity)
  have hmul := w439130.w000119.w851393.w068351.w413573 w744135 w539582
  have heq : ((Λ + Γ + (m + 1) * q) * D : ℝ) = (Λ + Γ) * D + (m + 1) * q * D := by ring
  rw [heq, w462571, mul_assoc (c ^ (p ^ m * D - N₀)), w269974, ← mul_sub]
  exact hmul

end w439130.w906888.w042895.w851393

end

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888

namespace w787366

theorem w116072 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    w151515 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      (w317477 p (w049505 r m) K w667447.v198511 - WittVector.map C (θ v) * w317477 p
          (w049505 r m) K w667447.w136368) *
        w207692 p K r m g₀ θ v := by
  simp only [w151515, w207692, eval₂_mul, eval₂_C, eval₂_prod, eval₂_sub, eval₂_X, w454515,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  ring

end w787366

theorem w130572 : w787366 := by
  intro p _ K _ r m q g₀ θ v w h
  rw [w787366.w116072, mul_assoc, map_add, map_mul _ (_ - _), h, ← map_mul, ← map_add]
  generalize (WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) :
    WittVector p (v129527 K (w049505 r m))) = t
  generalize w317477 p (w049505 r m) K w667447.v198511 = b
  generalize w317477 p (w049505 r m) K w667447.w136368 = a
  generalize WittVector.map C (θ v) = s
  exact congrArg _ (by ring)

end w439130.w906888.w042895.w851393

end

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888
open w439130.w000119.w851393 (w293803)
open w439130.w000119.w851393.w453764 (w646525 w479713 w695577 w291047 w498630 w088814 w511500
  w292141
  w743196 w316583 w579604 w584432 w435199)

namespace w453764

section w156835
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)}
  {w : WittVector p (v129527 K (w049505 r m))} {c' : WittVector p K} {j₀ : Fin 5}

variable (p K m) in
def w156835 (r : ℕ) (ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K))
    (w : WittVector p (v129527 K (w049505 r m))) :
    MvPolynomial (w646525 m) K →ₐ[K] v129527 K (w049505 r m) :=
  aeval (Sum.elim (fun v => (w479220 p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

theorem w119584 (l : Fin 2) :
    WittVector.truncate (m + 1)
        (w300491.map (w156835 p K m r ρ w : MvPolynomial (w646525 m) K →+* v129527 K (w049505 r m))
            (w088814 p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * w479220 p K r m ρ j₀ * w] :
            w300491 p (Fin 2) (v129527 K (w049505 r m))) l) := by
  fin_cases l
  · simp [w300491.map, w088814]
  · show WittVector.truncate (m + 1) (WittVector.map _
        (WittVector.map C c' * w291047 p K m j₀ * w498630 p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * w479220 p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine w548559.w763967.2 fun j
        hj => ?_
    · simp [w156835]
    · simp only [w291047, w156835, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj,
          ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [w498630, w156835, hj]

theorem w486519 (I : v174850 (w158898 2 (m + 1))) :
    ev K (w158898 2 (m + 1)) (![0, WittVector.map C c' * w479220 p K r m ρ j₀ * w] :
        w300491 p (Fin 2) (v129527 K (w049505 r m)))
        (monomial I 1) =
      w156835 p K m r ρ w (ev K (w158898 2 (m + 1)) (w088814 p K m c' j₀) (monomial I 1)) := by
  rw [w968919, w480998 (fun l => (w119584 l).symm)]

theorem w909377 (d : w646525 m →₀ ℕ) :
    w156835 p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (w479220 p K r m ρ) (monomial (w511500 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [w156835, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [w511500]

theorem w703510 {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ w271546 p (w049505 r m) K 1 (Γ * p ^ j / p ^ m))
    (d : w646525 m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      w271546 p (w049505 r m) K 1 (Γ * ((Finsupp.weight (w695577 p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine w579604 (le_of_eq ?_)
    (w584432 Finset.univ _ _ fun j _ => w539713 (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [w695577, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end w156835

section w119037
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)} {w : WittVector p (v129527 K (w049505 r m))}
  {c' : WittVector p K}
  {j₀ : Fin 5}

theorem w937907 {d : w646525 m →₀ ℕ} (h1 : 1 ≤ v957260 p 1 (w511500 d))
    (hk : v957260 p 1 (w511500 d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (w479220 p K r m ρ)
        (monomial (w511500 d) 1) ∈ w635708 p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem w172619 {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ w271546 p (w049505 r m) K 1 (Γ * p ^ j / p ^ m))
    (I : v174850 (w158898 2 (m + 1)))
    (h1 : 1 ≤ v957260 p 1 I) (hID : v957260 p 1 I ≤ D') (hD' : D' ≤ k) {Q : v129527 K (w049505 r m)}
    (hQ : Q ∈ w271546 p (w049505 r m) K 1 (Λ * (D' - v957260 p 1 I))) :
    Q * ev K (w158898 2 (m + 1))
        (![0, WittVector.map C c' * w479220 p K r m ρ j₀ * w] : w300491 p (Fin 2) (v129527 K (w049505 r m)))
            (monomial I 1) ∈
      w635708 p K r m k ρ * w271546 p (w049505 r m) K 1 ((Λ + Γ) * D') := by
  have hrel := w292141 (K := K) (w := w479713 p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j)
        (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have w473490 := w292141 (K := K) (w := w695577 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero)
        (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [w486519, (ev K (w158898 2 (m + 1)) (w088814 p K m c' j₀) (monomial I 1)).as_sum, map_sum,
      Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (w158898 2 (m + 1)) (w088814 p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (w158898 2 (m + 1)) (w088814 p K m c' j₀) (monomial I 1)).coeff d • monomial d
          (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have w795580 : v957260 p 1 (w511500 d) = v957260 p 1 I := by rw [w316583, w743196 hrel I hd]
  have w666838 := w703510 hw d
  rw [w743196 w473490 I hd] at w666838
  rw [hm, map_smul, w909377, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (w479220 p K r m ρ) (monomial (w511500 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (w479220 p K r m ρ) (monomial (w511500 d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul
      (w937907 (w795580 ▸ h1) (w795580 ▸ hID.trans hD'))
    (w579604 ?_ (w294710 w666838 hQ)))
  nlinarith [w073840 (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end w119037

end w453764

open w453764 in
theorem w089507 : w453764 := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [v393700 x _ P (subset_refl _), w293803,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => v957260 p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ v957260 p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : v957260 p 1 I ≤ D'
  · exact w172619 hΛ hΓ hw I h1 hID hD'
      (w435199 (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (w780248 I hP))
  · have w579418 : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : v957260 p 1 a ≤ D' - v957260 p 1 I := w780248 I hP ha
      rw [not_le] at hID
      linarith [w073840 (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [w579418, map_zero, zero_mul]
    exact zero_mem _

end w439130.w906888.w042895.w851393

end

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888
open w439130.w000119 (w579027)
open w439130.w000119.w851393 (w293803 v224228 w724118)

theorem w534330 (hF : w094525) : w089098 := by
  intro p _ K _ r m θ e g P y L U E' N hP hN hLU
  have key : ∀ I ∈ (w073250 p (w158898 2 (m + 1)) K P).support.filter (fun I => v957260 p 1 I < 1),
      ∃ R : v129527 K (w049505 r m), ev K (w158898 2 (m + 1))
        ![L, WittVector.map C θ * L + w317477 p (w049505 r m) K y ^ e * U] (D p K I P) =
            w569591 p K r m y ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ v957260 p 1 I := w073840 (p := p) (fun _ => zero_le_one) I
    refine hF p K r m θ e g P I y L U N hP ?_ hLU
    have : ((e : ℝ) + m + 1) * v957260 p 1 I ≤ (e + m + 1) := by
      have : (0 : ℝ) ≤ e + m + 1 := by positivity
      nlinarith
    linarith
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (w073250 p (w158898 2 (m + 1)) K P).support.filter (fun I => v957260 p 1 I < 1),
    (if hI : I ∈ (w073250 p (w158898 2 (m + 1)) K P).support.filter
        (fun I => v957260 p 1 I < 1) then R I hI else 0) *
      ev K (w158898 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [w293803, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end w439130.w906888.w042895.w851393

end

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888
open w439130.w000119 (w699512 w579027)

namespace w094525

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem w360134 (θ : WittVector p K) (e : ℕ) (y : w667447 r)
    (L U : WittVector p (v129527 K (w049505 r m)))
    (Q : v129527 K (w158898 2 (m + 1))) :
    ev K (w158898 3 (m + 1)) ![L, w317477 p (w049505 r m) K y, U]
        (ev K (w158898 2 (m + 1)) (w699512 p K m θ e) Q) =
      ev K (w158898 2 (m + 1)) ![L, WittVector.map C θ * L + w317477 p (w049505 r m) K y ^ e * U] Q := by
  set φ := ev K (w158898 3 (m + 1)) ![L, w317477 p (w049505 r m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (φ : v129527 K (w158898 3 (m + 1)) →+* v129527 K (w049505 r m))
      (w317477 p (w158898 3 (m + 1)) K l)) = WittVector.truncate (m + 1)
          (![L, w317477 p (w049505 r m) K y, U] l) :=
    fun l => w920867 (dep := w158898 3 (m + 1)) _ l
  have hC : WittVector.map (φ : v129527 K (w158898 3 (m + 1)) →+* v129527 K (w049505 r m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [w968919]
  refine DFunLike.congr_fun (w480998 fun l => ?_) Q
  fin_cases l
  · simpa [w699512, w300491.map] using h 0
  · have h0 : WittVector.truncate (m + 1)
        (WittVector.map (φ : v129527 K (w158898 3 (m + 1)) →+* v129527 K (w049505 r m))
        (w317477 p (w158898 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1)
        (WittVector.map (φ : v129527 K (w158898 3 (m + 1)) →+* v129527 K (w049505 r m))
        (w317477 p (w158898 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (w317477 p (w049505 r m) K y) := h 1
    have h2 : WittVector.truncate (m + 1)
        (WittVector.map (φ : v129527 K (w158898 3 (m + 1)) →+* v129527 K (w049505 r m))
        (w317477 p (w158898 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : v129527 K (w158898 3 (m + 1)) →+* v129527 K (w049505 r m))
        (WittVector.map C θ * w317477 p (w158898 3 (m + 1)) K 0 +
          w317477 p (w158898 3 (m + 1)) K 1 ^ e * w317477 p (w158898 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + w317477 p (w049505 r m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

theorem w686277 (y : w667447 r) (L U : WittVector p (v129527 K (w049505 r m))) {N : ℕ} {s : ℝ}
    {Q : v129527 K (w158898 3 (m + 1))} (hQ : Q ∈ w755000 p K m s) (hs : (N : ℝ) ≤ s) :
    w569591 p K r m y ^ N ∣ ev K (w158898 3 (m + 1)) ![L, w317477 p (w049505 r m) K y, U] Q := by
  have hb : w569591 p K r m y ^ N = (w317477 p (w049505 r m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [w569591, w199037, aeval_X, pow_mul]
    rfl
  rw [hb, ← Q.support_sum_monomial_coeff, map_sum]
  refine Finset.dvd_sum fun a ha => ?_
  have hN : p ^ m * N ≤ a (v514491 m) := by
    have h : s ≤ (a (v514491 m) : ℝ) / (p : ℝ) ^ m := (mem_restrictSupport_iff K).1 hQ ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have h' : (N : ℝ) * (p : ℝ) ^ m ≤ a (v514491 m) := (le_div_iff₀ hp).1 (hs.trans h)
    rw [mul_comm]
    exact_mod_cast h'
  rw [ev, aeval_monomial]
  refine Dvd.dvd.mul_left ((pow_dvd_pow _ hN).trans ?_) _
  by_cases h0 : a (v514491 m) = 0
  · simp [h0]
  · exact Finset.dvd_prod_of_mem (fun v =>
        ((![L, w317477 p (w049505 r m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

end w094525

theorem w947786 : w094525 := by
  intro p _ K _ r m θ e g P I y L U N hP hN _
  have hQ : ev K _ (w699512 p K m θ e) (D p K I P) ∈ w755000 p K m (g - (e + m + 1) * v957260 p 1 I) :=
    (Submodule.mem_iInf _).1 hP I
  obtain ⟨R, hR⟩ := w094525.w686277 y L U hQ hN
  exact ⟨R, by rw [← w094525.w360134, hR]⟩

end w439130.w906888.w042895.w851393

end

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888

namespace w641451

theorem w905706 {σ K : Type} [Field K] (s : σ →₀ ℕ) (Q : MvPolynomial σ K) :
    monomial s (1 : K) ∣ Q ↔ ∀ a ∈ Q.support, s ≤ a := by
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton (f := fun s => monomial s (1 : K)),
    mem_ideal_span_monomial_image_iff_dvd]
  refine forall₂_congr fun a ha => ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, monomial_dvd_monomial, one_dvd, and_true]
  exact or_iff_right (mem_support_iff.1 ha)

def w512744 (r m : ℕ) (y : w667447 r) : v973332 (w049505 r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem w228957 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : w667447 r) :
    w569591 p K r m y = X (w512744 r m y) ^ p ^ m := by
  simp only [w569591, w199037, aeval_X, w317477, WittVector.coeff_mk, w512744, w049505, Nat.add_sub_cancel,
    Nat.succ_pos, ↓reduceDIte]

end w641451

open w641451 in
theorem w685606 : w641451 := by
  intro p _ K _ r m n y N Q hy hQ
  have w573381 : Function.Injective fun j => w512744 r m (y j) := fun i j h =>
    hy (congrArg (fun v : v973332 (w049505 r m) => v.1.1) h)
  have w462571 : ∀ j, w569591 p K r m (y j) ^ N j =
      monomial (Finsupp.single (w512744 r m (y j)) (p ^ m * N j)) 1 := by
    intro j
    rw [w228957, ← pow_mul, X_pow_eq_monomial]
  have w728137 : (∏ j, w569591 p K r m (y j) ^ N j) =
      monomial (∑ j, Finsupp.single (w512744 r m (y j)) (p ^ m * N j)) 1 := by
    simp only [w462571, monomial_sum_one]
  rw [← dvd_iff_exists_eq_mul_right, w728137, w905706]
  intro a ha u
  rw [Finsupp.finsetSum_apply]
  by_cases hu : ∃ j, w512744 r m (y j) = u
  · obtain ⟨j, rfl⟩ := hu
    rw [Finset.sum_eq_single j (fun i _ hij => Finsupp.single_eq_of_ne (fun h => hij (w573381 h.symm)))
      (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]
    have hj := hQ j
    rw [← dvd_iff_exists_eq_mul_right, w462571, w905706] at hj
    simpa using hj a ha (w512744 r m (y j))
  · simp only [not_exists] at hu
    rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Ne.symm (hu i))]
    exact Nat.zero_le _

end w439130.w906888.w042895.w851393

end

module
public import P.M45919
public import P.M13009
public import P.M78049

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

namespace w978382

namespace w850916

theorem w492174 {p q : ℤ[X]} (hp : p.Monic) (hq : q.Monic) (f : ℤ[X]) :
    f /ₘ p /ₘ q = f /ₘ (p * q) := by
  refine ((div_modByMonic_unique (f /ₘ p /ₘ q) (f %ₘ p + p * (f /ₘ p %ₘ q)) (Polynomial.Monic.mul hp hq) ⟨?_, ?_⟩).1).symm
  · have e1 := modByMonic_add_div f p
    have e2 := modByMonic_add_div (f /ₘ p) q
    linear_combination e1 + p * e2
  · have h1 : degree (f %ₘ p) < degree (p * q) :=
      (degree_modByMonic_lt f hp).trans_le (degree_le_mul_left p (Polynomial.Monic.ne_zero hq))
    have h2 : degree (p * (f /ₘ p %ₘ q)) < degree (p * q) := by
      rw [degree_mul, degree_mul]
      exact WithBot.add_lt_add_left (degree_eq_bot.not.mpr (Polynomial.Monic.ne_zero hp)) (degree_modByMonic_lt _ hq)
    exact (degree_add_le _ _).trans_lt (max_lt h1 h2)

variable {k : ℕ} (node : Fin k → ℤ)

theorem w420996 : (w607290 node).Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)

theorem w598518 (v : Fin k) : (w391006 node v).Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)

theorem w844962 : (w607290 node).natDegree = k := by
  unfold w607290
  rw [natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem w467190 (v : Fin k) : (w391006 node v).natDegree = k - 1 := by
  unfold w391006
  rw [natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

theorem w233801 (f : ℤ[X]) (N : ℕ) :
    ∑ j ∈ Finset.range N, v219170 node f j * w607290 node ^ j + w607290 node ^ N * (f /ₘ w607290 node ^ N) = f := by
  induction N with
  | zero => simp [divByMonic_one]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have e := modByMonic_add_div (f /ₘ w607290 node ^ N) (w607290 node)
    rw [w492174 (Polynomial.Monic.pow (w420996 node) N) (w420996 node), ← pow_succ] at e
    have hd : v219170 node f N = (f /ₘ w607290 node ^ N) %ₘ w607290 node := rfl
    rw [← hd] at e
    linear_combination ih + w607290 node ^ N * e

theorem w148194 {f : ℤ[X]} (b : ℕ) (hf : f.natDegree < 2 * b * k) :
    ∑ j ∈ Finset.range (2 * b), v219170 node f j * w607290 node ^ j = f := by
  have hm : (w607290 node ^ (2 * b)).Monic := Polynomial.Monic.pow (w420996 node) _
  have h0 : f /ₘ w607290 node ^ (2 * b) = 0 := by
    rw [divByMonic_eq_zero_iff hm]
    refine degree_lt_degree ?_
    rw [Polynomial.Monic.natDegree_pow (w420996 node), w844962]
    simpa [mul_comm, mul_assoc, mul_left_comm] using hf
  have := w233801 node f (2 * b)
  rwa [h0, mul_zero, add_zero] at this

theorem w857258 (f : ℤ[X]) (j : ℕ) :
    ∑ i : Fin k, (v219170 node f j).coeff i • (Polynomial.X : ℤ[X]) ^ (i : ℕ) = v219170 node f j := by
  have hd : (v219170 node f j).degree < (k : ℕ) := by
    have := degree_modByMonic_lt (f /ₘ w607290 node ^ j) (w420996 node)
    rwa [degree_eq_natDegree (Polynomial.Monic.ne_zero (w420996 node)), w844962] at this
  simp_rw [smul_X_eq_monomial]
  rw [sum_fin (fun i c => monomial i c) (fun i => monomial_zero_right i) hd]
  exact sum_monomial_eq _

theorem w110355 (a : ℤ) : taylor a (Polynomial.X - C a) = Polynomial.X := by
  rw [map_sub, taylor_X, taylor_C, add_sub_cancel_right]

theorem w841876 (b : ℕ) (c : Fin (2 * b) × Fin k → ℤ) (mv : Fin (2 * b) × Fin k) :
    (w229600 node b *ᵥ c) mv = (taylor (node mv.2)
      (∑ w828903 : Fin (2 * b) × Fin k, c w828903 • ((Polynomial.X : ℤ[X]) ^ (w828903.2 : ℕ) * w607290 node ^ (w828903.1 : ℕ)))).coeff mv.1 := by
  simp only [mulVec, dotProduct, w229600, Matrix.of_apply, map_sum, map_smul, finset_sum_coeff, coeff_smul,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem w930205 (b : ℕ) (mv : Fin (2 * b) × Fin k) :
    ∑ w828903 : Fin (2 * b) × Fin k, w497977 node b w828903 mv • ((Polynomial.X : ℤ[X]) ^ (w828903.2 : ℕ) * w607290 node ^ (w828903.1 : ℕ)) =
      (Polynomial.X - C (node mv.2)) ^ (mv.1 : ℕ) * w391006 node mv.2 ^ (2 * b) := by
  set g := (Polynomial.X - C (node mv.2)) ^ (mv.1 : ℕ) * w391006 node mv.2 ^ (2 * b) with hg
  have w795580 : g.natDegree < 2 * b * k := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := mv.2.pos; omega⟩
    have hm := mv.1.isLt
    rw [hg, Polynomial.Monic.natDegree_mul (Polynomial.Monic.pow (monic_X_sub_C _) _)
      (Polynomial.Monic.pow (w598518 node _) _), Polynomial.Monic.natDegree_pow (monic_X_sub_C _),
      natDegree_X_sub_C, Polynomial.Monic.natDegree_pow (w598518 node _), w467190, Nat.add_sub_cancel,
      mul_one]
    have e : 2 * b * (k' + 1) = 2 * b * k' + 2 * b := by ring
    rw [e]
    omega
  rw [Fintype.sum_prod_type]
  simp only [w497977, Matrix.of_apply]
  rw [← hg]
  calc ∑ j : Fin (2 * b), ∑ i : Fin k, (v219170 node g j).coeff i • ((Polynomial.X : ℤ[X]) ^ (i : ℕ) * w607290 node ^ (j : ℕ))
      = ∑ j : Fin (2 * b), v219170 node g j * w607290 node ^ (j : ℕ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [← smul_mul_assoc]
        rw [← Finset.sum_mul, w857258]
    _ = g := by
        rw [Fin.sum_univ_eq_sum_range (fun j => v219170 node g j * w607290 node ^ j)]
        exact w148194 node b w795580

theorem w650179 (b : ℕ) :
    w229600 node b * w497977 node b = Matrix.of fun mv w998745 : Fin (2 * b) × Fin k =>
      if mv.2 = w998745.2 then
        w165934 (Polynomial.taylor (node mv.2) (w391006 node mv.2 ^ (2 * b))) (2 * b) (2 * b) mv.1 w998745.1
      else 0 := by
  ext mv w998745
  have hcol : (w229600 node b * w497977 node b) mv w998745 = (w229600 node b *ᵥ fun w828903 => w497977 node b w828903 w998745) mv := by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol, w841876, w930205, Matrix.of_apply]
  split_ifs with w573381
  · rw [← w573381, taylor_mul, taylor_pow, w110355, w165934, mul_comm]
  · have hmem : mv.2 ∈ Finset.univ.erase w998745.2 := Finset.mem_erase.mpr ⟨w573381, Finset.mem_univ _⟩
    have hsplit : w391006 node w998745.2 = (Polynomial.X - C (node mv.2)) * ∏ w ∈ (Finset.univ.erase w998745.2).erase mv.2,
        (Polynomial.X - C (node w)) := (Finset.mul_prod_erase _ (fun w => Polynomial.X - C (node w)) hmem).symm
    have hX : taylor (node mv.2) ((Polynomial.X - C (node w998745.2)) ^ (w998745.1 : ℕ) * w391006 node w998745.2 ^ (2 * b)) =
        Polynomial.X ^ (2 * b) * (taylor (node mv.2) (Polynomial.X - C (node w998745.2)) ^ (w998745.1 : ℕ) *
          taylor (node mv.2) (∏ w ∈ (Finset.univ.erase w998745.2).erase mv.2, (Polynomial.X - C (node w))) ^ (2 * b)) := by
      rw [hsplit, taylor_mul, taylor_pow, taylor_pow, taylor_mul, w110355]
      ring
    rw [hX, coeff_X_pow_mul', if_neg (not_le.mpr mv.1.isLt)]

theorem w005798 (p : ℤ[X]) (n : ℕ) : (w165934 p n n).det = p.coeff 0 ^ n := by
  rw [det_of_isLowerTriangular]
  · have hd : ∀ i : Fin n, w165934 p n n i i = p.coeff 0 := fun i => by
      simp [w165934, coeff_mul_X_pow']
    simp [hd]
  · intro i j hij
    have hij' : (i : ℕ) < j := hij
    simp [w165934, coeff_mul_X_pow', not_le.mpr hij']

theorem w439738 (hinj : Function.Injective node) (v : Fin k) : (w391006 node v).eval (node v) ≠ 0 := by
  unfold w391006
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hw).1 (hinj h).symm

theorem w151700 (hinj : Function.Injective node) (b : ℕ) :
    (w229600 node b * w497977 node b).det ≠ 0 := by
  have w150941 : w229600 node b * w497977 node b = blockDiagonal fun v =>
      w165934 (taylor (node v) (w391006 node v ^ (2 * b))) (2 * b) (2 * b) := by
    rw [w650179]
    ext mv w998745
    simp [blockDiagonal_apply]
  rw [w150941, det_blockDiagonal, Finset.prod_ne_zero_iff]
  intro v _
  rw [w005798, taylor_coeff_zero, eval_pow]
  exact pow_ne_zero _ (pow_ne_zero _ (w439738 node hinj v))

end w850916

open w850916

variable {k : ℕ} (node : Fin k → ℤ)

theorem w345197 {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ) (x y : Fin (2 * b) × Fin k) :
    |w229600 node b x y| ≤ (4 * H : ℤ) ^ (6 * k * b) :=
  w687068.w226171 node hH hn b x y

theorem w800887 {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ) (x y : Fin (2 * b) × Fin k) :
    |w497977 node b x y| ≤ (4 * H : ℤ) ^ (20 * k * b) :=
  w876612.w789055 node hH hn b x y

theorem w714590 (b : ℕ) :
    w229600 node b * w497977 node b = Matrix.of fun mv w998745 : Fin (2 * b) × Fin k =>
      if mv.2 = w998745.2 then
        w165934 (Polynomial.taylor (node mv.2) (w391006 node mv.2 ^ (2 * b))) (2 * b) (2 * b) mv.1 w998745.1
      else 0 :=
  w650179 node b

theorem w534267 (hinj : Function.Injective node) (b : ℕ) : Function.Injective (w229600 node b).mulVec := by
  refine Matrix.mulVec_injective_of_det_ne_zero fun h => w151700 node hinj b ?_
  rw [det_mul, h, zero_mul]

theorem w200525 (hinj : Function.Injective node) (b : ℕ) : Function.Injective (w497977 node b).mulVec := by
  refine Matrix.mulVec_injective_of_det_ne_zero fun h => w151700 node hinj b ?_
  rw [det_mul, h, mul_zero]

end w978382

end w920300.w403676

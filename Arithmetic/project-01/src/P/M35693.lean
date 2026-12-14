import P.M05691
import P.M02584
import P.M02744

namespace w595962

open w242173.K w439130.w611278 MvPolynomial w277889

variable {g M : ℕ}

private theorem w822243 {Λ D : Type} {f : Λ → ℂ} {a : ℂ} (h : HasSum f a) (n : Λ → D) (s : D → Finset Λ)
    (h1 : ∀ d, ∀ v ∈ s d, n v = d) (h2 : ∀ v, v ∉ s (n v) → f v = 0) : HasSum (fun d => ∑ v ∈ s d, f v) a := by
  refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 h).sigma fun d => ?_
  refine (hasSum_subtype_iff_indicator (s := {v | n v = d}) (f := f)).2 ?_
  rw [← Finset.sum_congr rfl fun v w573381 => Set.indicator_of_mem (s := {v | n v = d}) (h1 d v w573381) f]
  refine hasSum_sum_of_ne_finset_zero fun v w573381 => Set.indicator_apply_eq_zero.2 fun e => h2 v ?_
  rwa [show n v = d from e]

private theorem w618216 (hM : M ≠ 0) (N : ℤ) :
    ex (2 / M ^ 2) ^ (N % (M : ℤ) ^ 2).toNat = ex (2 * N / M ^ 2) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h0 : ((M : ℤ) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have h1 : (((N % (M : ℤ) ^ 2).toNat : ℕ) : ℂ) = N - M ^ 2 * (N / (M : ℤ) ^ 2 : ℤ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg N h0), Int.emod_def]
    push_cast
    rfl
  rw [ex, ← Complex.exp_nat_mul, h1, ← mul_one (Complex.exp _), ← w347996 (N / (M : ℤ) ^ 2), ex, ex,
    ← Complex.exp_add]
  congr 1
  field_simp
  ring

private theorem w928318 (v : Fin g → ℤ) (i : Fin g) : |v i| ≤ (v495401 v).degree := by
  have h : (v i + v i).natAbs ^ 2 ≤ (v495401 v).degree := Finsupp.le_degree s(i, i) (v495401 v)
  have h2 := (Nat.le_self_pow two_ne_zero _).trans h
  rw [Int.abs_eq_natAbs]
  omega

theorem w398678 (hM : M ≠ 0) (b : w935068 g M) : w935909 {ξ | w421579 (v348260 M ξ)}
    (w270997 M (ex (2 / M ^ 2)) b) fun ξ => w667951 M (v348260 M ξ) b := by
  intro ξ hξ
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  let c : (Fin g → ℤ) → ℂ := fun x => ex (2 / M ^ 2) ^ ((∑ i, x i * (b.2 i : ℕ)) % (M : ℤ) ^ 2).toNat
  let F : (Fin g → ℤ) → ℂ := fun x =>
    if ∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ) then c x * w759223 (v495401 x) ξ else 0
  have w573381 : ∀ l i, (M : ℂ) * w356441 (v749107 b) l i = v l i := fun l i => by
    simp only [w356441, v749107, v]
    push_cast
    field_simp
  have hinj : Function.Injective v := fun l l' h => funext fun i =>
    mul_left_cancel₀ (Nat.cast_ne_zero.2 hM : (M : ℤ) ≠ 0) (add_right_cancel (congrFun h i))
  have w220495 : ∀ l, w855666 b * term (v348260 M ξ) (v749107 b) l = F (v l) := fun l => by
    have hd : ∀ i, (M : ℤ) ∣ v l i - (b.1 i : ℕ) := fun i => ⟨l i, add_sub_cancel_right _ _⟩
    simp only [F, c, ite_eq_left hd]
    rw [w618216 hM, term, w294183 (w573381 l), w340837, mul_left_comm, mul_comm, w855666,
      ← w340837]
    congr 2
    simp only [dotProduct, w040329, v749107, v, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
    ring
  have h1 : HasSum (F ∘ v) (w667951 M (v348260 M ξ) b) := by
    have h := (w084119 hξ.2 (v749107 b) none).of_norm.hasSum.mul_left (w855666 b)
    rw [w360781 hξ.1, ← w722466 hξ.1]
    simpa only [Option.elim_none, one_mul, w197430, Function.comp_def, ← w220495] using h
  have h2 : HasSum F (w667951 M (v348260 M ξ) b) := (hinj.hasSum_iff fun x hx => ite_eq_right fun hd => by
    choose l hl using hd
    exact hx ⟨l, funext fun i => (sub_eq_iff_eq_add.1 (hl i)).symm⟩).1 h1
  have w354342 : ∀ {d : Sym2 (Fin g) →₀ ℕ} {x : Fin g → ℤ}, (∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2) →
      v495401 x = d := fun h => Finsupp.ext fun s => Sym2.ind (fun i j => (h i j).symm) s
  have h3 := w822243 h2 v495401 (fun d => {x ∈ Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-d.degree : ℤ) d.degree | (∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ)) ∧
        ∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2})
    (fun d x hx => w354342 (Finset.mem_filter.1 hx).2.2) fun x hx => ite_eq_right fun hd => hx
      (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (w928318 x i)),
        hd, fun _ _ => rfl⟩)
  convert h3 using 2 with d
  rw [MvPowerSeries.coeff_apply, w270997, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨-, hd, he⟩ := Finset.mem_filter.1 hx
  simp only [F, c, ite_eq_left hd, w354342 he]

end w595962

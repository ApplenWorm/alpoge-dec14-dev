import P.M75688
import P.M24090

namespace w595962

open w242173.K w242173.K.w561525 Matrix w807688 w357067.K

def w744872 (s g L i : ℕ) : ℕ := L / s ^ g / s ^ i % s

def w625787 (s g L i : ℕ) : ℕ := L % s ^ g / s ^ i % s

def v325453 (s g : ℕ) (f f' : ℕ → ℕ) : ℕ :=
  ((List.range g).map fun i => f' i * s ^ i).sum + s ^ g * ((List.range g).map fun i => f i * s ^ i).sum

def w930221 (g N M : ℕ) {R : Type} [CommRing R] (ζ : R) (W : ℕ → ℕ → R) (L B : ℕ) : Prop :=
  let u := fun i => M / N * w744872 N g B i
  let u' := fun i => M / N * w625787 N g B i
  let l := w744872 (N * M) g L
  let l' := w625787 (N * M) g L
  W L B * ζ ^ ((List.range g).map fun i => u' i * l i + M * ((l i + u i) / M * ((l' i + u' i) % M))).sum =
    ζ ^ ((List.range g).map fun i => u i * l' i + M ^ 2 * ((l i + u i) / M * ((l' i + u' i) / M)) +
      M * ((l' i + u' i) / M * ((l i + u i) % M))).sum *
        W (v325453 (N * M) g (fun i => (l i + u i) % M) fun i => (l' i + u' i) % M) 0

variable {g N M s : ℕ}

theorem w894966 (f : ℕ → ℕ) : ((List.range g).map f).sum = ∑ i : Fin g, f i := Finset.sum_range f

theorem w753958 (b : w529675 (Fin g) s) (i : Fin g) :
    w744872 s g (w865754 b) i = b.1 i ∧ w625787 s g (w865754 b) i = b.2 i :=
  ⟨congrArg (fun c : w529675 (Fin g) s => (c.1 i : ℕ)) ((w899098 g s).symm_apply_apply b),
    congrArg (fun c : w529675 (Fin g) s => (c.2 i : ℕ)) ((w899098 g s).symm_apply_apply b)⟩

theorem w052982 {f f' : ℕ → ℕ} (b : w529675 (Fin g) s) (h : ∀ i : Fin g, f i = b.1 i ∧ f' i = b.2 i) :
    v325453 s g f f' = w865754 b := by
  simp [v325453, w894966, w865754, finFunctionFinEquiv_apply, h]

theorem w125004 [NeZero M] (hM : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) {W : ℕ → ℕ → ℂ}
    (w697876 : ∀ r : w529675 (Fin g) M, w071700 M Ω r = W (v325453 (N * M) g (w744872 M g (w865754 r))
      (w625787 M g (w865754 r))) 0) (l : w529675 (Fin g) (N * M)) (b : w529675 (Fin g) N) :
    w930221 g N M (ex (1 / M ^ 2)) W (w865754 l) (w865754 b) ↔
      v779970 N Ω (v422919 M (up l)) b = W (w865754 l) (w865754 b) := by
  obtain ⟨j, hj⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (hj ▸ NeZero.ne M)
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have M₁ : (M : ℝ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have d : M / N = j := by rw [hj, Nat.mul_div_cancel_left _ N₀.bot_lt]
  let r : w529675 (Fin g) M := (fun i => Fin.ofNat M (l.1 i + j * b.1 i), fun i => Fin.ofNat M (l.2 i + j * b.2 i))
  let q : (Fin g → ℤ) × (Fin g → ℤ) :=
    (fun i => ((l.1 i + j * b.1 i) / M : ℕ), fun i => ((l.2 i + j * b.2 i) / M : ℕ))
  have w348245 (c : ℕ) : (c : ℝ) / N = j * c / M := by
    rw [div_eq_div_iff N₁ M₁, hj]
    push_cast
    ring
  have one (a c : ℕ) : (M : ℝ)⁻¹ * ((a : ℤ) : ℝ) + c / N = ((a + j * c) % M : ℕ) / M + (((a + j * c) / M : ℕ) : ℤ) := by
    have : (((a + j * c) % M : ℕ) : ℝ) + M * ((a + j * c) / M : ℕ) = a + j * c := by exact_mod_cast Nat.mod_add_div _ M
    rw [w348245, Int.cast_natCast, Int.cast_natCast]
    field_simp
    linarith
  have e : v422919 M (up l) + v749107 b = v749107 r + w502884 q := Prod.ext (funext fun i => one _ _) (funext fun i => one _ _)
  have power (n : ℕ) (t : ℂ) : ex t ^ n = ex (n * t) := by rw [ex, ex, ← Complex.exp_nat_mul, mul_left_comm]
  have col := w697876 r
  simp only [v325453, w894966, w753958] at col
  simp only [w930221, v325453, w894966, w753958, d]
  erw [← col]
  rw [eq_comm, ← div_eq_iff (pow_ne_zero _ (w384488 _))]
  refine iff_of_eq (congrArg (· = _) ?_)
  rw [div_eq_iff (pow_ne_zero _ (w384488 _)), w791820 h, v159054, e, w458608 h, ← w158689, ← w958366, ← mul_assoc,
    ← w958366, mul_right_comm, power, power, ← w958366, w071700]
  congr 2
  simp only [sym, dotProduct, v749107, w348245, v422919, w502884, up, q, r, Fin.val_ofNat, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, Int.cast_natCast, Nat.cast_sum, Int.cast_sum, Int.cast_mul, Complex.ofReal_sub,
    Complex.ofReal_sum, Complex.ofReal_one, one_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize (l.1 i + j * b.1 i) / M = a, (l.2 i + j * b.2 i) / M = a', (l.1 i + j * b.1 i) % M = c,
    (l.2 i + j * b.2 i) % M = c'
  push_cast
  field_simp
  ring

theorem v219035 [NeZero M] {ζ : w340002} :
    IsPrimitiveRoot ζ (2 * M ^ 2) ↔ ∃ e : w340002 →+* ℂ, e ζ = ex (1 / M ^ 2) := by
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have p : IsPrimitiveRoot (ex (1 / M ^ 2)) (2 * M ^ 2) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * M ^ 2)) using 1
    rw [ex]
    congr 1
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => (h ▸ p).of_map_of_injective e.injective⟩
  have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, he⟩ := (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ ζ).ge (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _),
        Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos _), minpoly.aeval]⟩)
  exact ⟨e, he⟩

theorem w323692 : ∃ D T : ℕ → ℕ, Computable D ∧ Computable T ∧ ∀ (g N M : ℕ) (W : ℕ → ℕ → w340002) (y : ℕ → w340002),
    M ≠ 0 → 8 ∣ N → N ∣ M →
    (∀ j < M ^ g * M ^ g, y j = W (v325453 (N * M) g (w744872 M g j) (w625787 M g j)) 0) →
    (v322236 (g := g) (N := N) (M := M) (s := N * M) (fun l b => W (w865754 l) (w865754 b)) ↔
      ∃ ζ, IsPrimitiveRoot ζ (2 * M ^ 2) ∧ ((w313887 fun b => y (w899098 g M b) ≠ 0) ∧
        w273579 ζ (D (g + M)) (T (g + M)) fun b => y (w899098 g M b)) ∧
        ∀ L < (N * M) ^ g * (N * M) ^ g, ∀ B < N ^ g * N ^ g, w930221 g N M ζ W L B) := by
  obtain ⟨D, hD, null⟩ := w212951
  obtain ⟨A, hA, -, w837217⟩ := w196953.w711585
  refine ⟨D, fun n => A n * (D n + 1), hD, Primrec.nat_mul.to_comp.comp hA (Computable.succ.comp hD),
    fun g N M W y M₀ w376869 hM hy => ?_⟩
  have := NeZero.mk M₀
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero M₀ hM⟩
  have val (Ω) (c : w529675 (Fin g) M) : w385834 Ω (w123946.v382633 (w123946.w837989 c)) = w071700 M Ω c :=
    congrArg _ (by ext <;> simp [v749107, w123946.v382633, w123946.w837989])
  have rule {e : w340002 →+* ℂ} {κ ζ} (w568087 : κ ≠ 0) (L B) :
      w930221 g N M (e ζ) (fun L B => κ * e (W L B)) L B ↔ w930221 g N M ζ W L B := by
    simp only [w930221]
    rw [mul_assoc, mul_left_comm _ κ, mul_right_inj' w568087, ← map_pow, ← map_pow, ← map_mul, ← map_mul, e.injective.eq_iff]
  refine ⟨fun ⟨e, Ω, κ, h, w568087, w⟩ => ?_, fun ⟨ζ, p, ⟨w794211, w228561⟩, w⟩ => ?_⟩
  · obtain ⟨ε, hε⟩ := w286251 e
    have z : e (ε (1 / M ^ 2)) = ex (1 / M ^ 2) := (hε _).trans (by simp)
    have col (r : w529675 (Fin g) M) : w071700 M Ω r = κ * e (W (v325453 (N * M) g (w744872 M g (w865754 r))
        (w625787 M g (w865754 r))) 0) := by
      have le := Nat.le_mul_of_pos_left M (NeZero.pos N)
      have := w (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) 0
      beta_reduce at this
      rw [w791820 h, v159054, show v749107 (0 : w529675 (Fin g) N) = 0 by ext <;> simp [v749107], ← w052982 (s := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) (w753958 r),
        ← w052982 (f := 0) (f' := 0) 0 (by simp)] at this
      refine (congrArg (w385834 Ω) (w971033 r)).trans (.trans (b := w385834 Ω (v422919 M (up (m := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le)))) rfl ?_)
      simpa [sym, v325453, ex] using this
    have v (r : w529675 (Fin g) M) : w385834 Ω (w123946.v382633 (w123946.w837989 r)) = κ * e (y (w899098 g M r)) := by
      rw [val, hy _ (w899098 g M r).2]
      exact col r
    refine ⟨_, v219035.2 ⟨e, z⟩, ⟨fun b => (w196953.w986028 (w376869.trans hM) M₀ h b).imp fun c o =>
      ⟨o.1, fun q => o.2 (by rw [v, q, map_zero, mul_zero])⟩, fun l le x hx => ?_⟩, fun L hL B hB => ?_⟩
    · have := w837217 g M l (.trans (by decide) (w376869.trans hM)) M₀ (fun m => e (x m)) (fun P lt => by
        simpa only [← z, w357067.K.row, map_zpow₀, map_sum, map_mul, map_zero] using congrArg e (hx P (Nat.cast_le.2
          (lt.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))))) Ω h
      simp only [w196953.w733006, v, Finset.prod_mul_distrib, mul_left_comm _ (∏ _ : Fin l, κ), ← Finset.mul_sum, ← map_prod,
        ← map_mul, ← map_sum] at this
      exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun _ _ => w568087))
    · obtain ⟨l, hl⟩ := (w899098 g (N * M)).surjective ⟨L, hL⟩
      obtain ⟨b, hb⟩ := (w899098 g N).surjective ⟨B, hB⟩
      obtain rfl : w865754 l = L := congrArg Fin.val hl
      obtain rfl : w865754 b = B := congrArg Fin.val hb
      exact (rule w568087 _ _).1 (z ▸ (w125004 hM h col l b).2 (w l b))
  obtain ⟨e, z⟩ := v219035.1 p
  obtain ⟨κ, Ω, w568087, h, v⟩ := null g M w340002 e ζ z (w376869.trans hM) M₀ _ w794211 fun l le x hx => w228561 l le x fun P _ => hx P le_top
  exact ⟨e, Ω, κ, h, w568087, fun l b => (w125004 (W := fun L B => κ * e (W L B)) hM h (fun r => (val Ω r).symm.trans
    ((v r).trans (congrArg (κ * e ·) (hy _ (w899098 g M r).2)))) l b).1 (z ▸ (rule w568087 _ _).2 (w _ (w899098 g _ l).2 _ (w899098 g _ b).2))⟩

end w595962

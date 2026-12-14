import P.M71210

set_option autoImplicit false
noncomputable section
namespace w581521.w011635
open Matrix Finset
variable {n Q : ℕ} {ψ a e : M n ℚ} {A C : Subalgebra ℚ (M n ℚ)} {U : Fin 2 → Submodule ℚ (M n ℚ)} {Ψ : M n (MvPolynomial (Fin n × Fin n) ℚ)}
  {S S' : Set (M n ℚ)}
def w179820 (Q : ℕ) (A : Subalgebra ℚ (M n ℚ)) : Prop := ∃ r ≤ Q, ∃ b b' : Fin r → M n ℚ, w779472 A.toSubmodule b b' ∧ ∀ i, w391041 7 Q (b i) ∧ w391041 7 Q (b' i)
variable (g₀ : w299695.w524132 Q) (w824767 : n * n ≤ Q) (lin : w361084)
include g₀ w824767 lin
theorem w003531 (f : w710034 ψ a e A C U Ψ) (w131807 : w179820 Q (B a)) (w975141 : w179820 Q A) (w782478 : ∀ x ∈ C, x ∈ Submodule.span ℚ {y | y ∈ C ∧ w391041 6 Q y})
    (w302158 : w391041 0 Q e) (w631462 : ∀ i j m, ((Ψ i j).coeff m).den ≤ Q) : ∃ (S S' : Set (M n ℚ)) (c₀ : ℕ),
    (∀ x ∈ S ∪ S', w391041 15 Q x) ∧ c₀ ≤ w299695.E 8 Q ∧ S ⊆ B a ∧ S' ⊆ A ∧ 0 < c₀ ∧
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [StarRing R] [Algebra ℝ R] [Module.Finite ℝ R] [Nontrivial R] (κ : M n ℚ →ₗ[ℚ] R) q Λ₀ Λ E tr,
    w940399 ψ a κ → w574571 q Λ₀ Λ E tr → 0 < q → c₀ ∣ q → (∀ x ∈ S, q • κ x ∈ Λ₀ ∧ tr (κ x) ≤ q) → (∀ x ∈ S', q • κ x ∈ Λ) →
    ∀ (N : ℕ) (g u : R), 0 < N → g = 1 + (q ^ 8 * N) • u → u ∈ Λ → star g * g = 1 → g * star g = 1 → g * (1 - κ e) = 1 - κ e →
    (∀ c ∈ C, e * c * e = c → κ c ∈ E ∧ star g * κ c * g ∈ E) → ∃ G, ∃ v ∈ Λ, G = 1 + N • v ∧ star G * G = 1 ∧ G * κ e = g * κ e ∧
      (∀ c ∈ C, Commute (κ c) G) ∧ ∀ j (W : Submodule ℚ R), (∀ z, (∀ y, Commute y z) → ∀ y ∈ U j, (z + star z) * κ y ∈ W) →
        ∀ x ∈ U j, G * κ x * star G ∈ W := by
  have sk := f.fx.sk
  obtain ⟨AB, w450218, w046811, w803620⟩ := f.le
  obtain ⟨e1, e2, w164545⟩ := f.w221971
  obtain ⟨_, lb, b, b', hb, w582664⟩ := w131807
  obtain ⟨ν, n1, w570428, w384013⟩ := w266718 g₀ w824767 lin f.fx lb hb w582664
  obtain ⟨w484959, -, c, c', hc, w688360⟩ := w975141
  let C₀ := C.toSubmodule ⊓ LinearMap.eqLocus (LinearMap.mulLeftRight ℚ (e, e)) .id
  have w849597 : ∀ x ∈ C₀, v201174 ψ x ∈ C₀ := fun x p => ⟨f.w849597 x p.1, by
    simpa only [sk.mul, e2, ← mul_assoc] using! congrArg (v201174 ψ) (show e * x * e = x from p.2)⟩
  have w046106 : w982008 C₀ := fun x p h => by_contra fun z => (f.pos x p.1 p.2 z).ne' ((trace_mul_comm _ _).trans (h _ (w849597 x p)))
  obtain ⟨_, d, hd, d0⟩ := w745450 (U := C₀) (v201174 ψ) w849597 sk.w396367 (fun x y => by rw [← sk.v159054, sk.mul, sk.w396367]) w046106
  have w852854 : Submodule.span ℚ {y | y ∈ C₀ ∧ w391041 8 Q y} = C₀ := le_antisymm (Submodule.span_le.2 fun _ p => p.1) fun x p => by
    rw [← show e * x * e = x from p.2]
    refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (LinearMap.mulLeftRight ℚ (e, e)) _)).2 (fun y r => ?_) (w782478 x p.1))
    exact Submodule.subset_span ⟨⟨C.mul_mem (C.mul_mem w164545 r.1) w164545, show e * (e * y * e) * e = e * y * e by
      rw [← mul_assoc, ← mul_assoc, e1, mul_assoc, e1]⟩, v817012 g₀ w824767 (v817012 g₀ w824767 w302158.mono r.2) w302158.mono⟩
  obtain ⟨_, ld, d₁, d₂, hd₁, sd⟩ := w182163 g₀ w824767 lin w852854 w046106 fun _ p => p.2
  have w579066 : ∀ i, 0 < (v201174 ψ (d i) * d i).trace⁻¹ := fun i => inv_pos.2 (f.pos _ (hd.m i).1 (hd.m i).2 fun z => d0 i (by simp [z]))
  generalize hw : (fun i => (v201174 ψ (d i) * d i).trace⁻¹) = w
  simp only [congrFun hw] at hd w579066
  have w013515 : ∀ y, (∀ x ∈ A, Commute x y) → ∀ x ∈ C₀, y * x ∈ C₀ ∧ x * y ∈ C₀ := fun y p x r => by
    have : e * x * e = x := r.2
    exact ⟨⟨C.mul_mem (f.w067924 y p).1 r.1, show e * (y * x) * e = y * x by
      rw [← mul_assoc, (f.w067924 y p).2, mul_assoc y, mul_assoc y, this]⟩, C.mul_mem r.1 (f.w067924 y p).1, show e * (x * y) * e = x * y by
      rw [← mul_assoc, mul_assoc _ y, ← (f.w067924 y p).2, ← mul_assoc, this]⟩
  have w282952 : ∀ x, ∑ i, d i * x * w i • v201174 ψ (d i) ∈ A := fun x => w742459 f.nd fun y p => (hd.w067924 (w013515 y p) x).symm
  have w187344 : ∀ i, d i ∈ B a ∧ w i • v201174 ψ (d i) ∈ B a := fun i => ⟨w450218 (hd.m i).1, w450218 (hd.m' i).1⟩
  obtain ⟨c₁, c1, hc1, s1⟩ : ∃ c₁ : ℕ, 0 < c₁ ∧ (∀ i : (Fin w484959 ⊕ Fin w484959) × Fin n × Fin n, ∃ z : ℤ, c₁ • i.1.elim c c' i.2.1 i.2.2 = z) ∧
      c₁ = (w299695.E 7 Q).factorial := ⟨_, Nat.factorial_pos _, fun ⟨i, j, l⟩ => w306437 (by
        cases i; exacts [((w688360 _).1 j l).2, ((w688360 _).2 j l).2]), rfl⟩
  let c₂ := fun _ : Fin n × Fin n => Q.factorial
  have c2 : ∀ i, 0 < c₂ i := fun _ => Q.factorial_pos
  have w009678 := fun i : Fin n × Fin n => w624509 (w631462 i.1 i.2)
  refine ⟨{1, ∑ i, w i • v201174 ψ (d i) * d i} ∪ (Set.range b ∪ Set.range fun i => b' i * ν), Set.range c ∪ (Set.range c' ∪ Set.range
    fun j => ∑ i, d i * c' j * w i • v201174 ψ (d i)), 3 * (c₁ * ∏ i, c₂ i), ?_, ?_, ?_, ?_,
    mul_pos three_pos (mul_pos c1 (prod_pos fun i _ => c2 i)), ?_⟩
  · rintro _ (((rfl | rfl) | ⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact w313712 g₀
    · exact (congrArg (w391041 15 Q) (hd.symm.v745273 hd₁.symm (LinearMap.mul ℚ _))).mpr (v648556 g₀ ld fun i => v817012 g₀ w824767 (sd i).2 (sd i).1.2.mono)
    · exact (w582664 i).1.mono
    · exact (v817012 g₀ w824767 (w582664 i).2.mono w384013).mono
    · exact (w688360 i).1.mono
    · exact (w688360 i).2.mono
    exact (congrArg (w391041 15 Q) (hd.w333256 hd₁ (c' i))).mpr (v648556 g₀ ld fun j => v817012 g₀ w824767 (v817012 g₀ w824767 (sd j).1.2 (w688360 i).2.mono).mono (sd j).2)
  · rw [s1, prod_const, card_univ]
    exact w299695.v791119 g₀ (w299695.Le.mono (j := 6) (.mul .v952775 (.mul (.v576702 (.v570375 le_rfl)) (.pow (.v576702 (.v570375 (w299695.w633640 7 Q)))
      (.v570375 (w299695.w718892 7 (by simpa using w824767)))))))
  · rintro _ ((rfl | rfl) | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [one_mem _, sum_mem fun i _ => mul_mem (w187344 i).2 (w187344 i).1, hb.m i, (B a).mul_mem (hb.m' i) (w570428 a (Commute.refl a))]
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [hc.m i, hc.m' i, w282952 _]
  intro R _ _ _ _ _ _ κ q Λ₀ Λ E tr k r q0 w269440 hS hS' N g u w314287 eg w266173 g1 g2 w731638 w269027
  obtain ⟨Z, _, _, _, _, _, _, τ, inj, w020667⟩ := w106707 R
  obtain ⟨s, π, t, hT⟩ := w456816 f.fx hb n1 w570428 k inj w020667
  obtain ⟨q', hq⟩ := (dvd_mul_right _ _).trans w269440
  have w641148 : ∀ x ∈ _, ∀ j, 2 * tr (κ x) < (q ^ (j + 2) * N : ℕ) := fun x p j => (mul_le_mul_of_nonneg_left (hS x p).2 two_pos.le).trans_lt (by
    have := mul_pos (pow_pos q0 j) w314287
    have : 3 ≤ q := by omega
    exact_mod_cast (by rw [pow_add, mul_right_comm, sq]; nlinarith : 2 * q < q ^ (j + 2) * N))
  let O := Λ.comap (algebraMap Z R)
  have cm : ∀ {j}, c j ∈ B a ∧ c' j ∈ B a := ⟨AB (hc.m _), AB (hc.m' _)⟩
  have T1 : ∀ x y, (s (x * y)).trace = (s (y * x)).trace := fun x y => by rw [t.w942729, t.w942729, trace_mul_comm]
  have w074002 : ∀ x ∈ Λ, q ^ 2 • (s x).trace ∈ O := fun x p => by
    obtain ⟨A, A', i, i', h⟩ := r.w391106
    refine (h _).2 ?_
    rw [← Algebra.commutes, mul_assoc, i', mul_one, ← one_mul x, ← i, mul_assoc, T1, map_nsmul, hT, smul_sum]
    refine sum_mem fun i _ => ?_
    simpa only [smul_mul_assoc, mul_smul_comm, smul_smul, sq] using
      mul_mem (mul_mem (hS _ (.inr (.inl ⟨i, rfl⟩))).1 ((h x).1 p)) (hS _ (.inr (.inr ⟨i, rfl⟩))).1
  have w561525 : ∀ y ∈ _, ∀ x ∈ Λ, q ^ 3 • (s (κ y * x)).trace ∈ O := fun y p x m => by
    simpa only [smul_mul_assoc, map_nsmul, trace_smul, smul_smul, ← pow_succ] using w074002 _ (mul_mem (hS' y p) m)
  have w276988 : ∀ (z : Fin w484959 → Z) j, (∀ i, q ^ j • z i ∈ O) → q ^ (j + 1) • π (∑ i, z i • up Z (c i)) ∈ Λ := fun z j h => by
    simpa only [map_sum, map_smul, t.pu cm.1, smul_sum, map_nsmul, smul_mul_smul_comm, ← pow_succ, ← Algebra.smul_def] using
      Λ.sum_mem (t := univ) fun i _ => mul_mem (show algebraMap Z R _ ∈ Λ from h i) (hS' _ (.inl ⟨i, rfl⟩))
  have w752463 : ∀ (i : Fin w484959 ⊕ Fin w484959) j l, q • up Z (i.elim c c') j l ∈ O := fun i j l => by
    obtain ⟨_, rfl⟩ := ((dvd_mul_right _ _).mul_left 3).trans w269440
    obtain ⟨z, h⟩ := hc1 (i, j, l)
    rw [mul_comm, mul_smul, w157589, ← map_nsmul, h, map_intCast]
    exact nsmul_mem (intCast_mem O z) _
  have sc : ∀ {y x}, y ∈ B a → Commute (κ y) x → Commute (up Z y) (s x) := fun p h =>
    (t.sl p _).1.symm.trans ((congrArg s h).trans (t.sl p _).2)
  have ex : ∀ x, (∀ y, (∀ x ∈ A, Commute x y) → Commute (κ y) x) → ∑ j, (s (κ (c' j) * x)).trace • up Z (c j) = s x := fun x h => by
    simpa only [t.sl cm.2] using hc.w387721 fun y p => (sc (w450218 (f.w067924 y p).1) (h y p)).symm
  obtain ⟨P, hP⟩ : ∃ P : R →+ R, ∀ x, ∑ i, κ (w i • v201174 ψ (d i)) * (x * κ (d i)) = P x := ⟨AddMonoidHom.mk'
    (fun x => ∑ i, κ (w i • v201174 ψ (d i)) * (x * κ (d i))) fun x y => by
    simp only [mul_add, add_mul, sum_add_distrib], fun _ => rfl⟩
  have w047994 : ∀ x ∈ Λ, q ^ 4 • P x ∈ Λ := fun x m => by
    rw [← t.w603763 (P x), ← ex _ fun y p => ?_]
    · refine w276988 _ 3 fun j => ?_
      convert w561525 _ (.inr (.inr ⟨j, rfl⟩)) x m using 2
      simp only [← hP, mul_sum, sum_mul, map_sum, trace_sum, k.mul (w187344 _).1 (mul_mem cm.2 (w187344 _).2), k.mul cm.2 (w187344 _).2, mul_assoc,
        T1 (κ (d _))]
    have : ∑ i, κ (y * w i • v201174 ψ (d i)) * (x * κ (d i)) = ∑ i, κ (w i • v201174 ψ (d i)) * (x * κ (d i * y)) :=
      hd.symm.w780968 (((LinearMap.mul ℚ R).compl₂ (LinearMap.mulLeft ℚ x)).compl₁₂ κ κ) (w013515 y p)
    simpa only [Commute, SemiconjBy, ← hP, mul_sum, sum_mul, mul_assoc, k.mul (w450218 (f.w067924 y p).1) (w187344 _).2,
      k.mul (w187344 _).1 (w450218 (f.w067924 y p).1)] using this
  have w187119 : g ∈ Λ := eg ▸ add_mem (one_mem _) (nsmul_mem w266173 _)
  have sg : star g = 1 + (q ^ 8 * N) • star u := by rw [eg, star_add, star_one, star_nsmul]
  have w153652 : ∀ x ∈ C₀, Commute (κ x) g := fun x p => by
    obtain ⟨-, -, j, hj⟩ := r.st _ (add_mem (mul_mem (w047994 _ (r.st u w266173).1) w187119) (nsmul_mem (mul_mem (w047994 1 (one_mem _)) w266173) q))
    have := w612381 r.w684822 r.pos (w := w) (k := fun i => κ (d i)) (k' := fun i => star g * κ (d i) * g) (N := q ^ 3 * N) (t := -j)
      (fun i => ⟨w579066 i, (w269027 _ (hd.m i).1 (hd.m i).2).1, (w269027 _ (hd.m i).1 (hd.m i).2).2, by
        simp only [star_mul, star_star, mul_assoc, r.w525304 (star g), g2, mul_one, ← mul_assoc g, one_mul]⟩) (by
        have p1 := hP 1
        have p2 := congrArg (· * g) (hP (star g))
        simp only [map_smul, k.st (w187344 _).1, one_mul, sum_mul, mul_assoc _ _ g] at p1 p2
        simp only [mul_assoc _ _ g, p1, p2, Int.cast_neg, ← hj, mul_neg, ← nsmul_eq_mul, ← map_nsmul tr, ← map_sub, ← map_neg]
        rw [sg, map_add, add_mul, show P 1 * g = P 1 + (q ^ 8 * N) • (P 1 * u) by
          rw [eg, mul_add, mul_one, mul_smul_comm]]
        simp only [smul_mul_assoc, map_nsmul P]
        congr 1
        module) (by simpa only [map_sum, k.mul (w187344 _).2 (w187344 _).1, map_smul, k.st (w187344 _).1] using w641148 _ (.inl (.inr rfl)) 1)
    rw [← hd.e x p, map_sum]
    refine Commute.sum_left _ _ _ fun i _ => map_smul κ _ _ ▸ Commute.smul_left ?_ _
    simpa only [← mul_assoc, g2, one_mul] using! (congrArg (g * ·) (this i)).symm
  have w763331 := mul_pos (pow_pos q0 8) w314287
  have w916319 : ∀ {x}, Commute x g → Commute x u := fun h => w772506 w763331 (by
    simpa only [eg, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using h.eq)
  have w198004 : u * κ e = u := (sub_eq_zero.1 (w772506 w763331 (by
    rwa [eg, add_mul, one_mul, smul_mul_assoc, add_eq_left, mul_one_sub, ← smul_zero (q ^ 8 * N)] at w731638))).symm
  have w780557 := ex u fun y p => by
    have h1 := w916319 (w153652 e ⟨w164545, show e * e * e = e by rw [e1, e1]⟩)
    have h2 := (w916319 (w153652 _ (w013515 y p e ⟨w164545, show e * e * e = e by rw [e1, e1]⟩).1)).eq
    rwa [k.mul (w450218 (f.w067924 y p).1) (w450218 w164545), mul_assoc, h1.eq, w198004, ← k.mul (w450218 (f.w067924 y p).1) (w450218 w164545), ← (f.w067924 y p).2,
      k.mul (w450218 w164545) (w450218 (f.w067924 y p).1), ← mul_assoc, w198004] at h2
  have w223984 : ∀ i j, (q ^ 4 • s u) i j ∈ O := fun i j => by
    simpa only [← w780557, Matrix.smul_apply, Matrix.sum_apply, smul_sum, smul_mul_smul_comm, ← pow_succ, smul_eq_mul] using!
      O.sum_mem (t := univ) fun l _ => mul_mem (w561525 _ (.inr (.inl ⟨l, rfl⟩)) u w266173) (w752463 (.inl l) i j)
  have y2 : ∀ i j, (q ^ 5 • (s u + w199037 (s u))) i j ∈ O := fun i j => by
    have : q • star ((q ^ 4 • s u) i j) ∈ O := by
      simpa only [← algebraMap_star_comm, ← map_nsmul] using! (r.st _ (w223984 i j)).1
    simpa only [Matrix.smul_apply, Matrix.add_apply, smul_add, star_nsmul, smul_smul, ← pow_succ'] using!
      add_mem (nsmul_mem (w223984 i j) q) this
  have w158012 : a ∈ B a := Commute.refl a
  obtain ⟨l, hl⟩ := w020667 (κ a) (k.w020667 _ fun y p => (k.mul p w158012).symm.trans ((congrArg κ (Commute.symm p)).trans (k.mul w158012 p)))
  have a1 : ∀ x, up Z a * s x = l • s x ∧ s x * up Z a = l • s x := fun x => by
    simp only [← (t.sl w158012 x).1, ← (t.sl w158012 x).2, ← hl, ← Algebra.commutes, ← Algebra.smul_def, map_smul, and_self]
  have a2 : ∀ x, up Z a * w199037 (s x) = -l • w199037 (s x) := fun x => by
    simpa only [map_mul, w383175, w186861, show star l = -l from inj (by
      rw [algebraMap_star_comm, map_neg, hl, ← k.st w158012, f.fx.as, map_neg])] using congrArg w199037 (a1 x).1
  have w802905 : ∀ x y, s x * w199037 (s y) = 0 := fun x y => by
    refine (((f.fx.w397363 a fun _ p => Commute.symm p).2 f.fx.a0).map (up Z)).mul_right_eq_zero.1 (w772506 two_pos ?_)
    have := mul_assoc (s x) (up Z a) (w199037 (s y))
    rw [(a1 x).2, a2, smul_mul_assoc, mul_smul_comm, neg_smul] at this
    rw [← mul_assoc, (a1 x).1, smul_mul_assoc, two_smul, smul_zero, add_eq_zero_iff_eq_neg, ← this]
  have w538570 : ∀ x y, w199037 (s x) * s y = 0 := fun x y => by simpa only [map_mul, w534740, map_zero] using congrArg w199037 (w802905 x y)
  have w537118 : ∀ x, Commute (up Z a) (s x) := fun x => (a1 x).1.trans (a1 x).2.symm
  obtain ⟨x, hx⟩ : ∃ x, (q ^ 8 * N) • u = x := ⟨_, rfl⟩
  have m1 : (1 + s (star x)) * (1 + s x) = 1 := by
    have : star x + x + star x * x = 0 := by
      rw [eg, hx, star_add, star_one] at g1
      linear_combination (norm := noncomm_ring) g1
    have := congrArg s this
    rw [map_add, map_add, t.w942729, map_zero] at this
    linear_combination (norm := noncomm_ring) this
  have d2 : (1 + w199037 (s x)).det = star (1 + s x).det := by
    rw [show 1 + w199037 (s x) = w199037 (1 + s x) by rw [map_add, map_one]]; exact ((starRingEnd Z).map_det _).symm
  have d1 : (1 + s x).det = 1 := by
    obtain ⟨z, m, h⟩ := w756253 w223984 (q ^ 4 * N)
    rw [smul_smul, mul_right_comm, ← pow_add, ← map_nsmul, hx] at h
    obtain ⟨-, -, j, hj⟩ := r.st _ m
    refine inj ((w612381 r.w684822 r.pos (w := fun _ : Unit => 1) (k := fun _ => algebraMap Z R 1) (N := q ^ 4 * N) (t := -j) (fun _ =>
      ⟨one_pos, (r.w481399 _ fun _ => (Algebra.commutes _ _).symm).1, (r.w481399 _ fun _ => (Algebra.commutes _ _).symm).1, by
        simp only [← algebraMap_star_comm, ← map_mul, ← d2]
        rw [← sk.det, map_add, sk.v122109, ← t.w954539, ← det_mul, m1, det_one, star_one, one_mul]⟩) ?_ ?_ ()).symm)
    · simp only [h, univ_unique, sum_singleton, map_one, star_one, one_smul, one_mul, map_add, map_nsmul, hj, Int.cast_neg]
      push_cast; ring
    simpa only [univ_unique, sum_singleton, map_one, star_one, one_smul, one_mul, k.one] using w641148 _ (.inl (.inl rfl)) 2
  have w694113 : 1 + s x + w199037 (s x) = 1 + (q ^ 3 * N) • q ^ 5 • (s u + w199037 (s u)) := by
    simp only [← hx, map_nsmul]; module
  have w379932 : s x * up Z e = s x := by rw [← (t.sl (w450218 w164545) x).2, ← hx, smul_mul_assoc, w198004]
  obtain ⟨h1, h2, h3, h4⟩ := f.pull (O := O) τ (fun z m => ⟨(isIntegral_algHom_iff (algebraMap Z R).toIntAlgHom inj).1 (r.st _ m).2.1,
    fun h => by_contra fun z0 => by
      obtain ⟨v, w573381⟩ := (r.w481399 _ fun _ => (Algebra.commutes z _).symm).2 m ((map_ne_zero_iff _ inj).2 z0)
      obtain ⟨z', hz⟩ := w020667 ↑v⁻¹ fun y => Commute.units_inv_right (w573381 ▸ (Algebra.commutes z y).symm)
      simpa [h] using congrArg τ (inj (by rw [map_mul, hz, ← w573381, v.mul_inv, map_one]) : z * z' = 1)⟩)
    (y := (q ^ 2 * q' * N) • q ^ 5 • (s u + w199037 (s u))) rfl (by rw [w694113, smul_smul 3, pow_succ q 2]; congr 2; rw [hq]; ring)
    (fun i j => nsmul_mem (y2 i j) _) (w802905 x x) (a1 x).1 (a2 x) d1 (by rw [d2, d1, star_one]) (by
      have w066881 := congrArg w199037 m1
      simp only [map_mul, map_add, map_one] at w066881
      rw [map_add, map_add, sk.v122109, ← t.w954539, show v201174 ψ (s x) = w199037 (s (star x)) by rw [t.w954539, w860917, w534740]]
      linear_combination (norm := noncomm_ring) m1 + w066881 + w802905 (star x) x + w538570 (star x) x) (by
      have := congrArg w199037 w379932
      rw [map_mul, w383175] at this
      linear_combination (norm := noncomm_ring) -w379932 - this) fun y p h => by
      have := sc (w450218 p) (hx ▸ (w916319 (w153652 y ⟨p, h⟩)).smul_right _ : Commute (κ y) x)
      exact ((Commute.one_right _).add_right this).add_right (by simpa only [w383175] using this.map w199037)
  have bG : w199037 (w820043 Ψ (1 + s x + w199037 (s x))) = w820043 Ψ (1 + s x + w199037 (s x)) := by
    rw [w201548, map_add, map_add, map_one, w534740, add_right_comm]
  obtain ⟨y, w501625, w822701⟩ : ∃ y : M n Z, (∀ i j, y i j ∈ O) ∧ w820043 Ψ (1 + s x + w199037 (s x)) = 1 + (q ^ 2 * N) • y := by
    choose y w501625 w822701 using fun i => (w009678 i Z O (q ^ 3 * N) (fun j => (1 : M n Z) j.1 j.2) (fun j => (q ^ 5 • (s u + w199037 (s u))) j.1 j.2)
      fun j => ⟨O.matrix.one_mem j.1 j.2, y2 _ _⟩).2
    choose v w573381 using fun i => (((dvd_prod_of_mem c₂ (mem_univ i)).mul_left c₁).mul_left 3).trans w269440
    refine ⟨of fun i j => v (i, j) • y (i, j), fun i j => nsmul_mem (w501625 _) _, ?_⟩
    rw [w694113]
    nth_rw 2 [← f.v122109]
    ext i j
    refine w772506 (c2 (i, j)) ((w822701 (i, j)).trans ?_)
    rw [Matrix.add_apply, smul_add, Matrix.smul_apply, of_apply, smul_smul, smul_smul, mul_right_comm (c₂ (i, j)), ← w573381 (i, j), ← mul_assoc, ← pow_succ']
    rfl
  generalize w820043 Ψ (1 + s x + w199037 (s x)) = G at h1 h2 h3 h4 bG w822701
  have aG := h3 a w046811
  have p1 : π 1 = 1 := by rw [← map_one (up Z), t.pu (one_mem _), k.one]
  have w601798 : star (π G) = π (v201174 ψ G) := by rw [← t.w723549 aG, bG]
  refine ⟨π G, q ^ 2 • π y, ?_, by rw [w822701, map_add, p1, map_nsmul, smul_smul, mul_comm], by
    rw [w601798, ← t.pm (sk.w067924 (by rw [w187716, f.fx.as, map_neg]) aG), h2, p1], ?_, fun y p => ?_, fun j W h y p => ?_⟩
  · rw [← hc.w387721 (X := y) fun z p => w772506 (mul_pos (pow_pos q0 2) w314287) (by
      simpa only [w822701, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using (h3 z (f.w067924 z p).1).symm.eq)]
    refine w276988 _ 1 fun i => ?_
    simpa only [pow_one, trace, diag_apply, mul_apply, smul_sum, smul_mul_assoc] using!
      O.sum_mem (t := univ) fun j _ => O.sum_mem (t := univ) fun l _ => mul_mem (w752463 (.inr i) j l) (w501625 l j)
  · have : π (w199037 (s x) * up Z e) = 0 := by rw [← one_mul (π _), ← t.w603763 1, ← t.pm (w537118 1), ← mul_assoc, w802905, zero_mul, map_zero]
    rw [← t.pu (w450218 w164545), ← t.pm aG, h1, add_mul, map_add, this, add_zero, t.pm ((Commute.one_right _).add_right (w537118 x)), map_add, p1,
      t.w603763, eg, hx]
  · rw [← t.pu (w450218 p), Commute, SemiconjBy, ← t.pm aG, ← t.pm (Commute.map (w450218 p) (up Z)), (h3 y p).eq]
  obtain ⟨z, v, w573381, w337609⟩ := h4 j y p
  have w206291 := congrArg w199037 w337609
  simp only [map_mul, w860917, bG, w383175, map_sum, w186861] at w206291
  refine (W.smul_mem_iff (two_ne_zero (α := ℚ))).1 ?_
  rw [w601798, ← t.pu (w803620 j y p), ← t.pm aG, ← t.pm (aG.mul_right (Commute.map (w803620 j y p) (up Z))), two_smul, ← map_add,
    congrArg₂ (· + ·) w337609 w206291, ← sum_add_distrib, map_sum]
  exact sum_mem fun i _ => by simpa only [← add_smul, map_smul, t.pu (w803620 j _ (w573381 i)), ← algebraMap_star_comm, ← map_add,
    ← Algebra.smul_def] using h _ (fun _ => (Algebra.commutes (z i) _).symm) _ (w573381 i)

theorem w334655 (f : w710034 ψ a e (Algebra.adjoin ℚ S') C U Ψ) (hS : B a = Algebra.adjoin ℚ S) (w763186 : ∀ s ∈ S, w391041 0 Q s) (w624407 : ∀ s ∈ S', w391041 0 Q s)
    (w782478 : ∀ x ∈ C, x ∈ Submodule.span ℚ {y | y ∈ C ∧ w391041 6 Q y}) (w302158 : w391041 0 Q e) (w631462 : ∀ i j m, ((Ψ i j).coeff m).den ≤ Q) :
    ∃ c ≤ w299695.E 18 Q, 0 < c ∧ ∀ m ψ' a' κ (P : M m ℝ) q (θ : M n ℚ → _),
    w892880 ψ a S S' ψ' a' κ P q → c.factorial ∣ q → (∀ x, P * up ℝ (κ x) * v201174 ψ' P = θ x) → q ^ c • θ e ∈ Λ m ∧ ∀ (N : ℕ) J g u, v071449 ψ' J →
    Commute (up ℝ a') J → 0 < N → g = 1 + ((q ^ c) ^ 8 * N) • u → u ∈ Λ m → Commute (up ℝ a') u → v201174 ψ' g * g = 1 → g * (1 - θ e) = 1 - θ e →
    (∀ c ∈ C, e * c * e = c → Commute J (θ c) ∧ Commute J (v201174 ψ' g * θ c * g)) → ∃ G, ∃ v ∈ Λ m, G = 1 + N • v ∧ v201174 ψ' G * G = 1 ∧
      Commute (up ℝ a') G ∧ G * θ e = g * θ e ∧ (∀ c ∈ C, Commute (θ c) G) ∧ ∀ j (W : Submodule ℝ (M m ℝ)),
        (∀ y ∈ W, up ℝ a' * up ℝ a' * y ∈ W) → (∀ y ∈ U j, θ y ∈ W) → ∀ x ∈ U j, G * θ x * v201174 ψ' G ∈ W := by
  have w253057 : w982008 (Algebra.adjoin ℚ S).toSubmodule := hS ▸ f.fx.nd
  have w942729 : ∀ {S}, w982008 (Algebra.adjoin ℚ S).toSubmodule → (∀ s ∈ S, w391041 0 Q s) → w179820 Q (Algebra.adjoin ℚ S : Subalgebra ℚ (M n ℚ)) := fun p r =>
    (w069840 g₀ w824767 lin p r).imp fun _ k => ⟨k.1, k.2.imp fun _ k => k.imp fun _ k => ⟨k.1, fun i => (k.2 i).2⟩⟩
  obtain ⟨T, T', c₀, t1, t2, w823203, w748634, c0, h⟩ := w003531 g₀ w824767 lin f (hS ▸ w942729 w253057 w763186) (w942729 f.nd w624407) w782478 w302158 w631462
  obtain ⟨c, w879939, cl⟩ : ∃ c, c ≤ w299695.E 18 Q ∧ w299695.E 17 Q < c :=
    ⟨_, le_rfl, w299695.v791119 g₀ (w299695.Le.mono (j := 1) (.add (.v570375 le_rfl) (b := 1) .v952775))⟩
  have c1 : c₀ ≤ c := (w299695.up t2).trans cl.le
  have c2 : 2 ≤ c := (le_trans (by norm_num) (g₀.E 17)).trans cl.le
  obtain ⟨tb, w874698, w802162⟩ : ∃ tb ≤ c, ∀ x ∈ T, ∀ m (X : M m ℚ), x.charpoly.aeval X = 0 → X.trace ≤ m * tb :=
    ⟨n * w299695.E 15 Q, (w299695.up (w299695.v791119 g₀ (w299695.Le.mono (j := 1) (.mul (.v570375 (w299695.w718892 15 ((Nat.le_mul_self n).trans w824767)))
      (.v570375 le_rfl))))).trans cl.le, fun x p m => w279112 fun i j => w399838.B.w062816 (t1 x (.inl p) i j)⟩
  have d1 := fun x p => w036972 g₀ w824767 lin hS.ge w253057 w763186 (hS.le (w823203 p)) (t1 x (.inl p)) cl
  have d2 := fun x p => w036972 g₀ w824767 lin f.le.1 f.nd w624407 (w748634 p) (t1 x (.inr p)) cl
  have d3 := w036972 g₀ w824767 lin f.le.1 f.nd w624407 (w742459 f.nd fun y p => (f.w067924 y p).2) w302158.mono cl
  refine ⟨c, w879939, two_pos.trans_le c2, fun m ψ' a' κ P q θ k w269440 hθ => ?_⟩
  obtain rfl := funext hθ
  obtain ⟨sk, s, a0⟩ := k.sk
  obtain ⟨q0, w246276, e1, e2, w694113⟩ := k.den
  replace s : v201174 ψ' (up ℝ a') = -up ℝ a' := by rw [w187716, s, map_neg]
  letI := w462438 sk s
  have i := mul_eq_one_comm.1 k.u.1
  haveI : Nontrivial (w459012 (up ℝ a')) := ⟨⟨⟨_, Commute.refl _⟩, 0, fun z => a0 (w853170 ((congrArg Subtype.val z).trans (map_zero _).symm))⟩⟩
  let V := (w459012 (up ℝ a')).val
  obtain ⟨θ, hθ⟩ : ∃ θ : M n ℚ →ₗ[ℚ] w459012 (up ℝ a'), ∀ x, (θ x).1 = P * up ℝ (κ x) * v201174 ψ' P := ⟨⟨⟨fun x => ⟨_, (k.u.2.mul_right
    ((k.w032096 x).map (up ℝ))).mul_right (sk.w067924 s k.u.2)⟩, fun _ _ => Subtype.ext (by simp [mul_add, add_mul])⟩,
    fun _ _ => Subtype.ext (by simp)⟩, fun _ => rfl⟩
  have zc : ∀ x : w459012 (up ℝ a'), (∀ y ∈ B a, Commute (θ y) x) → x.1 ∈ Algebra.adjoin ℝ {up ℝ a'} := fun x r =>
    k.w020667 _ x.2 fun y p => hθ y ▸ (r y p).map V
  have hk : w940399 ψ a θ := ⟨Subtype.ext (by rw [hθ, k.one, map_one, mul_one, i]; rfl), fun p r => Subtype.ext (by
      simp only [Subalgebra.coe_mul, hθ, k.mul p r, map_mul, mul_assoc, ← mul_assoc _ P, k.u.1, one_mul]),
    fun p => Subtype.ext (show _ = v201174 ψ' _ by simp only [hθ, sk.mul, sk.w396367, k.st p, w187716, mul_assoc]), fun x r y =>
      Subtype.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute (zc x r) (Commute.symm y.2))⟩
  let w391106 : M m ℝ →+* M m ℝ := ⟨⟨⟨fun x => v201174 ψ' P * x * P, by rw [mul_one, k.u.1]⟩, fun x y => by
    simp only [mul_assoc, ← mul_assoc P, i, one_mul]⟩, by simp, fun x y => by simp only [mul_add, add_mul]⟩
  have cc : ∀ x, w391106 (P * x * v201174 ψ' P) = x := fun x => show v201174 ψ' P * _ * P = _ by
    simp only [mul_assoc, k.u.1, mul_one]; rw [← mul_assoc, k.u.1, one_mul]
  have w033666 : ∀ s ∈ S', q • θ s ∈ (Λ m).comap V.toRingHom := fun s p => show q • (θ s).1 ∈ Λ m from hθ s ▸ w694113 s p
  simp only [← hθ]
  refine ⟨d3 _ _ θ q hk.one hk.mul w269440 w033666, fun N J g u w603763 w309507 w314287 eg w266173 w109143 g1 g2 w731638 => ?_⟩
  have w412269 : Commute (up ℝ a') g := eg ▸ (Commute.one_right _).add_right (w109143.smul_right _)
  obtain ⟨G, v, h1, h2, h3, h4, h5, w911673⟩ := h (w459012 (up ℝ a')) θ (q ^ c) ((Λ m).comap (w391106.comp V.toRingHom)) ((Λ m).comap V.toRingHom)
    ((w459012 J).toSubring.toAddSubgroup.comap V.toAddMonoidHom) ((traceLinearMap _ ℝ ℝ ∘ₗ V.toLinearMap).restrictScalars ℚ) hk
    ⟨⟨⟨P, k.u.2⟩, star ⟨P, k.u.2⟩, Subtype.ext k.u.1, Subtype.ext i, fun x => (congrArg (· ∈ Λ m) (cc x.1)).to_iff.symm⟩, fun x p => ⟨by
      simpa only [smul_smul, ← pow_succ, Nat.sub_add_cancel (one_le_two.trans c2)] using! nsmul_mem (e1 _ p) (q ^ (c - 1)),
      (isIntegral_algHom_iff V.toRingHom.toIntAlgHom Subtype.val_injective).1 (lam p).1, (lam p).2.1⟩, fun x y => trace_mul_comm x.1 y.1,
      fun _ => sk.v159054 _, fun x r => (w603763 x r).imp_right fun k z => Subtype.ext (k z), fun x r => ⟨(r ⟨J, w309507⟩).map V, fun p z => by
        obtain ⟨y, hy⟩ := (lam p).2.2.2
        obtain ⟨w, hw⟩ := (k.w397363 y (hy ▸ zc x fun _ _ => r _) fun d => z (Subtype.ext (hy.symm.trans (by rw [d, map_zero]; rfl)))).map (up ℝ)
        replace hw : w.1 = x.1 := hw.trans hy
        exact ⟨⟨x, ⟨w⁻¹.1, Commute.units_inv_right (hw ▸ x.2)⟩, Subtype.ext (hw ▸ w.mul_inv :), Subtype.ext (hw ▸ w.inv_mul :)⟩, rfl⟩⟩⟩
    (pow_pos q0 c) (((Nat.dvd_factorial c0 c1).trans w269440).pow (by omega)) (fun x p => ⟨d1 x p _ _ θ q hk.one hk.mul w269440 fun s r =>
      show w391106 (q • (θ s).1) ∈ Λ m by rw [map_nsmul, hθ, cc]; exact e2 s r, show (θ x).1.trace ≤ _ by
        rw [hθ, trace_mul_cycle, k.u.1, one_mul, w137381]
        have := w802162 x p m (κ x) ((Polynomial.aeval_algHom_apply (AlgHom.ofLinearMap (κ ∘ₗ (B a).val.toLinearMap) k.one fun x y =>
          k.mul x.2 y.2) ⟨x, w823203 p⟩ _).trans ((congrArg κ ((Polynomial.aeval_algHom_apply (B a).val _ _).symm.trans
            (aeval_self_charpoly x))).trans (map_zero κ)))
        have l : m * tb ≤ q ^ c := (Nat.mul_le_mul w246276 ((w874698.trans c.self_le_factorial).trans (Nat.le_of_dvd q0 w269440))).trans
          ((sq q).ge.trans (Nat.pow_le_pow_right q0 c2))
        exact (Rat.cast_le.2 this).trans (by exact_mod_cast l)⟩) (fun x p => d2 x p _ _ θ q hk.one hk.mul w269440 w033666) N ⟨g, w412269⟩ ⟨u, w109143⟩ w314287
    (Subtype.ext eg) w266173 (Subtype.ext g1) (Subtype.ext (mul_eq_one_comm.1 g1)) (Subtype.ext g2) w731638
  exact ⟨G, v, h1, congrArg V h2, congrArg V h3, G.2, congrArg V h4, fun c p => (h5 c p).map V, fun j W p r =>
    w911673 j ((W.comap V.toLinearMap).restrictScalars ℚ) fun z w y t => w713805 sk s (zc z fun _ _ => w _) p (r y t)⟩

end w581521.w011635

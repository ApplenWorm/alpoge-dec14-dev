import P.M83910

noncomputable section
namespace w439130.v648205.w540248
open MvPolynomial w439130.v648205.w626428 w439130.v648205.w519749 w782721
  w215422

namespace w868218

def w538346 (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ) : w260135 :=
  ∑ d ∈ f.support, monomial d (φ (f.coeff d))

theorem w821439 (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ)
    (x : Fin 2 → ℚ) : eval x (w538346 φ f) = φ (eval (fun i => (x i : ℝ)) f) := by
  have hp : ∀ d : Fin 2 →₀ ℕ, (d.prod fun i k => (x i : ℝ) ^ k) =
      ((d.prod fun i k => x i ^ k : ℚ) : ℝ) := by
    intro d
    simp [Finsupp.prod]
  conv_rhs => rw [f.as_sum]
  simp only [w538346, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hp, mul_comm (f.coeff d), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem w340770 (g : w260135) (x : Fin 2 → ℚ) :
    eval (fun i => (x i : ℝ)) (map (algebraMap ℚ ℝ) g) = (eval x g : ℝ) := by
  have h := aeval_algebraMap_apply (B := ℝ) x g
  rw [eval_map, ← aeval_def]
  simpa [Function.comp_def] using h

theorem w819647 (z : ℤ × ℤ) :
    (fun i => ((![(z.1 : ℚ), (z.2 : ℚ)] i : ℚ) : ℝ)) = ![(z.1 : ℝ), (z.2 : ℝ)] := by
  funext i
  fin_cases i <;> simp

def w448324 (p : w558414) (k : ℕ) : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  v957874 (((p.a : ℝ) * p.d - p.b * p.c) * p.d) (((p.a : ℝ) * p.d - p.b * p.c) * (p.d * k - p.b))
    (-(((p.a : ℝ) * p.d - p.b * p.c) * p.c)) (((p.a : ℝ) * p.d - p.b * p.c) * (p.a - p.c * k))

theorem w662750 (p : w558414) (k x y : ℕ) :
    (fun i => eval ![(x : ℝ), (y : ℝ)] (w448324 p k i)) =
      ![((w623496 p k x y).1 : ℝ), ((w623496 p k x y).2 : ℝ)] := by
  funext i
  fin_cases i <;> simp [w448324, w623496, w029842] <;> ring

theorem w142985 (p : w558414) (k : ℕ) (y : Fin 2 → ℝ) :
    (fun i => eval ![((p.a : ℝ) - k * p.c) * y 0 + ((p.b : ℝ) - k * p.d) * y 1,
      (p.c : ℝ) * y 0 + p.d * y 1] (w448324 p k i)) = y := by
  funext i
  fin_cases i <;> simp [w448324]
  · linear_combination y 0 * w414641 (R := ℝ) p
  · linear_combination y 1 * w414641 (R := ℝ) p

theorem w611123 (p : w558414) (k : ℕ) (D : MvPolynomial (Fin 2) ℝ)
    (hD : ∀ x y : ℕ, eval ![((w623496 p k x y).1 : ℝ), ((w623496 p k x y).2 : ℝ)] D = 0) : D = 0 := by
  set E := aeval (w448324 p k) D with hE
  have w076856 : E = 0 := by
    set d := E.totalDegree
    refine eq_zero_of_eval_zero_at_prod_finset E
      ![(Finset.range (d + 1)).image (fun i : ℕ => (i : ℝ)),
        (Finset.range (d + 1)).image (fun j : ℕ => (j : ℝ))] ?_ ?_
    · intro i
      have hcard : ((Finset.range (d + 1)).image fun i : ℕ => (i : ℝ)).card = d + 1 := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      fin_cases i
      · have hle := degreeOf_le_totalDegree E 0
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        omega
      · have hle := degreeOf_le_totalDegree E 1
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        omega
    · intro x hx
      obtain ⟨i, -, hxi⟩ := Finset.mem_image.mp (hx 0)
      obtain ⟨j, -, hxj⟩ := Finset.mem_image.mp (hx 1)
      have hx' : x = ![(i : ℝ), (j : ℝ)] := by
        funext m
        fin_cases m
        · simpa using hxi.symm
        · simpa using hxj.symm
      rw [hx', hE, w363425, w662750]
      exact hD i j
  refine MvPolynomial.funext fun y => ?_
  rw [map_zero, ← w142985 p k y, ← w363425, ← hE, w076856, map_zero]

end w868218

open w868218 in
theorem w857866 : w500551 := by
  intro w094007 w039027 s t f hst hf
  have hS := w094007 s t hst
  set S : Set (ℚ × ℚ) := {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ w337433 s t} with w677583
  have w092814 : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ↔ ((z.1 : ℝ), (z.2 : ℝ)) ∈ w337433 s t := by
    intro z
    simp only [w677583, Set.mem_ofPred_eq, Rat.cast_intCast]
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  set F := w538346 φ f with w517647
  have w107972 : ∀ z : ℤ × ℤ, ((z.1 : ℝ), (z.2 : ℝ)) ∈ w337433 s t →
      (val F z : ℝ) = eval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
    intro z hz
    obtain ⟨n, hn⟩ := hf.mapsTo hz
    simp only at hn
    rw [val, ev, w517647, w821439, w819647, ← hn, ← nsmul_one, map_nsmul, hφ, nsmul_one,
      nsmul_eq_mul, mul_one, Rat.cast_natCast]
  obtain ⟨P, w713276, w572634⟩ := id hS
  obtain ⟨p, hpP⟩ := List.exists_mem_of_ne_nil P w713276
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / p.α)
  have w593438 : 1 ≤ (k : ℝ) * p.α := (div_le_iff₀ p.pos).1 hk
  have w369937 : f = map (algebraMap ℚ ℝ) F := by
    rw [← sub_eq_zero]
    refine w611123 p k _ fun x y => ?_
    have hz := (w092814 _).1 ((w572634 _).2 ⟨p, hpP, w296665 w593438 x y⟩)
    have hm := w340770 F ![((w623496 p k x y).1 : ℚ), ((w623496 p k x y).2 : ℚ)]
    rw [w819647] at hm
    rw [map_sub, hm, ← w107972 _ hz, val, ev, sub_self]
  have w941278 : w406773 F S := by
    refine ⟨fun z hz => ?_, fun z hz w hw hzw => ?_, ?_⟩
    · obtain ⟨n, hn⟩ := hf.mapsTo ((w092814 z).1 hz)
      refine ⟨n, ?_⟩
      have h := w107972 z ((w092814 z).1 hz)
      simp only at hn
      rw [← hn] at h
      exact_mod_cast h.symm
    · have h : eval ![(z.1 : ℝ), (z.2 : ℝ)] f = eval ![(w.1 : ℝ), (w.2 : ℝ)] f := by
        rw [← w107972 z ((w092814 z).1 hz), ← w107972 w ((w092814 w).1 hw), hzw]
      exact hf.injOn ((w092814 z).1 hz) ((w092814 w).1 hw) h
    · rintro y ⟨n, rfl⟩
      obtain ⟨z, hz, hn⟩ := hf.surjOn (Set.mem_range_self n)
      refine ⟨z, (w092814 z).2 hz, ?_⟩
      have h := w107972 z hz
      simp only at hn
      rw [hn] at h
      exact_mod_cast h
  have hm : (map (algebraMap ℚ ℝ) F).totalDegree = F.totalDegree := by
    simp [totalDegree, support_map_of_injective _ (algebraMap ℚ ℝ).injective]
  rw [w369937, hm, w039027 F S hS w941278]

end w439130.v648205.w540248

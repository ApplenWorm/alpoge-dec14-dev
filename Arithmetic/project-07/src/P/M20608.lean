module
public import P.M50596

@[expose] public section

namespace w439130.v648205.w519749

open MvPolynomial w439130.v648205.w626428

private noncomputable def w538346 (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ) : w260135 :=
  ∑ d ∈ f.support, monomial d (φ (f.coeff d))

private theorem w821439 (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ)
    (x : Fin 2 → ℚ) : eval x (w538346 φ f) = φ (eval (fun i => (x i : ℝ)) f) := by
  have hp : ∀ d : Fin 2 →₀ ℕ, (d.prod fun i k => (x i : ℝ) ^ k) =
      ((d.prod fun i k => x i ^ k : ℚ) : ℝ) := by
    intro d
    simp [Finsupp.prod]
  conv_rhs => rw [f.as_sum]
  simp only [w538346, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hp, mul_comm (f.coeff d), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private theorem w340770 (g : w260135) (x : Fin 2 → ℚ) :
    eval (fun i => (x i : ℝ)) (map (algebraMap ℚ ℝ) g) = (eval x g : ℝ) := by
  have h := aeval_algebraMap_apply (B := ℝ) x g
  rw [eval_map, ← aeval_def]
  simpa [Function.comp_def] using h

private theorem w819647 (x y : ℕ) :
    (fun i => ((![(x : ℚ), (y : ℚ)] i : ℚ) : ℝ)) = ![(x : ℝ), (y : ℝ)] := by
  funext i
  fin_cases i <;> simp

private theorem w888282 {α : ℝ} (hα : 0 < α) (z : ℤ × ℤ) :
    ((z.1 : ℚ), (z.2 : ℚ)) ∈ w165602 α ↔
      ∃ a b : ℕ, z = ((a : ℤ), (b : ℤ)) ∧ (b : ℝ) ≤ α * a := by
  constructor
  · rintro ⟨h0, h1⟩
    simp only at h0 h1
    have w918091 : 0 ≤ z.2 := by exact_mod_cast h0
    have w860464 : (z.2 : ℝ) ≤ α * z.1 := by exact_mod_cast h1
    have h2 : 0 ≤ z.1 := by
      by_contra hneg
      have : (z.1 : ℝ) < 0 := by exact_mod_cast not_le.mp hneg
      have : (0 : ℝ) ≤ z.2 := by exact_mod_cast w918091
      nlinarith
    refine ⟨z.1.toNat, z.2.toNat, ?_, ?_⟩
    · ext <;> simp [h2, w918091]
    · have e1 : ((z.1.toNat : ℕ) : ℝ) = (z.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h2
      have e2 : ((z.2.toNat : ℕ) : ℝ) = (z.2 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg w918091
      rw [e1, e2]
      exact w860464
  · rintro ⟨a, b, rfl, h⟩
    refine ⟨by simp, ?_⟩
    simpa using h

theorem w825190 : w707102 := by
  intro hD hA α f hα hf
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  set F := w538346 φ f with w517647
  have w107972 : ∀ a b : ℕ, (b : ℝ) ≤ α * a →
      (eval ![(a : ℚ), (b : ℚ)] F : ℝ) = eval ![(a : ℝ), (b : ℝ)] f := by
    intro a b hab
    obtain ⟨n, hn⟩ := hf.mapsTo (show ((a, b) : ℕ × ℕ) ∈ {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1} from hab)
    simp only at hn
    rw [w517647, w821439, w819647, ← hn, ← nsmul_one, map_nsmul, hφ, nsmul_one,
      nsmul_eq_mul, mul_one, Rat.cast_natCast]
  have w369937 : f = map (algebraMap ℚ ℝ) F := by
    rw [← sub_eq_zero]
    set D := f - map (algebraMap ℚ ℝ) F
    set d := D.totalDegree
    set N := ⌈(d : ℝ) / α⌉₊
    refine eq_zero_of_eval_zero_at_prod_finset D
      ![(Finset.range (d + 1)).image (fun i : ℕ => ((N + i : ℕ) : ℝ)),
        (Finset.range (d + 1)).image (fun j : ℕ => ((j : ℕ) : ℝ))] ?_ ?_
    · intro i
      have hcard : ∀ g : ℕ → ℝ, Function.Injective g → ((Finset.range (d + 1)).image g).card = d + 1 :=
        fun g hg => by rw [Finset.card_image_of_injective _ hg, Finset.card_range]
      fin_cases i
      · have hle := degreeOf_le_totalDegree D 0
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [hcard _ (fun u v h => by simpa using h)]
        omega
      · have hle := degreeOf_le_totalDegree D 1
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hcard _ (fun u v h => by simpa using h)]
        omega
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_image.mp (hx 0)
      obtain ⟨j, hj, hxj⟩ := Finset.mem_image.mp (hx 1)
      have hx' : x = ![((N + i : ℕ) : ℝ), ((j : ℕ) : ℝ)] := by
        funext k
        fin_cases k
        · simpa using hxi.symm
        · simpa using hxj.symm
      have w525050 : (j : ℝ) ≤ α * ((N + i : ℕ) : ℝ) := by
        have hj' : (j : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hN : (d : ℝ) / α ≤ N := Nat.le_ceil _
        have w490760 : (d : ℝ) ≤ α * N := by
          rw [div_le_iff₀ hα] at hN
          linarith
        have : (N : ℝ) ≤ ((N + i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N i
        nlinarith
      have hm := w340770 F ![((N + i : ℕ) : ℚ), ((j : ℕ) : ℚ)]
      rw [w819647] at hm
      rw [hx', map_sub, hm, w107972 _ _ w525050, sub_self]
  have w492754 : ∀ a b : ℕ, (b : ℝ) ≤ α * a →
      (val F ((a : ℤ), (b : ℤ)) : ℝ) = eval ![(a : ℝ), (b : ℝ)] f := by
    intro a b hab
    rw [← w107972 a b hab]
    simp [val, ev]
  have w941278 : w721864 F α := by
    refine ⟨hα, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨a, b, rfl, hab⟩ := (w888282 hα z).mp hz
      obtain ⟨n, hn⟩ := hf.mapsTo (show ((a, b) : ℕ × ℕ) ∈ {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1} from hab)
      refine ⟨n, ?_⟩
      have h := w492754 a b hab
      simp only at hn
      rw [← hn] at h
      exact_mod_cast h.symm
    · intro z hz w hw hzw
      obtain ⟨a, b, rfl, hab⟩ := (w888282 hα z).mp hz
      obtain ⟨a', b', rfl, hab'⟩ := (w888282 hα w).mp hw
      have h : eval ![(a : ℝ), (b : ℝ)] f = eval ![(a' : ℝ), (b' : ℝ)] f := by
        rw [← w492754 a b hab, ← w492754 a' b' hab', hzw]
      have he := hf.injOn (show ((a, b) : ℕ × ℕ) ∈ {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1} from hab)
        (show ((a', b') : ℕ × ℕ) ∈ {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1} from hab') h
      simp only [Prod.mk.injEq] at he
      rw [he.1, he.2]
    · rintro y ⟨n, rfl⟩
      obtain ⟨⟨a, b⟩, hab, hn⟩ := hf.surjOn (Set.mem_range_self n)
      refine ⟨((a : ℤ), (b : ℤ)), (w888282 hα _).mpr ⟨a, b, rfl, hab⟩, ?_⟩
      have h := w492754 a b hab
      simp only at hn
      rw [hn] at h
      exact_mod_cast h
  obtain ⟨h2, hq⟩ := hA F α w941278 (hD F α w941278)
  refine ⟨?_, hq⟩
  have hm : (map (algebraMap ℚ ℝ) F).totalDegree = F.totalDegree := by
    simp [totalDegree, support_map_of_injective _ (algebraMap ℚ ℝ).injective]
  rw [w369937, hm, h2]

end w439130.v648205.w519749

module
public import P.M90009

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669.w273462
open MvPolynomial Matrix w439130.w056416

public theorem w978449 : w945843 := by
  intro g M s T R U hM _ hR _
  have hg : 0 < g := by have := hM.1; omega
  have hmem : ∀ P, T.ρ P = 0 → P ∈ T.cone.I := fun P h => by rw [← T.w442869]; exact h
  let w425977 : w951984 g := (T.c : w951984 g) * algebraMap (w034115 g) (w951984 g) (w969531 g ^ (g + 2))
  let V : w246527 g M → Fin g → w951984 g :=
    fun e j => algebraMap (w034115 g) (w951984 g) (w616038 {j} M e.1)
  have hD : ∀ E : Fin g → (w209312 T R U).E, T.ρ ((w209312 T R U).D E) =
      w425977 * (Matrix.of fun i j => V (E i) j).det := by
    intro E
    change T.ρ (T.D (Subtype.val ∘ E)) = _
    rw [T.w091052, w829896, map_mul, RingHom.map_det, mul_assoc]
    rfl
  refine ⟨fun E₀ E => hmem _ ?_, fun E₀ i j hij => hmem _ ?_, fun a e e' => hmem _ ?_⟩
  ·
    let A₀ : Matrix (Fin g) (Fin g) (w951984 g) := Matrix.of fun i j => V (E₀ i) j
    let B : Matrix (Fin g) (Fin g) (w951984 g) := Matrix.of fun i j => V (E i) j
    have w908846 : ∀ i j, (Matrix.of fun i' j' => V (Function.update E₀ j (E i) i') j') = A₀.updateRow j (B i) := by
      intro i j
      ext i' j'
      by_cases h : i' = j
      · subst h
        simp [A₀, B]
      · simp [A₀, B, updateRow_apply, Function.update_apply, h]
    have hC : T.ρ.mapMatrix (Matrix.of fun i j => (w209312 T R U).D (Function.update E₀ j (E i))) =
        w425977 • Matrix.of fun i j => (A₀.updateRow j (B i)).det := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, hD, w908846, Matrix.smul_apply, of_apply, smul_eq_mul]
    have w462571 : ∀ y : w951984 g, y ^ g = y * y ^ (g - 1) := fun y => by
      rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [map_sub, sub_eq_zero, map_mul, map_pow, map_mul, RingHom.map_det, hC, det_smul, w229073,
      Fintype.card_fin, hD, hD]
    change (w425977 * A₀.det) ^ g * (w425977 * B.det) = w425977 * A₀.det * (w425977 ^ g * (B.det * A₀.det ^ (g - 1)))
    rw [mul_pow, w462571 A₀.det]
    ring
  ·
    rw [hD, Matrix.det_zero_of_row_eq hij, mul_zero]
    ext j'
    simp [Function.update_apply, hij]
  ·
    have hρ : T.ρ (∑ c, (w209312 T R U).R a e e' c * X (.inl c)) = algebraMap (w034115 g) (w951984 g)
        (∑ c, w260583 R (T.w693887 a) e e' (T.w693887 c) * w252331 M (T.w693887 c)) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [map_mul, map_mul, w088661, T.w527834]
    rw [hρ]
    convert map_zero (algebraMap (w034115 g) (w951984 g))
    apply w368248
    intro p
    have hτ : w137641 (w144437 p.1) := p.2
    have h : ∑ c', aeval (fun o : Option (w935068 g M) => o.elim (w794249 M)
        (w667951 M (w144437 p.1))) (R (T.w693887 a) e e' c') * w667951 M (w144437 p.1) c' = 0 :=
      ((hR (T.w693887 a) e e').2 _ hτ).1
    rw [map_sum, map_zero]
    simp only [map_mul]
    rw [Equiv.sum_comp T.w693887 (fun c' => w999892.v080867 p (w260583 R (T.w693887 a) e e' c') *
      w999892.v080867 p (w252331 M c'))]
    simp only [w130428]
    have hsum : ∑ c', w999892.v080867 p (w260583 R (T.w693887 a) e e' c') *
        (p.1 none * w667951 M (w144437 p.1) c') = p.1 none ^ 4 * ∑ c', aeval (fun o : Option (w935068 g M) =>
          o.elim (w794249 M) (w667951 M (w144437 p.1))) (R (T.w693887 a) e e' c') *
            w667951 M (w144437 p.1) c' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c' _ => by rw [w674539 hR p (T.w693887 a) e e' c']; ring
    rw [hsum, h, mul_zero]

end w439130.w611278.w960669.w273462

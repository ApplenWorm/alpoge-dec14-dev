import P.M07807
import P.M81293
import P.M11340

namespace w595962

open w807688 Polynomial w823596.w686899

attribute [local irreducible] Computable

variable [Primcodable w340002] [w064767]

theorem w769025 : ComputablePred fun x : ((((ℕ × ℕ × ℕ) × List (List w340002)) × w340002) × ℕ) × ℕ =>
    w930221 x.1.1.1.1.1 x.1.1.1.1.2.1 x.1.1.1.1.2.2 x.1.1.2 (fun L B => (x.1.1.1.2.getD L []).getD B 0) x.1.2 x.2 := by
  unfold w930221 v325453 w744872 w625787
  exact w432057 (by fun_prop) (by fun_prop)

theorem w505310 : ComputablePred fun x : (ℕ × ℕ × ℕ) × List (List w340002) => x.1.2.2 ≠ 0 ∧ 8 ∣ x.1.2.1 ∧
    x.1.2.1 ∣ x.1.2.2 ∧ v322236 (g := x.1.1) (N := x.1.2.1) (M := x.1.2.2) (s := x.1.2.1 * x.1.2.2) fun l b =>
      (x.2.getD (w865754 l) []).getD (w865754 b) 0 := by
  obtain ⟨D, T, hD, hT, h⟩ := w323692
  obtain ⟨e, he⟩ := w217432.w001768 w064767.add w064767.mul
  obtain ⟨R, hR, mem⟩ := w823596.w046291.w402655
  let y (x : (ℕ × ℕ × ℕ) × List (List w340002)) : List w340002 := (List.range (x.1.2.2 ^ x.1.1 * x.1.2.2 ^ x.1.1)).map fun j =>
    (x.2.getD (v325453 (x.1.2.1 * x.1.2.2) x.1.1 (w744872 x.1.2.2 x.1.1 j) (w625787 x.1.2.2 x.1.1 j)) []).getD 0 0
  have hy : Computable y := by
    unfold y v325453 w744872 w625787
    fun_prop
  have root : ComputablePred fun z : ((ℕ × ℕ × ℕ) × List (List w340002)) × w340002 => z.2 ^ (2 * z.1.1.2.2 ^ 2) = 1 ∧
      ∀ d ∈ List.range (2 * z.1.1.2.2 ^ 2), z.2 ^ d = 1 → d = 0 :=
    w912576 (w432057 (by fun_prop) (.const 1)) (w409585 (w377136 (w432057 (by fun_prop) (.const 1)) (w432057 .snd (.const 0))) (by fun_prop))
  have null := w536098 (w442744.w668301 he) (g := fun z : ((ℕ × ℕ × ℕ) × List (List w340002)) × w340002 =>
    (((z.2, z.1.1.1, z.1.1.2.2), D (z.1.1.1 + z.1.1.2.2), T (z.1.1.1 + z.1.1.2.2)), y z.1)) (by fun_prop)
  have rule : ComputablePred fun x : ((ℕ × ℕ × ℕ) × List (List w340002)) × w340002 =>
      ∀ L ∈ List.range ((x.1.1.2.1 * x.1.1.2.2) ^ x.1.1.1 * (x.1.1.2.1 * x.1.1.2.2) ^ x.1.1.1),
        ∀ B ∈ List.range (x.1.1.2.1 ^ x.1.1.1 * x.1.1.2.1 ^ x.1.1.1),
          w930221 x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.2 (fun L B => (x.1.2.getD L []).getD B 0) L B := by
    refine w409585 ?_ (by fun_prop)
    refine w409585 ?_ (by fun_prop)
    exact w769025
  have some {P : ((ℕ × ℕ × ℕ) × List (List w340002)) × w340002 → Prop} (k : ComputablePred P) := w288997 (r := fun x ζ => P (x, ζ)) k
    (l := fun x : (ℕ × ℕ × ℕ) × List (List w340002) => R (2 * x.1.2.2 ^ 2)) (by fun_prop)
  have c₁ : Computable fun x : (ℕ × ℕ × ℕ) × List (List w340002) => x.1.2.1 := by fun_prop
  have c₂ : Computable fun x : (ℕ × ℕ × ℕ) × List (List w340002) => x.1.2.2 := by fun_prop
  refine (w912576 (w432057 c₂ (.const 0)).not (w912576 (w754871 (.const 8) c₁) (w912576 (w754871 c₁ c₂)
    (some (w912576 root (w912576 null rule)))))).of_eq
    fun ⟨⟨g, N, M⟩, w⟩ => and_congr_right fun M₀ => and_congr_right fun w376869 =>
        and_congr_right fun hM => ?_
  have pos : 0 < 2 * M ^ 2 := Nat.mul_pos two_pos (pow_pos (Nat.pos_of_ne_zero M₀) 2)
  refine .trans (exists_congr fun ζ => ?_) (h g N M (fun L B => (w.getD L []).getD B 0)
    (fun j => (y ((g, N, M), w)).getD j 0) M₀ w376869 hM fun j l => by simp [y, l]).symm
  simp only [List.mem_range, ← and_assoc]
  refine and_congr_left' (and_congr_left' (and_congr_left' ⟨fun k => .mk_of_lt _ pos k.1.2 fun d a b c =>
    a.ne' (k.2 d b c), fun k => ⟨⟨(mem _ _).2 ⟨X ^ (2 * M ^ 2) - C 1, X_pow_sub_C_ne_zero pos 1,
      natDegree_X_pow_sub_C.le, fun i => ?_, by simp [k.pow_eq_one]⟩, k.pow_eq_one⟩, fun d a b =>
        Nat.eq_zero_of_dvd_of_lt (k.dvd_of_pow_eq_one d b) a⟩⟩))
  rw [coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> simp <;> omega

end w595962

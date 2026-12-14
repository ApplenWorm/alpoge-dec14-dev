import P.M88619

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w123324
open Matrix L
open w692049 (w962158 w277309)
open W (w039537 v699051)
variable {D : w063846} {M N : ℕ}
def w056596 (D : w063846) : Subgroup (∀ l : w682678, w872068 D.n l) where
  carrier := {a | ∀ M, 0 < M → ∃ q ∈ Q D, ∀ l : w682678, (a l)⁻¹ * w733344 l q ∈ w990568 D M l}
  one_mem' _ _ := ⟨1, one_mem _, fun l => by simp⟩
  mul_mem' {a b} p q M m := by
    obtain ⟨y, w223984, y2⟩ := q M m
    obtain ⟨N, n⟩ := w828102 y
    obtain ⟨x, x1, w838305⟩ := p (M * N ^ 2) (mul_pos m (pow_pos n.1 2))
    refine ⟨x * y, mul_mem x1 w223984, fun l => ?_⟩
    convert mul_mem (y2 l) (w823042 n.1 (w645347 w223984 l) ((w039603 n.1).2 n l) (w838305 l)) using 1
    rw [map_mul, Pi.mul_apply]; group
  inv_mem' {a} p M m := by
    obtain ⟨y, w223984, y2⟩ := p 1 one_pos
    obtain ⟨N, n⟩ := w828102 y
    obtain ⟨x, x1, w838305⟩ := p (M * N ^ 2) (mul_pos m (pow_pos n.1 2))
    refine ⟨x⁻¹, inv_mem x1, fun l => ?_⟩
    convert w823042 n.1 (mul_mem (w936276 (y2 l)) (inv_mem (w645347 w223984 l))) (one_mul (‖(N : ℚ_[l])‖⁻¹) ▸ w267958 (w824847 (y2 l))
      (w974903 ((w039603 n.1).2 n l)) one_pos.le (by positivity)) (inv_mem (w838305 l)) using 1
    rw [map_inv, Pi.inv_apply]; group
theorem w965170 (w217802 : w643235) (l : ℕ) [Fact l.Prime] : w896646 D.L ℚ_[l] ≤ G D.L ℚ_[l] := by
  obtain ⟨C, h⟩ := w217802 (D.n + 2)
  exact (h _ D.L _ (w972854 l) _ ⟨le_rfl, (inv_mul_cancel₀ ((w972854 l).ν.ne_zero (mul_ne_zero
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) (w084195 D.mem)))).ge⟩).1
theorem w400985 (w110666 : E.w416950) (w217802 : w643235) (s : v699051 D) (l : w682678) : w896646 D.L ℚ_[l] ≤ (w056596 D).comap (MonoidHom.mulSingle _ l) := by
  refine (Subgroup.closure_le _).2 fun g ⟨y, w223984, y2⟩ M m => ?_
  obtain ⟨p, w042049, hp⟩ := Nat.exists_infinite_primes (l.1 + 3)
  haveI := Fact.mk hp
  have c : p.Coprime l := (Nat.coprime_primes hp l.2).2 (by omega)
  obtain ⟨e, M', d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m.ne' l l.2.ne_one
  obtain ⟨B, w858269, hB⟩ := (Set.finite_range fun x : Fin D.n × Fin D.n => g⁻¹.1 x.1 x.2).isBounded.exists_pos_norm_le
  have o := w285094 (p := l) (mul_pos m l.2.pos)
  obtain ⟨α, ⟨a1, ⟨j, a2⟩, a3⟩, w560602⟩ := w110666 D l (p * M') y (w597550 s) (mul_pos hp.pos (Nat.pos_of_mul_pos_left m))
    (c.mul_left (l.2.coprime_iff_not_dvd.2 d).symm) w223984 _ (div_pos o w858269)
  obtain ⟨q, w087246, rfl⟩ := w502056 p (by omega) a1 c (dvd_mul_right _ _) a3
  refine ⟨q, w087246, fun l' => ?_⟩
  rw [MonoidHom.mulSingle_apply]
  obtain rfl | o' := eq_or_ne l' l
  · rw [Pi.mulSingle_eq_same]
    have t := w779333.mul (v := w972854 l') (A := g⁻¹.1) (B := (w733344 l' q).1 - g.1) (fun i j => hB _ ⟨(i, j), rfl⟩)
      (fun i j => (y2 ▸ w560602 i j :).le) w858269.le (div_pos o w858269).le
    rw [mul_div_cancel₀ _ w858269.ne', mul_sub, g.inv_mul] at t
    exact w364907 (norm_nonneg _) (w539718 _) (mul_mem (inv_mem (w965170 w217802 _ (Subgroup.subset_closure ⟨y, w223984, y2⟩))) (w645347 w087246 _))
      (w867180 t (w709720 (dvd_mul_right _ _))) (w273962 t o.le ((w709720 (dvd_mul_left _ _)).trans_lt Padic.norm_p_lt_one)
        (g⁻¹ * w733344 l' q).mul_inv w770000)
  · have c' := (Nat.coprime_primes l'.2 l.2).2 fun e => o' (Subtype.ext e)
    have u := Padic.norm_natCast_eq_one_iff.2 c'
    rw [Pi.mulSingle_eq_of_ne o', inv_one, one_mul]
    exact w364907 (norm_nonneg _) (w539718 _) (w645347 w087246 _) (w867180 (w447223 a3 c') ((w709720 (dvd_mul_left _ _)).trans (by simp [u])))
      (w867180 ((w039603 a2.1).2 a2 l').2 (by simp [u]))
theorem w628094 (w110666 : E.w416950) (w217802 : w643235) : w394847 := fun D s T g M m a b => by
  refine (?_ : g ∈ w056596 D) M m
  induction T using Finset.induction_on generalizing g with
  | empty => exact (funext fun l => b l (by simp) : g = 1) ▸ one_mem _
  | insert l T n ih =>
    convert mul_mem (Subgroup.mem_comap.1 (w400985 w110666 w217802 s l (a l (by simp)))) (ih (Function.update g l 1)
      (fun l' c => by rw [Function.update_of_ne (by rintro rfl; exact n c)]; exact a l' (by simp [c]))
      fun l' c => by by_cases e : l' = l <;> [(subst e; simp); (rw [Function.update_of_ne e]; exact b l' (by simp [c, e]))]) using 1
    funext l'
    rw [Pi.mul_apply, MonoidHom.mulSingle_apply]
    obtain rfl | e := eq_or_ne l' l <;> simp [*]
end w581521.w608183.w123324

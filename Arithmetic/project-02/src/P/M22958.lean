import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

private theorem w723778 {k M N : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (W : Submodule k M) [FiniteDimensional k W] (f : M →ₗ[k] N) (T : Submodule k N)
    [FiniteDimensional k T] (h : W.map f ≤ T) :
    finrank k W ≤ finrank k ↥(W ⊓ LinearMap.ker f) + finrank k T := by
  have h1 := (f.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have h2 : finrank k ↥(W ⊓ LinearMap.ker f) = finrank k ↥((LinearMap.ker f).comap W.subtype) := by
    rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  have h3 := Submodule.finrank_mono h
  omega

theorem w629875 : w627190 := by
  intro cl hI w415832 k F _ _ _ _ X j E hj hE
  have hg : 2 ≤ w236986 k F := by nlinarith [hj, Nat.zero_le (j ^ 2)]
  have w455624 : (2 : ℤ) ≤ w236986 k F := by exact_mod_cast hg
  have : FiniteDimensional k (w169090 k E) := cl.w581873 k F E
  have hLE := cl.w556807 k F E (by omega)
  obtain ⟨w057965, w249954⟩ := (hI k F F (w169090 k E)).2 (w169090 k E)
  have : FiniteDimensional k (box (w169090 k E) (w169090 k E)) := w249954 inferInstance inferInstance
  have hT : ∀ m : ℕ, (finrank k (w169090 k (E + E + (m : ℤ) • X.K)) : ℤ) =
      7 * (w236986 k F : ℤ) - 7 + m * (2 * w236986 k F - 2) := by
    intro m
    have hd : (E + E + (m : ℤ) • X.K).v957260 = 8 * (w236986 k F : ℤ) - 8 + m * (2 * w236986 k F - 2) := by
      rw [w763942, w763942, w706039, cl.w350606 k F X, hE]
      ring
    rw [cl.w556807 k F _ (by
      rw [hd]
      nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℤ) ≤ m) (by linarith : (0 : ℤ) ≤ 2 * w236986 k F - 2)]), hd]
    ring
  have key : ∀ m : ℕ, ((w236986 k F : ℤ) - 1) * (9 * w236986 k F - 9 - (m : ℤ) ^ 2 - 6 * m) ≤
      finrank k ↥(box (w169090 k E) (w169090 k E) ⊓ w684590 X.D m) := by
    intro m
    induction m with
    | zero =>
      rw [w921236, inf_top_eq, w057965]
      push_cast
      rw [hLE, hE]
      exact le_of_eq (by ring)
    | succ m ih =>
      have hsucc : box (w169090 k E) (w169090 k E) ⊓ w684590 X.D (m + 1) =
          (box (w169090 k E) (w169090 k E) ⊓ w684590 X.D m) ⊓ LinearMap.ker (w656176 X.D m) := by
        rw [w527055, inf_assoc]
      have w428092 : (box (w169090 k E) (w169090 k E) ⊓ w684590 X.D m).map (w656176 X.D m) ≤ w169090 k (E + E + (m : ℤ) • X.K) := by
        rintro _ ⟨s, hs, rfl⟩
        exact (w415832 k F X m s hs.2).2 E E hs.1
      have : FiniteDimensional k (w169090 k (E + E + (m : ℤ) • X.K)) := cl.w581873 k F _
      have hst := w723778 (box (w169090 k E) (w169090 k E) ⊓ w684590 X.D m) (w656176 X.D m) _ w428092
      rw [← hsucc] at hst
      have hst' : (finrank k ↥(box (w169090 k E) (w169090 k E) ⊓ w684590 X.D m) : ℤ) ≤
          finrank k ↥(box (w169090 k E) (w169090 k E) ⊓ w684590 X.D (m + 1)) + finrank k (w169090 k (E + E + (m : ℤ) • X.K)) := by
        exact_mod_cast hst
      have hTm := hT m
      have e : ((w236986 k F : ℤ) - 1) * (9 * w236986 k F - 9 - ((m : ℤ) + 1) ^ 2 - 6 * ((m : ℤ) + 1)) =
          ((w236986 k F : ℤ) - 1) * (9 * w236986 k F - 9 - (m : ℤ) ^ 2 - 6 * m) -
            (7 * (w236986 k F : ℤ) - 7 + m * (2 * w236986 k F - 2)) := by ring
      push_cast
      linarith
  have hpos := key j
  have hj' : (j : ℤ) ^ 2 + 6 * j + 9 < 9 * w236986 k F := by exact_mod_cast hj
  have h1 : (0 : ℤ) < ((w236986 k F : ℤ) - 1) * (9 * w236986 k F - 9 - (j : ℤ) ^ 2 - 6 * j) :=
    mul_pos (by linarith) (by linarith)
  have hlt : 0 < finrank k ↥(box (w169090 k E) (w169090 k E) ⊓ w684590 X.D j) := by exact_mod_cast h1.trans_le hpos
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := box (w169090 k E) (w169090 k E) ⊓ w684590 X.D j) (fun h => by
    rw [h, finrank_bot] at hlt
    exact lt_irrefl 0 hlt)
  exact ⟨s, hs, hs0⟩

end w439130.w902588.v878938

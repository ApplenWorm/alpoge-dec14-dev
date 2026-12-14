import P.M14858
import P.M54676

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

namespace w640555

variable {L : Type} [Field L] {S : w753444 L} (G : v298013 S)

theorem gen (k : ℕ) (i i' : S.ι) (h : (G.σ ^ k) i = i') : ∃ φ : S.K i ≃ₐ[L] S.K i',
    (∀ f, (G.Φ ^ k) f i' = φ (f i)) ∧
      ∀ P, (G.π ^ k) ⟨i, P⟩ = ⟨i', P.v412612 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩⟩ := by
  induction k generalizing i' with
  | zero =>
    obtain rfl : i = i' := h
    exact ⟨.refl, fun _ => rfl, fun P => congrArg (Sigma.mk i) (w877358.w876567 (by ext a; rfl))⟩
  | succ k ih =>
    obtain ⟨φ, h1, h2⟩ := ih _ rfl
    rw [pow_succ', Equiv.Perm.mul_apply] at h
    subst h
    refine ⟨φ.trans (G.I.φ _), fun f => ?_, fun P => ?_⟩
    · rw [pow_succ', AlgEquiv.mul_apply]
      exact (G.map _ _).trans (by rw [h1]; rfl)
    · rw [pow_succ', Equiv.Perm.mul_apply, h2, G.w059037]
      exact congrArg (Sigma.mk _) (w877358.w876567 (by ext a; rfl))

theorem v584265 {k : ℕ} {i : S.ι} {φ ψ : S.K i ≃ₐ[L] S.K i} (h : G.w588642 k i φ) (h' : ∀ f, (G.Φ ^ k) f i = ψ (f i)) :
    ψ = φ := AlgEquiv.ext fun y => by
  simpa using (h' (Pi.single i y)).symm.trans (h.2.1 (Pi.single i y))

end w640555

open w640555 in
theorem w567134 : w781868 := by
  intro hC hS hA L _ S G e ζ lam D
  obtain ⟨hd, hcu, -, w965006, w357076, -, hiso⟩ := hS L S
  obtain ⟨n1, w570428⟩ := (hiso S G.I).2 fun β => by rw [← G.w059037, ← G.w059037, G.w224517]
  have w629055 : ∀ (k : ℕ) i, (G.σ ^ k) i = i → ∃ φ, G.w588642 k i φ := fun k i h =>
    have ⟨φ, h1, h2⟩ := gen G k i i h
    ⟨φ, h, h1, h2⟩
  have w456038 : G.σ ^ e = 1 := Equiv.ext fun i => by
    obtain ⟨φ, h, -⟩ := gen G e i _ rfl
    have := h (Pi.single i 1)
    rw [D.pow, Pi.single_eq_same, map_one, AlgEquiv.one_apply] at this
    by_contra h'
    rw [Pi.single_eq_of_ne (show (G.σ ^ e) i ≠ i from h')] at this
    exact zero_ne_one this
  have w824431 : ∀ β, (G.π β ∈ S.v259673 ↔ β ∈ S.v259673) ∧ (G.π β ∈ S.w076362 ↔ β ∈ S.w076362) := fun β => by
    refine ⟨G.w059037 β ▸ n1 β, ?_⟩
    rw [w753444.w076362, mem_filter, mem_filter, G.w059037, n1, ← (w570428 β.1).1]
    rfl
  have fst : ∀ β, (G.π β).1 = G.σ β.1 := fun β => by rw [G.w059037]; rfl
  have w292208 : ∀ (k : ℕ) β, (G.π ^ k) β ∈ S.v259673 ↔ β ∈ S.v259673 := fun k β => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, (w824431 _).1, ih]
  have w857491 : ∀ k i φ, G.w588642 k i φ → ∀ m, G.w588642 (k * m) i (φ ^ m) := fun k i φ h m => by
    obtain ⟨ψ, hψ⟩ := w629055 (k * m) i (by rw [pow_mul]; exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self h.1 m)
    rwa [v584265 G hψ (ψ := φ ^ m) ?_]
    clear hψ
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => exact fun f => by rw [Nat.mul_succ, add_comm, pow_add, AlgEquiv.mul_apply, h.2.1, ih, pow_succ',
        AlgEquiv.mul_apply]
  refine ⟨w456038, Equiv.ext fun ⟨i, P⟩ => ?_, fun k β => ?_, w824431, fun β hβ => ?_, w629055,
    fun k i φ h => ⟨fun ψ h' => v584265 G h h'.2.1, w857491 k i φ h, fun hi => ?_⟩,
    fun h => AlgEquiv.ext fun f => funext fun i => (h i).2.1 f⟩
  · obtain ⟨φ, h⟩ := w629055 e i (by rw [w456038]; rfl)
    rw [h.2.2, ← v584265 G h (ψ := 1) fun f => by rw [D.pow]; rfl, ((hA L _ (S.X i)).1 P).1]
    rfl
  · induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      simp only [pow_succ', Equiv.Perm.mul_apply]
      rw [fst, ih.1, ih.2, G.w224517]
      exact ⟨rfl, rfl⟩
  · have h1 := (mem_filter.1 hβ).1
    have h2 := (w824431 β).1.2 h1
    obtain ⟨a1, a2, -, w560602⟩ := w965006 β h1 ((w357076 D.w093986 β h1).2 hβ).1
    obtain ⟨-, -, -, w810668⟩ := w965006 _ h2 ((w357076 D.w093986 _ h2).2 ((w824431 β).2.2 hβ)).1
    have w531508 := (w560602 _ (S.w093545.2 a1)).2 (.inr rfl)
    rcases (w810668 (S.w224517 (G.π (S.w278090 β))) (S.w093545.2 ((w824431 _).1.2 a1))).1
      (by rw [← G.w224517, ← G.w224517, fst, fst, w531508]) with h | h
    · exact (a2 (G.π.injective (S.w818513 h))).elim
    · exact (S.w818513 h).symm
  · have h1 := hd i
    have h2 : S.d i = 2 * w236986 L (S.K i) - 2 + (S.w426872 i).v957260 := by
      rw [w753444.d, v211053.w763942, hC.w350606]
    refine ⟨D.pos, D.prim, (v584265 G (w857491 k i φ h e) fun f => ?_).symm, fun P => ?_, fun P => ?_, by omega, by omega,
      by omega⟩
    · rw [mul_comm, pow_mul, D.pow, one_pow]
      rfl
    · rw [hcu]
      split_ifs <;> simp
    · rw [hcu, hcu, ← h.2.2]
      simp only [w292208]

end w439130.w902588.w526801

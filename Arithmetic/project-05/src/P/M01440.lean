module

public import P.M89084

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999
open Polynomial

namespace v748001

theorem v581351 {S : Type*} [Semiring S] {g h : w260135 →+* S} (h₁ : g (C X) = h (C X))
    (h₂ : g X = h X) : g = h := by
  refine Polynomial.ringHom_ext (fun c => ?_) h₂
  have : g.comp C = h.comp C :=
    Polynomial.ringHom_ext (fun q => RingHom.congr_fun (Subsingleton.elim
      ((g.comp C).comp C) ((h.comp C).comp C)) q) h₁
  exact RingHom.congr_fun this c

section Dual

variable (g : E[X])

abbrev w801083 : TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) →+* AdjoinRoot g :=
  (TrivSqZeroExt.fstHom (AdjoinRoot g) (AdjoinRoot g) (AdjoinRoot g)).toRingHom

def w836409 (α β : AdjoinRoot g) : w260135 →+* TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) :=
  eval₂RingHom (eval₂RingHom ((TrivSqZeroExt.inlHom _ _).comp
      ((AdjoinRoot.of g).comp ((algebraMap w260135 E).comp (algebraMap ℚ w260135))))
    (TrivSqZeroExt.inl (AdjoinRoot.of g (ι (C X))) + TrivSqZeroExt.inr α))
    (TrivSqZeroExt.inl (AdjoinRoot.of g (ι X)) + TrivSqZeroExt.inr β)

theorem w334837 (α β : AdjoinRoot g) (m : w260135) :
    (w836409 g α β m).fst = AdjoinRoot.of g (ι m) := by
  have : (w801083 g).comp (w836409 g α β) = (AdjoinRoot.of g).comp (algebraMap w260135 E) :=
    v581351 (by simp [w836409, ι]) (by simp [w836409, ι])
  exact RingHom.congr_fun this m

variable [Fact (Irreducible g)]

theorem w651011 (α β : AdjoinRoot g) (m : nonZeroDivisors w260135) :
    IsUnit (w836409 g α β m) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, w334837, isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ (AdjoinRoot.of g).injective).2
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors m.2)

def w396705 (α β : AdjoinRoot g) : E →+* TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) :=
  IsLocalization.lift (M := nonZeroDivisors w260135) (w651011 g α β)

theorem w538189 (α β : AdjoinRoot g) (e : E) : (w396705 g α β e).fst = AdjoinRoot.of g e := by
  have : (w801083 g).comp (w396705 g α β) = AdjoinRoot.of g :=
    IsLocalization.ringHom_ext (nonZeroDivisors w260135) (RingHom.ext fun m => by
      simp [w396705, IsLocalization.lift_eq, w334837, ι])
  exact RingHom.congr_fun this e

instance v398430 : CharZero (AdjoinRoot g) :=
  charZero_of_injective_ringHom (AdjoinRoot.of g).injective

def w794172 (u : E) (α β : AdjoinRoot g) : TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) :=
  TrivSqZeroExt.inl (AdjoinRoot.root g) +
    TrivSqZeroExt.inr ((w396705 g α β u).snd / (3 * AdjoinRoot.root g ^ 2))

theorem w065533 (u : E) (hu : u ≠ 0) (hg : g = X ^ 3 - C u) (α β : AdjoinRoot g) :
    g.eval₂ (w396705 g α β) (w794172 g u α β) = 0 := by
  have key : (X ^ 3 - C u : E[X]).eval₂ (AdjoinRoot.of g) (AdjoinRoot.root g) = 0 := by
    rw [← hg]; exact AdjoinRoot.eval₂_root g
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at key
  have hs : AdjoinRoot.root g ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), eq_comm, map_eq_zero_iff _ (AdjoinRoot.of g).injective] at key
    exact hu key
  rw [congrArg (fun q : E[X] => q.eval₂ (w396705 g α β) (w794172 g u α β)) hg]
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
  ext
  · simp [w794172, w538189, key]
  · simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_pow, w794172, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, add_zero, zero_add, TrivSqZeroExt.snd_zero, smul_eq_mul, nsmul_eq_mul]
    rw [show Nat.pred 3 = 2 from rfl]
    field_simp
    ring

end Dual

theorem w683162 (f : w260135) (a b : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree) :
    ι (f - C (C a)) / ι (f - C (C b)) ≠ 0 := by
  have hpos : 0 < f.degree := natDegree_pos_iff_degree_pos.1 hd
  have w713276 : ∀ c : ℚ, ι (f - C (C c)) ≠ 0 := fun c => by
    refine (map_ne_zero_iff _ (IsFractionRing.injective w260135 E)).2 ?_
    exact (hm.sub_of_left (lt_of_le_of_lt degree_C_le hpos)).ne_zero
  exact div_ne_zero (w713276 a) (w713276 b)

theorem w829844 (f : w260135) (a b : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree)
    (g : E[X]) [Fact (Irreducible g)] (hg : g = X ^ 3 - C (ι (f - C (C a)) / ι (f - C (C b)))) :
    ∃ Ψ : AdjoinRoot g → AdjoinRoot g →
        AdjoinRoot g →+* TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g),
      (∀ α β z, (Ψ α β z).fst = z) ∧ (∀ α β, (Ψ α β (AdjoinRoot.of g (ι (C X)))).snd = α) ∧
        ∀ α β, (Ψ α β (AdjoinRoot.of g (ι X))).snd = β := by
  set u := ι (f - C (C a)) / ι (f - C (C b))
  have hu : u ≠ 0 := w683162 f a b hm hd
  refine ⟨fun α β =>
    AdjoinRoot.lift (w396705 g α β) (w794172 g u α β) (w065533 g u hu hg α β),
    fun α β z => ?_, fun α β => ?_, fun α β => ?_⟩
  · induction z using AdjoinRoot.induction_on with
    | ih p =>
      rw [AdjoinRoot.lift_mk]
      change w801083 g _ = _
      rw [hom_eval₂, ← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
      congr 1
      · exact RingHom.ext fun e => w538189 g α β e
      · simp [w794172]
  · simp [AdjoinRoot.lift_of, w396705, IsLocalization.lift_eq, w836409, ι]
  · simp [AdjoinRoot.lift_of, w396705, IsLocalization.lift_eq, w836409, ι]

end v748001

end w439130.v648205.w308999

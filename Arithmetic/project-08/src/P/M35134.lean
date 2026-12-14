module

public import P.M90956
public import P.M38654

@[expose] public section

noncomputable section
namespace w357961
namespace w790957
open v747052 v747052.Sub Matrix
universe u

section Calculus
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ μ ι' κ' : Type}

theorem w758223 (t : Matrix κ ι ℤ) : w837720 ℤ t = t := by ext; simp
theorem w672750 [DecidableEq ι] : w837720 R (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem w443073 : w837720 R (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
theorem w833564 (t : Matrix κ ι ℤ) : w837720 R (-t) = -w837720 R t := by ext; simp
theorem w361061 (f : κ → ι) : w837720 R (w996693 ℤ f) = w996693 R f := w973575 (Int.castRingHom R) f
theorem w073068 [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : w837720 R (s * t) = w837720 R s * w837720 R t :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem w636554 (s : Matrix κ ι ℤ) (t : Matrix μ ι ℤ) :
    w837720 R (fromRows s t) = fromRows (w837720 R s) (w837720 R t) := fromRows_map ..
theorem w026193 (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    w837720 R (fromCols s t) = fromCols (w837720 R s) (w837720 R t) := fromCols_map ..
theorem w109481 (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    w837720 R (fromBlocks s 0 0 t) = fromBlocks (w837720 R s) 0 0 (w837720 R t) := by
  rw [w837720, fromBlocks_map, Matrix.map_zero _ Int.cast_zero, Matrix.map_zero _ Int.cast_zero]
theorem w782199 [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • w837720 ℚ t' :=
  ⟨(t.den : ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem w217642 (s : Matrix κ ι R) (t : Matrix μ ι R) :
    v663963 (fromRows s t) (⊥ : M.Sub (κ ⊕ μ)) = v663963 s ⊥ ⊓ v663963 t ⊥ :=
  w998530 fun x => by simp [w668979, funext_iff]

theorem w337399 (v : Matrix ι κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    v814383 v U ≤ V.pow ι :=
  Finset.sup_le fun i _ => (v146988 _ ((h i).trans (w972527 V).ge)).trans (w458927 _ V)

theorem w031894 (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    v814383 (fromCols v v') (Sum.elim U U') = v814383 v U ⊔ v814383 v' U' := by
  refine eq_of_forall_ge_iff fun B => ?_
  simp only [v814383, Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Sum.forall, sup_le_iff]
  rfl

theorem w306510 (v : Matrix ι κ R) (v' : Matrix ι' κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    v814383 (fromBlocks v 0 0 v') (Sum.elim U U') = (v814383 v U).w530411 (v814383 v' U') := by
  classical
  have e : (1 : Matrix (ι ⊕ ι') (ι ⊕ ι') R) = fromCols (fromRows 1 0) (fromRows 0 1) := by
    rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one]
  rw [← Sub.v117787 (Sub.w530411 _ _), e, w182493, v042817, v042817, ← w031894, fromRows_mul, fromRows_mul,
    fromCols_fromRows_eq_fromBlocks]
  simp only [Matrix.one_mul, Matrix.zero_mul]

theorem w848939 (U : κ → M.Sub Unit) : Sub.v361912 U = v814383 (w996693 R Prod.snd) U := by
  classical
  have e : (fun j p : Unit × κ => w996693 R Prod.snd j p.2) = (1 : Matrix (Unit × κ) (Unit × κ) R) := by
    ext j p
    simp [w996693, Matrix.one_apply, Prod.ext_iff, eq_comm]
  rw [w579179, e, Sub.v117787]

theorem w788841 (X : M.Sub ι) (X' : M.Sub ι') (k : Matrix κ ι R) (k' : Matrix κ' ι' R) (p : Matrix μ ι R)
    (p' : Matrix μ ι' R) :
    (X.w530411 X' ⊓ v663963 (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) ⊥).map (fromCols p 0) =
      (X ⊓ v663963 k ⊥).map p ⊓ (X' ⊓ v663963 k' ⊥).map p' := by
  refine w998530 fun y => ?_
  have elim : ∀ (a : κ → M.W) (b : κ' → M.W), Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := fun a b => by simp [funext_iff]
  simp only [w217642, v501117, v695908, w509559, v205885, v860310, w458368, w015096, w237600,
    w680580, add_zero, zero_add, add_neg_eq_zero, elim]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, ⟨h, hk⟩, rfl⟩, _, ⟨h', hk'⟩, e.symm⟩
  · rintro ⟨⟨x, ⟨h, hk⟩, rfl⟩, x', ⟨h', hk'⟩, e⟩
    exact ⟨Sum.elim x x', ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Calculus

structure v528738 (A ι : Type) : Type 1 where
  (ρ κ μ : Type)
  [w546357 : Fintype ρ]
  [w872919 : Fintype κ]
  [w190957 : Fintype μ]
  v : Matrix ρ κ ℤ
  a : κ → A
  k : Matrix μ ρ ℤ
  p : Matrix ι ρ ℤ
attribute [instance] v528738.w546357 v528738.w872919 v528738.w190957

namespace v528738
variable {A ι κ : Type} [Fintype ι] [Fintype κ] {R : Type} [CommRing R] {M : v747052.{u} R}

def eval (d : v528738 A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  (v814383 (w837720 R d.v) (fun i => U (d.a i)) ⊓ v663963 (w837720 R d.k) ⊥).map (w837720 R d.p)

def gen (a : A) : v528738 A Unit := ⟨Unit, Unit, Unit, 1, fun _ => a, 0, 1⟩
def map (t : Matrix κ ι ℤ) (d : v528738 A ι) : v528738 A κ := ⟨d.ρ, d.κ, d.μ, d.v, d.a, d.k, t * d.p⟩
def v467638 (d d' : v528738 A ι) : v528738 A ι :=
  ⟨d.ρ ⊕ d'.ρ, d.κ ⊕ d'.κ, (d.μ ⊕ d'.μ) ⊕ ι, fromBlocks d.v 0 0 d'.v, Sum.elim d.a d'.a,
    fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)), fromCols d.p 0⟩

variable (U : A → M.Sub Unit)

theorem w241943 (a : A) : (gen a).eval U = U a := by
  change (v814383 (w837720 R (1 : Matrix Unit Unit ℤ)) (fun _ => U a) ⊓ v663963 (w837720 R (0 : Matrix Unit Unit ℤ)) ⊥).map
    (w837720 R (1 : Matrix Unit Unit ℤ)) = U a
  rw [w672750, w443073, v306500, inf_top_eq, Sub.v117787, v814383, Finset.univ_unique, Finset.sup_singleton]
  exact Sub.v117787 _

theorem v803917 (t : Matrix κ ι ℤ) (d : v528738 A ι) : (d.map t).eval U = (d.eval U).map (w837720 R t) := by
  rw [eval, eval, Sub.v708928, ← w073068]; rfl

theorem w148012 (d d' : v528738 A ι) : (d.v467638 d').eval U = d.eval U ⊓ d'.eval U := by
  have e : (fun i => U (Sum.elim d.a d'.a i)) = Sum.elim (fun i => U (d.a i)) fun i => U (d'.a i) := by
    funext i; cases i <;> rfl
  rw [eval, eval, eval, ← w788841, ← w306510, ← e, ← w109481, ← w109481, ← w833564,
    ← w026193, ← w636554, ← w443073, ← w026193]
  rfl

theorem w489192 {M : v747052.{u} ℚ} {U : A → M.Sub Unit} (top : ∃ a, U a = ⊤) {S : M.Sub ι}
    (h : v968609 (Set.range U) ι S) : ∃ d : v528738 A ι, d.eval U = S := by
  obtain ⟨n, m, W, k, p, hW, rfl⟩ := h.v666667
  choose a ha using fun j => show ∃ a, U a = W j from (hW j).elim id fun e => e ▸ top
  obtain ⟨c, k', hc, rfl⟩ := w782199 k
  obtain ⟨c', p', hc', rfl⟩ := w782199 p
  refine ⟨⟨Unit × Fin n, Fin n, Fin m, w996693 ℤ Prod.snd, a, k', p'⟩, ?_⟩
  rw [w583701 hc', w956577 hc, w848939, ← funext ha, ← w361061 (R := ℚ)]
  rfl

theorem w172082 {M : w322504.{u} R} (U : A → M.Sub Unit) (d : v528738 A ι) : w322504.w553964 (M := M) (d.eval U) =
    w322504.w553964 (M := M) (v814383 (w837720 R (fromRows d.k d.p * d.v)) fun i => U (d.a i)) -
      w322504.w553964 (M := M) (v814383 (w837720 R (d.k * d.v)) fun i => U (d.a i)) := by
  set X : M.Sub d.ρ := v814383 (w837720 R d.v) fun i => U (d.a i)
  have h₁ := w322504.w361357 (w837720 R d.k) X
  have h₂ := w322504.w361357 (w837720 R (fromRows d.k d.p)) X
  have h₃ := w322504.w361357 (w837720 R d.p) (X ⊓ v663963 (w837720 R d.k) ⊥)
  rw [inf_assoc, ← w217642, ← w636554] at h₃
  rw [w073068, w073068, ← v042817, ← v042817, eval]
  linarith
end v528738

end w790957
end w357961

module
public import P.M90956
public import P.M38654

@[expose] public section

noncomputable section
namespace w357961
namespace w790957
open v747052 v747052.Sub Matrix
universe u

private theorem w049889 {α β W : Type*} [Zero W] {a : α → W} {b : β → W} :
    Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by simp [funext_iff, Sum.forall]

section Calculus
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ μ ι' κ' : Type}

theorem w758223 (t : Matrix κ ι ℤ) : w837720 ℤ t = t := by ext; simp
theorem w672750 [DecidableEq ι] : w837720 R (1 : Matrix ι ι ℤ) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one
theorem w443073 : w837720 R (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
theorem w833564 (t : Matrix κ ι ℤ) : w837720 R (-t) = -w837720 R t := Matrix.map_neg _ Int.cast_neg t
theorem w361061 (f : κ → ι) : w837720 R (w996693 ℤ f) = w996693 R f := w973575 (Int.castRingHom R) f
theorem w073068 [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : w837720 R (s * t) =
    w837720 R s * w837720 R t :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem w636554 (s : Matrix κ ι ℤ) (t : Matrix μ ι ℤ) :
    w837720 R (fromRows s t) = fromRows (w837720 R s) (w837720 R t) := by ext (i | i) j <;> rfl
theorem w026193 (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    w837720 R (fromCols s t) = fromCols (w837720 R s) (w837720 R t) := by ext i (j | j) <;> rfl
theorem w109481 (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    w837720 R (fromBlocks s 0 0 t) = fromBlocks (w837720 R s) 0 0 (w837720 R t) := by
  ext (i | i) (j | j) <;> simp
theorem w782199 [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • w837720 ℚ t' := by
  let D := ∏ k, ∏ i, (t k i).den
  have hD : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 <| Finset.prod_ne_zero_iff.2 fun k _ =>
    Finset.prod_ne_zero_iff.2 fun i _ => (t k i).den_ne_zero
  have key : ∀ q : ℚ, q.den ∣ D → ((q.num * (D / q.den : ℕ) : ℤ) : ℚ) = q * D := by
    rintro q ⟨e, he⟩
    rw [he, Nat.mul_div_cancel_left _ q.den_pos]
    push_cast
    rw [← Rat.mul_den_eq_num]; ring
  refine ⟨(D : ℚ)⁻¹, Matrix.of fun k i => (t k i).num * (D / (t k i).den : ℕ),
      (inv_ne_zero hD).isUnit, ?_⟩
  ext k i
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  rw [key _ ((Finset.dvd_prod_of_mem (fun i => (t k i).den) (Finset.mem_univ i)).trans
    (Finset.dvd_prod_of_mem (fun k => ∏ i, (t k i).den) (Finset.mem_univ k)))]
  field_simp

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem w217642 (s : Matrix κ ι R) (t : Matrix μ ι R) :
    v663963 (fromRows s t) (⊥ : M.Sub (κ ⊕ μ)) = v663963 s ⊥ ⊓ v663963 t ⊥ :=
  Sub.w998530 fun x => by simp only [Sub.v695908, Sub.v205885, Sub.v860310, w668979,
      w049889]

theorem w337399 (v : Matrix ι κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    v814383 v U ≤ V.pow ι := Finset.sup_le fun i _ => by
  have := Sub.w458927 (Matrix.of fun j (_ : Unit) => v j i) (U i)
  rw [Sub.w972527] at this
  exact this.trans fun _ hx => Sub.v998217.2 fun j => h i (Sub.v998217.1 hx j)

theorem w031894 (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    v814383 (fromCols v v') (Sum.elim U U') = v814383 v U ⊔ v814383 v' U' := by
  simp only [Sub.v814383]
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem w306510 (v : Matrix ι κ R) (v' : Matrix ι' κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    v814383 (fromBlocks v 0 0 v') (Sum.elim U U') = (v814383 v U).w530411 (v814383 v' U') := by
  classical
  have hl : v814383 (fromRows v (0 : Matrix ι' κ R)) U =
      (v814383 v U).map (fromRows (1 : Matrix ι ι R) 0) := by
    rw [Sub.v042817, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  have hr : v814383 (fromRows (0 : Matrix ι κ' R) v') U' =
      (v814383 v' U').map (fromRows (0 : Matrix ι ι' R) 1) := by
    rw [Sub.v042817, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  rw [← fromCols_fromRows_eq_fromBlocks, w031894, hl, hr, ← Sub.w182493,
    fromCols_fromRows_eq_fromBlocks, fromBlocks_one, Sub.v117787]

theorem w848939 (U : κ → M.Sub Unit) : Sub.v361912 U = v814383 (w996693 R Prod.snd) U := by
  classical
  have e : (fun j (q : Unit × κ) => w996693 R Prod.snd j q.2) =
      (1 : Matrix (Unit × κ) (Unit × κ) R) := by
    ext ⟨⟨⟩, j⟩ ⟨⟨⟩, j'⟩; simp [w996693, one_apply, eq_comm]
  rw [Sub.w579179, e, Sub.v117787]

theorem w788841 (X : M.Sub ι) (X' : M.Sub ι') (k : Matrix κ ι R) (k' : Matrix κ' ι' R) (p : Matrix μ ι R)
    (p' : Matrix μ ι' R) :
    (X.w530411 X' ⊓ v663963 (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) ⊥).map (fromCols p 0) =
      (X ⊓ v663963 k ⊥).map p ⊓ (X' ⊓ v663963 k' ⊥).map p' := Sub.w998530 fun y => by
  simp only [Sub.v501117, Sub.v695908, Sub.w509559, Sub.v205885, Sub.v860310, w668979,
      w458368,
    w015096, w237600, w680580, add_zero, zero_add, w049889, add_neg_eq_zero]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, ⟨hk, hk'⟩, hp⟩, rfl⟩
    exact ⟨⟨_, ⟨h, hk⟩, rfl⟩, _, ⟨h', hk'⟩, hp.symm⟩
  · rintro ⟨⟨a, ⟨ha, hk⟩, rfl⟩, a', ⟨ha', hk'⟩, hp⟩
    exact ⟨Sum.elim a a', ⟨⟨ha, ha'⟩, ⟨hk, hk'⟩, hp.symm⟩, rfl⟩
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
  have h0 : v663963 (0 : Matrix Unit Unit R) (⊥ : M.Sub Unit) = ⊤ := top_unique fun x _ => by simp
  have h1 : (Matrix.of fun i (_ : Unit) => (1 : Matrix Unit Unit R) i default) = 1 := by ext; simp
  have e : (gen a).eval U = Sub.map (w837720 R (1 : Matrix Unit Unit ℤ))
      (v814383 (w837720 R (1 : Matrix Unit Unit ℤ)) (fun _ : Unit => U a) ⊓ v663963 (w837720 R (0 : Matrix Unit Unit ℤ)) ⊥) := rfl
  rw [e, w672750, w443073, h0, inf_top_eq, Sub.v117787]
  simp only [Sub.v814383, Finset.univ_unique, Finset.sup_singleton]
  show Sub.map _ (U a) = U a
  rw [h1, Sub.v117787]

theorem v803917 (t : Matrix κ ι ℤ) (d : v528738 A ι) :
    (d.map t).eval U = (d.eval U).map (w837720 R t) := by
  unfold eval
  rw [Sub.v708928, ← w073068]
  rfl

theorem w148012 (d d' : v528738 A ι) : (d.v467638 d').eval U = d.eval U ⊓ d'.eval U := by
  have hU : (fun i => U (Sum.elim d.a d'.a i)) =
      Sum.elim (fun i => U (d.a i)) (fun i => U (d'.a i)) := by
    funext i; cases i <;> rfl
  show Sub.map (w837720 R (fromCols d.p 0)) (v814383 (w837720 R (fromBlocks d.v 0 0 d'.v))
    (fun i => U (Sum.elim d.a d'.a i)) ⊓ v663963 (w837720 R (fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)))) ⊥) = _
  rw [hU, w026193, w109481, w636554, w109481, w026193,
      w833564, w443073,
    w306510, w788841]
  rfl

theorem w489192 {M : v747052.{u} ℚ} {U : A → M.Sub Unit} (top : ∃ a, U a = ⊤) {S : M.Sub ι}
    (h : v968609 (Set.range U) ι S) : ∃ d : v528738 A ι, d.eval U = S := by
  obtain ⟨a₀, ha₀⟩ := top
  obtain ⟨w, rfl⟩ := (v747052.w074639 U S).1 h
  obtain ⟨n, m, a, k, p, hw⟩ := w.v666667
  obtain ⟨c, k', hc, rfl⟩ := w782199 k
  obtain ⟨c', p', hc', rfl⟩ := w782199 p
  refine ⟨⟨Unit × Fin n, Fin n, Fin m, w996693 ℤ Prod.snd, fun j => (a j).elim a₀ id, k', p'⟩, ?_⟩
  have e : (fun j => U ((a j).elim a₀ id)) = fun j => (a j).elim ⊤ U :=
      funext fun j => by cases a j <;> simp [ha₀]
  rw [hw M U, Sub.w583701 hc', Sub.w956577 hc]
  show Sub.map _ (v814383 (w837720 ℚ (w996693 ℤ Prod.snd)) (fun j => U ((a j).elim a₀ id)) ⊓ _) = _
  rw [w361061, ← w848939, e]

theorem w172082 {M : w322504.{u} R} (U : A → M.Sub Unit) (d : v528738 A ι) : w322504.w553964 (M := M) (d.eval U) =
    w322504.w553964 (M := M) (v814383 (w837720 R (fromRows d.k d.p * d.v)) fun i => U (d.a i)) -
      w322504.w553964 (M := M) (v814383 (w837720 R (d.k * d.v)) fun i => U (d.a i)) := by
  rw [eval, w073068, w073068, w636554, ← Sub.v042817, ← Sub.v042817]
  have h1 := w322504.w361357 (M := M) (w837720 R d.p) ((v814383 (w837720 R d.v) fun i => U (d.a i)) ⊓ v663963 (w837720 R d.k) ⊥)
  have h2 := w322504.w361357 (M := M) (w837720 R d.k) (v814383 (w837720 R d.v) fun i => U (d.a i))
  have h3 := w322504.w361357 (M := M) (fromRows (w837720 R d.k) (w837720 R d.p)) (v814383 (w837720 R d.v) fun i => U (d.a i))
  rw [w217642, ← inf_assoc] at h3
  linarith
end v528738

end w790957
end w357961

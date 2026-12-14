module
public import P.M63656
public import P.M06160

@[expose] public section

noncomputable section
namespace w387988.w897473
open w439130.V

namespace w310054

section Point
variable {L F : Type} [Field L] [Field F] (z : v294081 L F)

private theorem w557432 {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [v294081.val, h]

private theorem v767216 : z.val 0 = 0 := by
  rw [w557432 z z.A.zero_mem]
  exact map_zero z.φ

private theorem v939105 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [w557432 z (z.A.mul_mem ha hb), w557432 z ha, w557432 z hb, ← map_mul]
  rfl

private theorem v701206 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  rw [w557432 z (z.A.sub_mem ha hb), w557432 z ha, w557432 z hb, ← map_sub]
  rfl

private theorem w427006 {ι : Type} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, w557432 z z.A.one_mem]
    exact map_one z.φ
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      v939105 z (h i (Finset.mem_insert_self i s))
        (z.A.prod_mem fun k hk => h k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => h k (Finset.mem_insert_of_mem hk)]

private theorem w107278 {A : Type} (H : MvPolynomial A L) (β : A →₀ ℕ) :
    (w953457 z H).coeff β = z.val (H.coeff β) := by
  classical
  rw [w953457, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, v767216]

private theorem w082089 {A : Type} (p : MvPolynomial A z.A) :
    w953457 z (MvPolynomial.map z.A.subtype p) = MvPolynomial.map z.φ p := by
  ext β
  rw [w107278, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  exact w557432 z (p.coeff β).2

end Point

private theorem w449948 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : ℕ → R)
    (D : ℕ) :
    f (w167561 a D) = w167561 (fun m => f (a m)) D := by
  rw [w167561, w167561, RingHom.map_det]
  congr 1

private theorem w855295 {L F E A : Type} [Field L] [Field F] [Field E] [Algebra F E]
    (z : v294081 L F) (v : A → E) (a : ℕ → MvPolynomial A L)
    (ha : ∀ m, a m ∈ (MvPolynomial.map (σ := A) z.A.subtype).range) (D : ℕ) :
    MvPolynomial.aeval v (w953457 z (w167561 a D)) =
      w167561 (fun m => MvPolynomial.aeval v (w953457 z (a m))) D := by
  choose a' ha' using fun m => RingHom.mem_range.1 (ha m)
  have h1 : w167561 a D = MvPolynomial.map z.A.subtype (w167561 a' D) := by
    rw [w449948]
    simp only [ha']
  let Ψ : MvPolynomial A z.A →+* E :=
    (MvPolynomial.aeval v).toRingHom.comp (MvPolynomial.map z.φ)
  have h2 : ∀ p, MvPolynomial.aeval v (w953457 z (MvPolynomial.map z.A.subtype p)) = Ψ p :=
      fun p => by
    rw [w082089]
    rfl
  rw [h1, h2, w449948]
  congr 1
  funext m
  rw [← ha' m, h2]

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : v354052 F K}
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)} {z : v294081 P.L F}

omit [NumberField F] in
private theorem w040578 (w293243 : ∀ a, ∀ f ∈ z.A, v239065 P a f ∈ z.A)
    (hinv : ∀ m : ℕ, ((m.factorial : P.L))⁻¹ ∈ z.A) {f : P.L} (hf : f ∈ z.A) (m : ℕ) :
    w593185 P f m ∈ (MvPolynomial.map (σ := 𝓑.v185394) z.A.subtype).range := by
  have step : ∀ p ∈ (MvPolynomial.map (σ := 𝓑.v185394) z.A.subtype).range,
      w181392 P p ∈ (MvPolynomial.map (σ := 𝓑.v185394) z.A.subtype).range := by
    rintro _ ⟨p, rfl⟩
    refine Subring.sum_mem _ fun a _ =>
      Subring.mul_mem _ ⟨MvPolynomial.X a, MvPolynomial.map_X _ _⟩
        (Subring.sum_mem _ fun β _ => ?_)
    have hc : v239065 P a ((MvPolynomial.map z.A.subtype p).coeff β) ∈ z.A := by
      rw [MvPolynomial.coeff_map]
      exact w293243 a _ (p.coeff β).2
    exact ⟨MvPolynomial.monomial β ⟨_, hc⟩, MvPolynomial.map_monomial _ _ _⟩
  have it : ∀ n, (w181392 P)^[n] (MvPolynomial.C f) ∈
      (MvPolynomial.map (σ := 𝓑.v185394) z.A.subtype).range := by
    intro n
    induction n with
    | zero => exact ⟨MvPolynomial.C ⟨f, hf⟩, MvPolynomial.map_C _ _⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih
  rw [w593185, MvPolynomial.smul_eq_C_mul]
  exact Subring.mul_mem _ ⟨MvPolynomial.C ⟨_, hinv m⟩, MvPolynomial.map_C _ _⟩ (it m)

end w310054

open w310054 in
theorem w272319 : w310054 := by
  intro F K _ _ _ _ 𝓑 y H q P z v S w406717 w605118 heval hcoeff w197245
  have w293243 : ∀ a, ∀ f ∈ z.A, v239065 P a f ∈ z.A := fun a f hf => (w197245 ⟨f, hf⟩).choose a
  have w764751 : ∀ (f : P.L) (hf : f ∈ z.A),
      PowerSeries.derivative (R := AlgebraicClosure F) (S ⟨f, hf⟩) =
        ∑ a, PowerSeries.C (v a) * S ⟨_, w293243 a f hf⟩ :=
    fun f hf => (w197245 ⟨f, hf⟩).choose_spec
  have hx : ∀ j, ∀ f ∈ (q j).1,
      P.x (.inl j) f ∈ z.A ∧ z.val (P.x (.inl j) f) = v080867 (q j) f :=
    fun j f hf => heval.mem (.inl j) f hf
  have ht : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((w406717 j).2.2 𝓑.t (Or.inl rfl)).1
  have hs : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b =>
    mul_mem (pow_mem (ht j) _)
      ((w406717 j).2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  have w083233 : ∀ n : ℕ, (n : P.L) ∈ z.A ∧ z.val (n : P.L) = n := fun n => by
    have := heval.const (n : F)
    rwa [map_natCast] at this
  have w146819 : ∀ e,
      v597120 P e ∈ z.A ∧ z.val (v597120 P e) = ∏ j, ((e : F) - v080867 (q j) 𝓑.t) := fun e => by
    have hm : ∀ j ∈ Finset.univ, (e : P.L) - P.x (.inl j) 𝓑.t ∈ z.A := fun j _ =>
      z.A.sub_mem (w083233 e).1 (hx j _ (ht j)).1
    refine ⟨z.A.prod_mem hm, ?_⟩
    rw [v597120, w427006 z _ _ hm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [v701206 z (w083233 e).1 (hx j _ (ht j)).1, (w083233 e).2, (hx j _ (ht j)).2]
  have w135205 : z.val (v597120 P 0) ≠ 0 := by
    rw [(w146819 0).2]
    exact Finset.prod_ne_zero_iff.2 fun j _ =>
      sub_ne_zero.2 (w605118.2.1 j 0 (Nat.zero_le _)).symm
  have h0 : v597120 P 0 ≠ 0 := fun h => w135205 (by rw [h, v767216])
  have hquot : ∀ e, v597120 P e / v597120 P 0 ∈ z.A := fun e => by
    rw [div_eq_mul_inv]
    exact z.A.mul_mem (w146819 e).1 (heval.inv _ (w146819 0).1 w135205)
  have hinv : ∀ m : ℕ, ((m.factorial : P.L))⁻¹ ∈ z.A := fun m =>
    heval.inv _ (w083233 _).1 (by rw [(w083233 _).2]; exact_mod_cast Nat.factorial_ne_zero m)
  let ψ : ∀ j, (q j).1 →+* PowerSeries (AlgebraicClosure F) := fun j => S.comp
    { toFun := fun f => ⟨P.x (.inl j) f, (hx j f f.2).1⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have hψ : ∀ j (f : (q j).1), ψ j f = S ⟨P.x (.inl j) f, (hx j f f.2).1⟩ := fun j f => rfl
  let u : 𝓑.v185394 → PowerSeries (AlgebraicClosure F) := fun j => ψ j ⟨𝓑.t, ht j⟩
  let φ : ℕ → PowerSeries (AlgebraicClosure F) := fun e => S ⟨_, hquot e⟩
  set V : Matrix 𝓑.v185394 𝓑.v185394 P.L := Matrix.of fun j b => v821038 P (.inl j) b with hV
  have w557112 : V.det ≠ 0 := by
    let w142202 : Matrix 𝓑.v185394 𝓑.v185394 z.A :=
      Matrix.of fun j b => ⟨P.x (.inl j) (𝓑.s b), (hx j _ (hs j b)).1⟩
    have e1 : V.det = z.A.subtype w142202.det := by
      rw [RingHom.map_det]
      rfl
    have e2 : z.φ w142202.det = (Matrix.of fun j b => v080867 (q j) (𝓑.s b)).det := by
      rw [RingHom.map_det]
      congr 1
      ext j b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, w142202]
      rw [← w557432 z, (hx j _ (hs j b)).2]
    intro h
    apply w605118.2.2
    rw [← e2, e1] at *
    have : w142202.det = 0 := by simpa using h
    rw [this, map_zero]
  have w684189 : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (Ne.isUnit w557112)
  have w887656 : ∀ a j, v239065 P a (P.x (.inl j) 𝓑.t) = V⁻¹ a j := fun a j => by
    rw [w865507.w705550, 𝓑.w308399, map_one, mul_one]
  have hdu : ∀ j, PowerSeries.derivative (R := AlgebraicClosure F) (u j) =
      ∑ a, PowerSeries.C (v a) * S ⟨_, w293243 a _ (hx j _ (ht j)).1⟩ := fun j => w764751 _ _
  refine ⟨ψ, u, φ, fun j h => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro j f
    rw [hψ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcoeff]
    have : w593185 P (P.x (.inl j) f) 0 =
        MvPolynomial.map z.A.subtype (MvPolynomial.C ⟨_, (hx j f f.2).1⟩) := by
      simp [w593185]
    rw [this, w082089, MvPolynomial.map_C, MvPolynomial.aeval_C, ← w557432 z,
      (hx j f f.2).2]
  · intro j f h
    rw [hψ, hψ, w764751, hdu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : (⟨_, w293243 a _ (hx j f f.2).1⟩ : z.A) =
        ⟨_, (hx j _ h).1⟩ * ⟨_, w293243 a _ (hx j _ (ht j)).1⟩ := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul]
      rw [w887656, w865507.w705550, mul_comm]
    rw [this, map_mul]
    ring
  · intro b h
    have hsum : ∀ a,
        (∑ j, (⟨_, w293243 a _ (hx j _ (ht j)).1⟩ : z.A) * ⟨_, (hx j _ (h j)).1⟩) =
          if a = b then 1 else 0 := by
      intro a
      apply Subtype.ext
      have : (V⁻¹ * V) a b = ∑ j, V⁻¹ a j * P.x (.inl j) (𝓑.s b) := by
        simp [Matrix.mul_apply, hV, v821038]
      rw [w684189, Matrix.one_apply] at this
      push_cast
      simp only [w887656]
      rw [← this]
      split_ifs <;> rfl
    calc ∑ j, ψ j ⟨_, h j⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (u j)
        = ∑ a, PowerSeries.C (v a) * S (∑ j,
            (⟨_, w293243 a _ (hx j _ (ht j)).1⟩ : z.A) * ⟨_, (hx j _ (h j)).1⟩) := by
          simp_rw [hdu, Finset.mul_sum, map_sum, map_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hψ]
          ring
      _ = PowerSeries.C (v b) := by
          simp_rw [hsum, apply_ite S, map_one, map_zero, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro e _
    have hS : ∀ e, S ⟨_, (w146819 e).1⟩ =
        ∏ j, ((e : PowerSeries (AlgebraicClosure F)) - u j) := fun e => by
      have : (⟨_, (w146819 e).1⟩ : z.A) = ∏ j, ((e : z.A) - ⟨_, (hx j _ (ht j)).1⟩) := by
        apply Subtype.ext
        simp [v597120]
      rw [this, map_prod]
      simp only [map_sub, map_natCast]
      rfl
    have h1 : ∏ j, -u j = S ⟨_, (w146819 0).1⟩ := by
      rw [hS]
      simp
    rw [h1, ← map_mul, ← hS]
    congr 1
    apply Subtype.ext
    exact div_mul_cancel₀ _ h0
  · intro e _ D
    rw [w470916, w855295 z v _ (fun m => w040578 w293243 hinv (hquot e) m)]
    congr 1
    funext m
    exact (hcoeff ⟨_, hquot e⟩ m).symm

end w387988.w897473

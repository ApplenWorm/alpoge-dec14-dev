import P.M90018

set_option autoImplicit false
noncomputable section
namespace w872523.P.w614323
open Matrix
open Fintype (card)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

section form
variable {R : Type} [CommRing R]
def w296653 (E a b : Matrix ι ι R) : R := E.det * (a * E.adjugate * bᵀ * E).trace
theorem w812048 (E x y z : Matrix ι ι R) (n : ℕ) : w296653 E (x + n • y) z = w296653 E x z + n * w296653 E y z := by
  simp only [w296653, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul]
  rw [nsmul_eq_mul]; ring
theorem w722580 (E x y z : Matrix ι ι R) (n : ℕ) : w296653 E z (x + n • y) = w296653 E z x + n * w296653 E z y := by
  simp only [w296653, transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul]
  rw [nsmul_eq_mul]; ring
theorem w422765 (a : Matrix ι ι ℤ) : ((a.trace : ℤ) : R) = (v930430 R a).trace := AddMonoidHom.map_trace (Int.castRingHom R) a
theorem w619539 (E a b : Matrix ι ι ℤ) : ((w296653 E a b : ℤ) : R) = w296653 (v930430 R E) (v930430 R a) (v930430 R b) := by
  have e : v930430 R E.adjugate = (v930430 R E).adjugate := (Int.castRingHom R).map_adjugate E
  have d : ((E.det : ℤ) : R) = (v930430 R E).det := (Int.castRingHom R).map_det E
  rw [w296653, Int.cast_mul, d, w422765, w099627, w099627, w099627, e]
  rfl
theorem w300976 {E ρ ρ' : Matrix ι ι R} {χ : R} (h1 : ρ' * ρ = 1) (h2 : ρ * ρ' = 1) (hE : ρᵀ * E * ρ = χ • E) (a b : Matrix ι ι R) :
    w296653 E (ρ * a * ρ') (ρ * b * ρ') = w296653 E a b := by
  have t : ρ'ᵀ * ρᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
  have w456038 : χ • (ρ' * E.adjugate * ρ'ᵀ) * E = E.det • 1 := by
    rw [Matrix.smul_mul, ← Matrix.mul_smul, ← hE]
    calc _ = ρ' * (E.adjugate * (ρ'ᵀ * ρᵀ) * E) * ρ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [t, Matrix.mul_one, adjugate_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]
  have w475049 : E.det • χ • (ρ' * E.adjugate * ρ'ᵀ) = E.det • E.adjugate := by
    have := congrArg (· * E.adjugate) w456038
    simp only [Matrix.mul_assoc _ E, mul_adjugate] at this
    rwa [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at this
  have w303567 : (ρ * a * ρ' * E.adjugate * (ρ * b * ρ')ᵀ * E).trace = (a * (χ • (ρ' * E.adjugate * ρ'ᵀ)) * bᵀ * E).trace := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_smul, ← hE]
    simp only [transpose_mul, ← Matrix.mul_assoc]
    rw [trace_mul_comm _ ρ]
    simp only [← Matrix.mul_assoc]
  have w824431 : ∀ X, E.det * (a * X * bᵀ * E).trace = (a * (E.det • X) * bᵀ * E).trace := fun X => by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [w296653, w296653, w303567, w824431, w475049, w824431]
end form

open scoped MatrixOrder in
theorem w500474 {E j a : Matrix ι ι ℝ} (hQ : (jᵀ * E).PosDef) (c : a * j = j * a) (a0 : a ≠ 0) : 0 < w296653 E a a := by
  obtain ⟨_, ⟨C, rfl⟩, e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hQ.isStrictlyPositive
  obtain ⟨C, C', h2, h1⟩ := C
  replace e : jᵀ * E = Cᵀ * C := by simpa [star_eq_conjTranspose] using e
  have t : C'ᵀ * Cᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
  have i : C' * C'ᵀ * jᵀ * E = 1 := by
    rw [Matrix.mul_assoc, e, Matrix.mul_assoc, ← Matrix.mul_assoc C'ᵀ, t, Matrix.one_mul, h1]
  have d : E.det ≠ 0 := (isUnit_det_of_left_inverse i).ne_zero
  have ad : E.adjugate = E.det • (C' * C'ᵀ * jᵀ) := by
    rw [← Matrix.one_mul E.adjugate, ← i, Matrix.mul_assoc _ E, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have c' : jᵀ * aᵀ = aᵀ * jᵀ := by rw [← transpose_mul, c, transpose_mul]
  have k : (a * (C' * C'ᵀ * jᵀ) * aᵀ * E).trace = (C * a * C' * (C * a * C')ᴴ).trace := by
    calc _ = (a * C' * C'ᵀ * (jᵀ * aᵀ) * E).trace := by simp only [Matrix.mul_assoc]
      _ = (a * C' * C'ᵀ * aᵀ * Cᵀ * C).trace := by rw [c']; simp only [Matrix.mul_assoc, e]
      _ = _ := by rw [trace_mul_comm, conjTranspose_eq_transpose_of_trivial]; simp only [transpose_mul, Matrix.mul_assoc]
  have p : 0 < (C * a * C' * (C * a * C')ᴴ).trace := (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun z => a0 (by
    have := congrArg (C' * · * C) (trace_mul_conjTranspose_self_eq_zero_iff.1 z)
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul] at this
    rwa [Matrix.mul_assoc, h1, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at this)
  rw [w296653, ad, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, k, smul_eq_mul, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 d) p

theorem v062926 {E : Matrix ι ι ℤ} {S : AddSubgroup (Matrix ι ι ℤ)} {w287700 : Matrix ι ι ℤ → Matrix ι ι ℤ → Prop} (pos : ∀ a ∈ S, a ≠ 0 → 0 < w296653 E a a)
    (ex : ∀ a ∈ S, ∃ b ∈ S, w287700 a (a + 4 • b)) (inv : ∀ a a' b b', w287700 a a' → w287700 b b' → w296653 E a' b' = w296653 E a b) : ∀ a ∈ S, w287700 a a := by
  have nn : ∀ a ∈ S, 0 ≤ w296653 E a a := fun a m => by
    by_cases z : a = 0
    · simp [z, w296653]
    · exact (pos a m z).le
  suffices h : ∀ n : ℕ, ∀ a ∈ S, w296653 E a a < n → w287700 a a from fun a m => h ((w296653 E a a).toNat + 1) a m (by omega)
  intro n
  induction n with
  | zero => exact fun a m h => (h.not_ge (nn a m)).elim
  | succ n ih =>
    intro a m h
    obtain ⟨b, w841755, r⟩ := ex a m
    by_cases z : b = 0
    · simpa [z] using r
    have p := pos b w841755 z
    have w087246 := inv _ _ _ _ r r
    have w105579 := nn _ (S.add_mem m (S.nsmul_mem w841755 2))
    rw [w812048, w722580, w722580] at w087246 w105579
    have w358612 := inv _ _ _ _ r (ih b w841755 (by push_cast at *; omega))
    rw [w812048] at w358612
    push_cast at w358612
    omega

def w773159 : w603599 →+* ZMod 4 := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) 4).comp w603599.subtype
theorem w068160 (a : Matrix ι ι ℤ) : w773159.mapMatrix (v930430 w603599 a) = v930430 (ZMod 4) a := by ext; simp
theorem inj (w210557 : w023956) : Function.Injective (Int.cast : ℤ → w603599) :=
  (injective_iff_map_eq_zero (Int.castRingHom w603599)).2 fun b h => zero_dvd_iff.1 (w210557.2.2.2.1 0 b 0 ((smul_zero _).trans h.symm))

variable {Γ : Type} [Group Γ] {L : w911996 Γ ι}
theorem v881710 (s : Γ) : L.ρ s * L.ρ s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem w066881 (s : Γ) : L.ρ s⁻¹ * L.ρ s = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem w358394 (w831843 : w496948 L L) (s : Γ) (a : Matrix ι ι ℤ) (m : a ∈ Hom L L ⊥) : ∃ a' ∈ Hom L L ⊥, v930430 w603599 a' = L.ρ s * v930430 w603599 a * L.ρ s⁻¹ :=
  let ⟨a', m', e⟩ := w831843 s a m
  ⟨a', m', by rw [e, Matrix.mul_assoc, v881710, Matrix.mul_one]⟩

theorem triv (w210557 : w023956) (w647828 : w733392) {χ : Γ → w603599} (w455305 : w704041 χ L) (w831843 : w496948 L L) {s : Γ} (hs : w773159.mapMatrix (L.ρ s) = 1) :
    ∀ a ∈ Hom L L ⊥, v930430 w603599 a = L.ρ s * v930430 w603599 a * L.ρ s⁻¹ := by
  obtain ⟨E, -, ⟨-, pd⟩, hE⟩ := w455305
  have hs' : w773159.mapMatrix (L.ρ s⁻¹) = 1 := by rw [← one_mul (w773159.mapMatrix _), ← hs, ← map_mul, v881710, map_one, hs]
  refine v062926 (E := E) (w287700 := fun a a' => v930430 w603599 a' = L.ρ s * v930430 w603599 a * L.ρ s⁻¹) (fun a m z => ?_) (fun a m => ?_) fun a a' b b' p q => inj w210557 ?_
  · have := w500474 pd m.1 fun e => z (by ext i k; simpa using congrFun (congrFun e i) k)
    rw [← w619539] at this
    exact_mod_cast this
  · obtain ⟨a', m', e⟩ := w358394 w831843 s a m
    have f := congrArg w773159.mapMatrix e
    rw [map_mul, map_mul, hs, hs', one_mul, mul_one, w068160, w068160] at f
    choose b hb using fun i k => (ZMod.intCast_eq_intCast_iff_dvd_sub (a i k) (a' i k) 4).1 (congrFun (congrFun f i) k).symm
    have g : 4 • Matrix.of b = a' - a := by ext i k; rw [Matrix.sub_apply, hb, Matrix.smul_apply, nsmul_eq_mul]; rfl
    exact ⟨.of b, (w647828 Γ ι ι L L).1 ⊥ 4 _ four_pos (g ▸ sub_mem m' m), by rw [g, add_sub_cancel, e]⟩
  · rw [w619539, w619539, p, q, w300976 (w066881 s) (v881710 s) (hE s)]
end w872523.P.w614323

open Matrix w872523.P.w614323 in
theorem w872523.P.v588094 (w210557 : w872523.w023956) (w647828 : w872523.w733392) (w097576 : w872523.w243231) : w872523.w664723 := by
  intro Γ ι _ _ _ L χ N Δ w455305 w831843 ⟨w314287, pr⟩
  classical
  let π : Δ →* (Matrix ι ι (ZMod 4))ˣ := (((w773159.mapMatrix : Matrix ι ι w603599 →+* _) : Matrix ι ι w603599 →* _).comp (L.ρ.comp Δ.subtype)).toHomUnits
  have eq : ∀ s t : Δ, π s = π t → ∀ a ∈ Hom L L ⊥, L.ρ s * v930430 w603599 a * L.ρ (s : Γ)⁻¹ = L.ρ t * v930430 w603599 a * L.ρ (t : Γ)⁻¹ := fun s t h a m => by
    have k : π (t⁻¹ * s) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
    have e := triv w210557 w647828 w455305 w831843 (s := (t : Γ)⁻¹ * s) (congrArg Units.val k) a m
    conv_rhs => rw [e]
    simp only [← Matrix.mul_assoc, ← map_mul]
    rw [Matrix.mul_assoc _ _ (L.ρ (t : Γ)⁻¹), ← map_mul]
    congr 3 <;> group
  choose rep hr using fun g : π.range => g.2
  let _ := Fintype.ofFinite π.range
  refine ⟨Fintype.card π.range, ?_, mul_pos Fintype.card_pos w314287, fun x => ?_⟩
  · have := Nat.card_le_card_of_injective (fun g : π.range => g.1.1) fun g g' h => Subtype.ext (Units.ext h)
    rwa [card_matrix, Nat.card_zmod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  obtain ⟨y, my, hy⟩ := pr x
  choose c w871141 hc using fun g => w358394 w831843 (rep g) y my
  have w846178 : v930430 w603599 (∑ g, c g) = ∑ g, L.ρ (rep g) * v930430 w603599 y * L.ρ (rep g : Γ)⁻¹ := by
    rw [show v930430 w603599 (∑ g, c g) = ∑ g, v930430 w603599 (c g) from map_sum (Int.castRingHom w603599).mapMatrix c _]
    simp only [hc]
  refine ⟨∑ g, c g, ⟨(sum_mem fun g _ => w871141 g).1, fun t mt => ?_⟩, fun z w646542 => ?_⟩
  · rw [w846178, Matrix.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft (π.rangeRestrict ⟨t, mt⟩)), Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [eq _ (⟨t, mt⟩ * rep g) (by rw [hr, map_mul, hr]; rfl) y my]
    simp only [Subgroup.coe_mul, _root_.mul_inv_rev, map_mul, Matrix.mul_assoc, w066881, Matrix.mul_one]
  have tr : ∀ g, (c g * z).trace = (y * z).trace := fun g => inj w210557 (by
    rw [w422765, w422765, w099627, w099627, hc, Matrix.mul_assoc, ← w646542.2 _ (inv_mem (rep g).2), ← Matrix.mul_assoc, trace_mul_comm]
    simp only [← Matrix.mul_assoc, w066881, Matrix.one_mul])
  have h := hy z ⟨w646542.1, fun s m => w646542.2 s (bot_le (a := Δ) m)⟩
  rw [Matrix.sub_mul, trace_sub, sub_eq_zero] at h ⊢
  rw [Matrix.sum_mul, trace_sum, mul_smul, Matrix.smul_mul, trace_smul, h]
  simp only [tr, Finset.sum_const, Finset.card_univ]

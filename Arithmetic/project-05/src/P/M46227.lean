module

public import P.M26028
public import P.M29656
import P.M77897

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace w357961
open w903466
namespace w904492
namespace v522024
variable {K : Type} [Field K] {M : w322504.{0} K} {k q : ℕ}

theorem w518509 (D : v999155 M k) (e : ℕ) :
    D.w915440 e = ⨅ v, v347674 (D.g v) (fun j => (D.z v).step (D.R v - j)) e := rfl

theorem w625649 (Λ : w143928 K) : w053850 K Λ.q := by
  refine ⟨Λ.q_pos, fun α β => ?_⟩
  simp only [map_add, map_mul, expand_C, expand_X]
  rcases eq_or_ne α 0 with rfl | h
  · simp [Λ.q_pos.ne']
  · have : C α * X + C β = C α * (X - C (-β / α)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ h, C_neg, sub_neg_eq_add]
    rw [this, mul_pow, Λ.poly, ← C_pow, mul_sub, ← C_mul, ← Λ.w514851, ← Λ.w514851, ← map_mul, mul_div_cancel₀ _ h, map_neg,
      C_neg, sub_neg_eq_add]

theorem w139327 (P i : ℕ) [Fact P.Prime] [CharP K P] : w053850 K (P ^ i) := by
  refine ⟨pow_pos (Fact.out : P.Prime).pos i, fun α β => ?_⟩
  simp only [map_add, map_mul, expand_C, expand_X, add_pow_char_pow, mul_pow, ← C_pow]

theorem w332929 (hq : 0 < q) {z : M.F} {R : ℕ} (hz : w327685 z R) (j : ℕ) :
    ((q : ℝ≥0) • z).step ((q * R : ℕ) - j) = z.step (R - (j / q : ℕ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hj : (j : ℝ) = q * (j / q : ℕ) + (j % q : ℕ) := by exact_mod_cast (Nat.div_add_mod j q).symm
  have hr : ((j % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt j hq
  have hr' : (0 : ℝ) ≤ (j % q : ℕ) := Nat.cast_nonneg _
  rw [w560912.w927538 (by exact_mod_cast hq.ne'), hz.1]
  have : ⌈(((q * R : ℕ) : ℝ) - j) / ((q : ℝ≥0) : ℝ)⌉ = (R : ℤ) - (j / q : ℕ) := by
    rw [Int.ceil_eq_iff, NNReal.coe_natCast, lt_div_iff₀ hq', div_le_iff₀ hq', Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast, Nat.cast_mul]
    constructor <;> linarith
  rw [this, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

theorem w804265 (hq : w053850 K q) (D D' : v999155 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) (e : ℕ) :
    D'.w915440 e = w889322.pull q D.w915440 e := by
  have node : ∀ v, v347674 (D'.g v) (fun j => (D'.z v).step (D'.R v - j)) e =
      w889322.pull q (v347674 (D.g v) fun j => (D.z v).step (D.R v - j)) e := fun v => by
    rw [← w430700 hq.1 (D.det v) (D'.det v) (by rw [w881701, w881701, hg, hg, hq.2])
      fun i j h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)]
    simp only [hz, hR, w332929 hq.1 (D.int v)]
  have comap : ∀ (n : ℕ) (t : Matrix (Fin n) (Fin e) K) (B : Fin k → M.Sub (Fin n)),
      (⨅ v, B v).v663963 t = ⨅ v, (B v).v663963 t := fun n t B =>
    GaloisConnection.u_iInf (l := v747052.Sub.map t) (u := v747052.Sub.v663963 t) fun _ _ => v747052.Sub.w122697
  simp only [w518509, node, w889322.pull, comap]
  exact iInf_comm

theorem w147386 (hq : 0 < q) (D D' : v999155 M k) (hR : D'.w492462 = q * D.w492462) (a : ℝ) : D'.v498322 a ≤ q * D.v498322 (a / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h₁ : (q : ℤ) * (⌈a / q⌉ - 1) < ⌈a⌉ := by
    have := Int.ceil_lt_add_one (a / q)
    rw [Int.lt_ceil]
    push_cast
    rw [← lt_div_iff₀' hq']
    linarith
  have h₂ : (q : ℤ) * ((D.w492462 : ℤ) - ⌈a / q⌉ + 1) ≤ q * D.v498322 (a / q) :=
    mul_le_mul_of_nonneg_left (Int.self_le_toNat _) (Nat.cast_nonneg q)
  rw [v999155.v498322, Int.toNat_le, hR]
  push_cast
  linarith

variable [Infinite K]
theorem w397856 (hq : w053850 K q) (D D' : v999155 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) {p : K × K} (hp : p ≠ 0) :
    D'.v565840.v892529 p = (q : ℝ≥0) • D.v565840.v892529 (p.1 ^ q, p.2 ^ q) := by
  have hp' : (p.1 ^ q, p.2 ^ q) ≠ 0 := fun h0 => hp (by
    rw [Prod.ext_iff] at h0 ⊢
    exact ⟨pow_eq_zero_iff hq.1.ne' |>.1 h0.1, pow_eq_zero_iff hq.1.ne' |>.1 h0.2⟩)
  refine w560912.w112386 (fun a => ?_) ?_
  · rw [w560912.w927538 (by exact_mod_cast hq.1.ne'), v999155.w567093, v999155.w567093, NNReal.coe_natCast]
    have idx := w147386 hq.1 D D' (by simp only [v999155.w492462, hR, Finset.mul_sum]) a
    let 𝔟 : w657597 M := ⟨w889322.pull q (D.w977455 (D.v498322 (a / q))), w549745 hq (D.w242365 _) (D.w242365 _).mul⟩
    have le : D'.w629235 (D'.v498322 a) ≤ 𝔟 := by
      refine D'.w134299 ((w804265 hq D D' hg hz hR _).trans_le (w383456 fun r hr => D.w194391 ?_))
      exact Nat.le_of_lt_succ (Nat.lt_of_not_le fun h => by have := (w658762 hr _ _).1 h; omega)
    exact (w657597.v422210 le p).trans (iSup_le fun e => w355625 hq.1 p e fun n =>
      le_iSup (fun n => ((D.w629235 (D.v498322 (a / q))).b n).map (w781849 (p.1 ^ q, p.2 ^ q) n)) n)
  · simp only [w560912.w064075, D.w818702 hp', D'.w818702 hp, hz, Finset.mul_sum, le_refl]

theorem w929393 (hq : w053850 K q) (D D' : v999155 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) {p : K × K} (hp : p ≠ 0) :
    D'.v565840.v892529 p = (q : ℝ≥0) • D.v565840.v892529 (p.1 ^ q, p.2 ^ q) := by
  let E : v999155 M k := ⟨D'.g, D'.det, D'.w560302, D'.z, fun v => q * D.R v, fun v => hz v ▸ (D.int v).smul q⟩
  have := w519466 E D' (Function.Embedding.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp [E])
    (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
  rw [← w397856 hq D E hg hz (fun _ => rfl) hp]
  simpa using this

end v522024
end w904492
end w357961

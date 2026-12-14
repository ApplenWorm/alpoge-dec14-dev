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
  have hn : (-β) ^ Λ.q = -β ^ Λ.q := by
    simpa [Λ.w514851, zero_pow Λ.q_pos.ne'] using congrArg (eval 0) (Λ.poly β)
  have h := congrArg (aeval (C α * X)) (Λ.poly (-β))
  rw [map_pow, map_sub, map_sub, map_pow, aeval_X, aeval_C, aeval_C, Λ.w514851, hn] at h
  simp only [algebraMap_eq, map_neg, sub_neg_eq_add, mul_pow] at h
  simp only [h, map_add, map_mul, map_pow, expand_C, expand_X]

theorem w139327 (P i : ℕ) [Fact P.Prime] [CharP K P] : w053850 K (P ^ i) := by
  refine ⟨pow_pos (Fact.out : P.Prime).pos i, fun α β => ?_⟩
  rw [add_pow_char_pow, mul_pow, ← C_pow, ← C_pow]
  simp

theorem w332929 (hq : 0 < q) {z : M.F} {R : ℕ} (hz : w327685 z R) (j : ℕ) :
    ((q : ℝ≥0) • z).step ((q * R : ℕ) - j) = z.step (R - (j / q : ℕ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [w560912.w927538 (by exact_mod_cast hq.ne'), hz.1, NNReal.coe_natCast]
  congr 1
  have e1 : ((q * R : ℕ) - j : ℝ) / q = (R : ℤ) + -((j : ℝ) / q) := by
    rw [Nat.cast_mul, sub_div, mul_div_cancel_left₀ _ hq'.ne', Int.cast_natCast, sub_eq_add_neg]
  rw [e1, Int.ceil_intCast_add, Int.ceil_neg, Int.floor_div_natCast, Int.floor_natCast,
      ← Int.natCast_div]
  simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, sub_eq_add_neg]

theorem w804265 (hq : w053850 K q) (D D' : v999155 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) (e : ℕ) :
    D'.w915440 e = w889322.pull q D.w915440 e := by
  calc D'.w915440 e = ⨅ v, v347674 (D'.g v) (fun j => (D.z v).step (D.R v - (j / q : ℕ))) e := by
        have hs := fun v j => w332929 (M := M) hq.1 (D.int v) j
        simp only [w518509, hz, hR, hs]
    _ = ⨅ v, w889322.pull q (v347674 (D.g v) fun j => (D.z v).step (D.R v - j)) e := iInf_congr fun v =>
        w430700 (g := D.g v) (g' := D'.g v) (A := fun j => (D.z v).step (D.R v - j)) hq.1
            (D.det v) (D'.det v)
          (by rw [w881701, w881701, hq.2, hg, hg])
          (fun i j h => (D.z v).anti (by simp only [sub_le_sub_iff_left, Nat.cast_le]; exact h)) e
    _ = w889322.pull q D.w915440 e :=
        by simp only [w889322.pull, v999155.w915440, v347674, w322504.v693648]; exact iInf_comm

theorem w147386 (hq : 0 < q) (D D' : v999155 M k) (hR : D'.w492462 = q * D.w492462) (a : ℝ) : D'.v498322 a ≤
    q * D.v498322 (a / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 : (((q : ℤ) * (⌈a / q⌉ - 1) : ℤ) : ℝ) < (⌈a⌉ : ℤ) := by
    push_cast; exact
        ((lt_div_iff₀' hq').1 (by linarith [Int.ceil_lt_add_one (a / q)])).trans_le (Int.le_ceil a)
  have h3 := mul_le_mul_of_nonneg_left (Int.self_le_toNat ((D.w492462 : ℤ) - ⌈a / q⌉ + 1))
      (Int.natCast_nonneg q)
  simp only [v999155.v498322, hR, Int.toNat_le, Nat.cast_mul]
  linarith [Int.cast_lt.1 h2]

variable [Infinite K]
theorem w397856 (hq : w053850 K q) (D D' : v999155 M k)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) {p : K × K} (hp : p ≠ 0) :
    D'.v565840.v892529 p = (q : ℝ≥0) • D.v565840.v892529 (p.1 ^ q, p.2 ^ q) := by
  have w181890 : D'.w492462 = q * D.w492462 := by simp only [v999155.w492462, hR, ← Finset.mul_sum]
  have hp' : (p.1 ^ q, p.2 ^ q) ≠ 0 := by simpa [Prod.ext_iff, pow_eq_zero_iff hq.1.ne'] using hp
  refine w560912.w112386 (fun a => ?_) (le_of_eq ?_)
  · rw [w560912.w927538
      (by exact_mod_cast hq.1.ne'), D.w567093, D'.w567093, NNReal.coe_natCast]
    have hi := w147386 hq.1 D D' w181890 a
    generalize D.v498322 (a / q) = e0, D'.v498322 a = e at hi ⊢
    let 𝔟 : w657597 M := ⟨w889322.pull q (D.w977455 e0), w549745 hq (D.w242365 e0) (D.w242365 e0).mul⟩
    have hle : D'.w629235 e ≤ 𝔟 := D'.w134299 <| by
      rw [w804265 hq D D' hg hz hR]
      refine w383456 fun r hr => D.w194391 ?_
      exact Nat.lt_succ_iff.1
          ((Nat.div_lt_iff_lt_mul hq.1).2 (by rw [Nat.succ_mul, mul_comm]; omega))
    unfold w657597.v892529
    refine iSup_le fun n => (v747052.Sub.v146988 _ (w657597.v186788.1 hle n)).trans ?_
    exact w355625 hq.1 p n fun m => le_iSup (fun m => (D.w977455 e0 m).map (w781849 _ m)) m
  · rw [w560912.w064075, D.w818702 hp', D'.w818702 hp, Finset.mul_sum]
    simp only [hz, w560912.w064075]

omit [Infinite K] in
private theorem w949425 (hq : 0 < q) {z : M.F} {R : ℕ} (hz : w327685 z R) :
    w327685 ((q : ℝ≥0) • z) (q * R) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : ∀ a, ((q : ℝ≥0) • z).step a = z.step ⌈a / q⌉ := fun a => by
    rw [w560912.w927538 (by exact_mod_cast hq.ne'), NNReal.coe_natCast, hz.1]
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have key : ∀ x : ℝ, ⌈x / q⌉ = -(⌊-x⌋ / q) := fun x => by
      rw [← Int.floor_div_natCast, neg_div, Int.floor_neg, neg_neg]
    rw [hs, hs, key, key, Int.floor_neg, Int.floor_neg, Int.ceil_intCast]
  · have : -((q * R : ℕ) : ℝ) / q = ((-R : ℤ) : ℝ) := by
      rw [Nat.cast_mul, neg_div, mul_div_cancel_left₀ _ hq'.ne']; simp
    rw [hs, this, Int.ceil_intCast]
    exact_mod_cast hz.2.1
  · have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have : ⌈((q * R : ℕ) + 1 : ℝ)     / q⌉ = ((R + 1 : ℕ) : ℤ) := Int.ceil_eq_iff.2
      ⟨by push_cast; rw [lt_div_iff₀  hq']; nlinarith, by push_cast; rw [div_le_iff₀ hq']; nlinarith⟩
    rw [hs, this]
    exact_mod_cast hz.2.2

theorem w929393 (hq : w053850 K q) (D D' : v999155 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) {p : K × K} (hp : p ≠ 0) :
    D'.v565840.v892529 p = (q : ℝ≥0) • D.v565840.v892529 (p.1 ^ q, p.2 ^ q) := by
  let D'' : v999155 M k :=
    { D' with R := fun v => q * D.R v, int :=
        fun v => by rw [hz]; exact w949425 hq.1 (D.int v) }
  have h := w519466 D'' D' (Function.Embedding.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩)
    (fun v => by simp [D'']) (fun w hw => (hw ⟨w, rfl⟩).elim) p 1 one_ne_zero
  simp only [one_smul, Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, w560912.w352774] at h
  rw [h]
  exact w397856 hq D D'' hg hz (fun v => rfl) hp

end v522024
end w904492
end w357961

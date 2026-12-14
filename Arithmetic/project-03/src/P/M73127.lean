module
public import P.M35342
public import P.M10417
public import P.M02230
public import P.M52652

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : F} (hx : w903725 k x) {n M : ℕ}
  (hM : M + p = p * n + 1) {α β : v921748 k F → F}
include hx hM

theorem w862122 (hα : α ∈ w365380 k F) (hβ : β ∈ w365380 k F)
    (h : ∀ f ∈ w943667 k x n, w081683 k x (f • α) = w081683 k x (f • β)) :
    ∀ f ∈ w943667 k x M, w081683 k x (f • α ^ p) = w081683 k x (f • β ^ p) := by
  intro f hf
  have hW : w963748 k x - (1 - (n : ℤ)) • w963748 k x = (n : ℤ) • w963748 k x := by
    rw [sub_smul, one_smul, sub_sub_cancel]
  obtain ⟨w085608, hb⟩ := w813036 hx ((1 - (n : ℤ)) • w963748 k x)
    (sub_mem hα hβ) (fun g hg => by
      have hg' : g ∈ w943667 k x n := by
        show g ∈ w169090 _
        rw [← hW]
        exact hg
      rw [smul_sub, w020672 hx ((w365380 k F).smul_mem g hα) ((w365380 k F).smul_mem g hβ), h g hg',
        sub_self])
  set b := α - β - fun _ => w085608 with w860044
  have w462571 : α ^ p = β ^ p + (fun _ => w085608 ^ p) + b ^ p := by
    funext P
    simp only [Pi.pow_apply, Pi.add_apply, w860044, Pi.sub_apply]
    rw [← add_pow_char, ← add_pow_char]
    congr 1
    ring
  have hM' : (M : ℤ) + (p : ℤ) * (1 - n) = 1 := by
    have := congrArg (Nat.cast (R := ℤ)) hM
    push_cast at this
    linarith
  have w539633 : f • b ^ p ∈ w691908 (w963748 k x) := by
    have hb' : b ^ p ∈ w691908 (((p : ℤ) * (1 - n)) • w963748 k x) := by
      intro P
      have h1 := hb P
      simp only [Finsupp.smul_apply, smul_eq_mul] at h1 ⊢
      simp only [Pi.pow_apply, map_pow]
      calc P.1 (b P) ^ p ≤ (WithZero.exp ((1 - (n : ℤ)) * w963748 k x P)) ^ p := by gcongr
        _ = WithZero.exp ((p : ℤ) * (1 - n) * w963748 k x P) := by
          rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_assoc]
    have := w267705 hf hb'
    rwa [← add_smul, hM', one_smul] at this
  have e1 : f • α ^ p = f • β ^ p + ((fun _ => f * w085608 ^ p) + f • b ^ p) := by
    rw [w462571]
    funext P
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [e1, w028457 hx ((w365380 k F).smul_mem f (w975785 hβ p))
      (add_mem (w726293 _) ⟨_, w539633⟩), w028457 hx (w726293 _) ⟨_, w539633⟩, w196726 hx,
    w333774 hx w539633, add_zero, add_zero]

theorem w367868 (hg : 2 ≤ w236986 k F) (hn : 2 ≤ n) (hα : α ∈ w365380 k F)
    (h : ∀ f ∈ w943667 k x M, w081683 k x (f • α ^ p) = 0) :
    ∀ f ∈ w943667 k x n, w081683 k x (f • α) = 0 := by
  intro f hf
  obtain ⟨w795580, -⟩ := w408814 hx
  have hM' : (M : ℤ) + p = p * n + 1 := by exact_mod_cast hM
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hW : w963748 k x - (1 - (M : ℤ)) • w963748 k x = (M : ℤ) • w963748 k x := by
    rw [sub_smul, one_smul, sub_sub_cancel]
  obtain ⟨hh, w502788⟩ := w813036 hx ((1 - (M : ℤ)) • w963748 k x)
    (w975785 hα p) (fun g hg => h g (by
      show g ∈ w169090 _
      rw [← hW]
      exact hg))
  have w107972 : ∀ P : v921748 k F, P.1 (α P ^ p - hh) ≤
      WithZero.exp ((p : ℤ) * ((1 - n) * w963748 k x P)) := by
    intro P
    have h1 := w502788 P
    simp only [Pi.sub_apply, Pi.pow_apply, Finsupp.smul_apply, smul_eq_mul] at h1
    convert h1 using 2
    linear_combination (w963748 k x P) * hM'
  have hD : w093574 k x hh ∈ w169090 (((p : ℤ) * (1 - n) + 1) • w963748 k x) := by
    refine Submodule.mem_comap.2 fun P => ?_
    have h3 := w953014 hx P p (w107972 P)
    rw [map_sub, w709298 p, zero_sub, Valuation.map_neg] at h3
    simp only [LinearMap.pi_apply, LinearMap.id_apply, Finsupp.smul_apply, smul_eq_mul]
    convert h3 using 2
    ring
  have hneg : (((p : ℤ) * (1 - n) + 1) • w963748 k x).degree < 0 := by
    rw [map_zsmul, w795580, smul_eq_mul]
    have hg' : (2 : ℤ) ≤ w236986 k F := by exact_mod_cast hg
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have hA : (p : ℤ) * (1 - n) + 1 < 0 := by nlinarith
    exact mul_neg_of_neg_of_pos hA (by omega)
  have hD0 : w093574 k x hh = 0 := by
    rw [w947708 hneg] at hD
    exact (Submodule.mem_bot k).1 hD
  obtain ⟨c, hc⟩ := w179864 p hx hD0
  have w057948 : (α - fun _ => c) ∈ w691908 ((1 - (n : ℤ)) • w963748 k x) := by
    intro P
    have h1 := w107972 P
    rw [hc, ← sub_pow_char, map_pow] at h1
    simp only [Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    rcases eq_or_ne (α P - c) 0 with h0 | h0
    · simp [h0]
    rw [v921748.w719894 P h0] at h1 ⊢
    rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul] at h1
    rw [WithZero.exp_le_exp]
    have hp : (0 : ℤ) < p := by omega
    nlinarith
  have w741467 : f • (α - fun _ => c) ∈ w691908 (w963748 k x) := by
    have := w267705 hf w057948
    rwa [← add_smul, add_sub_cancel, one_smul] at this
  have e : f • α = f • (α - fun _ => c) + fun _ => f * c := by
    funext P
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [e, w028457 hx ⟨_, w741467⟩ (w726293 _), w333774 hx w741467,
    w196726 hx, add_zero]

end w439130.w250134

module
public import P.M69161
public import P.M50123
public import P.M86804
public import P.M07723
public import P.M85005
public import P.M44439
public import P.M92940

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field.w829381
open w357961 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : v921748 L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (w963359 : w005550 (h.A.pl p.1.P).T h.ω p.1.P p.1.v113605 u f)

theorem w213513 (ε : ℕ → 𝓞 L) (hε : w265047 p.1.P ε) (w316566 : ∀ N : ℕ, ε N - 1 ∈ p.1.v113605 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal (𝓞 L)), w946848.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ w946848 → w946848 ≠ p.1.v113605 →
      ε N ∈ w946848 ^ N)
    (hu : w581611 (h.A.pl p.1.P).T h.ω ε u) (hu' : w581611 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.v113605) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    w322504.w553964 (M := (h.A.res p.1.P).M) ((h.w858548 p.1.ι S).map (t.map p.1.ι)) =
      w963359.T'.v857391 (w963359.iso κ' (((w963359.iso κ).symm (h.w112163 p w963359 S)).map t)) := by
  classical
  have hfin : Finite (𝓞 L →+* w637941 p.1.P) := by
    apply Nat.finite_of_card_ne_zero
    rw [w379014 (L := L) (p.1.P : ℕ) p.2]
    exact Module.finrank_pos.ne'
  letI : Fintype (𝓞 L →+* w637941 p.1.P) := Fintype.ofFinite _
  have hsum := h.w311573 p.2 Finset.univ (fun ι => Finset.mem_univ ι) (ε 1 • t) S
  have hres := w883580.w405581 (A := h.A) p.1.P (v675756 h.ω (ε 1 • t)) (h.e κ S)
  have w640775 := w883580.Field.w906738.w151662 h p w963359 ε hε w316566 hε0 hu hu' hcard t S
  have w220495 : ∀ ι : 𝓞 L →+* w637941 p.1.P,
      w322504.w553964 (M := (h.A.res p.1.P).M) ((h.w858548 ι S).map ((ε 1 • t).map ι)) =
        if RingHom.ker ι = RingHom.ker p.1.ι then
          w322504.w553964 (M := (h.A.res p.1.P).M) ((h.w858548 ι S).map (t.map ι)) else 0 := by
    intro ι
    split_ifs with hk
    · have w313712 : ι (ε 1) = 1 := by
        have h1 : ε 1 - 1 ∈ RingHom.ker ι := by
          rw [hk]
          have h2 := w316566 1
          rw [pow_one] at h2
          exact h2
        rwa [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h1
      have hm : (ε 1 • t).map ι = t.map ι := by
        ext i j
        simp [Matrix.map_apply, Matrix.smul_apply, w313712]
      rw [hm]
    · have w579418 : ι (ε 1) = 0 := by
        have h0 := hε0 1 (RingHom.ker ι) (RingHom.ker_isPrime ι) (w575112 ι) hk
        rwa [pow_one, RingHom.mem_ker] at h0
      have hm : (ε 1 • t).map ι = 0 := by
        ext i j
        simp [Matrix.map_apply, Matrix.smul_apply, w579418]
      rw [hm, v747052.Sub.w679744]
      exact w322504.w629957
  have w168412 := w883580.Field.w944463.w943093 Finset.univ (fun ι => Finset.mem_univ ι) p.1.ι hcard
    (fun ι => w322504.w553964 (M := (h.A.res p.1.P).M) ((h.w858548 ι S).map (t.map ι)))
    (fun ι₁ ι₂ h12 => h.w439177 ι₁ ι₂ h12 t S)
  rw [Finset.sum_filter] at w168412
  simp_rw [← w220495] at w168412
  have w036682 : (f : ℝ) * w322504.w553964 (M := (h.A.res p.1.P).M) ((h.w858548 p.1.ι S).map (t.map p.1.ι)) =
      (f : ℝ) * w963359.T'.v857391 (w963359.iso κ' (((w963359.iso κ).symm (h.w112163 p w963359 S)).map t)) := by
    rw [← w168412, hsum, ← w640775]
    exact hres
  have hf : (f : ℝ) ≠ 0 := by
    intro w029106
    have w260546 : f = 0 := by exact_mod_cast w029106
    rw [w260546, pow_zero] at hcard
    have hsub := (Nat.card_eq_one_iff_unique.mp hcard).1
    rw [Ideal.Quotient.subsingleton_iff] at hsub
    have h1 : (1 : 𝓞 L) ∈ p.1.v113605 := hsub ▸ Submodule.mem_top
    simp [Pair.v113605, RingHom.mem_ker] at h1
  exact mul_left_cancel₀ hf w036682

end w883580.Field.w829381

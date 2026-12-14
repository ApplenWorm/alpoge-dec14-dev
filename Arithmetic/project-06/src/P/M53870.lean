import P.M63483
import P.M88644

noncomputable section
namespace w439130.v274497
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655
open w439130.V.w214750.v126221 (subst)
open w351061 (ht)

namespace w030649
variable {k γ ι : Type} [Field k]

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : v992012 g P) : v992012 g' P :=
  (w951798 σ σ g g' P P).1 hg hP

theorem w721313 {σ : Type} (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (w951798 σ σ 0 0 0 0).2.2.1 i

theorem w903527 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (f : σ → τ) :
    v992012 g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := w951798 σ τ g 0 P 0
  exact h hP f

theorem w670129 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (hR : v992012 g R) :
    w596923 g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := w951798 σ σ g 0 0 0
  exact h R hR

theorem w164211 (c : γ → k) (y : ι → k) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (subst c f) = aeval (Sum.elim c y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with j | j <;> simp

theorem w468602 (c : γ → k) (y : k) (Q : MvPolynomial (Option γ) ℤ) :
    (optionEquivLeft ℤ γ Q).eval₂ (aeval c).toRingHom y = aeval (fun o => o.elim y c) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | j <;> simp

theorem w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem w186525 [NumberField k] [Fintype γ] (c : γ → k) : 1 ≤ v319926 c := by
  unfold v319926
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => w552000 (c j)
  linarith

theorem w079952 {b : ℕ} {G : ℕ → ℕ} (hG : w976274 b G) (n : ℕ) : n ≤ G n ∧ b * (n + 1) < G n := by
  have w462571 : (b + n + 2) ^ 2 ≤ w522146 b n :=
    Nat.pow_le_pow_right (by omega) ((by norm_num : 2 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  have hsq : n ≤ (b + n + 2) ^ 2 := (by omega : n ≤ b + n + 2).trans (Nat.le_self_pow two_ne_zero _)
  have hlt : b * (n + 1) < (b + n + 2) ^ 2 := by nlinarith
  exact ⟨hsq.trans (w462571.trans (hG.2 n)), hlt.trans_le (w462571.trans (hG.2 n))⟩

theorem w016201 {b : ℕ} {G : ℕ → ℕ} (hG : w976274 b G) (n m : ℕ) : m ≤ G^[n] m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (w079952 hG _).1

theorem w161048 [NumberField k] {b : ℕ} {G : ℕ → ℕ} (hG : w976274 b G) (w432456 : w805659.w210951 G)
    (w484628 : w737740 b G) {d g : ℕ} {𝓛 : v963597 (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k} (hd : d ≤ b)
    (hsize : 𝓛.v074912 g) (hst : w960950 𝓛 c a) (hs : 𝓛.s = 0) (l : Fin d) :
    ht (a l) ≤ G (G (G g)) * v319926 c := by
  have hg : 1 ≤ G g := by
    have hpos : 0 < w522146 b g := by unfold w522146; positivity
    exact hpos.trans_le (hG.2 g)
  set T := Finset.univ.map 𝓛.e
  have hT : ∀ t : T, False := fun t => by
    obtain ⟨j, -, -⟩ := Finset.mem_map.1 t.2
    exact absurd j.2 (by omega)
  obtain ⟨P, hPb, hP0, hPx⟩ := w484628 (G g) k k 𝓛.γ (Fin d) c T 𝓛.R (X (.inr l)) a
    (by simp; omega)
    (fun i => w586498 (w079952 hG g).1 (hsize.2.1 i))
    (w586498 hg (w721313 _)) hst
  set e : 𝓛.γ ⊕ Option T → Option 𝓛.γ := Sum.elim some fun _ => none
  have hunique : ∀ f : Option T → k, f = fun _ => f none := by
    intro f; funext o; rcases o with _ | t
    · rfl
    · exact (hT t).elim
  have heval : ∀ y, (optionEquivLeft ℤ 𝓛.γ (rename e P)).eval₂ (aeval c).toRingHom y =
      aeval (Sum.elim c fun _ => y) P := by
    intro y
    have hcomp : (fun o => o.elim y c) ∘ e = Sum.elim c fun _ => y := by
      funext o; rcases o with j | o <;> rfl
    rw [w468602, aeval_rename, hcomp]
  have hsub : ∀ f : Option T → k, aeval f (subst c P) = aeval (Sum.elim c fun _ => f none) P := by
    intro f; rw [w164211]; conv_lhs => rw [hunique f]
  have hbound := w432456 (G (G g)) k 𝓛.γ c (a l) _ (w670129 (w903527 hPb e))
    (by
      by_contra w264725
      push Not at w264725
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [w264725])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  simpa [v319926] using hbound

end w030649

open w030649 in
theorem w106224 : w030649 := by
  intro b G G' w424931 w432456 w484628 k _ _ d g 𝓛 c a hd hsize hst hs
  have hG := w424931.1
  set N := G (G (G g))
  have hH := w186525 c
  have w721131 : ∑ l, ht (a l) ≤ d * (N * v319926 c) := by
    calc ∑ l, ht (a l) ≤ ∑ _l : Fin d, N * v319926 c :=
          Finset.sum_le_sum fun l _ => w161048 hG w432456 w484628 hd hsize hst hs l
      _ = d * (N * v319926 c) := by simp [Finset.sum_const]
  have hconst : d * (N + 1) < G' g := by
    have h1 : d * (N + 1) < G N := ((Nat.mul_le_mul_right _ hd).trans_lt (w079952 hG N).2)
    have h4 : G N = G^[4] g := by simp only [N, Function.iterate_succ_apply', Function.iterate_zero_apply]
    have w004267 : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact w016201 hG 5 _
    exact h1.trans_le ((h4 ▸ w004267).trans (w424931.2 g))
  have w466646 : ((d * (N + 1) : ℕ) : ℝ) < G' g := by exact_mod_cast hconst
  have hpos : (0 : ℝ) < v319926 c := by linarith
  calc ∑ l, ht (a l) + d ≤ d * (N * v319926 c) + d * v319926 c := by
        gcongr
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    _ = ((d * (N + 1) : ℕ) : ℝ) * v319926 c := by push_cast; ring
    _ < G' g * v319926 c := mul_lt_mul_of_pos_right w466646 hpos

end w439130.v274497

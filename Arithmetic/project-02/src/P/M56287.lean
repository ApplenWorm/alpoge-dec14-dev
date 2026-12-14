module
public import P.M80922
public import P.M90485
public import P.M67234
public import P.M55288
public import P.M48828
public import P.M24525
import all P.M48828

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace w433795

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} {C : w433795 la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}
  (hG : w767388 G) (hs : s.w841495 b) (h : C.v452669 J b)
include hG hs h

theorem v452669.w417423 (hT : w177396) (hd : d ≤ b) (he : X.v047965 J e) (w513829 : X.size ≤ J)
    (k : v413650 s.σ.g) :
    ∃ (f : Fin (w406514 s.σ.g k.1) → X.K) (lam : Fin (w406514 s.σ.g k.1) → ℝ),
      w707386 (X.w404988 k.1) ((C.w215121 hT).v922057 (X.w404988 k.1) k.1) ((C.w215121 hT).norm s.w387067 k.1)
        ((w126701^[5] G b : ℕ) * ((discr X.F).natAbs : ℝ) ^ w126701^[5] G b) f lam ∧
      ∀ a, X.w854440 J e (la s.σ.w827718) k.1 (w126701^[5] G b) (f a) ∧ 0 < lam a ∧
        |Real.log (lam a)| ≤ (w126701^[5] G b : ℕ) * J := by
  classical
  have hg : 2 ≤ s.σ.g := s.σ.two_le
  have hk := Finset.mem_Icc.1 k.2
  set H := w126701^[4] G with w736681
  have hH : w767388 H := hG.w812168 4
  have w974735 : ∀ {x : ℕ} (n : ℕ), n ≤ 10 ^ 9 → x ≤ H^[n] b → x ≤ w126701^[5] G b := fun n hn hx =>
    hG.w219179 (k := 4) hn hx
  have hGH : ∀ {x : ℕ} (n : ℕ), n ≤ 10 ^ 9 → x ≤ G^[n] b → x ≤ H b := fun n hn hx =>
    hG.w775925 (k := 1) (hG.w033403 hn hx) (by norm_num)
  have w803135 : ∀ {i j : ℕ}, i ≤ j → H^[i] b ≤ H^[j] b := fun hij => hH.w324033 hij le_rfl
  have w119855 : ∀ {j : ℕ}, 1 ≤ j → H b ≤ H^[j] b := fun hj => hH.w324033 (i := 1) hj le_rfl
  have hg0 : s.σ.g ≤ G^[0] b := hs.model.w236986
  have hgb : s.σ.g ≤ G^[5] b := hG.v558824 5 hs.model.w236986
  have hdb : d ≤ G^[5] b := hG.v558824 5 hd
  have hcb : w256659 s.σ.g ≤ G^[5] b := w887445 hG (i := 0) hg0
  have w777486 : k.1 ≤ G^[5] b := w112956 hG (i := 0) hg0 k
  obtain ⟨u, hu, hli, w477261⟩ : ∃ u : Fin (w406514 s.σ.g k.1) → X.K,
      (∀ a, X.w854440 J e (la s.σ.w827718) k.1 (G^[5 + 140] b) (u a)) ∧
      LinearIndependent X.F u ∧ Submodule.span X.F (Set.range u) = X.w404988 k.1 :=
    w194980.w889952.w039998 hG hg hgb hdb hcb he (C.w400542 (s.σ.base 0)) (C.w400542 (s.σ.base 1))
      C.covers (by omega) w777486
  have hs0 : s.w841495 (G^[0] b) := hs
  have hm : w406514 s.σ.g k.1 ≤ H b := hGH 9 (by norm_num) (w953198 hG hgb w777486)
  have hΦ : Nat.card s.w114624 ≤ H b := hGH 4 (by norm_num) (hs0.w895229 hG)
  have hB : s.w387067 ≤ H b := hGH 20 (by norm_num) (hs0.w976896 hG)
  have hn : s.σ.w095456 * s.β.d ≤ H b :=
    hGH 4 (by norm_num) (hG.v904578 (hs.model.w292778 hG (i := 0)) (hG.v558824 3 hs.branch.degree))
  have w121855 : k.1 ≤ H b := hGH 5 (by norm_num) w777486
  have w657158 : b ≤ H b := hH.w016201 1 b
  have w446003 : s.σ.w095456 * s.β.d * (k.1 * s.w682452) ≤ s.w387067 := by
    have hk' : k.1 ≤ 8 * s.σ.w095456 + 2 := by
      unfold v088177.w095456
      omega
    have hF : 0 < Fintype.card (w852238 s.σ.g) := Fintype.card_pos
    unfold w119141.w387067 w119141.w252263
    calc s.σ.w095456 * s.β.d * (k.1 * s.w682452)
        ≤ (s.σ.w095456 * s.β.d + 1) * ((8 * s.σ.w095456 + 2) * s.w682452) :=
          Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_right _ hk')
      _ ≤ Fintype.card (w852238 s.σ.g) * (s.σ.w095456 * s.β.d + 1) *
          ((8 * s.σ.w095456 + 2) * s.w682452) := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_left _ hF
  have hdisc : Real.log ((discr X.F).natAbs : ℝ) ≤ max 1 J := by
    have h1 := X.w582833
    simp only [w439130.v896959.w627752] at h1
    rw [Nat.cast_natAbs]
    push_cast
    linarith [le_max_right 1 J]
  have h1 : C.v452669 J (H^[2] b) := h.mono (w657158.trans (w119855 (by norm_num)))
  have hu1 : ∀ a, X.w854440 J e (la s.σ.w827718) k.1 (H b) (u a) := fun a =>
    (hu a).mono (hGH 145 (by norm_num) le_rfl)
  have w789389 : ∀ (η : s.w114624) a,
      C.w788913 J (s.w702092 η) (H^[2] b) (((C.w215121 hT).frame η).triv k.1 (u a)) :=
    fun η a => ((h.mono w657158).triv hG (hs.mono w657158) (s.w702092 η) η w121855 (hu1 a)).mono
      (hG.w970934 (k := 3) (l := 4) (i := 1) (by norm_num) le_rfl)
  have w132578 : ∀ w486573 : s.w114624, Nat.card (Fin (w406514 s.σ.g k.1)) ≤ H^[2] b := fun _ => by
    rw [Nat.card_fin]; exact hm.trans (w119855 (by norm_num))
  have w592256 : ∀ η (γ : Fin (w406514 s.σ.g k.1) → ℕ), ∑ a, γ a ≤ s.σ.w095456 * s.β.d →
      (w438057 X.F J).v185148.size (((C.w215121 hT).frame η).w021049
        (∏ a, ((C.w215121 hT).frame η).triv k.1 (u a) ^ γ a)) ≤ H^[3] b := fun η γ hγ =>
    (h1.w244011 hG η (κ := Fin (w406514 s.σ.g k.1)) (w132578 η)
      (w789389 η) (fun a => ((C.w728106 hT k.1).isBounded η (u a) (hu a).mem).1)
      fun a => ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hγ).trans
        (hn.trans (w119855 (by norm_num)))).trans
      (hG.w970934 (k := 2) (l := 4) (i := 2) (by norm_num) le_rfl)
  have h3 : ∀ {x : ℕ}, x ≤ H b → x ≤ H^[3] b := fun hx => hx.trans (w119855 (by norm_num))
  obtain ⟨f, lam, P, w418967, hf, hP, w605702⟩ := w979426.w461314 hG (b := H^[3] b)
    (Φ := s.w114624) (S := C.w215121 hT) (E := X.w404988 k.1) (k := k.1) (u := u) (B := s.w387067)
    (h3 hΦ) (h3 hm) (h3 hn) (h3 hB) (h3 (by rw [X.finrank_eq]; exact hd.trans w657158)) w446003 hdisc (C.w728106 hT k.1) hli w477261 w592256
  have hQ : w126701^[2] G (H^[3] b) ≤ w126701^[5] G b :=
    w974735 4 (by norm_num) (hG.w970934 (k := 2) (l := 4) (i := 3) (by norm_num) le_rfl)
  have hJ1 : 1 ≤ J := X.w985024.trans w513829
  have hD1 : (1 : ℝ) ≤ ((discr X.F).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero X.F)
  refine ⟨f, lam, w187870 w418967 ?_ fun v x => w979426.v466085 x, fun a => ⟨?_, ?_⟩⟩
  · exact mul_le_mul (by exact_mod_cast hQ) (pow_le_pow_right₀ hD1 hQ)
      (pow_nonneg (zero_le_one.trans hD1) _) (Nat.cast_nonneg _)
  · rw [hf a]
    have w368823 : ∀ c, (w438057 X.F J).size (P a c) ≤ H^[4] b := fun c =>
      (hP a c).trans (hG.w970934 (k := 2) (l := 4) (i := 3) (by norm_num) le_rfl)
    refine (w194980.w854440.v096756 hG (i := 0) (b := H^[4] b)
      (by rw [Nat.card_fin]; exact hm.trans (w119855 (by norm_num))) w368823 fun c => (hu1 c).mono (w119855 (by norm_num))).mono ?_
    refine w974735 5 (by norm_num) ?_
    rw [Function.iterate_succ_apply']
    exact (hG.w033403 (n := 2) (by norm_num) le_rfl).trans (hG.w375972 1 3 _)
  · obtain ⟨hpos, w463900⟩ := w605702 a
    refine ⟨hpos, w463900.trans ?_⟩
    rw [max_eq_right hJ1]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (zero_le_one.trans hJ1)

end w433795

end w439130.w250134

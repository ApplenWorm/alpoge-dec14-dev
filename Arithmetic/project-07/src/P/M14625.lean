module
public import P.M44629

public section

noncomputable section
namespace w387988.w530595.v801307
open Polynomial Real IntermediateField w439130.V.w618655 w387988.w897473

namespace w144304

private theorem w894578 {k K : Type} [Field k] [Field K] [Algebra k K] {P q : k[X][X]} {x y : K}
    (h : w887255 P x y) (hq : q.Monic) (hy : q.eval₂ (aeval x : k[X] →ₐ[k] K).toRingHom y = 0) :
    P.natDegree ≤ q.natDegree := by
  let ψ : k[X] →+* k⟮x⟯ := (aeval (AdjoinSimple.gen k x)).toRingHom
  have hψ : (algebraMap k⟮x⟯ K).comp ψ = (aeval x : k[X] →ₐ[k] K).toRingHom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [ψ]
    · simp [ψ]
  have hq' : (q.map ψ).Monic := hq.map ψ
  have w432456 : aeval y (q.map ψ) = 0 := by rw [aeval_def, eval₂_map, hψ]; exact hy
  have hint : IsIntegral k⟮x⟯ y := ⟨q.map ψ, hq', w432456⟩
  have hle : (minpoly k⟮x⟯ y).natDegree ≤ q.natDegree := by
    rw [← hq.natDegree_map ψ]
    exact natDegree_le_of_dvd (minpoly.dvd _ y w432456) hq'.ne_zero
  have htop : k⟮x⟯⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ (k⟮x⟯⟮y⟯).restrictScalars k := by
      rw [adjoin_simple_adjoin_simple, h.adjoin_eq]
      trivial
    exact hz
  have hfin := adjoin.finrank hint
  rw [htop, IntermediateField.finrank_top'] at hfin
  rw [h.natDegree_eq, hfin]
  exact hle

private theorem irreducible {k K : Type} [Field k] [Field K] [Algebra k K] {P : k[X][X]} {x y : K} (hP : P.Monic)
    (h : w887255 P x y) : Irreducible P := by
  rw [hP.irreducible_iff_natDegree]
  refine ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · have := h.natDegree_pos
    rw [h1, natDegree_one] at this
    omega
  · have hsum : f.natDegree + g.natDegree = P.natDegree := by rw [← hfg, hf.natDegree_mul hg]
    have w432456 := h.root
    rw [← hfg, eval₂_mul, mul_eq_zero] at w432456
    rcases w432456 with hr | hr
    · have := w894578 h hf hr
      omega
    · have := w894578 h hg hr
      omega

private theorem w110654 {P : ℚ[X][X]} {J J' : ℝ} {T : Finset (ℚ × ℚ)} (h : w756211 P J T) (w513829 : J ≤ J') :
    w756211 P J' T :=
  fun z hz => ⟨(h z hz).1.trans w513829, (h z hz).2.1.trans w513829, (h z hz).2.2⟩

private theorem w694040 {P : ℚ[X][X]} {n m : ℕ} (h : w027929 P n) (hnm : n ≤ m) : w027929 P m :=
  ⟨h.1.trans hnm, fun i => (h.2 i).trans hnm⟩

private theorem w111116 {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {A : k[X][X]} {B : k[X]}
    (hab : a ≤ b) (h : w868847 S d a A B) : w868847 S d b A B :=
  ⟨h.1, fun i => (h.2.1 i).trans hab, h.2.2.1, h.2.2.2.1.trans hab, h.2.2.2.2⟩

private theorem w892131 {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (ℚ × ℚ)}
    (hab : a ≤ b) (h : w662390 S d a T) : w662390 S d b T := by
  obtain ⟨A, A', B, e, E, hf, hf', h1, h2, h3, h4, h5⟩ := h
  exact ⟨A, A', B, e, E, w111116 hab hf, w111116 hab hf', h1, h2, h3, h4.trans hab, h5⟩

private theorem v315885 (n : ℕ) : n ≤ (n + 2) ^ 4 :=
  (Nat.le_add_right n 2).trans (Nat.le_self_pow (by norm_num) _)

private theorem w466590 {G : ℕ → ℕ} (hG : w767388 G) (n : ℕ) : (n + 2) ^ 4 ≤ G^[2] n :=
  hG.w738684 (i := 1) (by simpa using (hG.v269580 n).le)
    (by have := hG.w188650 n; simp only [Function.iterate_one]; omega)

private theorem w778085 {G : ℕ → ℕ} (hG : w767388 G) (n : ℕ) : 16 * n ^ 3 ≤ G^[2] n := by
  have h0 : (16 * n ^ 3 : ℤ) ≤ ((n : ℤ) + 2) ^ 4 := by
    nlinarith [sq_nonneg ((n : ℤ) * ((n : ℤ) - 4)), sq_nonneg (n : ℤ), (Int.natCast_nonneg n)]
  have h1 : 16 * n ^ 3 ≤ (n + 2) ^ 4 := by exact_mod_cast h0
  exact h1.trans (w466590 hG n)

private theorem w991492 {G : ℕ → ℕ} (hG : w767388 G) (n : ℕ) : G ((n + 2) ^ 4) * (n + 1) ≤ G^[4] n := by
  have a2 : G ((n + 2) ^ 4) ≤ G^[3] n := hG.v073861 (w466590 hG n)
  have a3 : n + 1 ≤ G^[3] n := by have := hG.w877084 3 n; omega
  exact hG.v904578 a2 a3

private theorem w160657 {G : ℕ → ℕ} (hG : w767388 G) (n : ℕ) : 3 * G (G ((n + 2) ^ 4) * (n + 1)) ≤ G^[6] n := by
  have w531508 : G (G ((n + 2) ^ 4) * (n + 1)) ≤ G^[5] n := hG.v073861 (w991492 hG n)
  have a3 : 3 ≤ G^[5] n := by have := hG.w877084 5 n; omega
  exact hG.v904578 a3 w531508

private theorem w419725 {a J : ℝ} (n : ℕ) (ha : 1 ≤ a) (w513829 : 0 ≤ J) :
    exp (a * max 1 J / (a * (n + 1) + 1)) ≤ 3 * exp (J / (n + 1)) := by
  have hJ' : 0 < max 1 J := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmax : max 1 J ≤ J + 1 := max_le (by linarith) (by linarith)
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : a * max 1 J / (a * (n + 1) + 1) ≤ max 1 J / (n + 1) := by
    rw [div_le_div_iff₀ (by positivity) hn]
    nlinarith
  have h2 : max 1 J / (n + 1) ≤ J / (n + 1) + 1 := by
    rw [div_add_one hn.ne', div_le_div_iff_of_pos_right hn]
    have : (1 : ℝ) ≤ n + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    linarith
  calc exp (a * max 1 J / (a * (n + 1) + 1)) ≤ exp (J / (n + 1) + 1) := exp_le_exp.2 (h1.trans h2)
    _ = exp 1 * exp (J / (n + 1)) := by rw [exp_add, mul_comm]
    _ ≤ 3 * exp (J / (n + 1)) := mul_le_mul_of_nonneg_right exp_one_lt_three.le (exp_pos _).le

private theorem w482767 {G : ℕ → ℕ} (hG : w767388 G) (w973558 : w023300 G) (w047426 : w239489 G) {n : ℕ} {J : ℝ}
    (w513829 : 0 ≤ J) {P : ℚ[X][X]} {T : Finset (ℚ × ℚ)} (hm : P.Monic) (hi : Irreducible P) (hd : w027929 P n)
    (hz : w756211 P J T) (hD : w662390 (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T) :
    (T.card : ℝ) ≤ (3 * G (G ((n + 2) ^ 4) * (n + 1)) : ℕ) * exp (J / (n + 1)) := by
  have hJ1 : (1 : ℝ) ≤ max 1 J := le_max_left _ _
  obtain ⟨F, _, _, hF, hDF⟩ := w973558 P.natDegree ((n + 2) ^ 4) (max 1 J) T (hd.1.trans (v315885 n)) hJ1
    (fun z w650175 => ⟨(hz z w650175).1.trans (le_max_right _ _), (hz z w650175).2.1.trans (le_max_right _ _)⟩) hD
  have w523915 : (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) := (hG.v269580 _).le
  have hF' : G ((n + 2) ^ 4) ≤ G ((n + 2) ^ 4) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have w536068 : 2 * (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) := by
    have := hG.v707039 (i := 0) (b := (n + 2) ^ 4) (x := (n + 2) ^ 4) (y := (n + 2) ^ 4) le_rfl le_rfl
    exact (by omega : 2 * (n + 2) ^ 4 = (n + 2) ^ 4 + (n + 2) ^ 4) ▸ this
  have h1 : (1 : ℝ) ≤ G ((n + 2) ^ 4) := by
    have := hG.w188650 ((n + 2) ^ 4)
    exact_mod_cast (by omega : 1 ≤ G ((n + 2) ^ 4))
  have w425104 : (1 : ℝ) ≤ G ((n + 2) ^ 4) * max 1 J := by nlinarith
  have w303204 : J ≤ G ((n + 2) ^ 4) * max 1 J := by nlinarith [le_max_right 1 J]
  have hn : n ≤ G ((n + 2) ^ 4) * (n + 1) := ((v315885 n).trans w523915).trans hF'
  have hc := w047426 (G ((n + 2) ^ 4) * (n + 1)) (G ((n + 2) ^ 4) * max 1 J) P T F w425104 hm hi
    (w694040 hd hn) (w110654 hz w303204) ⟨hF.1.trans hF', hF.2⟩ (w892131 (w536068.trans hF') hDF)
  have he := w419725 n h1 w513829
  push_cast at hc ⊢
  calc (T.card : ℝ) ≤ _ := hc
    _ ≤ G (G ((n + 2) ^ 4) * (n + 1)) * (3 * exp (J / (n + 1))) :=
        mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
    _ = _ := by ring

end w144304

open w144304 in
theorem w264434 (model : w072280) (common : w957346) (G G' : ℕ → ℕ) (hG : w439130.V.w618655.Lift G G')
    (high : w387988.w897473.w174758 G) (w973558 : w387988.w530595.v801307.w023300 G)
    (w047426 : w239489 G) : w478429 Polynomial.Monic G' := by
  intro n J K _ _ P x y T w513829 w459568 w675291 w245098 hd hprim hm hz
  have hi : Irreducible P := irreducible hm w245098
  have w354342 : 1 ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
  have w312980 : ∀ B : ℕ, T.card ≤ B → B ≤ G' n → (T.card : ℝ) ≤ G' n * exp (J / (n + 1)) := fun B h1 h2 =>
    calc (T.card : ℝ) ≤ G' n := by exact_mod_cast h1.trans h2
      _ ≤ G' n * exp (J / (n + 1)) := le_mul_of_one_le_right (Nat.cast_nonneg _) w354342
  by_cases hg : 2 ≤ w236986 ℚ K
  · refine w312980 (G (n + 1)) ?_ (hG.le (hG.1.v073861 (i := 1) (by simpa using hG.1.w877084 1 n)) (by norm_num))
    have w181343 := high n ℚ K P x y w459568 hg w245098 hd hprim
    rw [Module.finrank_self] at w181343
    have hsub : (↑T : Set (ℚ × ℚ)) ⊆ {p : ℚ × ℚ | P.evalEval p.1 p.2 = 0} := fun z w650175 => (hz z w650175).2.2
    have h := (Set.encard_le_encard hsub).trans w181343
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  have hg1 : w236986 ℚ K = 1 := by omega
  have hpos : 0 < P.natDegree := w245098.natDegree_pos
  by_cases w523213 : ∀ z ∈ T, (derivative P).evalEval z.1 z.2 = 0
  · refine w312980 (16 * n ^ 3) ?_ (hG.le (w778085 hG.1 n) (by norm_num))
    have w713276 : derivative P ≠ 0 := fun h => hpos.ne' (derivative_eq_zero.1 h)
    have hlt : (derivative P).natDegree < P.natDegree := natDegree_derivative_lt hpos.ne'
    have hcoeff : ∀ i, ((derivative P).coeff i).natDegree ≤ n := by
      intro i
      rw [coeff_derivative, show ((i : ℚ[X]) + 1) = C ((i : ℚ) + 1) by simp]
      exact (natDegree_mul_C_le _ _).trans (hd.2 (i + 1))
    have hsub : (↑T : Set (ℚ × ℚ)) ⊆ {z : ℚ × ℚ | P.evalEval z.1 z.2 = 0 ∧
        (derivative P).evalEval (z.1 : ℚ) (z.2 : ℚ) = 0} := fun z w650175 => ⟨(hz z w650175).2.2, by simpa using w523213 z w650175⟩
    have h := (Set.encard_le_encard hsub).trans (common ℚ n P (derivative P) hm hi hd w713276 hlt hcoeff)
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  simp only [not_forall] at w523213
  obtain ⟨z, w650175, w333658⟩ := w523213
  have hD := model K P x y z.1 z.2 n J T hm w245098 hg1 hd (hz z w650175).2.2 w333658 hz
  refine (w482767 hG.1 w973558 w047426 w513829 hm hi hd hz hD).trans
    (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  exact_mod_cast hG.le (w160657 hG.1 n) (by norm_num)

end w387988.w530595.v801307

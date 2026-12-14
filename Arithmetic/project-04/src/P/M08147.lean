import P.M08194

noncomputable section
namespace w439130.E.w541061
open w357961
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867)

private theorem w066484 {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith

private theorem w288030 {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

theorem w317327 : w886660 := by
  intro hPl w602375 w898539 w975856 hWs hUp hML w190587 w537358 w902435
  intro T s m dp w ε L hH hε hw r hr
  obtain ⟨-, -, w284538, -, -, hlen, -⟩ := w537358 T hH.wf T.k le_rfl r hr
  have hN := s.w161285
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.w098071
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have w293533 : 1 ≤ m := by exact_mod_cast hm1
  have w815056 := hH.k
  have w403753 : (up T s true r.S).v783589 (fun a => w588642.v364617 T m a ∧ w588642.v561655 T (some r.z) a) :=
    w975856 T s m hH r.z r.T r.θ (hH.wf.rule r hr).1
  have w753760 : (up T s false (r.K T.o)).v783589 (fun a => w588642.v364617 T m a ∧ w588642.v561655 T none a) :=
    w898539 T s m hH (r.K T.o) (hH.wf.rule r hr).2.1
  have w735657 : w756867 (up T s true r.S) ≤ 7 * m ^ 2 := by
    simpa [w439130.v922959.S, w756867] using hWs T s m hH true r.S
  have w241465 : w756867 (up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := hWs T s m hH false (r.K T.o)
    have h2 : w756867 (r.K T.o) ≤ m := w284538.trans w815056
    calc w756867 (up T s false (r.K T.o)) ≤ 7 * m ^ 2 * w756867 (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have w676891 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right w293533 (by norm_num)
  have w240261 : w756867 (up T s true r.S) + w756867 (up T s false (r.K T.o)) ≤ w := by omega
  have w469651 : ((up T s true r.S).eval L.val ⊔ (up T s false (r.K T.o)).eval L.val) ⊓
      L.val (G.w816080.v036057 T.dep s r.ω r.γ) ≤ (up T s false (r.K T.o)).eval L.val := by
    have hc : ((G.w816080.M T.dep s : w689164 (w588642 T)).eval L.val ⊓ L.val (G.w816080.v036057 T.dep s r.ω r.γ)) ⊔
        (G.w816080.v129527 T.dep s : w689164 (w588642 T)).eval L.val ≤ (up T s false (r.K T.o)).eval L.val :=
      (w902435 T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (hUp T s L.val true r.S) (hUp T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have hl : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
      w919496.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.w899098 r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.w060706 r hr _ _ (w403753.mono fun _ h => h.1) (w753760.mono fun _ h => h.1) (w403753.mono fun _ h => h.2)
      (w753760.mono fun _ h => h.2) w240261
      (fun β => (hUp T s L.val true r.S).trans (hML T s L.val β)) w469651
  have hTS : -((3 * (w756867 (up T s true r.S) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true r.S) :=
    w602375 T s m dp w ε L (some r.z) _ w403753 (by omega)
  have hTK : -((3 * (w756867 (up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    w602375 T s m dp w ε L none _ w753760 (by omega)
  have w218946 : (w756867 (up T s true r.S) : ℝ) + w756867 (up T s false (r.K T.o)) ≤ w := by exact_mod_cast w240261
  have w784412 : -L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right w218946 hε
    nlinarith
  have w309070 : (r.pl.map fun f => L.w899098 r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (w919496.rel (L.ev T true r.S) (L.ev T false f.P) +
        w919496.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := w066484 r.pl (fun f => L.w899098 r f (L.ev T true r.S) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (w919496.rel (L.ev T true r.S) (L.ev T false f.P) +
        w919496.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := hPl T s m dp w ε L hH hε hw r hr f hf
        linarith
    rwa [w288030] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact w288030 _ _ _
  rw [hC] at hl
  have w653227 : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans w815056
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have w060879 : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right w653227 hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have w157548 : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, w157548]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) *
      w919496.rel (L.ev T true r.S) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) *
      w919496.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith

end w439130.E.w541061

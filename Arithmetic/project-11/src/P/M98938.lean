import P.M92248
import P.M11911
import P.M40186
import P.M99090

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w439130 w439130.E
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)

private theorem w727703 (x : ℤ) : w439130.v023688 x = Real.log (x.natAbs : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w439130.v023688]
  · have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hx
    rw [w439130.v023688, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

private theorem w053726 {α : Type} (F : α → ℝ) :
    ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    change ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← w053726 F l]
    simp

private theorem w562268 {A : v746865} {d : v622112 A} {n : ℕ} {K : w444176 d n} {m : ℕ}
    (h : K.w919035) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.w717789 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.w338779 * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.w338779 * K.J) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.w118401
      simp [hQ, h0] at this
    · exact h0
  have hσ := h.w797536.1
  have w605702 := h.w416030
  have w513829 : 100 * (K.Q : ℝ) ^ 2 ≤ K.J :=
    (h.w473987 (by norm_num : 2 < 60)).trans h.w144903
  have w669174 : (K.Q : ℝ) ^ 2 = 10000 * (m : ℝ) ^ 6 := by
    rw [show (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 by exact_mod_cast hQ]
    ring
  have w632629 := h.w705503
  have w382417 : 57 / 100 * (K.w014017 * K.J) ≤ K.w338779 * K.J := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hσ w632629.le
  rw [w669174] at w513829
  rw [w444176.w057680, w669174, one_div_mul_eq_div, le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  refine ⟨?_, by nlinarith⟩
  calc 3 * (K.w014017 / (10000 * (m : ℝ) ^ 6) * K.J) * (1200 * (m : ℝ) ^ 6)
      = 9 / 25 * (K.w014017 * K.J) := by field_simp; ring
    _ ≤ _ := by nlinarith

private theorem w847695 {κ : Type} [Fintype κ] (lm ln g : κ → ℝ) {σ J γ R I Ψ₁ w280407 E ε : ℝ}
    (hσ : 0 < σ) (w513829 : 0 < J) (w911673 : ∑ i, (lm i * (g i * σ) * R - ln i) ≤ I)
    (hL : I ≤ γ * σ * J * R - Ψ₁ - w280407 + E) (hE : E ≤ ε * (σ * J)) :
    ((∑ i, lm i / J * g i) - γ) * R ≤
      ∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - w280407 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ w513829
  have eA : ∑ i, lm i * (g i * σ) * R = σ * J * ((∑ i, lm i / J * g i) * R) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [Finset.sum_sub_distrib, eA] at w911673
  rw [← Finset.sum_div, ← sub_div, ← sub_div, ← sub_le_iff_le_add, le_div_iff₀ hc]
  linarith

theorem v235887.v295377.w291609 {A : v746865} {d : v622112 A} (T : w439130.w673368)
    {K : w444176 d T.n} {a : v235887 K T.dep T.τ} (V : a.v295377) (s :
        w560388.w816080)
    (m Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) (h : K.w141924)
    (hyp : w300987.w038599 T s m) (hQ : K.Q = 100 * m ^ 3) (hQ' : K.Q ^ 12 ≤ Q')
    (w573381 : w077423 T Q' K.J a.q y e) (w040236 : ∀ r ∈ T.rules, a.w655499 r.ω) :
    ∃ L : w300987.w175935 T s m (fun v l => w439130.v023688 (y v l) / K.J) (35 * m ^ 3)
        (1 / (1200 * (m : ℝ) ^ 6)),
      ∀ x : w689164 (w300987.w226221 T), w919496.val (x.eval L.value) =
        w919496.val ((x.map (G.v995607.map fun v : w300987.w127686 T =>
          w374670 a.q a.w734448 y e v.1)).eval V.w130487) := by
  have hU := h.w322204
  obtain ⟨hs, -, w374840⟩ := w062109 (K := K) hyp hQ
  obtain ⟨-, hadm, hz, w740289⟩ := w193822 T a Q' y e hU hQ' w573381
  obtain ⟨w032394, w217572⟩ := w562268 hU hQ
  have hc : 0 < K.w338779 * K.J := mul_pos hU.w604020 hU.w705503
  have hε : 0 ≤ K.w717789 2 * K.J := mul_nonneg (hU.w978070 2).le hU.w705503.le
  set w156992 : w300987.w226221 T → G.v995607 T.dep (T.ι → ℤ) :=
    G.v995607.map fun v : w300987.w127686 T => w374670 a.q a.w734448 y e v.1 with hat
  let pt : Option T.V → T.ι → ℤ := fun o => o.elim 0 (w374670 a.q a.w734448 y e)
  have w167635 : ∀ o, a.v732368 (pt o)
    | none => fun l => by
      simp only [pt, Option.elim, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
    | some v => hadm v
  have w601594 : ∀ x : w689164 (w300987.w226221 T), A.v968609 (x.eval
      fun b => V.w130487 (w156992 b)) := by
    intro x
    induction x with
    | atom b => exact v746865.w450670 _ ((V.w338160 _ _).2 _)
    | sup x x' ih ih' => exact v746865.w842092 ih ih'
    | inf x x' ih ih' => exact v746865.w067405 ih ih'
  have w112801 : ∀ {b}, w300987.w226221.v732368 T m b → a.w736792 (w156992 b) :=
      fun hb => ⟨hadm _, hb.1, hb.2.1⟩
  have w091938 : ∀ {x : w689164 (w300987.w226221 T)}, x.v783589 (w300987.w226221.v732368 T m)
      → (x.map w156992).v783589 a.w736792 :=
    fun hx => w689164.v783589.v011456 (q' := a.w736792) (g := fun b => w689164.atom (w156992 b)) (fun _ hb => w112801 hb) hx
  have w579418 : ∀ s t β, w156992 ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ := fun s t β => by
    simp only [hat, G.v995607.map]
    exact congrArg (fun z => (⟨z, s, t, β⟩ : G.v995607 T.dep (T.ι → ℤ))) hz
  have w354342 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ f.g * s.N * K.w338779 := fun r hr f hf =>
    mul_nonneg ((w374840 r hr).2 f hf).2.1 hU.w604020.le
  have w392499 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ¬ (a.q : ℕ) ∣ (y r.z f.ϖ).natAbs :=
      fun r hr f hf hd =>
    ((w573381.w031609 r hr).1 f hf).2.1 (Int.natCast_dvd.2 hd)
  refine ⟨{
    carrier := A.M.Sub Unit
    value := fun b => V.w130487 (w156992 b)
    slope := fun o S => a.w653858 (pt o) S / (K.w338779 * K.J)
    w351697 := fun S S' => w620020.w695190 A a.q S S' / (K.w338779 * K.J)
    w117465 := fun r f S S' =>
      w683092.w996999 A (y r.z f.ϖ).natAbs (f.g * s.N * K.w338779) S S' /
          (K.w338779 * K.J)
    w268067 :=
        fun x x' => div_nonneg (w620020.w805959.w855317 A d a.q a.Λ _ _ (w601594 x)
          (w601594 x')).1 hc.le
    w775172 := fun r hr f hf S S' => by
      have h1 := (w683092.w658903.1 A (y r.z f.ϖ).natAbs _ S S' (w354342 r hr f hf)).2
      rw [div_le_iff₀ hc, w727703]
      calc _ ≤ _ := h1
        _ = _ := by field_simp [hU.w705503.ne']
    w410276 := fun r hr f hf S S' S'' => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (w683092.w658903.2.1 A _ _ S S' S'' (w354342 r hr f hf))
          hc.le
    w771415 := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right ((w620020.w805959.w996999 A d a.q _ _ (w601594 x)
          (w601594 x')).2.1 _ _ S
        (w354342 r hr f hf) (w392499 r hr f hf)).1 hc.le
    w380848 := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right ((w620020.w805959.w996999 A d a.q _ _ (w601594 x)
          (w601594 x')).2.1 _ _ S
        (w354342 r hr f hf) (w392499 r hr f hf)).2 hc.le
    w161788 := fun o x hx hw => by
      have h1 := V.w013666 hU hs (pt o) (x.map w156992) (w167635 o) (w091938 hx)
        (by rw [w560388.w779380.w935253, hQ]; omega)
      rw [w689164.v803917] at h1
      exact (div_le_iff₀ hc).2 (h1.trans (by linarith))
    w573106 := fun o x x' => by
      have h1 := div_le_div_of_nonneg_right
        (w620020.w805959.w855317 A d a.q (a.move (pt o) • a.Λ) _ _ (w601594 x) (w601594
            x')).2 hc.le
      have h4 : 4 / (K.w338779 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) := (div_le_iff₀ hc).2 w217572
      simp only [add_div] at h1
      simp only [v235887.w653858]
      linarith
    w526573 := fun o b hb hf => by
      have w869464 : (w156992 b).y = pt o ∨ ((w156992 b).y = 0 ∧ (w156992 b).s ≤ (w156992 b).t) ∨
          (pt o = 0 ∧ w874569 K a.q a.w734448 (w156992 b).y) := by
        rcases o with _ | v
        · exact Or.inr (Or.inr ⟨rfl, w740289 _ (hb.2.2.2 hf)⟩)
        · rcases (hf : b.y = (v, true) ∨ w300987.w226221.v414455 T b) with h1 | ⟨h0, hst⟩
          · left
            change w374670 a.q a.w734448 y e b.y.1 = _
            rw [h1]
            rfl
          · refine Or.inr (Or.inl ⟨?_, hst⟩)
            change w374670 a.q a.w734448 y e b.y.1 = 0
            rw [h0]
            exact hz
      have h1 := V.w739948 hU hs (pt o) (w156992 b) (w167635 o) (w112801 hb) w869464
      rw [le_div_iff₀ hc]
      linarith
    w582169 := fun r hr f hf => by
      obtain ⟨w578199, hg0, w298011⟩ := (w374840 r hr).2 f hf
      have hpos := ((w573381.w031609 r hr).1 f hf).1
      have h1 := V.w791010 h hs (w374670 a.q a.w734448 y e r.z) f.ϖ (y r.z
          f.ϖ).natAbs
        (f.g * s.N) (G.o097893 T.dep {f.ϖ} * s.A - r.θ * s.N)
        (fun β => if G.w036615.v153197 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0) (hadm r.z) w578199
        (mul_pos hpos (pow_pos (by exact_mod_cast a.q.2.pos) _))
        (dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _) hg0 w298011
        (fun β => by simp only [Finset.mem_singleton])
      have e1 : w156992 (G.w816080.w305471 T.dep s (0 : w300987.w127686 T) {f.ϖ} (f.g +
          r.θ)) =
          ⟨0, fun β => if G.w036615.v153197 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0, 0,
            G.o097893 T.dep {f.ϖ} * s.A - r.θ * s.N - f.g * s.N⟩ := by
        change (⟨w374670 a.q a.w734448 y e T.o,
          fun β => if G.w036615.v153197 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0, 0,
          G.o097893 T.dep {f.ϖ} * s.A - (f.g + r.θ) * s.N⟩ : G.v995607 T.dep (T.ι →
              ℤ)) = _
        rw [hz]
        congr 1
        ring
      rw [e1, div_le_iff₀ hc]
      exact h1.trans (by linarith)
    liouville := fun r hr x x' hx hx' _ _ hw hβ w469651 => by
      obtain ⟨hω, -⟩ := w374840 r hr
      have hw' : w756867 (x.map w156992) + w756867 (x'.map w156992) ≤ K.Q := by
        rw [w560388.w779380.w935253, w560388.w779380.w935253, hQ]
        omega
      have w889936 : ∀ l, r.ω l ≠ T.τ l → w374670 a.q a.w734448 y e r.z l = 0 :=
          fun l hl => by
        rcases w573381.wt r hr l with h1 | ⟨-, h0⟩
        · exact absurd h1 hl
        · simp only [w374670, h0, zero_mul]
      have hL := V.w443944 hU hs (w374670 a.q a.w734448 y e r.z) r.ω (r.γ * s.N)
          (x.map w156992)
        (x'.map w156992) (hadm r.z) (w040236 r hr) hω w889936 (w091938 hx) (w091938 hx') hw'
        (fun β => by rw [w689164.v803917, ← w579418]; exact hβ β)
        (by rw [w689164.v803917, w689164.v803917, ← w579418]; exact w469651)
      rw [w689164.v803917, w689164.v803917] at hL
      have hcop : Pairwise fun i j : Fin r.pl.length =>
          Nat.Coprime (y r.z r.pl[i].ϖ).natAbs (y r.z r.pl[j].ϖ).natAbs :=
              by
        intro i j hij
        have w683248 := (w573381.w031609 r hr).2
        rcases lt_or_gt_of_ne hij with h1 | h1
        · exact Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 w683248 i j i.2 j.2 h1)
        · exact Nat.Coprime.symm
            (Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 w683248 j i j.2 i.2 h1))
      have w911673 := (w620020.w805959.w996999 A d a.q _ _ (w601594 x) (w601594 x')).2.2 (Fin
          r.pl.length)
        (fun i => (y r.z r.pl[i].ϖ).natAbs) (fun i => r.pl[i].g * s.N * K.w338779)
        (fun i => w354342 r hr _ (List.getElem_mem i.2)) (fun i => w392499 r hr _ (List.getElem_mem i.2))
        hcop
      simp only [← w727703] at w911673
      have key := w847695 (κ := Fin r.pl.length)
          (fun i => w439130.v023688 (y r.z r.pl[i].ϖ))
        (fun i => w683092.w996999 A (y r.z r.pl[i].ϖ).natAbs (r.pl[i].g * s.N * K.w338779)
          (x.eval fun b => V.w130487 (w156992 b)) (x'.eval fun b => V.w130487 (w156992 b)))
        (fun i => r.pl[i].g * s.N) hU.w604020 hU.w705503
        (R := w919496.rel (x.eval fun b => V.w130487 (w156992 b))
          (x'.eval fun b => V.w130487 (w156992 b)))
        w911673 hL (ε := 1 / (1200 * (m : ℝ) ^ 6)) (by linarith only [w032394, hε])
      rw [← w053726, ← w053726]
      exact key }, fun x => congrArg w919496.val (w689164.v803917 V.w130487 w156992 x).symm⟩

end w403962.w816080

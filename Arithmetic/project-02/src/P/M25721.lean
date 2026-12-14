import P.M75760

noncomputable section

namespace w439130.w893729.v024315.w386538

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

theorem w995867 (o : v119115) (h1 : w769332) (h2 : w177257) (h4 : w438786) (h5 : w611141) (w911673 : w099486)
    (w376869 : w112289) (w004267 : w190229) (w206190 : v818345) : w184612 := by
  intro L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P ω N G k y hP hN hG hk hy
  obtain ⟨m, w, io, hm, hA⟩ := o.adapted L Ω F t hB hg E.X b S M hP.model P hP ρ η hE.span hE.ind
  have w745764 := o.w486707 L Ω F t hB hg ρ r E η ξ hE m hm
  obtain ⟨f, lam, hF⟩ := o.frames L Ω F t hB hg ρ r _ _ ξ w745764 b S M P w io hP hA
  obtain ⟨c, hc⟩ := o.w022751 L Ω F t hB hg ρ r _ _ ξ w745764 b S M P w io hP hA f lam hF
  obtain ⟨la, hl⟩ := h1 L Ω F t hB hg ρ r _ _ ξ w745764 b S M P w io hP hA ω N k hk
  obtain ⟨g1, g2⟩ := h2 L Ω F t hB hg E.X b S M hP.model P hP N G k hN hG hk.w224517 fun β => (hk.one β).2
  obtain ⟨d, d', hd⟩ := h4 L Ω F t hB hg ρ r _ _ ξ w745764 b S M P w io hP hA f lam _ _ k ω la (t - algebraMap L Ω c) hF g1
    ⟨g1.w083519, fun β => (hk.one β).1, g2⟩ hl
  have a : ∀ {p}, w890210 p → p L Ω F t ρ r (E.v157470 m) ξ b.1 S M P ω (N * N) N d d' :=
    fun h => h L Ω F t hB hg ρ r _ _ ξ w745764 b S M P w io hP hA f lam _ N _ k ω la c d d' hF g1 hc hN hk hl hd
  obtain ⟨μ, 𝒱, hμ⟩ := a w004267
  exact ⟨_, _, w206190 L Ω F t hB hg ρ r E η ξ hE m hm _ N b d d' y
    ⟨⟨(a h5).1, (a h5).2, (a w911673).1, (a w911673).2⟩, _, μ, 𝒱, a w376869 y hy, hμ⟩⟩

theorem v769418 (o : v119115) (it : w527474) (h3 : v419420) (h4 : w854257) (w004267 : w710469) (w754179 : v651840) (hR : v352400)
    (w206190 : v850939) (h12 : w795699) (h13 : w545467) : w273711 := by
  intro L Ω F _ _ _ _ _ _ t hB hg C r ξ d₀ a hd hL ha hk φ hφ hc
  obtain ⟨ρ, E, η, hX, hE, hκ⟩ := o.w370779 L Ω F t hB hg C r ξ d₀ a hd hL ha hk
  obtain ⟨K, _, _, _, _, hK, hn, A, A', hA, hA'⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra Ω K) (_ : Algebra F K)
      (_ : IsScalarTower Ω F K), v696127 Ω (algebraMap F K E.X.x) ∧ 0 < finrank Ω⟮E.X.x⟯ F ∧
      ∃ A A', w053146 L t (algebraMap F K E.X.x) A A' ∧
        ∀ f, A (algebraMap F K f) = algebraMap F K (E.a f) ∧ A' (algebraMap F K f) = algebraMap F K (E.X.D f) :=
    ⟨AlgebraicClosure F, _, _, _, inferInstance, o.closure L Ω F t hB hg ρ r E η ξ hE⟩
  have := hK.closed
  obtain ⟨B, hI⟩ := it L Ω K t _ hB hK
  have w544947 := o.k.w453110 hB
  have hχ : (0 : ℝ) < 2 * w236986 Ω F - 2 := by
    have : (2 : ℝ) ≤ w236986 Ω F := by exact_mod_cast hg
    linarith
  set χ : ℝ := 2 * w236986 Ω F - 2 with w376265
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, n, N, hN, hy, w746062, hex⟩ := h3 L Ω F t hB hg ρ r E η ξ hE φ (ε / 2) hφ (hX ▸ hc) (by positivity)
  obtain ⟨d, d', hG⟩ := h4 L Ω F t hB hg ρ r E η ξ hE y n N hN hy hex
  obtain ⟨b₀⟩ := o.k.w551985 hB
  have hadm := (hG b₀).1.adm
  obtain ⟨ν, hν, hball⟩ := o.w488897 L Ω t hB F ρ d hadm.base.1 hadm.base.2
  have w463900 := o.w529383 L Ω t hB ρ ν hν E.κ fun b => by
    obtain ⟨c, hc⟩ := (hG b).1.w422886
    exact ⟨c, fun v w573381 => hc v ((hball b v).1 w573381)⟩
  obtain ⟨-, hls, hl⟩ := o.w630835 L Ω t hB ρ ν hν r E.Ξ
  obtain ⟨n', π, κ', ν', hν', hle, hκ', w406896, hst, w795580⟩ :=
    o.flags L Ω t hB ρ ν hν r E.Ξ E.κ (ε / 2 / χ) hκ w463900 (by positivity)
  have s1 : v114827 ((N ^ 2 / 3 : ℝ) • y) := w544947.map₂ (fun u _ => (N ^ 2 / 3 : ℝ) * u) y y (by simp) hy hy
  have s2 : v114827 ((-χ * N ^ 2 / 3) • w630835 ν E.Ξ) :=
    w544947.map₂ (fun u _ => (-χ * N ^ 2 / 3) * u) _ _ (by simp) hls hls
  have hz := w544947.map₂ (fun u v => u + v) _ _ (by simp) s1 s2
  have hm := w544947.w327158.add _ _ s1 s2
  rw [w544947.w327158.smul _ _ hy, w544947.w327158.smul _ _ hls] at hm
  obtain ⟨m1, w066881, w894543⟩ := w004267 L Ω F t hB hg ρ r E η ξ hE (_ + _) n d hz hadm fun b => by
    obtain ⟨z, μ, 𝒱, ⟨m, m', p1, p2, w042049, w182631⟩, w682313⟩ := (hG b).2
    refine ⟨_, μ, 𝒱, ?_, w682313⟩
    have := hl b m m' (fun v w573381 => p1 v ((hball b v).1 w573381)) (fun j => ⟨(hball b _).2 (p2 j).1, (p2 j).2⟩) w042049
    have := mul_le_mul_of_nonneg_left this hχ.le
    have := mul_le_mul_of_nonneg_left (show z ≤ (y b - χ * w630835 ν E.Ξ b) / 3 by linarith) (sq_nonneg (N : ℝ))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨w362547, P, G, G', Ψ, hS⟩ := w754179 L Ω F t hB hg ρ r E η ξ hE _ hK B hI A A' n N d d' hN hA' (fun b => (hG b).1)
    _ π κ' ν' hν' (fun b v w573381 => (hle b v).trans ((hball b v).2 w573381)) hκ' w406896
  have hU := o.vert L Ω F t hB hg ρ r E η ξ hE _ hK B hI n d (_ + _) 0 hadm hz w362547 m1 w066881 w894543
  obtain ⟨r1, r2, w080042, -⟩ := hR K
  have w595136 : (0 : ℚ) < N := by exact_mod_cast hN
  have hN1 : (0 : ℚ) ≤ 1 - 1 / N := by
    rw [sub_nonneg, div_le_one w595136]
    exact_mod_cast hN
  have q0 : ∀ q : ℚ, 0 ≤ q → w179268 (q • v892529 K t) := fun q hq => w080042 q _ hq (r1 _ _)
  have w087246 : w179268 (w809109 t K E + (E.k / 3 : ℚ) • v892529 K t) := by
    convert w080042 (1 / 3) _ (by norm_num) (r1 _ (algebraMap F K ∘ fun q : E.l => q.1)) using 1
    rw [w809109]
    module
  have w105579 : w179268 (w930378 K d - (1 / N : ℚ) • v516306 t K E d + (w809109 t K E + (E.k / 3 : ℚ) • v892529 K t)) := by
    convert r2 _ _ (w080042 _ _ hN1 (r2 (w930378 K d) _ (r1 _ _) w087246)) (w080042 (1 / N) _ (by positivity)
      (r2 _ _ (r1 _ (algebraMap F K ∘ fun i : d => i.1.g.2)) (q0 (E.k / 3) (by positivity)))) using 1
    rw [v516306]
    module
  obtain ⟨H, H', D', e, hS', hsub⟩ := w206190 L Ω _ t _ hB hK A A' hA _ κ' ν' P G G' Ψ N _ _ _ _ hS w087246 w105579
  have w086941 := (h12 L Ω _ t _ hB hK B hI).1
  have w271105 : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 := h13 L Ω _ t _ hB hK A A' hA n' κ' ν' P H _ _ _ hS' B
    ((1 / 3 * v463997 y + -χ / 3 * v463997 (w630835 ν E.Ξ)) / finrank Ω⟮E.X.x⟯ F) H' _ hI
    ⟨?_, hU.w396091, hU.w511031, hU.fL, hU.w169090, by simp [hU.w461042], ?_, by simp [hU.w441269], ?_⟩
    (w086941 _ (r2 _ _ w105579 (q0 e (by positivity)))) hsub hst
  · obtain ⟨-, -, e2⟩ := o.w038159 L Ω F t hB hg ρ r E η ξ hE _ hK B hI
    have w694113 := o.w281403 L Ω F t hB hg ρ r E η ξ hE _ hK B hI C hX.symm
    have hn' : (0 : ℝ) < finrank Ω⟮E.X.x⟯ F := by exact_mod_cast hn
    have w033666 := mul_le_mul_of_nonneg_left e1 hn'.le
    rw [mul_add, mul_left_comm, e2, mul_left_comm, mul_div_cancel₀ _ hn'.ne'] at w033666
    have w574061 := mul_le_mul_of_nonneg_right w795580 hχ.le
    rw [add_mul, div_mul_cancel₀ _ hχ.ne'] at w574061
    linarith
  · convert w086941 _ (r2 _ _ (r2 (w930378 K d) _ (r1 _ _) w087246) (q0 e (by positivity))) using 1
    module
  · have := hU.w396564
    simp only [Nat.cast_zero, zero_smul, add_zero] at this
    simp [this, hU.w441269, hU.w461042]
  · have := hU.w857780
    rw [hm] at this
    have e : B ((1 / N : ℚ) • v516306 t K E d) ((1 / N : ℚ) • v516306 t K E d) = B (v516306 t K E d) (v516306 t K E d) / N ^ 2 := by
      simp only [map_smul, LinearMap.smul_apply, Rat.smul_def]
      push_cast
      ring
    rw [e, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) this
    ring

theorem v524025 (w497392 : w694640) (w878884 : w251773) (w555465 : w549503) (w134016 : w676170)
    (w267142 : w506178) (w211235 : w961062) (w765305 : w979921) (w073137 : w448927)
    (w167319 : w923564) (w256384 : w184079) (w583549 : w440152) (w409216 : w700207)
    (w181733 : w190637) (w871752 : w177684) (w514930 : w245073) (w088586 : w659582) (w756273 : w959243)
    (w241519 : w692673) (w983087 : w248943) (w262559 : w880216) (w812641 : w623913) (w552598 : w468617)
    (w791036 : w557501) (w253220 : w145673) (w831836 : w562774) (w918803 : w934357) :
    v119115 → w527474 → w324180 → w904736 → w273711 := fun o it w302158 m768693 =>
  v769418 o it (w241519 o (w497392 o) (w995867 o (w878884 o) (w555465 o) (w211235 o (w134016 o) (w267142 o))
    (w073137 o) (w167319 o (w765305 o)) (w256384 o) (w583549 o) (w409216 o)) (w181733 o))
    (w983087 o (w181733 o) (w871752 o) (w514930 o) (w088586 o) (w756273 o)) (w262559 o) (w812641 o) w552598
    (w253220 o w552598 w791036) (w831836 o) (w918803 o w302158 m768693 (w831836 o))

end w439130.w893729.v024315.w386538

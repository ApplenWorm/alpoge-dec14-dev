import P.M08194

noncomputable section
namespace w439130.E.w541061
open w357961
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867)

theorem w016015 (hR : w371437) (w181890 : w177130) (w512847 : w695776) (w537358 : w746893) (hD : w116612)
    (w271607 : w319977) (h5 : w814446) (w146135 : w934986) (hE : w535833) : w473839 := by
  intro F hF T s m hT hτ w815056 hA hε hN hmN J w513829 M hM w354958
  have hH : v724991 T s m := ⟨hT, hτ, w815056, hA, hε, hN, hmN⟩
  have w632629 : 0 ≤ J := le_trans (Nat.cast_nonneg _) w513829
  obtain ⟨q, hq, w780477, w423175, w566506⟩ := hF T s m hT hτ w815056 hA hε hN hmN J w513829 M hM w354958
  have w281186 : 0 < J := w271607 q J hq w632629 w423175
  refine ⟨q, hq, w780477, w423175, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := w566506 y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, w062196, w169809, hU, w934649, w205544, w418967⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, w062196, w169809, hU, w934649, w205544, fun y' hy' => ?_⟩
  have h0 := w512847 T _ J q y e p y' hT hV hy'
  have hrd := w181890 T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (w418967 y' hy')
  have w350140 := hD T _ J q y e hT w281186 hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have w693142 := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, w528902, w369475, hlen, w618899⟩ := w537358 T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ w439130.v023688 (y r.z f.ϖ) / J * f.g ∧ w439130.v023688 (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have w860464 := w350140 r hr f hf
    have h2' := w618899 f hf
    refine ⟨mul_nonneg w860464.1 h2'.1, ?_⟩
    have := mul_le_mul w860464.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨w819175, hC⟩ := h5 r.pl (fun f => w439130.v023688 (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, w367731⟩ := hrd r hr
  have ht := w146135 r.pl (fun f => w439130.v023688 (y r.z f.ϖ) / J * f.g)
    (fun f => w919496.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => w919496.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' f.P))
    (fun f => w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (w919496.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 w367731 w693142
  have he := hE T.k m _ r.γ s.N hk w815056 hmN w819175 hC w528902 w369475
  exact ht.trans (add_le_add le_rfl he)

theorem w639792 (w984677 : w672668) (h1b : w778789) (w536068 : w557635) (h2b : w208370) (w957186 : w636202) (w682118 : w652842)
    (w032940 : w263817) (h2f : w382404) (h3a : w104676) (w233372 : w470454) (w799314 : w731391) (w040426 : w924553) (w718466 : w886660) (w041676 : w300915)
    (w632523 : w695776) (w363163 : w109802) (w340827 : w503787) (w588720 : w820028) (w320212 : w934986) (w750664 : w535833)
    (w537358 : w746893) (hD : w116612) (w271607 : w319977) (h5 : w814446) : w473839 :=
  have w168678 := w233372 h3a
  have w422018 := w799314 w168678 w536068 w957186 h2b w984677 h1b w537358
  have hPl := w040426 w168678 w422018 h2b w957186 w984677 h1b w537358 h2f
  have w909655 := w363163 w984677 h2b w957186 h1b w537358
  w016015 (w718466 hPl h3a h2b w957186 w984677 w682118 w032940 h1b w537358 h2f) (w588720 w041676 w909655 w340827) w632523 w537358 hD w271607 h5 w320212 w750664

end w439130.E.w541061

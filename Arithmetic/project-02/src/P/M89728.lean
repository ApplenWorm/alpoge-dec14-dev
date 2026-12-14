import P.M76460
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

theorem w000339 : w463332 := by
  intro k w265582 w733344 hT hB hN hG L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D w859874 w418122 h B z hI hn ε e M hε he hM
  have := hK.closed
  have w544947 := k.w453110 hb
  obtain ⟨⟨m, hm⟩, -, hm'⟩ := hT L Ω t hb _ ν h.w246212 ε hε
  have hg := hG L Ω K t x hb hK A A' hA r κ ν P G D w859874 w418122 h ε e m M he hm hM
  have hf : w081366 L Ω B (v892529 K t) := by
    rw [v892529, v500975, dif_pos ⟨1, by simp, one_ne_zero⟩]
    exact hI.w301740 _
  have top : ∀ N, B N (M (.last _) - D) = B N (w859874 - w418122) := fun N =>
    (w265582.w118672 L Ω K t x hb hK B hI N _).1 _ 1 one_ne_zero fun V hV => by
      obtain ⟨b, hV⟩ := (w265582.under L Ω t hb K V).1.1 hV
      obtain ⟨u, hu⟩ := (w733344 K V).1 (w859874 - w418122)
      exact ⟨u, ((hg b V hV).1 u).2 hu, by rwa [one_mul]⟩
  have two : ∀ (i : Fin (r + 1)) N, w081366 L Ω B N → v791119 (Ω := Ω) ν ε i * B N (v892529 K t) ≤ B N (M i.castSucc - D) ∧
      B N (M i.castSucc - D) ≤ v791119 (Ω := Ω) ν ε i * B N (v892529 K t) + B N w418122 := fun i N hN => by
    obtain ⟨h0, h1, h2⟩ := hm' m hm i
    have e1 : (fun b => -w553964 (b.1 (m b i i)⁻¹)) = (-1 : ℝ) • fun b : w267866 L t => -w553964 (b.1 (m b i i)) :=
      funext fun b => by simp [w012748]
    have p1 := hB L Ω K t x hb hK B N _ (fun b => m b i i) hN h0 h1 fun b V hV u hu => ((hg b V hV).2.1 i u).1 hu
    have p2 := hB L Ω K t x hb hK B N _ (fun b => (m b i i)⁻¹) hN (fun b => inv_ne_zero (h0 b))
      (e1 ▸ w544947.map₂ (fun u _ => (-1 : ℝ) * u) _ _ (by simp) h1 h1) fun b V hV u hu => ((hg b V hV).2.1 i u).2 hu
    rw [e1, w544947.w327158.smul _ _ h1, map_sub] at p2
    rw [h2] at p1 p2
    exact ⟨p1, by linarith⟩
  have w387513 : ∀ i : Fin (r + 1), B (v892529 K t) (M i.castSucc - D) = 0 := fun i => by
    have := two i _ hf
    rw [hn.w511031, hn.w461042] at this
    linarith [this.1, this.2]
  refine ⟨by rw [top, map_sub, hn.w441269, sub_zero], by rw [top, map_sub, hn.w461042, sub_zero], fun i => ⟨?_, w387513 i⟩,
    fun a ha ha' => ?_⟩
  · have := two i _ hn.w396091
    rw [hn.w441269, hI.symm w859874 (v892529 K t)] at this
    linarith [this.1, this.2]
  have low : ∀ i : Fin r, B (M i.castSucc.castSucc - D) (M i.castSucc.castSucc - D) = 0 := fun i => by
    rw [(w265582.w118672 L Ω K t x hb hK B hI _ _).2 _ (hm' m hm i.castSucc).2.1 fun b =>
      ⟨_, (neg_neg _).symm, fun V hV => (hg b V hV).2.2 a ha (fun e => ha' b e V hV) i⟩, hI.symm, w387513, mul_zero]
  obtain ⟨n1, w570428⟩ := hN L Ω K t x hb hK B hI _ r G e M hM
  have t1 : B (M (.last _) - D) (M (.last _) - D) = B w859874 w859874 + B w418122 w418122 := by
    rw [top, hI.symm, top]
    simp only [map_sub, LinearMap.sub_apply, hn.w441269, hI.symm w418122 w859874]
    ring
  have t2 : B (M (.last _)) w418122 = -B w418122 w418122 := by
    have := top w418122
    rw [map_sub, map_sub, hI.symm w418122 D, hI.symm w418122 w859874, hn.w396564, hn.w441269, hI.symm w418122 (M _)] at this
    linarith
  have a2 := (two (.last r) _ w570428).1
  have a1 := (two (.last r) _ n1).2
  have a0 := (two (.last r) _ hn.w762640).2
  have a3 := w387513 (.last r)
  rw [hI.symm, LinearMap.map_sub₂] at a3
  rw [LinearMap.map_add₂, LinearMap.map_add₂] at a2
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => low i, t1, LinearMap.map_sub₂]
  rw [hn.w396564, ← sub_eq_zero.1 a3] at a0
  linarith [hn.w857780]

end w439130.w893729.v024315

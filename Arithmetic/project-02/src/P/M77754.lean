import P.M22239
import P.M43717
import P.M69985
import P.M82756
import P.M33521
import P.M71059
import P.M68899

noncomputable section

namespace w439130.w893729.v999155.w386538

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w867436 (hN : w427034) (g : ℕ) :
    ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℕ, w670288 g n₀ n₁ A := by
  obtain ⟨n₀, n₁, h0, h1, h2, A, hA⟩ := hN g
  refine ⟨n₀, n₁, h0, h1, h2, ⌈A⌉₊, ?_⟩
  intro L Ω F _ _ _ _ _ _ t ht X β hg2 s b hb hg r J κ u ξ G q δ θ hδ hθ hξ hc hc' ε hε
  obtain ⟨S, M, P, w, h3, w977972, h4⟩ := hA L Ω F t ht X β hg2 s b hb hg r κ.ν κ.m u ξ G q κ.α δ θ κ.w458584 κ.v654092
    κ.w078998 κ.w228776 hδ hθ hξ hc hc' ε hε
  refine ⟨S, M, P, w, h3, w977972, h4.trans ?_⟩
  rw [v190655.z]
  have : A * δ ≤ (⌈A⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil A) hδ
  linarith

theorem v258391 (hN : w427034) (hL : v752461) (hS : w748991) (hF : v419745) : w132768 := by
  intro g n hg
  obtain ⟨n₀, n₁, h0, h1, h2, A', hA'⟩ := w867436 hN g
  obtain ⟨N, A₀, hA₀, hSt⟩ := hS g n n₀ n₁ hg h0 h1
  have w674138 := fun (J m s n' : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (ε : ℝ) (hm : 2 ≤ m) (hε : 0 < ε) =>
    hF g n n₀ n₁ A' N ((N + 1) ^ 2) J m s n' A₀ ε p hA₀ hA' hm hε
  refine ⟨n₀, n₁, N, A₀, h0, h1, h2,
    fun J m s n' p ε => if h : 2 ≤ m ∧ 0 < ε then Classical.choose (w674138 J m s n' p ε h.1 h.2) else 0, ?_⟩
  intro F K _ _ _ _ _ _ C w333139
  obtain ⟨L, X, s, b, e, hX, w898539⟩ := hSt F K C w333139
  have w365556 : w514595 X s 1 ((N + 1) ^ 2) := (w576804 hX.card 1).2 _ le_rfl
  obtain ⟨f, hf⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch w365556).1 w333139 hg
  obtain ⟨Z, V, hV⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch w365556).2 f hf
  refine ⟨X, s, b, e, V, w898539, ⟨f, Z, hf.1, hf.2, fun E _ _ _ T w512847 => (hV.2 E T w512847).2.ge⟩, ?_⟩
  intro J m hm r n' p u hu ε hε
  have key := Classical.choose_spec (w674138 J m s n' p ε hm hε) F K C L X b e r u f Z V hX le_rfl hV w898539.height hu
  beta_reduce
  rw [dif_pos ⟨hm, hε⟩]
  exact key

theorem done (k : w032377) (n : w845019) (v : Val.v602443) (p : v010040.w110534) (t : v425721.v602443) (s : v234420.v602443)
    (l : w350093) (f : w273711) : w132768 :=
  have re := w678756 k.w482450 v.w308158
  have w613781 := w596270 k.w482450 v.w762185 re (w135442 k.w482450 v re) (w695315 k.w482450 v v.w801561 (w045527 v.poly) re)
  have en := w331569 k.w482450 v.w308158
  have no := w779101 t.w581994 w613781
  have ce := w495957 l.1 t w613781 (w323087 k.w482450 t re)
  have w456816 := w114963 k.w482450 re
  have w130284 := w008882 t (w287711 t)
  have ta := w632877 t.w581994
  have w592866 := w862626 v.w762185 p
  have w991681 := w346445 k.w482450 v.w308158 t.w581994
  have w097175 := w575336 t.w581994 (w793744 k.w482450 v.w308158 re) (w714954 k.w482450 v v.w801561 re)
  have w807418 := w886986 s
  v258391 l.2.2.2 (w844262 t s en w130284 w991681)
    (w629875 p t s (w623008 s (w846045 k.w482450 k.w702554) w097175) w807418 (w856862 s w097175 w807418) (w423025 t s w613781 en w130284 w807418))
    (finish p s ta (w301201 s) (v668078 k.w246212 t s w592866 (w350234 t (w287711 t) w130284) ta
      (w281695 k n l.1 l.2.2.1 f ce w456816 ta (w840084 k.w482450) (w501935 k.w246212 l.2.1 t w613781)) (w301201 s)) (w289224 p w592866)
      (v645221 t.w581994 w613781 no ce w456816 w592866 w991681) (w994697 k.w482450 s w097175) (w082514 s en no) (w631961 l.1 s w613781 en no))

end w439130.w893729.v999155.w386538

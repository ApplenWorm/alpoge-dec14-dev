import P.M15994
import P.M06809
import P.M01129
import P.M92130
import P.M91928
import P.M05481

noncomputable section
namespace w439130.w611278.Dual
open w217432 v790910 w242173.K w123946 w892023 w357067 w357067.w664428 NumberField Module Height w814108 w595962

namespace w423378

theorem w938841 {G ε h D x w c c' d : ℝ} (hd : 1 ≤ d) (hG : 0 ≤ G) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hw : 0 ≤ w) (hc : 0 ≤ c) (hcc : c ≤ c') (h₁ : 2 * h ≤ (G + ε) * D + c) (h₂ : D / d ≤ x + w) :
    2 * h / d ≤ (G + ε) * x + ((G + 1) * w + c') := by
  have e₁ : 2 * h / d ≤ (G + ε) * (D / d) + c / d := by
    rw [mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right h₁ (by linarith)
  have e₂ : (G + ε) * (D / d) ≤ (G + ε) * (x + w) := mul_le_mul_of_nonneg_left h₂ (by linarith)
  have e₃ : c / d ≤ c := div_le_self hc hd
  have e₄ : (G + ε) * w ≤ (G + 1) * w := mul_le_mul_of_nonneg_right (by linarith) hw
  rw [mul_add] at e₂
  linarith

theorem w366790 {g R : ℕ} {W : Matrix (Fin g) (Fin g) ℂ} {H H' : ℝ} (h : w202907 W R H) (le : H ≤ H') :
    w202907 W R H' := fun L _ _ i y hy => (h L i y hy).trans le

end w423378

open w423378 in
theorem w633419 : w423378 := by
  intro w246785 w265442 hAlg w583871 w419093 w692656 M₁ R C hC hθ hR n K _ A
  let B : w807688.w589644 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
  let e : w340002 →+* ℂ := (IsAlgClosed.lift : w340002 →ₐ[ℚ] ℂ).toRingHom
  letI := e.toAlgebra
  obtain ⟨ε, hε⟩ := w357067.K.w286251 e
  obtain ⟨M, _, X, π, w774495⟩ := w043553 (g := A.dim) (w321856 B) hε rfl
  obtain ⟨W, φ, l, z, lift, w381272⟩ := w265442 K M (w321856 B) e ε A.dim X π w774495
  obtain ⟨m, u, m0, w317477, ker⟩ := w583871 K M A ε A.dim X π w774495
  obtain ⟨c, θ, w457948, -⟩ := z.v008408
  obtain ⟨T, hT⟩ := w419093 A.dim l X.Ω W π.ker φ u.ker X.w457948.sg z.sg z.iso z.w069986 w381272
    (fun w hw => w317477.low w hw) ker
  have w536139 : w208862 W := hAlg _ W c ε θ w457948
  refine ⟨e.toAlgebra, X.Ω, m, u, W, T, m0, hAlg _ X.Ω X.c ε X.θ X.w457948, w536139, w317477, hT, fun S good => ?_⟩
  obtain ⟨w669257, w376869, w157548⟩ := hR A.dim n
  have w814792 : w807688.dim B = A.dim := rfl
  obtain ⟨L, _, y, rfl, deg, le, w420516⟩ := w391618 (A := B)
    (n := A.dim + R A.dim n + finrank ℚ K) (S := S) (Nat.le_add_left _ _) (by omega) w669257.ne' (by omega) w376869
    (fun w hw γ ⟨F, h⟩ k Q nd => good w hw (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2)
      ⟨F.p, F.prime, F.e, F.above, fun z q => (congrArg (‖F.e <| γ.1 z - ·‖) (pow_one z)).ge.trans_lt (h z q)⟩ k Q
        fun c => nd ((Int.cast_natCast (R := 𝓞 K) k).symm ▸ c :)) z (by omega) one_ne_zero (by omega)
    fun γ a b => lift γ ⟨b, a⟩
  obtain ⟨v, w573381, -⟩ := y.w191294 w669257.ne'
  have h₁ := (hθ (8 * A.dim) n).2 (R A.dim n) w669257 w157548 y.Ω y.w499241 _ y.i v w573381
  have h₂ := w067556 K L _ S le deg w420516
  have w713276 : w667951 (R A.dim n) y.Ω ≠ 0 := fun h0 =>
    (w246785 (8 * A.dim) (R A.dim n) w669257 y.Ω (even_iff_two_dvd.2 (dvd_trans (by norm_num) w376869)) w536139).1 0 h0
  refine w366790 (w692656 _ _ y.Ω _ y.i v w713276 w573381) ?_
  have hd : (1 : ℝ) ≤ finrank ℚ L := Nat.one_le_cast.2 finrank_pos
  have w906346 := hC (show 8 * A.dim + n + R A.dim n + finrank ℚ L ≤
    8 * A.dim + n + R A.dim n + w032286 (A.dim + R A.dim n + finrank ℚ K) by omega)
  have e₈ : ((8 * A.dim : ℕ) : ℝ) / 2 = 4 * A.dim := by push_cast; ring
  simp only [e₈] at h₁
  have key := w938841 hd (by positivity) (by positivity)
    (div_le_self zero_le_one (le_add_of_nonneg_left n.cast_nonneg)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_le.2 w906346) h₁ h₂
  exact key.trans_eq (by simp only [w071934]; push_cast; ring)

end w439130.w611278.Dual

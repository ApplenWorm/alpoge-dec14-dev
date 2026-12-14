import P.M38861
import P.M52104
import P.M44175
import P.M55147
import P.M99363
import P.M67642
import P.M29601
import P.M88021

noncomputable section
namespace w403962.w897473
open Polynomial w357961.w560388.w846893
open w357961.w080701 (w702044)

private theorem w579604 {p : ℕ} {K : Type} [CommRing K] {ω : Fin 5 → ℝ} {x y : ℝ} (h : x ≤ y) :
    w271546 p w501759 K ω x ≤ w271546 p w501759 K ω y :=
  MvPolynomial.restrictSupport_mono K fun _ hu => le_trans hu h

private theorem w916248 {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * w127343 a N * (a * N * (N - 1)) + 3 * w687239 a N + 2 +
        (w127343 a N * (a * N * (N - 1)) + w687239 a N) ≤
      w427858 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [w427858, w687239, w127343, Nat.add_sub_cancel]
  have h1 : a * (M + 1) ^ 2 ≤ a ^ 2 * (M + 1) ^ 4 := by
    calc a * (M + 1) ^ 2 ≤ (a * (M + 1) ^ 2) * (a * (M + 1) ^ 2) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = a ^ 2 * (M + 1) ^ 4 := by ring
  nlinarith [Nat.mul_le_mul_left a (show M ≤ (M + 1) ^ 2 by nlinarith)]

private theorem w408644 {K : Type} [CommRing K]
    (f : MvPolynomial (Fin 2) K) :
    w236479 K (v545052 K (MvPolynomial.rename ![(0 : Fin 3), 2] f)) =
      MvPolynomial.aeval
        ![MvPolynomial.X (w076321 0 0), MvPolynomial.X (w076321 2 0)] f := by
  have h : (w236479 K).comp ((v545052 K).comp (MvPolynomial.rename ![(0 : Fin 3), 2])) =
      MvPolynomial.aeval
        ![MvPolynomial.X (w076321 0 0), MvPolynomial.X (w076321 2 0)] := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [w236479, v545052, w223656]
  exact DFunLike.congr_fun h f

theorem w400933 (h : w840739) : w331805 := by
  intro a N p _ hp G m0 ζ α β lam hG hD w254759 hΔ hx hm hrel
  have ha : 1 ≤ a := hD.one_le
  have hN : 2 ≤ N := hD.two_le
  have h12 : 12 * a * N ^ 2 < p := by
    refine lt_of_le_of_lt ?_ hp
    simp only [w427858, w687239, w127343]
    nlinarith [Nat.zero_le (a * N ^ 2 * (a * N)), Nat.zero_le (a * (N - 1)),
      Nat.zero_le (a ^ 2 * N ^ 4)]
  set w265480 := G.map (MvPolynomial.map (w186276 (p := p) (K := w702044 p)))
  set Δ := w439130.D.v163401 w265480 (derivative w265480)
  set ξ := w489540 ζ
  have hw := w023940 hG
  obtain ⟨C0, w819175, hc0, hc1, w385885⟩ := w904364 (p := p) (K := w702044 p) hw
  have hL : w789119 p (w702044 p) a N G C0 := ⟨hG, ⟨α, β, lam, hD⟩, w254759, w819175, hc1, w385885⟩
  obtain ⟨b, hA⟩ := w145450 hL
  have w594103 : Δ.IsHomogeneous (a * N * (N - 1)) := by
    have := w594378 hD.w981559
      (w736480 hD.w981559)
      (fun _ hi => w916418 hD.w981559 hi)
    rwa [show N * (a * (N - 1)) = a * N * (N - 1) by ring] at this
  have hW : w922048 p (w702044 p) G 0 = v545052 (w702044 p) (w324745 w265480) := by
    rw [w922048, hc0, w160218]
  have w547309 : MvPolynomial.eval ξ (v545052 (w702044 p) (w324745 w265480)) = 0 := by
    rw [← hW]; exact w476158 G m0 ζ (hrel 0) 0 (by norm_num)
  have w537358 := w476158 G m0 ζ (hrel 0) 1 (by norm_num)
  have hx' : ξ (0, 0) ≠ 0 := hx
  have w870431 : MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] Δ ≠ 0 := hΔ
  obtain ⟨w812317, w731111, w474007, w663607, w167635⟩ := w623083 hL hw hA w594103 ξ
  obtain ⟨hat, w107109, hg⟩ := w167635 w547309 hx' w870431
  obtain ⟨q, qs, w020806, R, R', w188411, w898539, w713276⟩ := w706829 hA h12 hat w107109
    (t1 := MvPolynomial.eval ξ (w916587 p) / ξ (0, 0) ^ (2 * p))
  have w561511 : w532386 p a N 0 R R' :=
    ⟨w898539.1.mono (by omega), w898539.2.mono (by omega)⟩
  obtain ⟨q', w939531, w558500, w780418, hq', w270102, w785429⟩ := w577986 hA h12 w188411 w561511
  obtain ⟨w261472, w996371, w526729⟩ :=
    h p (w702044 p) a N G C0 b hL h12 hA q' w939531 w558500 R R' w780418 w898539 hq' w270102 w785429
  have w759951 := w526729 ξ w547309 w537358 hx' w870431 w713276
  have hg0 : w388448 p (w702044 p) (v545052 (w702044 p) (w324745 w265480)) ≠ 0 := by
    intro h0; apply hg; rw [h0, map_zero]
  obtain ⟨P, A, w465394, w926895, w627885, w974956, w788995, w088162, w131902, w874870⟩ :=
    w989474 ha (by omega) hg0 w812317 w731111 w474007 w663607 w261472 w594103 w996371
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have w686147 := w827940 ha w627885
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ hp0.ne'] at w686147
  have w473490 : ∀ (e : ℕ) (E : w292256 (w702044 p)), E.IsWeightedHomogeneous (w804696 a p) e →
      e ≤ p * (w127343 a N * (a * N * (N - 1)) + w687239 a N) →
      w236479 (w702044 p) E ∈ w271546 p w501759 (w702044 p) 1
        ((w127343 a N * (a * N * (N - 1)) + w687239 a N : ℕ) : ℝ) := by
    intro e E hE he
    refine w579604 ?_ (w827940 ha hE).2
    rw [div_le_iff₀ hp0, mul_comm]
    exact_mod_cast he
  have heq := congrArg (w236479 (w702044 p)) w788995
  simp only [map_mul, map_pow, map_add] at heq
  rw [w408644, ← hW, w571661 G m0,
    w571661 G m0, pow_mul (w236479 (w702044 p) (MvPolynomial.X (0, 0))),
    ← w514689] at heq
  have w875704 := w253607 hm (w134656 G m0) w594103 w254759
    w686147.2 (w473490 _ A w088162 (Nat.sub_le _ _)) (w473490 _ w465394 w131902 (Nat.sub_le _ _))
    (w473490 _ w926895 w874870 (Nat.sub_le _ _)) heq (k := w427858 a N)
    (by unfold w427858; omega) (w916248 ha hN)
  refine ⟨w236479 (w702044 p) P, w579604 ?_ w686147.2, w686147.1, w875704, ?_⟩
  · exact_mod_cast (by unfold w427858; omega : w687239 a N ≤ _)
  · rw [w088649, w974956 _ w547309]
    exact mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ w759951)

end w403962.w897473

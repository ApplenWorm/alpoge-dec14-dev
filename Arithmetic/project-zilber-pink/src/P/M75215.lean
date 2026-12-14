import P.M68534
import P.M50342

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w248003.w529457
open Matrix NumberField Module L w608183.w123324 B Filter Topology
open w692049 (w793557 w277309 w962158 v080436 v155653)
open E (w870640 w767836 v734540 w202300 w415104 w370804)
open w209888 hiding v921748 v893965 w565168
open w209888.R (w445133 w671160 w405602 w121806 w210872 w190160 w451526 w342161 w768982 w420481)
open w608183 (Val w779333 v921748 w972854)
open w581521.LT (w512442 w953561 w894268)
open w926680 (w871141)
open scoped IntermediateField
theorem w348483 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {S : w911996} (w378702 : w621504) (mk : w109693) (w322294 : w608183.w210422) (w938558 : w172155.N.w920300 S) {mm : ℕ} {D U₀ D' w804857} (w187845 : ∃ c ≤ w608293, w399838.w693945.w300103 S D c)
    (mf' : ∃ c ≤ w608293, w399838.w693945.w300103 S D' c) (w075365 : ∃ c ≤ w608293, w399838.w693945.w394579 S D D' c) (w728621 : ∃ N ≤ w608293, ∃ ζ, w399838.w123946 w608293 ζ ∧ ∃ c ≤ w608293, w399838.w693945.w288116 S D U₀ c N ζ)
    (w320075 : ∃ N ≤ w608293, ∃ ζ, w399838.w123946 w608293 ζ ∧ ∃ c ≤ w608293, w399838.w693945.w288116 S D' w804857 c N ζ) {f n₀ : ℕ} (_ : n₀ ≤ w608293)
    (w783540 : ∃ c ≤ w608293, w399838.w693945.w001724 S D U₀ mm c n₀) (w566004 : ∃ c ≤ w608293, w399838.w693945.w000926 S D mm f c) (out : w399838.w693945.w645843 S D D' mm 1) : ∃ c ≤ w399838.A 70 w608293, w399838.w693945.w099383 S D D' U₀ w804857 f c := by
  obtain ⟨a, _, n0, w265582⟩ := w783540
  obtain ⟨N₀, w314287, w269440, c, _, h⟩ := w002553 w774495 w378702 mk w322294 w187845 mf' w075365 w728621 w320075 (a := 1 * a + (1 + 1 + 1) + 1) (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495) ‹_› n0
  obtain ⟨_, st⟩ := w938558 D
  obtain ⟨b, _, w685942⟩ := w566004
  obtain ⟨o, _, w163234⟩ : ∃ o ≤ w608293, w399838.w693945.w645843 S D D' mm o := ⟨1, le_trans (by decide) w774495, out⟩
  obtain ⟨g, hg⟩ : ∃ g, g = c + (1 + c + 1) * a + 1 := ⟨_, rfl⟩
  have : g ≤ w399838.A 46 w608293 := hg.trans_le (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  obtain ⟨e₀, _, de⟩ := w399838.w693945.v687841 (i := 60) (E.w227313 (w399838.w693945.w641148 (j := 51) w774495) (c := (1 + (g + 1) + 1) * b) (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495))
  constructor
  constructor
  swap
  intro y hy y' hy' k η U U' t B β e e' ψ i q i' q' gp ex _ w731930 lo F _ r w461042 w575353
  obtain ⟨r₁, k₁, r1, w059037, f1, w331580, u, pl⟩ := w265582 y hy k η U t B i q gp
  obtain ⟨k', R, R', l, j, w706241⟩ := h y hy y' hy' k η k₁ r₁ i q i' q' f1 u
  have w512593 := q.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have w858269 : (0 : ℝ) ≤ B := B.cast_nonneg
  have l1 := Real.log_natCast_nonneg r
  have w079641 : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  generalize hY : finrank ℚ k + η + B + 2 + Real.log |(discr F : ℝ)| + Real.log r = Y
  have w916073 : 2 ≤ Y := by linarith
  have w411932 : ∀ N, ∀ τ ∈ K R N₀ ⊓ K R' N₀, w172155.N.w263970 R U t e F N τ → ∃ (p : ℕ) (v : w793557 p) (d E : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, ∃ x w 𝔱 δ₀,
      v.σ = σ ∧ ¬ p ∣ r ∧ w236305 mm (S.C D) y U t v E x w 𝔱 δ₀ ∧ w890150 D.L e (w368920 e 𝔱) F ∧ R'.w759782 σ p d ∧
        (p + (E + d) : ℝ) ≤ (Y + N) ^ g := fun N τ m cl => by
    have n : (0 : ℝ) ≤ N := N.cast_nonneg
    have Z : 2 ≤ Y + N := by linarith
    have X : finrank ℚ k + η + B + 2 ≤ (Y + N) ^ 1 := v527400 (by linarith)
    obtain ⟨p, v, d, d', σ, G, cp, e, w951349, cn, n1, w570428, bp⟩ := w706241 N (r₁ * (r * N)) (Y + N) τ m cl.1 (mul_pos r1 (mul_pos w575353 cl.1))
      (dvd_mul_right _ _) (by linarith) ((le_trans (by exact_mod_cast w331580) (w380233 Z (w693794 Z a) (v527400 (a := finrank ℚ k) (by linarith)))).trans
        (pow_le_pow_right₀ (one_le_two.trans Z) (by omega))) (by linarith) (w070838 Z r1 (mul_pos w575353 cl.1) (w059037.trans (w541109 X a))
          (w070838 Z w575353 cl.1 (v527400 (by linarith)) (v527400 ((Real.log_le_self n).trans (by linarith)))))
    obtain ⟨E, x, w, 𝔱, δ₀, w794211, w208379⟩ := pl k' R p v σ d l cp e (mt (·.mul_right _) w951349) (w755441 w269440 G.1) n1
    have : (0 : ℝ) ≤ d := d.cast_nonneg
    exact ⟨p, v, d', E, σ, G, x, w, 𝔱, δ₀, e, fun a => w951349 ((a.mul_right _).mul_left _), w794211,
      cl.2 p v σ E x w 𝔱 δ₀ e (fun a => w951349 ((a.mul_left _).mul_left _)) cn w794211.w570199, w570428, le_trans (by linarith)
        (hg ▸ w407332 Z bp (w208379.trans (w541109 (w407332 Z X ((le_add_of_nonneg_right (by positivity)).trans bp)) a)))⟩
  obtain ⟨N, ⟨τ, m, cl⟩, bN⟩ := de (fun N => ∃ τ ∈ K R N₀ ⊓ K R' N₀, w172155.N.w263970 R U t e F N τ) Y w916073 (st k' y R U t B j gp e F _ w731930.fac.1
    inferInstance (Subgroup.index_inf_ne_zero (w957964 R w314287).1 (w957964 R' w314287).1)) fun N ⟨τ, m, cl⟩ => by
    obtain ⟨p, v, d, E, σ, G, x, w, 𝔱, δ₀, ev, -, w794211, w338389, -, bp⟩ := w411932 N τ m cl
    obtain ⟨N', w995636, bN⟩ := w685942 k' y R U t B j gp e F p v σ E x w 𝔱 δ₀ w731930.fac.1 w461042 ev w794211 w338389
    have n : (1 : ℝ) ≤ N := by exact_mod_cast cl.1
    have w166225 := Real.log_natCast_nonneg N
    have w285968 := Nat.cast_add (R := ℝ) p E ▸ Real.log_natCast_nonneg (p + E)
    have Z : 2 ≤ Y + Real.log N := by linarith
    have p0 := v.hp.1.pos
    have w924829 : Real.log (Y + N) ≤ Y + Real.log N := (Real.log_le_log (by linarith) (by nlinarith : _ ≤ (Y + 1) * N)).trans (by
      rw [Real.log_mul (by linarith) (by linarith)]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Y + 1)])
    have w568345 := (Real.log_le_log (by positivity) ((add_le_add_right (le_add_of_nonneg_right d.cast_nonneg) _).trans bp)).trans_eq (Real.log_pow _ _)
    exact ⟨N', ⟨σ, G, w995636⟩, bN.trans (w541109 (le_trans (by linarith) (w407332 Z (v527400 le_rfl)
      (w568345.trans (w380233 Z (w693794 Z g) (v527400 w924829) (Real.log_nonneg (by linarith)))))) b)⟩
  obtain ⟨p, v, d, E, σ, -, x, w, 𝔱, δ₀, ev, w951349, w794211, w338389, w570428, bp⟩ := w411932 N τ m cl
  have := i.2.1
  have := w086941 k
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ((w378702 k).1.trans_ne finrank_pos.ne') σ.1
  replace bp := bp.trans (w541109 (w407332 w916073 (v527400 le_rfl) bN) g)
  refine ⟨p, v, (E + d) ^ o, minpoly ℚ δ₀, w951349, ?_, w163234 k' y R U t B j gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ₀ ex w731930 ev w794211 w338389 w570428 m0
    fun l _ z => ?_⟩
  · push_cast
    exact w407332 w916073 ((le_add_of_nonneg_right (by positivity)).trans bp) (w541109 ((le_add_of_nonneg_left p.cast_nonneg).trans bp) o)
  obtain ⟨⟨γ, a⟩, γ', a'⟩ := And.intro (R.ex (σ ^ (m * z))) (R'.ex (σ ^ (m * z)))
  rw [← map_pow, ← map_pow]
  exact w338493 (v104270 R a) (v104270 R' a') (lo _ γ γ' (w183225.1 (by rw [pow_mul]; exact pow_mem hm z)) a a')
  exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
end w581521.w248003.w529457

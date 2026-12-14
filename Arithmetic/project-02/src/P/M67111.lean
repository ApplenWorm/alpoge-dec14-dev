import P.M84505
import P.M25540

namespace w439130.v240138.w692647
open w563048.V NumberField Module Height w285463 w285463.v861911 w478512 w507472 WithZero w705092
namespace w376762
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [w523590 K L]

theorem const (x : v921748 K L) {w : L} (h : ∀ P : v921748 K L, P.1 w ≤ 1) : w = algebraMap K L (x.ev w) := by
  classical
  have : w - algebraMap K L (x.ev w) ∈ w169090 (-v749107 x) := w459524.2 fun P => by
    by_cases e : P = x
    · subst e
      simpa using w000077 (n := 0) (P.w350113 (h P))
    · simpa [Finsupp.single_apply, e, Ne.symm e] using P.1.map_sub_le (h P) (w425345 P _)
  rwa [w947708 (by simp), Submodule.mem_bot, sub_eq_zero] at this

omit [IsAlgClosed K] [w523590 K L] in
theorem v187697 {x P : v921748 K L} {t : L} (h : t ∈ w169090 (v749107 x)) (e : P ≠ x) : P.1 t ≤ 1 := by
  classical
  simpa [Finsupp.single_apply, e, Ne.symm e] using w459524.1 h P

omit [IsAlgClosed K] [w523590 K L] in
theorem w046667 (P : v921748 K L) (a : K) : P.ev (algebraMap K L a) = a := P.w362701 (by simp)

theorem v449027 {x : v921748 K L} {t z u : L} (ht : t ∈ w169090 (v749107 x)) (w163234 : x.v121985 t = -1) (hz : z ∈ w169090 (v749107 x))
    (ou : x.v121985 u = 1) (e : x.ev (z * u) = 1) : x.ev (t⁻¹ / u) ≠ 0 ∧
      ∃ c, ∀ P ≠ x, P.ev z = x.ev (t⁻¹ / u) * P.ev t + c := by
  have t0 : t ≠ 0 := fun h => by simp [h, v921748.v121985] at w163234
  have u0 : u ≠ 0 := fun h => by simp [h, v921748.v121985] at ou
  have w326395 := x.w719894 t0
  have w654060 := x.w719894 u0
  rw [w163234, neg_neg] at w326395
  rw [ou] at w654060
  have w569478 : x.1 z ≤ exp 1 := by simpa using w459524.1 hz x
  have w753228 : x.1 (t * u) = 1 := by rw [map_mul, w326395, w654060, ← exp_add]; simp
  have w872534 : x.1 (z * u) ≤ 1 := le_of_le_of_eq (by rw [map_mul, map_mul, w326395]; gcongr) w753228
  have inv : t⁻¹ / u = (t * u)⁻¹ := by rw [mul_inv, div_eq_mul_inv]
  have one : x.ev (t⁻¹ / u) * x.ev (t * u) = 1 := by
    rw [← x.w254328 (by rw [inv, map_inv₀, w753228, inv_one]) w753228.le, inv, inv_mul_cancel₀ (mul_ne_zero t0 u0),
      ← map_one (algebraMap K L), w046667]
  generalize x.ev (t⁻¹ / u) = μ at one ⊢
  have reg : ∀ (P : v921748 K L) a f, P.1 f ≤ 1 → P.1 (algebraMap K L a * f) ≤ 1 := fun P a f h =>
    (map_mul P.1 _ _).trans_le (mul_le_one' (w425345 P a) h)
  have all : ∀ P : v921748 K L, P.1 (z + algebraMap K L (-μ) * t) ≤ 1 := fun P => by
    by_cases p : P = x
    · subst p
      have : P.1 (z * u + algebraMap K L (-μ) * (t * u)) < 1 := by
        rw [← P.w406644 (P.1.map_add_le w872534 (reg _ _ _ w753228.le)), P.w265443 w872534 (reg _ _ _ w753228.le),
          P.w254328 (w425345 _ _) w753228.le, w046667, e, neg_mul, one, add_neg_cancel]
      rw [← mul_assoc, ← add_mul, map_mul, w654060, exp_neg, mul_inv_lt_iff₀ exp_pos, one_mul] at this
      simpa using w000077 this
    · exact P.1.map_add_le (v187697 hz p) (reg _ _ _ (v187697 ht p))
  refine ⟨left_ne_zero_of_mul_eq_one one, x.ev (z + algebraMap K L (-μ) * t), fun P p => ?_⟩
  have := congrArg P.ev (const x all)
  rw [w046667, P.w265443 (v187697 hz p) (reg _ _ _ (v187697 ht p)), P.w254328 (w425345 _ _) (v187697 ht p), w046667] at this
  rw [← this]
  ring

theorem v029875 {m : ℕ} {x : v921748 K L} {y : Fin m → v921748 K L} {t : L} {Δ : v930162 K L} {b : Set K} (ht : t ∈ w169090 (v749107 x))
    (w163234 : x.v121985 t = -1) (ap : w355524 x y) (G : Δ.w767388 0 x) (w : Δ.v804745 0 x y b) : x.ev (t⁻¹ / Δ.u) ≠ 0 ∧
      ∀ j j', ∃ p ∈ b, ∃ q ∈ b, x.ev (t⁻¹ / Δ.u) * ((y j).ev t - (y j').ev t) = p - q := by
  obtain ⟨hz, -, e⟩ := G.pole 1 (by simp)
  rw [one_smul] at hz
  rw [pow_one] at e
  obtain ⟨n, c, hc⟩ := v449027 ht w163234 hz G.ord e
  refine ⟨n, fun j j' => ⟨_, w.2.2 1 (by simp) j, _, w.2.2 1 (by simp) j', ?_⟩⟩
  rw [hc _ fun h => ap.1 ⟨j, h⟩, hc _ fun h => ap.1 ⟨j', h⟩]
  ring

end w376762

theorem w495400 (_h : w742298) : w692647.w850933 := by
  intro N hN
  refine ⟨2 * Real.log (2 * N : ℕ), ?_⟩
  intro K L _ _ _ _ _ _ F _ _ _ _ m n x y t T h α ht w163234 ap ⟨i₀, i₁, ne⟩ hα hT ⟨s, hs⟩
  obtain ⟨E, _, _, _, σ, sub⟩ := w693740 F s
  obtain ⟨μ, μ', hμ, hμ', le⟩ := hs E σ sub
  choose j hj using hα
  let a : Fin (n * n) → F := (fun p : Fin n × Fin n => α p.1 - α p.2) ∘ finProdFinEquiv.symm
  have ha : a ≠ 0 := Function.ne_iff.2 ⟨finProdFinEquiv (i₀, i₁), by simpa [a, sub_eq_zero] using ne⟩
  have key : ∀ (ν : E) (b : Set K), ∀ Δ ∈ T, σ ν = x.ev (t⁻¹ / Δ.u) → Δ.v804745 0 x y b → ν⁻¹ ≠ 0 ∧ ∀ i, ∃ G : E,
      (∃ p ∈ b, ∃ q ∈ b, σ G = p - q) ∧ 1 * (algebraMap F E ∘ a) i ^ 1 = G * 1 ^ 1 * ν⁻¹ ^ 1 := fun ν b Δ w377402 e w => by
    obtain ⟨n0, d⟩ := w376762.v029875 ht w163234 ap (hT Δ w377402) w
    rw [← e] at n0 d
    have n1 : ν ≠ 0 := (map_ne_zero σ).1 n0
    refine ⟨inv_ne_zero n1, fun i => ⟨ν * algebraMap F E (a i), ?_, by simp only [Function.comp_apply]; field_simp⟩⟩
    rw [map_mul, σ.commutes]
    simp only [a, Function.comp_apply, map_sub, hj]
    exact d _ _
  have := w519636.w750394 E _ 1 1 1 (2 * N) (algebraMap F E ∘ a) 1 1 (fun v => (μ v)⁻¹) (fun v => (μ' v)⁻¹) one_pos
    (by omega) (w780388.w728641 _ ha) one_ne_zero one_ne_zero (v328050 (σ : E →+* K) T
      (fun Δ => (x.ev (t⁻¹ / Δ.u))⁻¹) fun v => (hμ' v).imp fun _ h => ⟨h.1, by rw [map_inv₀, h.2.1]⟩)
    (fun v => ?_) fun v => ?_
  · simp only [w780388.v666667, Nat.cast_one, one_mul, logHeight_one, sub_zero, map_inv₀, Real.log_inv, mul_neg,
      Finset.sum_neg_distrib, finsum_neg_distrib, a, logHeight_comp_equiv] at this
    have p : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.2 finrank_pos
    have p' : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
    rw [← div_le_iff₀' p']
    refine le_of_mul_le_mul_left ?_ p
    unfold w266979
    linarith
  · obtain ⟨Δ, w377402, e, χ, hχ, w⟩ := hμ v
    obtain ⟨n0, d⟩ := key _ _ Δ w377402 e w
    refine ⟨n0, 0, fun i => (d i).imp fun G ⟨⟨p, hp, q, hq, e⟩, e'⟩ => ⟨?_, e'⟩⟩
    rw [← hχ, RingHom.coe_coe, e, map_sub, Nat.cast_mul, Nat.cast_two, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hp hq)
  · obtain ⟨Δ, w377402, e, W, hW, w⟩ := hμ' v
    obtain ⟨n0, d⟩ := key _ _ Δ w377402 e w
    refine ⟨n0, 0, fun i => (d i).imp fun G ⟨⟨p, hp, q, hq, e⟩, e'⟩ => ⟨?_, e'⟩⟩
    rw [← hW, RingHom.coe_coe, map_mul, map_natCast, e, Nat.cast_mul, mul_assoc, mul_sub]
    exact mul_mem (natCast_mem W 2) (sub_mem hp hq)

end w439130.v240138.w692647

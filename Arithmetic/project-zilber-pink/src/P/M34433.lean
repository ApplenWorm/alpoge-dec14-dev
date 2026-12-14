import P.M79234

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w544176
open Matrix Complex w581521.L w581521.w926680 w581521.w926680.A Filter Topology
open NormedSpace (exp)
open W (w997872)
open w964983 (w379299 v376252 w595371 w731612)
open w964983.P (v879687 E w350410)
open N (v298013 w165337)
open Z.w384949 (w731153 w104969 w562004)

section
variable {n : ℕ} {P A B : w427199 n ℂ}
theorem w472009 (p : P * P = P) (b : P * B * P = B * P) : (v879687 P (A * B)).det = (v879687 P A).det * (v879687 P B).det := by
  rw [← det_mul, ← w964983.P.w942315 p]
  exact congrArg det (w964983.P.w195088 (by simp only [mul_assoc] at b ⊢; rw [b]))
theorem v485831 {μ : ℂ} : μ ∈ A.charpoly.roots ↔ ∃ v ≠ 0, A *ᵥ v = μ • v := by
  rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm (b := A *ᵥ _)]
theorem w551563 (p : P * P = P) (a : P * A * P = A * P) {μ : ℂ} (m : μ ∈ (v879687 P A).charpoly.roots) :
    μ = 1 ∨ ∃ v ≠ 0, P *ᵥ v = v ∧ A *ᵥ v = μ • v := by
  obtain ⟨v, v0, e⟩ := v485831.1 m
  have k := congrArg (P *ᵥ ·) e
  simp only [v879687, a, mulVec_mulVec, mul_add, mul_sub, ← mul_assoc, p, mul_one, sub_self, add_zero, mulVec_smul] at k
  rw [v879687, a, add_mulVec, k, sub_mulVec, one_mulVec] at e
  refine (smul_eq_zero.1 (show (μ - 1) • (P *ᵥ v - v) = 0 by linear_combination (norm := module) e)).imp sub_eq_zero.1 fun f => ?_
  rw [← mulVec_mulVec, sub_eq_zero.1 f] at k
  exact ⟨v, v0, sub_eq_zero.1 f, k⟩
theorem w789232 (S : Submonoid ℂ) (p : P * P = P) (a : P * A * P = A * P) (h : ∀ μ v, v ≠ 0 → A *ᵥ v = μ • v → μ ∈ S) :
    (v879687 P A).det ∈ S := by
  rw [det_eq_prod_roots_charpoly]
  exact multiset_prod_mem _ fun μ m => (w551563 p a m).elim (· ▸ one_mem S) fun ⟨v, v0, _, e⟩ => h μ v v0 e
end
theorem w346857 {H : w063846} {P : w427199 H.n ℝ → Prop} (o : P 1) (m : ∀ g x, P g → P (g * exp (ad H.L ℝ x))) {g : w427199 H.n ℝ} (hg : g ∈ w997872 H) :
    P g := by
  refine (isPreconnected_connectedComponentIn.induction₂' (fun a b => P a → P b) (fun a ha => ?_) (fun _ _ _ _ _ _ p r => r ∘ p)
    w428869 hg) o
  have u := (w239370 ha).1.1
  have c : Tendsto (a⁻¹ * ·) (𝓝[w997872 H] a) (𝓝 1) :=
    ((continuous_const.matrix_mul continuous_id).tendsto' a 1 (nonsing_inv_mul a u)).mono_left nhdsWithin_le_nhds
  filter_upwards [c.eventually (w305471 univ_mem), self_mem_nhdsWithin] with b k hb
  obtain ⟨x, -, e⟩ := k (w239370 (w745806 (w167517 ha) hb)).1
  obtain rfl : a * exp (ad H.L ℝ x) = b := by rw [e, mul_nonsing_inv_cancel_left _ _ u]
  exact ⟨m a x, fun p => by simpa only [mul_assoc, w846479, w755093, mul_one] using m _ (-x) p⟩

variable {H D : w063846} {φ : Matrix (Fin D.n) (Fin H.n) ℝ} {z : w295602 D.n ℝ} {q : ℝ} {x y : w295602 H.n ℝ} {a b : ℕ} {g k : w427199 D.n ℝ}
  {g' k' : w427199 H.n ℝ}
def w397177 (D : w063846) {m : ℕ} (φ : Matrix (Fin D.n) (Fin m) ℂ) (P : w427199 D.n ℂ) : Prop :=
  P * P = P ∧ ∀ Z, P * ad D.L ℂ (φ *ᵥ Z) * P = ad D.L ℂ (φ *ᵥ Z) * P
structure Lift (H D : w063846) (φ : Matrix (Fin D.n) (Fin H.n) ℝ) (z : w295602 D.n ℝ) (a b : ℕ) (g : w427199 D.n ℝ) (g' : w427199 H.n ℝ) : Prop where
  w425014 : w379299 D g ∧ w379299 H g'
  w507647 : g * φ = φ * g' ∧ g *ᵥ z = z
  j : ∀ y ∈ H.X, w917840 D g (φ *ᵥ y + z) ^ b = w917840 H g' y ^ a
  st : ∀ P, w397177 D (φ.map ofReal) P → P * g.map ofReal * P = g.map ofReal * P ∧ (v879687 P (g.map ofReal)).det = 1
  cm : ∀ T, w240050.w620167.w823596 D T → g * T = T * g
theorem w678249 (i : g * φ = φ * g' ∧ g *ᵥ z = z) (y : w295602 H.n ℝ) : g *ᵥ (φ *ᵥ y + z) = φ *ᵥ g' *ᵥ y + z := by
  rw [mulVec_add, w555077 i.1, i.2]
namespace w842049
variable (h : w842049 H D φ z q)
include h
theorem mul (l : Lift H D φ z a b g g') (m : Lift H D φ z a b k k') : Lift H D φ z a b (g * k) (g' * k') where
  w425014 := ⟨w562004 l.w425014.1 m.w425014.1, w562004 l.w425014.2 m.w425014.2⟩
  w507647 := ⟨w206999 l.w507647.1 m.w507647.1, by rw [← mulVec_mulVec, m.w507647.2, l.w507647.2]⟩
  j y hy := by
    rw [w917840, w917840, w709852, w709852, w129199 m.w425014.1 (h.mem y hy), w129199 m.w425014.2 hy, mul_pow, mul_pow, m.j y hy, w678249 m.w507647]
    exact congrArg (· * _) (l.j _ (m.w425014.2.2 y hy))
  st P p := by
    rw [w709852, w472009 p.1 (m.st P p).1, (m.st P p).2, (l.st P p).2, mul_assoc, mul_assoc, ← (m.st P p).1]
    exact ⟨by simp only [← mul_assoc, (l.st P p).1], mul_one _⟩
  cm T t := by rw [mul_assoc, m.cm T t, ← mul_assoc, l.cm T t, mul_assoc]
theorem ex (x : w295602 H.n ℝ) : exp (ad D.L ℝ (φ *ᵥ x)) * φ = φ * exp (ad H.L ℝ x) ∧ exp (ad D.L ℝ (φ *ᵥ x)) *ᵥ z = z :=
  ⟨v136111 (w109292 φ) (h.hom x), funext fun i => by
    have : _ * _ = _ * _ := v136111 (w109292 (replicateCol (Fin 1) z)) (A := ad D.L ℝ (φ *ᵥ x)) (B := 0)
      (show _ * _ = _ * _ from Matrix.ext fun i j => (congrFun (h.v930430 x) i).trans (by simp))
    rw [NormedSpace.exp_zero, Matrix.mul_one] at this
    exact congrFun (congrFun this i) 0⟩
variable (cn : w731612) (bs : D.y₀ = φ *ᵥ H.y₀ + z) (w085426 : b * q = a)
include cn bs w085426
theorem w579852 (x : w295602 H.n ℝ) : Lift H D φ z a b (exp (ad D.L ℝ (φ *ᵥ x))) (exp (ad H.L ℝ x)) := by
  have d := w897828 (ad D.L ℝ (φ *ᵥ x))
  have d' := w897828 (ad H.L ℝ x)
  rw [← w108612] at d d'
  rw [w801708] at d
  refine ⟨⟨w445618 D _, w445618 H _⟩, h.ex x, fun y hy => ?_, fun P p => ?_, fun T t => v136111 (w109292 T) (t _)⟩
  · simpa only [one_smul, w917840] using h.v239065 cn bs w085426 d d' hy fun t _ => by
      rw [← w758509, ← w758509, ← mulVec_smul]
      exact ⟨w731153 (w445618 D _).1, w731153 (w445618 H _).1, _, w104969 (w445618 H _) hy,
        w678249 (h.ex (t • x)) y ▸ w104969 (w445618 D _) (h.mem y hy)⟩
  let S : Subalgebra ℝ (w427199 D.n ℝ × w427199 D.n ℝ) :=
    { carrier := {M | P * M.1.map ofReal * P = M.1.map ofReal * P}
      mul_mem' := fun {M N} (u : _ = _) (v : _ = _) => show P * (M.1 * N.1).map _ * P = (M.1 * N.1).map _ * P by
        rw [w709852, mul_assoc, mul_assoc, ← v]; simp only [← mul_assoc, u]
      add_mem' := fun {M N} (u : _ = _) (v : _ = _) => show P * (M.1 + N.1).map _ * P = (M.1 + N.1).map _ * P by
        rw [Matrix.map_add _ ofReal_add, mul_add, add_mul, add_mul, u, v]
      algebraMap_mem' := fun c => show P * (diagonal fun _ => c).map _ * P = (diagonal fun _ => c).map _ * P by
        rw [diagonal_map ofReal_zero, ← smul_one_eq_diagonal]; simp [p.1] }
  have s : ∀ t : ℝ, _ * _ = _ * _ := fun t => v136111 S (A := t • ad D.L ℝ (φ *ᵥ x)) (B := t • 0) (S.smul_mem (x := (ad D.L ℝ (φ *ᵥ x), 0))
    (show _ * _ = _ * _ by rw [← w108612, w801708]; exact p.2 _) t)
  have t := w720096 d (show P * 1 * P = P by rw [mul_one, p.1])
  replace t := t.congr_deriv (w323419 (((traceLinearMap _ ℂ ℂ).comp ((LinearMap.mulRight ℂ P).comp ((LinearMap.mulLeft ℂ P).comp
    (LinearMap.mulRight ℂ 1)))).comp ((w447472 D.L ℂ).comp (φ.map ofReal).mulVecLin)) (fun u v => by
      change trace (P * (ad D.L ℂ (_ *ᵥ _) * 1) * P) = 0
      rw [← w555077 (h.w392082 u).1, w343292, mul_one, mul_sub, sub_mul, trace_sub, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← p.2,
        ← p.2 u, sub_eq_zero]
      simp only [← mul_assoc]
      rw [trace_mul_comm _ P, trace_mul_comm _ P]
      simp only [← mul_assoc, p.1]
      rw [mul_assoc, trace_mul_comm, ← mul_assoc]) (v337716 x))
  simp only [mul_one] at t
  have := w220534 (ψ := fun t => (v879687 P ((exp (t • ad D.L ℝ (φ *ᵥ x))).map ofReal)).det) fun u _ => ⟨_, t, fun v =>
    (congrArg (fun M => (v879687 P M).det) (d.2.1 v u)).trans (w472009 p.1 (s u))⟩
  exact ⟨by simpa only [one_smul] using s 1, by simpa [v879687, p.1] using this⟩
theorem lift (m : g' ∈ w997872 H) : ∃ g, Lift H D φ z a b g g' :=
  w346857 (P := fun g' => ∃ g, Lift H D φ z a b g g') ⟨_, by simpa only [w611040, NormedSpace.exp_zero] using h.w579852 cn bs w085426 0⟩
    (fun _ x ⟨_, l⟩ => ⟨_, h.mul l (h.w579852 cn bs w085426 x)⟩) m
theorem v376252 (hy : y ∈ H.X) : v376252 D (φ *ᵥ y + z) ^ b = v376252 H y ^ a := by
  obtain ⟨v, -, rfl, -⟩ := w224524 w350410 hy
  have l := h.w579852 cn bs w085426 v
  have p := w900572 l.w425014.1 (h.mem _ w350410)
  have r := w900572 l.w425014.2 w350410
  rw [w678249 l.w507647, w964983.v376252.eq_1 D (φ *ᵥ H.y₀ + z), ← bs, w594646 cn w350410, bs, norm_one] at p
  rw [w964983.v376252.eq_1 H H.y₀, w594646 cn w350410, norm_one] at r
  rw [eq_inv_of_mul_eq_one_right p, eq_inv_of_mul_eq_one_right r, inv_pow, inv_pow, pow_right_comm, ← norm_pow, l.j _ w350410,
    norm_pow, pow_right_comm]
end w842049
end w581521.w569026.w544176

import P.M52665
import P.M29272
import P.M58449
import P.M62955
import P.M51751
import P.M67993
import P.M88707
import P.M15518
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w581521.Z.w384949
open Matrix Complex Filter Topology Metric w581521.L
open w581521.N (v298013 w165337)
open w581521.w964983 (w379299 v376252)
open NormedSpace (exp)
variable {D : w063846} {g g' : w427199 D.n ℝ} {y : w295602 D.n ℝ}

theorem w557745 : N.w943397 := N.w593959.w059429 w172982 w337615
theorem w810415 (g g' : w427199 D.n ℝ) : (g * g').map ofReal = g.map ofReal * g'.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem w310978 (e : g * g' = 1) : g.map ofReal * g'.map ofReal = 1 := by
  rw [← w810415, e]; exact Matrix.map_one _ ofReal_zero ofReal_one
theorem w731153 (a : v298013 D g) : v298013 D (g.map ofReal) := by
  refine ⟨isUnit_det_of_right_inverse (w310978 (mul_nonsing_inv g a.1)), fun x => ?_⟩
  have h1 : ∀ v, g.map ofReal * ad D.L ℂ (v337716 v) = ad D.L ℂ (g.map ofReal *ᵥ v337716 v) * g.map ofReal := fun v => by
    rw [← w801708, w108612, w108612, ← w810415, ← w810415, a.2]
  rw [show x = v337716 (fun i => (x i).re) + I • v337716 fun i => (x i).im from funext fun i => by simp [v337716, mul_comm I]]
  simp only [mulVec_add, mulVec_smul, w512220, w758509, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1]
theorem w104969 (a : w379299 D g) (hy : y ∈ D.X) : w165337 D (g.map ofReal) y (g *ᵥ y) :=
  ⟨a.2 y hy, by rw [w801708, sub_self, mulVec_zero]⟩
theorem w562004 (h : w379299 D g) (h' : w379299 D g') : w379299 D (g * g') :=
  ⟨N.w019269.w165106 h.1 h'.1, fun y hy => mulVec_mulVec y g g' ▸ h.2 _ (h'.2 y hy)⟩
theorem w568519 (hy : y ∈ D.X) : ∃ g g', w379299 D g ∧ w379299 D g' ∧ g * g' = 1 ∧ g *ᵥ D.y₀ = y := by
  obtain ⟨Y, -, -, e⟩ := (w764984 _ D.L _ D.mem).2.2.2.2.2.1 y hy
  exact ⟨_, _, w445618 D Y, w445618 D (-Y), by rw [w846479]; exact w755093 _, e.symm⟩
theorem w818455 {γ : w473129 D.n} (h : w323984 D.L D.y₀ γ) : w379299 D (w656176 ℝ γ) :=
  ⟨⟨isUnit_det_of_right_inverse (w619373 γ).1, w787498 h⟩, fun y hy => h.2.subset ⟨y, hy, rfl⟩⟩
theorem w020875 {γ : w473129 D.n} (h : w323984 D.L D.y₀ γ) : w379299 D (w656176 ℝ γ⁻¹) :=
  inv_eq_right_inv (w619373 (R := ℝ) γ).1 ▸ w964983.P.w049875 (w818455 h)
theorem w505297 {G G' : w427199 D.n ℂ} (a : v298013 D G) (e : G * G' = 1) (Z : w295602 D.n ℂ) : D.e2 (G *ᵥ Z) = G * (D.e2 Z * G') := by
  have e' := mul_eq_one_comm.1 e
  rw [w063846.e2, w063846.e2, w954675.w819044 a.2 e]
  simp only [sq, mul_add, add_mul, one_mul, e, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [← mul_assoc G' G, e', one_mul]
theorem w949409 {n : ℕ} {M : w427199 n ℝ} {K : ℝ} (h : ∀ i j, |M i j| ≤ K) (v : w295602 n ℝ) (i : Fin n) : |(M *ᵥ v) i| ≤ n * (K * ‖v‖) := by
  have := Finset.sum_le_card_nsmul Finset.univ (fun k => |M i k * v k|) (K * ‖v‖) fun k _ => by
    rw [abs_mul]
    exact mul_le_mul (h i k) (norm_le_pi_norm v k) (abs_nonneg _) ((abs_nonneg _).trans (h i k))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact (Finset.abs_sum_le_sum_abs (fun k => M i k * v k) Finset.univ).trans this
theorem w004847 {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {M : ℕ} (hb : D.Base M θ 𝒯) (hy : y ∈ D.X)
    {γ : w473129 D.n} (h : γ ∈ D.w499190 M) : H.w987572 D θ 𝒯 (v089970 γ y) = H.w987572 D θ 𝒯 y := by
  obtain ⟨s, s0, e⟩ := (hb.sep y hy _ (v783488.w851393.w893910 (v783488.w851393.w206181 h) hy)).2 ⟨γ, h, rfl⟩
  simp only [H.w987572, e, Pi.smul_apply, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]

end w581521.Z.w384949

import P.M87768
import P.M30391
import P.M78420
import P.M62028

set_option autoImplicit false
noncomputable section
namespace w581521.w167885
open Matrix w581521.w933418 Complex
open L (w605519 w343292 w611040 w758509 w108612 w801708 w325980 w198395 w519622 w444814 w421469)
namespace w778853
open scoped ComplexOrder in
theorem v874003 (D : w063846) : ∃ ε : w427199 D.n ℂ, (∀ x, (∀ y ∈ D.X, D.w046811 y *ᵥ x = 0) ↔ ε *ᵥ x = x) ∧ ∀ a, ε * ad D.L ℂ a = ad D.L ℂ a * ε := by
  have m : ∀ x, x ∈ ⨅ y ∈ D.X, LinearMap.ker (D.w046811 y).mulVecLin ↔ ∀ y ∈ D.X, D.w046811 y *ᵥ x = 0 := fun x => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
  obtain ⟨ε, e1, e2, w694113⟩ := w314679 (w198395 (L := D.L)) (⨅ y ∈ D.X, LinearMap.ker (D.w046811 y).mulVecLin) fun x a b => by_contra fun z => by
    have p := ((w444814 D.mem.2).dotProduct_mulVec_pos z).ne'
    rw [show Matrix.map (-(w825663 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ D.y₀ ^ 2)) : w427199 D.n ℝ) ofReal = -(w825663 D.L ℂ * (1 + (2 : ℂ) • D.w046811 D.y₀ ^ 2)) by
      rw [w063846.w046811, w108612, w325980]
      ext i j
      simp [sq, Matrix.mul_apply, Matrix.one_apply, apply_ite ofReal], neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq,
      ← mulVec_mulVec, (m x).1 a _ (mem_connectedComponentIn D.mem), mulVec_zero, smul_zero, add_zero, dotProduct_neg,
      b _ ((m _).2 fun y t => funext fun i => ?_), neg_zero] at p
    · exact p rfl
    · simpa [w063846.w046811, w108612, mulVec, dotProduct] using congrArg star (congrFun ((m x).1 a y t) i)
  refine ⟨ε, fun x => ⟨fun h => e2 x ((m x).2 h), fun h => (m x).1 (h ▸ e1 x)⟩, fun a => w694113 _ (fun x h => (m _).2 fun y t => ?_)
    (w519622 a)⟩
  have k := w343292 (L := D.L) (v337716 y) x
  rw [show ad D.L ℂ (v337716 y) *ᵥ x = 0 from (m x).1 h y t, w611040, eq_comm, sub_eq_zero] at k
  rw [w605519 a, mulVec_neg, mulVec_mulVec, w063846.w046811, k, show ad D.L ℂ x * ad D.L ℂ (v337716 y) = 0 from ext_of_mulVec_single fun i => ?_,
    zero_mulVec, neg_zero]
  rw [zero_mulVec, ← mulVec_mulVec, w605519 (v337716 y), show (Pi.single i 1 : w295602 D.n ℂ) = v337716 (Pi.single i 1) from funext fun j => by
    simp [v337716, Pi.single_apply, apply_ite ofReal], w108612, ← w801708, mulVec_neg, neg_eq_zero]
  exact w482185 _ _ y fun s => by
    rw [← w758509, w605519, neg_eq_zero]
    exact (m x).1 h _ (w421469 _ t)
end w778853
open w778853
theorem v187697 (w317680 : w234091.w001289) : w245507 := fun D C p hp v σ d α β y y' x x' u u' c h m m' l o => by
  have q := hp.out.pos
  let f : w427199 D.n v.V →+* w427199 D.n ℂ := v.V.subtype.mapMatrix
  have w001209 : ∀ A : w427199 D.n ℤ, f ((Int.castRingHom v.V).mapMatrix A) = v083616 (w277309 A) := fun A => Matrix.ext fun i j =>
    (map_intCast v.V.subtype _).trans (Rat.cast_intCast _).symm
  have qs : ∀ (e : ℕ) (A : w427199 D.n ℚ), v083616 ((e : ℚ) • A) = (e : ℂ) • v083616 A := fun e A => Matrix.ext fun i j =>
    (Rat.cast_mul _ _).trans (congrArg (· * _) (Rat.cast_natCast e))
  have w600593 : ∀ (g : w427199 D.n v.V) (z : w295602 D.n ℂ), (∀ i, z i ∈ v.V) → ∀ i, (f g *ᵥ z) i ∈ v.V := fun g z a i =>
    show ∑ j, (g i j).1 * z j ∈ v.V from sum_mem fun j _ => mul_mem (g i j).2 (a j)
  have lim : ∀ {y y' u}, C.w180751 σ y y' u → ∃ g g' : w427199 D.n v.V, w056814 p g u ∧ f g * f g' = 1 ∧
      ∀ z : w295602 D.n ℂ, (∀ i, (f g *ᵥ z) i ∈ v.V) ↔ ∀ i, z i ∈ v.V := fun m => by
    obtain ⟨w, w383109, i⟩ := C.inv _ _ _ _ m
    obtain ⟨g, a⟩ := w988174 c q (C.wf _ _ _ _ m).2.2.2.1
    obtain ⟨g', a'⟩ := w988174 c q (C.wf _ _ _ _ w383109).2.2.2.1
    have e : f g' * f g = 1 := by rw [← map_mul, (a'.mul a).eq c q (w506142 1) i, map_one, map_one]
    refine ⟨g, g', a, mul_eq_one_comm.1 e, fun z => ⟨fun b => ?_, w600593 g z⟩⟩
    have := w600593 g' _ b
    rwa [mulVec_mulVec, e, one_mulVec] at this
  obtain ⟨g, g', a, i, b⟩ := lim m
  obtain ⟨g₁, -, a₁, -, b₁⟩ := lim m'
  obtain ⟨e, A, B, e0, hA, hB, l⟩ := l
  have k : f g₁ * v083616 α = v083616 β * f g := v745273 (K := ℂ) e0 (by
    rw [← mul_smul_comm, ← smul_mul_assoc, ← qs, ← qs, ← hA, ← hB, ← w001209, ← w001209, ← map_mul, ← map_mul,
      (a₁.mul (w506142 A)).eq c q ((w506142 B).mul a) l])
  obtain ⟨ε, e1, e2⟩ := v874003 D
  have cm : f g * ε = ε * f g := w065926 ((LinearMap.mulLeft ℂ (f g)).eqLocus (LinearMap.mulRight ℂ (f g))) ε fun φ => by
    obtain ⟨t, t0, Z, w512847⟩ := den (ε.map φ)
    have w512847 : w277309 Z = (t : ℚ) • ε.map φ := Matrix.ext w512847
    refine v745273 (K := ℂ) t0 (show (t : ℂ) • (f g * v083616 (ε.map φ)) = (t : ℂ) • (v083616 (ε.map φ) * f g) from ?_)
    rw [← mul_smul_comm, ← smul_mul_assoc, ← qs, ← w512847, ← w001209, ← map_mul, ← map_mul, (a.mul (w506142 Z)).eq c q ((w506142 Z).mul a)
      (w317680 D C σ y y' u m Z fun s => w096662 ?_)]
    rw [w418333, w418333, w512847, smul_mul_assoc, mul_smul_comm, w555022 φ]
    rw [show (ad D.L ℤ s).map (Int.cast : ℤ → ℂ) = ad D.L ℂ fun i => s i from Matrix.ext fun i j => by
      simp [ad, Matrix.sum_apply, -zsmul_eq_mul], e2]
  intro z hz
  obtain ⟨w, rfl⟩ : ∃ w, z = f g *ᵥ w := ⟨f g' *ᵥ z, by rw [mulVec_mulVec, i, one_mulVec]⟩
  rw [b, mulVec_mulVec, ← k, ← mulVec_mulVec, b₁]
  refine o w ((e1 w).2 ?_)
  have := congrArg (f g' *ᵥ ·) ((e1 _).1 hz)
  simpa only [mulVec_mulVec, ← cm, ← mul_assoc, mul_eq_one_comm.1 i, one_mul, one_mulVec] using this
end w581521.w167885

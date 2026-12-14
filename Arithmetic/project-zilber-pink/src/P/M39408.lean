import P.M23094
import P.M88316
import P.M31884

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w448063
open Matrix NormedSpace Filter Topology v747052 w581521.L w581521.w240050.w620167
open W (w039537 w093127 w137743 v699051 w997872 Pair w748115 w213904)
open w926680 (w770535 w704127)
open w926680.A
variable {D D₀ : w063846} {m : ℕ} {ρ : Fin D.n → w427199 m ℚ} {ψ a : w427199 m ℚ} {z A A' Y : w427199 m ℝ} {t : Fin 2 → w427199 D.n ℚ} {e : Fin 2 → w427199 m ℚ}
  {g g' : w427199 D.n ℝ} {y : w295602 D.n ℝ}

theorem w019877 : Continuous (exp : w427199 m ℝ → w427199 m ℝ) := by open scoped Matrix.Norms.Operator in exact exp_continuous
theorem v562041 (h : g ∈ w997872 D) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 := ⟨mul_nonsing_inv _ (w239370 h).1.1, nonsing_inv_mul _ (w239370 h).1.1⟩
theorem v777704 {P : w427199 D.n ℝ → Prop} (o : P 1) (k : ∀ g x, P g → P (exp (ad D.L ℝ x) * g)) : ∀ g ∈ w997872 D, P g :=
  w346857 isPreconnected_connectedComponentIn subset_rfl w428869 univ_mem (fun g _ x _ _ => ⟨k g x, fun u => by
    simpa only [← mul_assoc, w846479, mul_eq_one_comm.1 (w755093 (ad D.L ℝ x)), one_mul] using k _ (-x) u⟩) o
theorem w665366 {n : ℕ} {A B C : w427199 n ℝ} (i : A⁻¹ * A = 1) (h : A * B = C * A) : A⁻¹ * C = B * A⁻¹ := by
  rw [← mul_one (_ * C), ← mul_eq_one_comm.1 i, mul_assoc, ← mul_assoc C, ← h, ← mul_assoc, ← mul_assoc, i, one_mul]
theorem w466517 {U E : Fin 2 → w427199 m ℝ} {p : w427199 m ℝ} (i : ∀ j, (U j)⁻¹ * U j = 1) (c : U 0 * p = p * U 0) :
    (U 0 * E 0 * (U 0)⁻¹ * p).rank = (E 0 * p).rank ∧
      (U 1 * E 1 * (U 1)⁻¹ * (U 0 * E 0 * (U 0)⁻¹ * p)).rank = (E 1 * (U 1)⁻¹ * U 0 * E 0 * p).rank := by
  have l := fun B : w427199 m ℝ => rank_mul_eq_left_of_isUnit_det _ B (isUnit_det_of_right_inverse (i 0))
  have r := fun j (B : w427199 m ℝ) => rank_mul_eq_right_of_isUnit_det _ B (isUnit_det_of_left_inverse (i j))
  rw [mul_assoc _ _ p, w665366 (i 0) c, ← mul_assoc, ← mul_assoc, l, l]
  simp only [mul_assoc, r, and_self]
variable (ρ a Y) in
def w065886 (t : w427199 D.n ℚ) : Prop := Commute Y (w093127 a) ∧ ∀ x, w093127 t *ᵥ x = x → Commute Y (v647467 ρ x)
theorem w065886.w391106 {t} (h : w065886 ρ a Y t) (u : Lift ρ ψ a g A) (u' : Lift ρ ψ a g' A') (i : g * g' = 1) (c : g' * w093127 t = w093127 t * g') :
    w065886 ρ a (A * Y * A') t := ⟨(Commute.mul_left u.2.1 h.1).mul_left u'.2.1, fun x f => show _ = _ by
  rw [mul_assoc, u'.2.2, ← mul_assoc, mul_assoc A, (h.2 _ (by rw [mulVec_mulVec, ← c, ← mulVec_mulVec, f])).eq, ← mul_assoc, u.2.2,
    mulVec_mulVec, i, one_mulVec, mul_assoc, mul_assoc, mul_assoc]⟩
section
variable (p : Pair D m ρ ψ a z t e)
include p
theorem w978337 (h : g ∈ w997872 D) (u : Lift ρ ψ a g A) : Lift ρ ψ a g⁻¹ A⁻¹ := have i := w890894 p u
  ⟨by rw [← congrArg (A⁻¹ᵀ * · * A⁻¹) u.1, mul_assoc, mul_assoc, i.2.1, mul_one, ← mul_assoc, ← transpose_mul, i.2.1, transpose_one, one_mul],
    w665366 i.1 u.2.1, fun x => w665366 i.1 (by rw [u.2.2, mulVec_mulVec, (v562041 h).1, one_mulVec])⟩
theorem w986238 (i) : Commute (w093127 (e i)) (w093127 a) := Commute.map (p.inv i).2.2.2.2.2.1.symm w735801
theorem w221971 (i) : w093127 (e i) * w093127 (e i) = w093127 (e i) := (map_mul w735801 _ _).symm.trans (congrArg w735801 (p.inv i).2.2.2.1)
theorem v594492 (i) : w093127 (t i) * w093127 (t i) = 1 := (map_mul w735801 _ _).symm.trans ((congrArg w735801 (p.inv i).2.1).trans (map_one w735801))
theorem w797414 (u : Lift ρ ψ a g A) (i) : A * w093127 (e i) * A⁻¹ * (A * w093127 (e i) * A⁻¹) = A * w093127 (e i) * A⁻¹ := by
  rw [mul_assoc, mul_assoc A _ A⁻¹, ← mul_assoc A⁻¹, (w890894 p u).1, one_mul, mul_assoc, ← mul_assoc (w093127 _), w221971 p]
end
theorem v929462 (d : w704127 ρ ψ a y z t e) : ∃ p ∈ Algebra.adjoin ℝ {w093127 a}, p ≠ 0 ∧ p * p = p ∧ ∃ η > 0, ∀ (g : Fin 2 → _) (A : Fin 2 → w427199 m ℝ),
    (∀ i, g i ∈ w997872 D ∧ Lift ρ ψ a (g i) (A i) ∧ ∀ u, w770535 D y ((g i * w093127 (t i) * (g i)⁻¹ - w093127 (t i)) *ᵥ u) ≤ η * w770535 D y u) →
    (A 0 * w093127 (e 0) * (A 0)⁻¹ * p).rank ≤ (A 1 * w093127 (e 1) * (A 1)⁻¹ * (A 0 * w093127 (e 0) * (A 0)⁻¹ * p)).rank + 2 := by
  obtain ⟨p, mp, p0, pp, gen⟩ := d.gen
  have q := d.pair.1
  let 𝓔 : Fin 2 → Set (w427199 m ℝ) := fun i => {E | ∃ c C, c ∈ w997872 D ∧ c * w093127 (t i) = w093127 (t i) * c ∧ Lift ρ ψ a c C ∧ E = C * w093127 (e i) * C⁻¹}
  have w379032 : ∀ i, (𝓔 i).Finite := fun i => w671723 (by rintro _ ⟨c, C, -, -, u, rfl⟩; exact w797414 q u i) (by
    rintro _ ⟨c, C, h, k, u, rfl⟩ _ ⟨c', C', h', k', u', rfl⟩
    have z := ((show w065886 ρ a (w093127 (e i)) (t i) from ⟨w986238 q i, fun x f => ((w002806.w905116 (R := ℝ) q i x).1 f).symm⟩).w391106 u' (w978337 q h' u') (v562041 h').1
      (w665366 (v562041 h').2 k')).w391106 (w978337 q h u) u (v562041 h).2 k
    generalize C' * w093127 (e i) * C'⁻¹ = Y at z
    have : w093127 (e i) * _ = _ * w093127 (e i) := w921571 (W := (Subalgebra.centralizer ℝ {w093127 (e i)}).toSubmodule)
      (S := (fun b => (b, b)) '' insert a {b | ∃ x, t i *ᵥ x = x ∧ b = ∑ k, x k • ρ k}) (fun c h => by
        rintro _ rfl
        exact Commute.map (d.w481399 i c (h _ ⟨a, .inl rfl, rfl⟩) fun x f => h _ ⟨_, .inr ⟨x, f, rfl⟩, rfl⟩).symm w735801) (x := C⁻¹ * Y * C) (by
        rintro _ ⟨_, rfl | ⟨x, f, rfl⟩, rfl⟩
        exacts [z.1, show _ * w093127 _ = w093127 _ * _ from w894227 (ρ := ρ) x ▸ z.2 _ ((w506176 _ x).trans (congrArg w729349 f))]) _ rfl
    simpa only [mul_assoc, (w890894 q u).2.1, mul_one, ← mul_assoc C C⁻¹, one_mul] using congrArg (C * · * C⁻¹) this)
  have c := (w258383 ρ).continuous_of_finiteDimensional
  obtain ⟨w848696, h₀, O₁, h₁, hO⟩ := mem_nhds_prod_iff.1 ((eventually_all_finite (w379032 0)).2 fun E₀ _ => (eventually_all_finite (w379032 1)).2 fun E₁ _ =>
    ((show Continuous fun x : w295602 D.n ℝ × w295602 D.n ℝ => E₁ * exp (-w258383 ρ x.2) * exp (w258383 ρ x.1) * E₀ * p from (((continuous_const.mul
      (w019877.comp (c.comp continuous_snd).neg)).mul (w019877.comp (c.comp continuous_fst))).mul continuous_const).mul continuous_const).tendsto'
        (0, 0) (E₁ * (E₀ * p)) (by simp [mul_assoc])).eventually (w241212 _))
  have w425014 : ∀ i, w964983.w379299 D (w093127 (t i)) := fun i =>
    ⟨⟨isUnit_det_of_right_inverse (v594492 q i), w381899 (q.inv i).1.2.2⟩, (q.inv i).1.2.2.2⟩
  choose η w512593 hη using fun i => w281308 (v286093.w716345 d.cut.w996675.2.2.2) (w386335 (w425014 i) (v594492 q i) (w305471 (inter_mem h₀ h₁)))
  refine ⟨p, mp, p0, pp, min (η 0) (η 1), lt_min (w512593 0) (w512593 1), fun g A h => ?_⟩
  have : ∀ i, ∃ x ∈ w848696 ∩ O₁, ∃ c C, c ∈ w997872 D ∧ c * w093127 (t i) = w093127 (t i) * c ∧ Lift ρ ψ a c C ∧ A i = exp (v647467 ρ x) * C := fun i => by
    obtain ⟨m, l, k⟩ := h i
    have s : g i * w093127 (t i) * (g i)⁻¹ * (g i * w093127 (t i) * (g i)⁻¹) = 1 := by
      rw [mul_assoc, mul_assoc (g i) _ _⁻¹, ← mul_assoc _⁻¹, (v562041 m).2, one_mul, mul_assoc, ← mul_assoc (w093127 _), v594492 q, one_mul, (v562041 m).1]
    obtain ⟨u, ⟨mu, o⟩, e⟩ := hη i _ (fun u => (k u).trans (mul_le_mul_of_nonneg_right (by fin_cases i <;> simp) (w708367.w842308 d.cut.w996675.2.2.2 u)))
      ⟨isUnit_det_of_right_inverse s, w954675.mul (w954675.mul (w239370 m).1.2 (w425014 i).1.2) (w239370 (w167517 m)).1.2⟩ s
    obtain ⟨x, o', rfl⟩ := o (w239370 mu).1
    exact ⟨x, o', _, _, w745806 (w167517 mu) m, by
      rw [← mul_assoc, ← w665366 (v562041 mu).2 e.symm, mul_assoc, mul_assoc, mul_assoc, (v562041 m).2, mul_one], v438869 (w978337 q mu (w029953 q x)) l, by
      rw [← mul_assoc, (w890894 q (w029953 q x)).2.1, one_mul]⟩
  choose x o c C w871141 k u e₁ using this
  have r₁ := w466517 (E := fun i => w093127 (e i)) (fun i => (w890894 q (u i)).1) (w542506 (u 0).2.1 mp)
  have r₂ := w466517 (E := fun i => C i * w093127 (e i) * (C i)⁻¹) (fun i => (w890894 q (w029953 q (x i))).1) (w542506 (w029953 q (x 0)).2.1 mp)
  have r₃ := gen c C fun i => ⟨w871141 i, k i, .of_mul_eq_one _ (w890894 q (u i)).2.1, (u i).2.1, fun j => by
    rw [← w126567, (u i).2.2, mulVec_single_one]; rfl⟩
  have r₄ := hO (Set.mk_mem_prod (o 0).1 (o 1).2) _ ⟨_, _, w871141 0, k 0, u 0, rfl⟩ _ ⟨_, _, w871141 1, k 1, u 1, rfl⟩
  simp only [e₁, Matrix.mul_inv_rev, Matrix.exp_neg, ← w698773, mul_assoc] at r₁ r₂ r₃ r₄ ⊢
  omega

theorem w715945 (h : g ∈ w997872 D) (w) : w770535 D (g *ᵥ y) (g *ᵥ w) = w770535 D y w := by
  rw [w770535, w964983.P.w713683 (w239370 h).1, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, mul_assoc,
    (v562041 h).2, mul_one, one_mulVec, w770535]
theorem w456816 {n n' : ℕ} {L : w148367 n} {L' : w148367 n'} {π : Matrix (Fin n) (Fin n') ℝ} {y y'} (h : ad L ℝ y * π = π * ad L' ℝ y') :
    w178655 L y * π = π * w178655 L' y' := by
  simp only [w178655, pow_two, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
theorem w630627 (hy : y ∈ D.X) (c : w823596 D g) (i : g * g = g) (w) : w770535 D y (g *ᵥ w) ≤ w770535 D y w := by
  have k : ∀ {f}, w823596 D f → f * f = f → w770535 D y (f *ᵥ w) = w ⬝ᵥ D.w569409 y *ᵥ f *ᵥ w := fun c i => by
    rw [w770535, v286093.w928618, v286093.w928618, mulVec_mulVec w, w456816 (c y), ← mulVec_mulVec, w891079, w891079, c.ad, c.ad, ← c w, mul_assoc,
      ← mul_assoc _ _ (ad _ _ _), i]
  have := w708367.w842308 hy ((1 - g) *ᵥ w)
  rw [k (fun x => by rw [mul_sub, sub_mul, c x, mul_one, one_mul]) (by simp [mul_sub, sub_mul, i]), sub_mulVec, one_mulVec, mulVec_sub,
    dotProduct_sub, ← k c i] at this
  exact sub_nonneg.1 this
variable {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {s : Matrix (Fin D₀.n) (Fin D.n) ℝ} (c : v139598 D g) (S : Sc D₀ D (g * w343542 ι) g s)
include S
theorem v208596 : s * (g * w343542 ι) * s = s := by rw [Matrix.mul_assoc, S.w603763, S.w302158]
theorem w421714 (x) : ad D₀.L ℝ (s *ᵥ x) * (s * (g * w343542 ι)) = ad D₀.L ℝ (s *ᵥ x) := by rw [S.pm.1, ← S.pm.1.ad, mulVec_mulVec, v208596 S]
include c
theorem w423467 (x) : s * ad D.L ℝ x = ad D₀.L ℝ (s *ᵥ x) * s := by
  rw [← w421714 S, S.pm.1, Matrix.mul_assoc s, Matrix.mul_assoc s, ← S.ad, mulVec_mulVec, S.w603763, c.1.ad, ← Matrix.mul_assoc, S.w302158]
theorem w534447 (y u) : w770535 D (w039537 ι y) ((g * w343542 ι) *ᵥ u) = w770535 D₀ y ((s * (g * w343542 ι)) *ᵥ u) := by
  have : ad D.L ℝ (w039537 ι y) * (g * w343542 ι) = g * w343542 ι * ad D₀.L ℝ y := by
    rw [← S.f670928, ← Matrix.mul_assoc, c.1, ← c.1.ad, show g *ᵥ w039537 ι y = _ from mulVec_mulVec y g (w343542 ι), S.ad, Matrix.mul_assoc,
      Matrix.mul_assoc _ (ad _ _ _), S.pm.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc _ s, S.w603763]
  rw [w770535, w770535, v286093.w928618, v286093.w928618, mulVec_mulVec u (w178655 _ _), mulVec_mulVec u (w178655 _ _), w456816 this, w456816 (S.pm.1 y), ← mulVec_mulVec u _ (w178655 _ _),
    ← mulVec_mulVec u _ (w178655 _ _),
    w891079, w891079, S.ad, S.ad, S.pm.1.ad, S.pm.1.ad, ← Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]
theorem w346028 {y} (h : y ∈ D₀.X) (h' : w039537 ι y ∈ D.X) {B : w427199 D.n ℝ} {η : ℝ} (w512593 : 0 ≤ η) (k : ∀ v, w770535 D (w039537 ι y) (B *ᵥ v) ≤ η * w770535 D (w039537 ι y) v)
    (u) : w770535 D₀ y ((s * B * (g * w343542 ι)) *ᵥ u) ≤ η * w770535 D₀ y u := by
  rw [← mulVec_mulVec, ← mulVec_mulVec _ s, ← v208596 S, ← mulVec_mulVec _ _ s, ← w534447 c S, mulVec_mulVec _ _ s, S.w603763]
  exact ((w630627 h' c.1 c.2.1 _).trans (k _)).trans (mul_le_mul_of_nonneg_left (w534447 c S y u ▸ w630627 h S.pm.1 S.pm.2.1 u) w512593)

end w581521.w569026.w448063

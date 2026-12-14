import P.M10368
import P.M26085
import P.M29143
import P.M13115

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w926680.w682902
open Matrix Complex Filter Topology Metric w581521.L w581521.w964983.Y w581521.Z.w384949
open w581521.N (v298013 w165337)
open w581521.N.w019269 (w508730 w863079 w356276 w165106 v449048 w402188)
open w581521.w964983 (v930430 w731612 v276258 v376252)
open w581521.w964983.P (w350410 w611667)
open w581521.v783488 (w122178)
variable {D : w063846} {ψ : w295602 D.n ℝ → ℂ} {k : ℕ} {x : w295602 D.n ℝ} {Z Z' n : w295602 D.n ℂ} {P : ℕ} {𝒲 : Submodule ℂ (w295602 D.n ℂ)}
open w581521.E.w344946
open W (v699051 w137743)

def w597550 (a : D.w498032) (j : Fin a.m) : w295602 D.n ℂ := fun i => (a.N j i : ℂ)
def v657442 (a : D.w498032) : Submodule ℂ (w295602 D.n ℂ) := Submodule.span ℂ {Z | ∃ ω ∈ v325187 D.L ℂ, ∃ j, Z = ω *ᵥ w597550 a j}
variable (a : D.w498032)
theorem w076007 (j : Fin a.m) : w597550 a j ∈ v657442 a := Submodule.subset_span ⟨1, one_mem _, j, (one_mulVec _).symm⟩
theorem w085426 : Ab (v657442 a) := by
  have ind : ∀ A B A' B' : w427199 D.n ℂ, (∀ ω ∈ v325187 D.L ℂ, ω * A = A * ω ∧ ω * A' = A' * ω) →
      (∀ j, A * ad D.L ℂ (w597550 a j) * B = A' * ad D.L ℂ (w597550 a j) * B') → ∀ Z ∈ v657442 a, A * ad D.L ℂ Z * B = A' * ad D.L ℂ Z * B' :=
    fun A B A' B' c h Z m => by
      induction m using Submodule.span_induction with
      | mem Z m =>
        obtain ⟨ω, o, j, rfl⟩ := m
        rw [w112261 o, ← mul_assoc A, ← mul_assoc A', ← (c ω o).1, ← (c ω o).2, mul_assoc ω, mul_assoc ω, mul_assoc ω, mul_assoc ω, h]
      | zero => rw [w611040, mul_zero, zero_mul, mul_zero, zero_mul]
      | add _ _ _ _ i i' => rw [w512220, mul_add, add_mul, mul_add, add_mul, i, i']
      | smul _ _ _ i => rw [w758509, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, i]
  have c : ∀ {ω}, ω ∈ v325187 D.L ℂ → ∀ x, Commute ω (ad D.L ℂ x) := w327887.1
  have e : ∀ j, ad D.L ℂ (w597550 a j) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ (a.N j)) := fun j => w902578 ℂ _
  have w674330 : ∀ x, (∀ j, ad D.L ℂ x * ad D.L ℂ (w597550 a j) = ad D.L ℂ (w597550 a j) * ad D.L ℂ x) → ∀ Z ∈ v657442 a,
      ad D.L ℂ Z * ad D.L ℂ x = ad D.L ℂ x * ad D.L ℂ Z := fun x h Z m => by
    simpa only [mul_one, one_mul] using ind 1 (ad D.L ℂ x) (ad D.L ℂ x) 1 (fun ω o => ⟨Commute.one_right ω, c o x⟩)
      (fun j => by rw [mul_one, one_mul, h]) Z m
  have i0 : ∀ A B : w427199 D.n ℂ, (∀ ω ∈ v325187 D.L ℂ, ω * A = A * ω) → (∀ j, A * ad D.L ℂ (w597550 a j) * B = 0) → ∀ Z ∈ v657442 a,
      A * ad D.L ℂ Z * B = 0 := fun A B o h Z m =>
    (ind A B 0 0 (fun ω m => ⟨o ω m, Commute.zero_right ω⟩) (fun j => (h j).trans (mul_zero _).symm) Z m).trans (mul_zero _)
  refine fun Z m Z' m' => ⟨w674330 Z' (fun j => w674330 _ (fun i => ?_) Z' m') Z m, fun Z'' m'' => (mul_one _).symm.trans (i0 _ 1
    (fun ω o => (c o Z).mul_right (c o Z')) (fun l => (mul_one _).trans (i0 _ _ (fun ω o => c o Z) (fun j => ?_) Z' m')) Z'' m'')⟩
  · have := w343292 (L := D.L) (a.N j) (a.N i)
    rw [(a.w067924 j i i).1, w611040, eq_comm, sub_eq_zero] at this
    rw [e, e, ← map_mul, ← map_mul, this]
  · rw [mul_assoc, ← one_mul (ad D.L ℂ Z)]
    exact i0 1 _ (fun ω _ => Commute.one_right ω) (fun i => by
      rw [one_mul, ← mul_assoc, e, e, e, ← map_mul, ← map_mul, (a.w067924 i j l).2, map_zero]) Z m
theorem w617143 (j : Fin a.m) (ζ : ℂ) : a.w366591 (Pi.single j ζ) = ζ • w597550 a j := by
  rw [w063846.w498032.w366591, Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  rfl
theorem w020316 (j : Fin a.m) {ζ : ℂ} (h : 0 ≤ ζ.im) (i : Fin a.m) : 0 ≤ ((Pi.single j ζ : Fin a.m → ℂ) i).im := by
  rw [Pi.single_apply]; split_ifs; exacts [h, le_rfl]
theorem w257803 (j : Fin a.m) (hx : x ∈ D.X) {ζ : ℂ} (h : 0 ≤ ζ.im) : v364617 x (ζ • w597550 a j) := by
  rw [← w617143]; exact a.pos _ (w020316 a j h) x hx
variable (ψ k P) in
def w353565 : Prop := ∀ γ ∈ D.w499190 3, ∀ y ∈ D.X, ψ (v089970 (γ ^ P) y) = D.w825404 (v930430 D (γ ^ P)) y ^ k * ψ y
variable (cn : w731612)
include cn
theorem w017286 (l : w353565 ψ k P) (j : Fin a.m) (hx : x ∈ D.X) (m : ℤ) : val ψ k x ((2 * (3 * P : ℕ) * m : ℂ) • w597550 a j) = ψ x := by
  obtain ⟨γ, g1, -, w731638⟩ := w868153 w337615 a 3 (Pi.single j m)
  rw [show (fun i => (2 * (3 : ℕ) * (Pi.single j m : Fin a.m → ℤ) i : ℂ)) = Pi.single j (2 * (3 : ℕ) * m : ℂ) from funext fun i => by
    rw [Pi.single_apply, Pi.single_apply]; split_ifs <;> simp, w617143] at w731638
  have e : ∀ P : ℕ, D.e2 ((2 * (3 * P : ℕ) * m : ℂ) • w597550 a j) = v930430 D (γ ^ P) := fun P => by
    induction P with
    | zero => rw [Nat.mul_zero, Nat.cast_zero, mul_zero, zero_mul, zero_smul, w043041, pow_zero]; exact (w533388 (R := ℂ)).symm
    | succ P ih => rw [Nat.mul_succ, Nat.cast_add, mul_add, add_mul, add_smul, (w085426 a).add (Submodule.smul_mem _ _ (w076007 a j))
        (Submodule.smul_mem _ _ (w076007 a j)), ih, ← w731638, pow_succ, w964983.P.w099627]
  have b := w611667 (v783488.w851393.w206181 (pow_mem g1 P))
  rw [val, e, w911380 w337615 hx b.1 (b.2.2 x hx), l γ g1 x hx, mul_div_cancel_left₀ _ (pow_ne_zero _ ((cn D).1 _ b.1 x hx _ (b.2.2 x hx)).1)]
variable (c : w122178 D) (P0 : 0 < P) {k' : ℕ} {f g : w295602 D.n ℝ → ℂ} (hψ : D.w750543 ψ) (hf : f ∈ D.w414667) (hg : g ∈ D.w414667) (w968083 : w353565 ψ k P)
  (w384715 : w353565 f (k + k') P) (w553964 : w353565 g k' P) (e : ∀ y ∈ D.X, f y = ψ y * g y) (n0 : ∃ y ∈ D.X, g y ≠ 0)
include c P0 hψ hf hg w968083 w384715 w553964 e n0
theorem v680926 (j : Fin a.m) : ∃ C : ℝ, 0 ≤ C ∧ v157942 ψ k (w597550 a j) (2 * (3 * P : ℕ)) C := by
  have ms := fun ζ : ℂ => (v657442 a).smul_mem ζ (w076007 a j)
  have up : ∀ u w, D.w750543 u → w353565 u w P → w938593 c.Ω (3 * P) fun q => val u w (c.pt q.2) (q.1 • w597550 a j) := fun u w h l ζ z v w573381 => by
    have hx := (c.bij.1 v w573381).1
    have o := w257803 a j hx z
    refine ⟨w370023 cn h c (F := fun ζ : ℂ => ζ • w597550 a j) (analyticAt_id.smul analyticAt_const) (fun q => (w085426 a).v905798 (ms q)) w573381 o, fun m => ?_⟩
    show val u w (c.pt v) ((2 * (3 * P : ℕ) * m + ζ) • w597550 a j) = val u w (c.pt v) (ζ • w597550 a j)
    rw [add_smul, (w692588 cn (w085426 a) hx (ms _) (ms _) o (w257803 a j (v554185 o).1 (by simp))).2, w017286 a cn l j (v554185 o).1]
    rfl
  have w942977 : ∀ u w, u ∈ D.w414667 → w486039 c.Ω fun q => val u w (c.pt q.2) (q.1 • w597550 a j) := fun u w h v w573381 => by
    obtain ⟨C, b, C0, hC⟩ := w609506 w337615 a cn h w (‖c.pt v‖ + 1)
    refine ⟨C, b, C0, ?_⟩
    filter_upwards [c.op.1.mem_nhds w573381, (c.w464246.1 v w573381).continuousAt.tendsto.norm.eventually_le_const (lt_add_one _)] with v' m1 w066881 ζ z
    have := hC _ (c.bij.1 v' m1).1 w066881 _ _ (w020316 a j z) (by rw [w617143]; exact v554185 (w257803 a j (c.bij.1 v' m1).1 z) :
      D.w062698 _ _ (w007744 (c.pt v') (D.e2 (ζ • w597550 a j))))
    rwa [w617143, Pi.norm_single] at this
  obtain ⟨y, hy, n1⟩ := n0
  obtain ⟨C, C0, hC⟩ := v798554 (mul_pos three_pos P0) c.op.1 c.op.2.1.isPreconnected (up ψ k hψ w968083) (up f _ hf.1 w384715) (up g _ hg.1 w553964)
    (w942977 f _ hf) (w942977 g _ hg) (fun ζ z v w573381 => by
      simp only [val]
      rw [e _ (v554185 (w257803 a j (c.bij.1 v w573381).1 z)).1, pow_add, mul_div_mul_comm]) (c.bij.2 y hy).1 (by
      have := w017286 a cn w553964 j hy 0
      rw [Int.cast_zero, mul_zero] at this
      show val g k' (c.pt (c.cd y)) ((0 : ℂ) • w597550 a j) ≠ 0
      rwa [(c.bij.2 y hy).2.1, this])
  refine ⟨C, C0, fun x hx ζ z => w257803 a j hx z, fun x hx m => ?_, fun x hx => ?_⟩
  · rw [← w017286 a cn w968083 j hx m, ofReal_mul, ofReal_mul, ofReal_natCast, ofReal_intCast, ofReal_ofNat]
  · have := hC _ (c.bij.2 x hx).1
    simp only [(c.bij.2 x hx).2.1] at this
    exact this

theorem w030417 (s : v699051 D) (b : w524132 D) (w779923 : H.v897839 a) : ∃ S : ℝ, ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) →
    ‖val ψ k x (a.w366591 fun j => I * t j)‖ ≤ S := by
  choose C C0 d using v680926 a cn c P0 hψ hf hg w968083 w384715 w553964 e n0
  replace d := fun j => (d j).mono (Finset.single_le_sum (fun j _ => C0 j) (Finset.mem_univ j))
  have C1 : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => C0 j
  generalize ∑ j, C j = A at d C1
  obtain ⟨V, hV⟩ : ∃ V, V = AddSubmonoid.closure {Z | ∃ r : ℝ, ∃ ω ∈ w137743 D, ∃ j, Z = (r : ℂ) • (w871141 ω *ᵥ w597550 a j)} := ⟨_, rfl⟩
  have w : ∀ s ∈ V, s ∈ v657442 a := hV ▸ (AddSubmonoid.closure_le (S := (v657442 a).toAddSubmonoid)).2 (by
    rintro _ ⟨r, ω, o, j, rfl⟩
    exact (v657442 a).smul_mem _ (Submodule.subset_span ⟨_, w413334 (w327887.2 o), j, rfl⟩))
  have w002935 : ∀ δ : ℝ, 0 < δ → ∃ (ι : Type) (_ : Fintype ι) (v : ι → w295602 D.n ℂ),
      (∀ i, v157942 ψ k (v i) (2 * (3 * P : ℕ)) A ∧ ∀ r : ℝ, (r : ℂ) • v i ∈ V) ∧ (∀ s ∈ V, ∃ r : ι → ℝ, s = ∑ i, (r i : ℂ) • v i) ∧
      ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∃ τ : ι → ℝ, (∀ i, 0 ≤ τ i) ∧ ∑ i, τ i ≤ δ * ∑ j, t j ∧
        ∑ i, (I * τ i) • v i = a.w366591 fun j => I * t j := fun δ δ0 => by
    obtain ⟨ι, _, γ, η, q, u1, w780697, w991243, u4⟩ := w791193 s b w779923 P0 δ0
    have cast : ∀ (B : w427199 D.n ℚ) j, w871141 B *ᵥ w597550 a j = fun i => ((B *ᵥ w684624 (a.N j)) i : ℂ) := fun B j => funext fun i => by
      simp [w871141, w597550, w684624, mulVec, dotProduct]
    have lin : ∀ (r : ι → ℚ) (t : Fin a.m → ℝ), ∑ p : ι × Fin a.m, ((r p.1 * t p.2 : ℝ) : ℂ) • (w871141 (η p.1) *ᵥ w597550 a p.2) =
        ∑ j, (t j : ℂ) • (w871141 (∑ i, r i • η i) *ᵥ w597550 a j) := fun r t => by
      have : w871141 (∑ i, r i • η i) = ∑ i, (r i : ℂ) • w871141 (η i) := Matrix.ext fun _ _ => by simp [w871141, Matrix.sum_apply]
      simp only [this, Fintype.sum_prod_type_right, sum_mulVec, smul_mulVec, Finset.smul_sum, smul_smul, ofReal_mul, ofReal_ratCast,
        mul_comm]
    refine ⟨ι × Fin a.m, inferInstance, fun p => w871141 (η p.1) *ᵥ w597550 a p.2, fun p => ⟨?_, fun r => hV ▸ AddSubmonoid.subset_closure
      ⟨r, _, (u1 p.1).2.2.1, _, rfl⟩⟩, fun s hs => ?_, fun t t0 => ⟨fun p => q p.1 * t p.2, fun p => mul_nonneg
        (Rat.cast_nonneg.2 (u1 p.1).2.1) (t0 p.2), ?_, ?_⟩⟩
    · have := (d p.2).conj cn (w085426 a) (w076007 a _) (v783488.w851393.w206181 (pow_mem (u1 p.1).1 P)) (w968083 _ (u1 p.1).1)
      rwa [show v930430 D (γ p.1 ^ P) = w871141 (w430843 (γ p.1 ^ P)) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, cast, (u1 p.1).2.2.2,
        ← cast] at this
    · rw [hV] at hs
      induction hs using AddSubmonoid.closure_induction with
      | mem _ m =>
        obtain ⟨r, ω, o, j, rfl⟩ := m
        obtain ⟨r', rfl⟩ := u4 ω o
        refine ⟨_, Eq.trans ?_ (lin r' (Pi.single j r)).symm⟩
        rw [Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, ofReal_zero, zero_smul])
          (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ i i' =>
        obtain ⟨r, rfl⟩ := i
        obtain ⟨r', rfl⟩ := i'
        exact ⟨r + r', by simp only [Pi.add_apply, ofReal_add, add_smul, Finset.sum_add_distrib]⟩
    · rw [Fintype.sum_prod_type' fun i j => (q i : ℝ) * t j, ← Finset.sum_mul_sum]
      exact mul_le_mul_of_nonneg_right w780697 (Finset.sum_nonneg fun j _ => t0 j)
    · simp only [w063846.w498032.w366591, mul_smul I, ← Finset.smul_sum]
      rw [lin, w991243, show w871141 (1 : w427199 D.n ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one]
      simp only [one_mulVec]
      rfl
  obtain ⟨ι, _, v, v1, v2, -⟩ := w002935 1 one_pos
  obtain ⟨S, hS⟩ := v929462 cn (w085426 a) w v1 hψ c (by positivity) v2 a.w115587
  refine ⟨S, fun x hx t t0 => ge_of_tendsto (f := fun δ : ℝ => Real.exp (A * (δ * ∑ j, t j)) * S) (x := 𝓝[>] 0)
    ((Continuous.tendsto' (by fun_prop) 0 S (by simp)).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun δ δ0 => ?_)⟩
  obtain ⟨ι, _, v, v1, -, v3⟩ := w002935 δ δ0
  obtain ⟨τ, w416359, w565506, w381718⟩ := v3 t t0
  have := ((hS x hx).v078602 cn (w085426 a) w v1 (a.w115587.2 hx) w416359 Finset.univ 0 (zero_mem _)).2
  rw [zero_add, w381718] at this
  exact this.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left w565506 C1))
    ((norm_nonneg _).trans (hS x hx 0 (zero_mem _)).2))

end w581521.w926680.w682902

import P.M81994
import P.M84990
import P.M59510
import P.M64289
import P.M99163
import P.M92900

set_option autoImplicit false
noncomputable section
namespace w175273.v074069.w189078
open Matrix Complex w581521 w175273.v071449
open w810138 (v460876 w300491 w238469 w040329 w814753)
open w810138.w468798 (sym w074208)
open w228282 (w982834 v602622 w772616 w599178 w694113 v708981 v918804 w340883 w833695 v394629 w247873 v821038)
open w228282.v542856 (w371044 w930344 w420888 v665522 w532367)
variable {n g r M k : ℕ} {𝔲 : w228282.Sub r} {D : w194980 n} {ρ : w295602 n ℚ →ₗ[ℚ] v460876 (g + r) ℚ} {T : w300491 (g + r)} {μ₀ μ s : w295602 n ℂ}
  {m m' : w599178 r ℚ} {f : w300491 (g + r) → ℂ}

def w276576 (𝔲 : w228282.Sub r) (m₀ : w599178 r ℚ) (d : ℕ) : Set (w599178 r ℚ) := {m | m.IsSymm ∧ ∀ S ∈ 𝔲, (m * S).trace = d * (m₀ * S).trace}
theorem w577985 : w420888 (w276576 𝔲 m) := ⟨⟨isSymm_zero, fun S _ => by simp⟩, fun i j a h b h' => ⟨h.1.add h'.1, fun S s => by
  rw [Matrix.add_mul, trace_add, h.2 S s, h'.2 S s, Nat.cast_add, add_mul]⟩⟩
def w899098 (β : w247873 g r M →₀ ℕ) : w599178 r ℚ := ∑ k ∈ β.support, β k • v665522 k.1
theorem w648870 (β : w247873 g r M →₀ ℕ) (S : w599178 r ℚ) :
    (w899098 β * S).trace = (β.sum fun k e => (e : ℚ) * (v821038 k.1 ⬝ᵥ S *ᵥ v821038 k.1)) / 2 := by
  rw [w899098, Matrix.sum_mul, trace_sum, Finsupp.sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, trace_smul, nsmul_eq_mul, mul_div_assoc]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div, v665522, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem v460018 (a : w481439) {c 𝒯} (G : w228282.w767388 g M c 𝒯) (𝒟 : w228282.v974137 g r M 𝔲) (h : f ∈ 𝒟.w357546) : ∃ k m d, f ∈ w930344 g M k (w276576 𝔲 m d) := by
  obtain ⟨d, P, hP, -, rfl⟩ := h
  obtain ⟨β, hβ⟩ : ∃ β, ∀ i, w228282.w843587 𝔲 (𝒟.α i) β :=
    (isEmpty_or_nonempty (Fin 𝒟.n)).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => 𝒟.hom i j⟩
  refine ⟨_, w899098 β, _, w228282.v542856.w438585 w577985 (d := 1) (k := β.degree) (x := 𝒟.θ) (fun i => w371044.v460018 (μ := w899098 (𝒟.α i)) ?_
    ⟨Finset.sum_induction _ Matrix.IsSymm (fun _ _ a b => a.add b) isSymm_zero fun k _ =>
      (Matrix.IsSymm.ext fun i j => by simp [v665522, mul_comm] : (v665522 k.1).IsSymm).smul _,
      fun S s => by rw [w648870, w648870, (hβ i).2 S s, Nat.cast_one, one_mul]⟩) hP⟩
  have := w371044.v227210 (𝒟.α i).support fun k => (w228282.v542856.w157521 ⟨a.G.f.w586532, a.G.f.w524808, a.l.w057649, a.l.w051665, a.l.w176739, a.l.w751528⟩ a.b.hB1 G
    (a.b.w860498 g r M c 𝒯 G) k).pow (𝒟.α i k)
  simp only [mul_one] at this
  rw [← (hβ i).1, show (fun T => 𝒟.θ T i) = ∏ k ∈ (𝒟.α i).support, (fun T => w228282.co M T k) ^ 𝒟.α i k from
    funext fun T => by rw [Finset.prod_apply]; rfl]
  exact this

def w582664 {R : Type} (X : v460876 (g + r) R) : w599178 r R := X.submatrix (fun i => w694113 g r (.inr (.inl i))) fun j => w694113 g r (.inr (.inr j))
theorem w666724 {R : Type} [Field R] {c : R} {a : v460876 g R} {v : w772616 g r R} {S : w599178 r R} : w582664 (v602622 c a v S) = S := by
  ext; simp [w582664, v602622, w228282.w683382]
def v157470 (ρ : w295602 n ℚ →ₗ[ℚ] v460876 (g + r) ℚ) (m : w599178 r ℚ) : w295602 n ℚ := fun i => -(m * w582664 (ρ (Pi.single i 1))).trace
theorem v580090 (K : Type) [Field K] [CharZero K] (s : w295602 n K) :
    v508012 K (v157470 ρ m) ⬝ᵥ s = -(m.map (Rat.cast : ℚ → K) * w582664 (v857391 ρ K s)).trace := by
  rw [v857391, Fintype.linearCombination_apply, show w582664 (∑ i, s i • (ρ (Pi.single i 1)).map (Rat.cast : ℚ → K)) =
    ∑ i, s i • w582664 ((ρ (Pi.single i 1)).map (Rat.cast : ℚ → K)) by ext; simp [w582664, Matrix.sum_apply], Matrix.mul_sum, trace_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, ← mul_neg, mul_comm]
  congr 1
  simp [v508012, v157470, Matrix.trace, Matrix.mul_apply, w582664]
theorem w511211 (x : w295602 n ℚ) : v157470 ρ m ⬝ᵥ x = -(m * w582664 (ρ x)).trace := by
  rw [show ρ x = v857391 ρ ℚ x from ((congrArg ρ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).trans
    (Fintype.linearCombination_apply _ _ _).symm]
  exact v580090 ℚ x
section
variable (a : w481439) (w910061 : w748115) (pb : w497977 𝔲 D ρ)
include w910061 pb
theorem w195021 (h : m.IsSymm) (h' : m'.IsSymm) (e : v157470 ρ m = v157470 ρ m') : m = m' :=
  w228282.v542856.w234937 h h' (MonoidHom.ext fun S => by
    obtain ⟨s, u⟩ := ((w910061 n g r 𝔲 D ρ pb ℂ).2.1 _).2 ⟨0, 0, 0, _, by simp [w238469], isSymm_add_transpose_self S.toAdd, rfl⟩
    have := (v580090 ℂ s).symm.trans ((congrArg (v508012 ℂ · ⬝ᵥ s) e).trans (v580090 ℂ s))
    rw [u, w666724, neg_inj] at this
    exact congrArg w228282.w221971 this)
include a
theorem w749429 (h : w588642 ρ T μ) (u : s ∈ w779923 D.L D.w ℂ 2) :
    (w582664 (v857391 ρ ℂ s)).IsSymm ∧ w588642 ρ (T + v394629 g (w582664 (v857391 ρ ℂ s))) (v885041 D s *ᵥ μ) := by
  obtain ⟨-, w583709, w462446, -, -, w355749⟩ := w910061 n g r 𝔲 D ρ pb ℂ
  have m1 := (a.l.w057649 g r).1 ℂ
  obtain ⟨S, e⟩ := (w355749 s).1 u
  obtain ⟨c, x, v, S', -, w419095, e'⟩ := (w583709 _).1 ⟨s, e⟩
  obtain rfl : S = S' := ((m1 _ _ 0 _ _ _ _ _ _).2.1.1 e').2.2.2
  have w033666 := (a.l.w751528 g r T h.1).2.2.1
  obtain ⟨c', x', v', S'', sp, -, e''⟩ := (w583709 _).1 ⟨(2 * I) • μ, (map_smul _ _ _).trans (h.2.symm.trans w033666)⟩
  rw [← ((m1 _ _ 0 _ _ _ _ _ _).2.1.1 e'').2.1] at sp
  obtain ⟨-, s1, -, s2⟩ := (a.l.w176739 g r).1 T h.1
  obtain ⟨p1, p2, w042049, w182631, -⟩ := (a.l.w176739 g r).2.1 (v918804 T) h.1.2 (w340883 T) _ (s1.add w419095)
  have q : (2 * I) • v857391 ρ ℂ (v885041 D s *ᵥ μ) = w228282.w779923 T + (v602622 0 0 0 S * w228282.w779923 T - w228282.w779923 T * v602622 0 0 0 S) := by
    rw [v885041, add_mulVec, one_mulVec, map_add, w462446, e, h.2, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]
  rw [e, w666724, s2]
  refine ⟨w419095, p1, ?_⟩
  rw [q, (a.l.w751528 g r _ p1).2.2.1, p2, w042049, w182631, w033666, (m1 _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [w238469]) sp, ← one_smul ℂ (v602622 0 _ _ _),
    (m1 _ _ _ _ _ _ _ _ _).1, show ∀ w : w772616 g r ℂ, w228282.w601501 0 w = 0 from fun w => by simp [w228282.w601501]]
  congr 1
  · simp
  · simp
  · simp
  · module
theorem w775107 (w110838 : w435170) {t : w196953 D μ₀ → Fin (g + r) → Fin (g + r) → ℂ} (w419095 : ∀ F, (Matrix.of (t F)).IsSymm)
    (pt : ∀ μ, μ ∈ v202846 D μ₀ ↔ ∃ T, w588642 ρ T μ) (ht : ∀ T μ, w588642 ρ T μ → ∀ F, w012146 D μ₀ μ F → Matrix.of (t F) = T ∧ AnalyticAt ℂ t F)
    (tr : ∀ a, w323984 D μ₀ a → ∀ T μ T', w588642 ρ T μ → w588642 ρ T' (a.map ofReal *ᵥ μ) → (w833695 T').map im = (w833695 T).map im)
    (w109143 : ∀ μ ∈ v202846 D μ₀, ∃ (C : ℝ) (N : ℕ), ∀ a, w323984 D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖a.map ofReal *ᵥ μ‖) ^ N)
    (w : w371044 M k m f) : w951978 D μ₀ 0 (v157470 ρ m) fun F => f (Matrix.of (t F)) := by
  refine ⟨fun F ⟨μ, h⟩ => ?_, fun μ F h b d => ?_, fun s u μ F h => ?_, fun μ F h => ?_⟩ <;> obtain ⟨T, hT⟩ := (pt μ).1 h.1 <;>
    obtain ⟨e, w464246⟩ := ht T μ hT F h
  · have A : AnalyticAt ℂ (fun v => f (sym v)) (w074208 T) := w228282.w468798.Q.w957481 _ _ (a.w382937 g r).1 (w.w499379.comp (f := fun v i j => sym v i j)
      (fun v _ => (AnalyticAt.pi fun i => AnalyticAt.pi fun j => w810138.w468798.w339855 analyticAt_id i j).differentiableAt.differentiableWithinAt)
      fun v h => h) _ (show sym (w074208 T) ∈ w982834 g r by rw [w810138.w468798.w809892 hT.1.1]; exact hT.1)
    have := A.comp_of_eq' (f := fun F => w074208 (Matrix.of (t F)))
      (AnalyticAt.pi fun p => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 w464246 p.1.1) p.1.2) (congrArg w074208 e)
    simp only [fun F => w810138.w468798.w809892 (w419095 F)] at this
    exact this.analyticWithinAt
  · rw [pow_zero, mul_one, e]
    exact congrArg f (ht T μ hT _ (w664489 d h)).1
  · obtain ⟨s1, v⟩ := w749429 a w910061 pb hT (neg_mem (show s ∈ S.G D ℂ 2 from u))
    refine (congrArg f (ht _ _ v _ (w281198 (w183159 u) (w356968 u) ((pt _).2 ⟨_, v⟩)
      (by rwa [mulVec_mulVec, w469098 u, one_mulVec]))).1).trans ?_
    rw [e, w.idx T hT.1 _ s1, w532367, ← neg_neg (Matrix.trace _), ← v580090, dotProduct_neg, neg_neg]
  choose μ' e1 f1 using fun b : {b // w323984 D μ₀ b} => w399734 b.2 h
  choose T' h' using fun b => (pt _).1 (f1 b).1
  let z := fun b : {b // w323984 D μ₀ b} => b.1.map ofReal *ᵥ μ
  have w674330 : ∀ i j, (fun b => b.1⁻¹ i j) ∈ S.w497977 z := fun i j => (w109143 μ h.1).imp fun _ q => q.imp fun _ q b =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (q b.1 b.2 i j)
  have w399631 : ∀ i j, (fun b => |w040329 (v918804 (T' b)) i j|) ∈ S.w497977 z := fun i j => (S.w576113 z fun p => S.w576113 z fun q => mul_mem (w674330 p q)
      (S.w864947 z (2 * I * μ q * ρ (Pi.single p 1) (w694113 g r (.inl i)) (w694113 g r (.inl j))).re)).imp fun _ q => q.imp fun _ q b => by
    have e2 : μ' b = v708981 b.1⁻¹ *ᵥ μ := by
      conv_rhs => rw [e1 b, mulVec_mulVec, ← w024719, nonsing_inv_mul _ b.2.1.isUnit, v071449.w178345, one_mulVec]
    have w447797 : (w040329 (v918804 (T' b)) i j : ℂ) = ∑ p, ∑ q, (b.1⁻¹ p q : ℝ) *
        (2 * I * μ q * ρ (Pi.single p 1) (w694113 g r (.inl i)) (w694113 g r (.inl j))) := by
      have := congrFun (congrFun ((a.l.w751528 g r _ (h' b).1).2.2.1.symm.trans (h' b).2) (w694113 g r (.inl i))) (w694113 g r (.inl j))
      rw [e2] at this
      refine Eq.trans (by simp [v602622, w228282.w683382, v708981]) (this.trans ?_)
      simp only [Matrix.smul_apply, v857391, Fintype.linearCombination_apply, Matrix.sum_apply, mulVec, dotProduct, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum, v708981, Matrix.map_apply]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    replace w447797 := congrArg re w447797
    simp only [ofReal_re, re_sum, re_ofReal_mul] at w447797
    rw [abs_abs, w447797]
    exact q b
  obtain ⟨C₁, N₁, n1⟩ := w110838 g M
  obtain ⟨C₂, -, w570428⟩ := w.w236842
  obtain ⟨C, N, q⟩ := mul_mem (mul_mem (S.w864947 z C₂) (pow_mem (S.w720464 z (f := fun b => ‖w814753 M (v918804 (T' b))‖) (mul_mem (S.w864947 z C₁)
    (pow_mem (add_mem (one_mem _) (S.w576113 z fun i => S.w576113 z (w399631 i))) N₁)) fun b => (abs_norm _).trans_le (n1 _ (h' b).1.2)) k))
    (S.w864947 z ‖w532367 m (w833695 T)‖)
  refine ⟨|C| * (1 + ‖μ‖) ^ N, N, fun b hb => ?_⟩
  have := w570428 _ (h' ⟨b, hb⟩).1
  rw [w228282.v542856.w040937, ← tr b hb _ _ T (h' ⟨b, hb⟩) (by have := e1 ⟨b, hb⟩; rw [this] at hT; exact hT), ← w228282.v542856.w040937] at this
  refine (congrArg (‖f ·‖) (ht _ _ (h' ⟨b, hb⟩) _ (f1 _)).1).trans_le (this.trans ((le_abs_self _).trans ((q ⟨b, hb⟩).trans ?_)))
  rw [mul_assoc, ← mul_pow]
  have w253539 : 0 ≤ ∑ i, ∑ j, |b i j| := by positivity
  have w223984 : ‖z ⟨b, hb⟩‖ ≤ (∑ i, ∑ j, |b i j|) * ‖μ‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (norm_sum_le_of_le _ fun j _ => (norm_mul _ _).trans_le (mul_le_mul (Complex.norm_real _).le (norm_le_pi_norm μ j)
      (norm_nonneg _) (abs_nonneg (b i j)))).trans ((Finset.sum_mul _ _ _).ge.trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, |b i j|) (fun _ _ => by positivity) (Finset.mem_univ i)) (norm_nonneg _)))
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg μ]) N) (by positivity) (abs_nonneg C)
end

theorem v799816 (a : w481439) (w910061 : w748115) (w715738 : w188430) (w248306 : w924645) (w676138 : w846000) (w110838 : w435170) (aut : w781405) : w171972 := by
  intro n g r 𝔲 D ρ T₀ μ₀ pb h₀ M c 𝒯 Γ G _ 𝒟 f hf
  classical
  obtain ⟨p0, pt⟩ := w715738 n g r 𝔲 D ρ T₀ μ₀ pb h₀
  obtain ⟨-, B, t, -, w419095, ht⟩ := w676138 n g r 𝔲 D ρ T₀ μ₀ pb h₀
  obtain ⟨k, m, d, w⟩ := v460018 a G 𝒟 hf
  obtain ⟨u, w788783, q, rfl⟩ := w228282.v542856.w070989 w
  have inj : Set.InjOn (v157470 ρ) u.support := fun x b y b' => w195021 w910061 pb (q x b).1 (q y b').1
  have li := inj.leftInvOn_invFunOn
  choose! P hP using fun μ => (pt μ).1
  have un : ∀ T μ, w588642 ρ T μ → P μ = T := fun T μ h =>
    ((ht _ μ (hP μ ((pt μ).2 ⟨T, h⟩))).2.1 _ (ht T μ h).1).1.symm.trans ((ht T μ h).2.1 _ (ht T μ h).1).1
  refine ⟨fun μ => (∑ x ∈ u.support, u x) (P μ), ⟨0, u.support.image (v157470 ρ),
    fun χ F => u (Function.invFunOn (v157470 ρ) u.support χ) (Matrix.of (t F)), Finset.forall_mem_image.2 fun x b => ⟨?_,
      Finset.forall_mem_image.2 fun y b' v w573381 => ?_⟩, fun μ F h => ?_⟩, fun T μ h => congrArg _ (un T μ h)⟩
  · beta_reduce
    rw [li b]
    exact w775107 a w910061 pb w110838 w419095 pt (fun T μ h => (ht T μ h).2.1) (w248306 n g r 𝔲 D ρ T₀ μ₀ pb h₀).2.2
      (fun μ h => ((aut n D μ₀ p0).2.1 μ h).2.2) (w788783 x)
  · obtain ⟨S, hS, e⟩ := ((a.l.w057649 g r).2.2.1 𝔲 _).1 ((pb.u.2 v).1 w573381)
    rw [w511211, w511211, e, w666724, (q x b).2 S hS, (q y b').2 S hS]
  · beta_reduce
    rw [Finset.sum_image inj, Finset.sum_apply, ((ht _ μ (hP μ h.1)).2.1 F h).1]
    exact Eq.congr_left (Finset.sum_congr rfl fun x b => by rw [li b])

end w175273.v074069.w189078

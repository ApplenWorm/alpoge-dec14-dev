import P.M53158
import P.M89270
import P.M34262
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.J
open Matrix Complex Filter Topology Metric w174642.B w581521.w964983 w581521.w964983.P w581521.w234091.Ab w581521.w624951.P
open w581521.W (v592540 v426578 Int v658437 v699051 w748115 w137743 w053045 v200799 w225675 w739545 w056596 w409063 w945785 w278384 w039537 w093127 w921278)
open w581521.v783488 (w122178)
open w581521.w234091.w801962 (w636601 w047497)
open w581521.N.w019269 (w356276)
open MvPolynomial (eval aeval IsHomogeneous)
open w810138.w250134
variable {D : w063846} {M k w j : ℕ} {f : w295602 D.n ℝ → ℂ} {Γ : Subgroup (w473129 D.n)} {κ : Type}
theorem w894589 (ch : N.w722121) (hc : Lie.w725101) (ce : Lie.w264051) (lv : F.w249175) (w924829 : F.w311857) (cn : w731612) (w130284 : v783488.w832119) (w925231 : w006228) (bp : w052711)
    (fs : w569026.w219593) (w022695 : w150510) (w244205 : w558388) (w845117 : w902960) (pr : w487890) : w878285 := by
  intro w₀ p₀ D₀ y₀ t₀ w144888 n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := w022695 n
  obtain ⟨c₃, H₃⟩ := w845117 D₀ w144888.w996675.1 n
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_pos p₀ c₂.succ_pos).ne'
  have w602661 := w399838.w930260.w588642.w309973 (j.le_succ.trans hj.ge)
  obtain ⟨e, he⟩ : w399838.w930260.w497977 fun W => W ^ c₁ * (j + 1) + W ^ c₃ * (W ^ n ^ 2 * (W ^ c₁ * (j + 1) + 1) ^ n) := .v376620 <| show w497977 _ from by pb
  refine ⟨e, (), trivial, fun D ι X t w233073 hn w910061 _ M p d => ?_⟩
  obtain ⟨c, -⟩ := w130284 D
  obtain ⟨w, r₁, w579066, w247127, z₁, f₁, b₁⟩ := H₁ D X hn w233073 w910061.2.2.2.2.1 M p d
  obtain ⟨s, s1, -, -, s2⟩ := w234021 lv fs p d w579066 f₁ b₁
  replace H₂ := H₂ D X hn w233073 w910061.2.2.2.2.1 M w s p d w579066 s1 (fun k f => s2 M k f p) (w * (j + 1)) (by
    rw [← hj, mul_comm]; exact Nat.mul_le_mul_left _ (c₂.le_succ.trans (Nat.le_mul_of_pos_left _ p₀)))
  replace H₃ := fun M' k n f p (a : ∀ i, D.w387038 M' k (f i)) => H₃ D ι X _ _ k n f w233073 hn w910061 (w441847 lv p) fun i => w182496 (a i)
  replace he := he (X + M + 2) (by omega)
  have w862646 : (X + 2) ^ c₃ ≤ (X + M + 2) ^ c₃ := Nat.pow_le_pow_left (by omega) _
  refine ⟨w * (j + 1), hj ▸ ⟨w * c₂.succ, by ring⟩, fun r z li ⟨f₂, sp⟩ => ?_⟩
  have w187560 : 0 < w * (j + 1) := by positivity
  have pr := fun β J b => pr D M _ r z β J p d f₂ b
  have w007793 : ∀ k f, D.w387038 M (w * (j + 1) * k) f → ∃ C' : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C' * ‖z y‖ ^ k := fun k f a => by
    obtain ⟨C, hC⟩ := b₁ _ f (mul_assoc w _ k ▸ a)
    choose b hb using fun i => sp _ (mul_comm (j + 1) w ▸ w233756 (f₁ i) (j + 1))
    refine ⟨|C| * (r * ‖b‖) ^ k, fun y m => (hC y m).trans ?_⟩
    rw [mul_assoc, ← mul_pow, pow_mul]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg C)
    have e := Real.rpow_inv_natCast_pow (x := r * ‖b‖ * ‖z y‖) (by positivity) j.succ_ne_zero
    refine le_of_le_of_eq (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      le_of_pow_le_pow_left₀ j.succ_ne_zero (by positivity) ?_) _) e
    rw [e, ← norm_pow, show z₁ y i ^ j.succ = _ from hb i y m]
    exact (norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le ((norm_le_pi_norm _ l).trans (norm_le_pi_norm b i))
      (norm_le_pi_norm _ l)).trans_eq (by simp [mul_assoc])
  have one : D.w750543 fun _ => 1 := ((w902096 D).one_mem).1
  refine ⟨⟨w233073, p, d, w187560, le_trans (add_le_add (Nat.mul_le_mul_right _ w247127) ((H₃ M _ r _ p f₂ li).trans ?_)) he⟩, f₂,
    fun y m y' m' ⟨u, u0, hu⟩ => ?_, fun β b y m => v918387 (fun i => Fin.cons (z y i) fun p => v592540 D (β p) (z · i) y) fun u q => ?_,
    fun M' k f p a => w995679 (s2 M' _ f p (mul_assoc w _ k ▸ a)) fun Q q => sp _ (w029398 s1 q), fun M' k n f p a l =>
      (H₃ M' k n f p a l).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (w862646.trans (le_trans (le_add_left
        (Nat.le_mul_of_pos_right _ (by positivity))) he)))), fun β J ε q b => w731686 cn (pr β J b).2.1 (mul_comm _ _) (Nat.succ_ne_zero _)
          (fun C => (pr β J b).2.2 C w187560 w007793) q, fun y m => ?_, fun k f g φ a b o q => or_iff_not_imp_left.2 fun n => ?_⟩
  · rw [mul_assoc]
    exact Nat.mul_le_mul w862646 (Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left hn 2))) ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_right _ w247127)) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) ((Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)))))
  · have t : ∀ f, D.w387038 M (w * (j + 1)) f → f y' = u * f y := fun f a => by
      obtain ⟨b, hb⟩ := sp f a
      rw [hb y m, hb y' m', hu, dotProduct_smul, smul_eq_mul]
    have n := w246104 w925231 p d (fun k f => s2 M k f p) m
    obtain ⟨i, hi⟩ := Function.ne_iff.1 n
    have e : s y = (s y' i ^ j / (u * s y i ^ j)) • s y' := funext fun l => by
      have := t _ (by rw [mul_add_one, mul_comm]; exact w186267 (w233756 (s1 i) j) (s1 l))
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero u0 (pow_ne_zero _ hi))]
      linear_combination -this
    obtain ⟨f, a, -, b, -, q⟩ := H₂ y m _ one
    exact (q y' m' ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩).resolve_left ((t f a).trans_ne (by rwa [b, mul_one]))
  · choose v w573381 using fun p => v783488.w505966.v814383 c hc ce (β p)
    replace w573381 := fun p => (w573381 p).trans (b.2 p)
    obtain ⟨m1, -⟩ := c.bij.2 y m
    have o := c.op.1.eventually_mem m1
    have k : ∀ g, D.w750543 g → g y * u 0 + ∑ p, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) (v p) * u p.succ = 0 := fun g w836701 => by
      obtain ⟨f, a, -, e1, e2, -⟩ := H₂ y m g w836701
      obtain ⟨l, hl⟩ := sp f a
      have w694113 : ∀ p, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) (v p) = ∑ i, l i * v592540 D (β p) (z · i) y := fun p => by
        rw [← w193957 c w836701 m, w573381, ← e2 _ (b.2 p), ← w573381, w193957 c a.1.1 m, ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          (((w733708 c).1 (f₂ i).1.1).differentiableAt (c.op.1.mem_nhds m1)).hasFDerivAt.const_mul (l i)).congr_of_eventuallyEq
            (f₁ := fun v => f (c.pt v)) (o.mono fun x h => hl _ (c.bij.1 x h).1)).fderiv, ContinuousLinearMap.sum_apply]
        exact Finset.sum_congr rfl fun i _ => congrArg (l i * ·) (w193957 c (f₂ i).1.1 m _).symm
      simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at q
      simp only [← e1, hl y m, w694113, dotProduct, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, ← mul_add, q, mul_zero]
    have u0 : u 0 = 0 := by simpa using k _ one
    refine funext (Fin.cases u0 (Fintype.linearIndependent_iff.1 b.1 _ ?_))
    have : ∑ p : Fin (v426578 D), u p.succ • v p = 0 := funext fun i => by
      have e : ∀ x ∈ c.Ω, c.cd (c.pt x) i = x i := fun x h => congrFun (c.bij.1 x h).2 i
      have := k (c.cd · i) ((w733708 c).2 ((differentiable_apply i).differentiableOn.congr e))
      rw [((hasFDerivAt_apply i _).congr_of_eventuallyEq (f₁ := fun v => c.cd (c.pt v) i) (o.mono e)).fderiv] at this
      simpa [u0, mul_comm] using this
    simpa only [mulVec_sum, mulVec_smul, w573381, mulVec_zero] using congrArg (c.B *ᵥ ·) this
  · obtain ⟨f, a, b, e, -⟩ := H₂ y m _ one
    obtain ⟨l, hl⟩ := sp f a
    have n := (hl y m).symm.trans_ne (e.trans_ne one_ne_zero)
    obtain ⟨i, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    refine ⟨l, n, fun ε q => (w731686 cn b (a := 1) (e := 1) rfl one_ne_zero (fun C => (pr (c.B.col ∘ Fin.cast (w675245 ch w924829 c)) (fun _ => i)
      ⟨(mulVec_injective_iff.1 c.op.2.2.2.1).comp _ (Fin.cast_injective _), fun p => funext fun a =>
        congrFun₂ c.op.2.2.2.2 a _⟩).2.2 C w187560 w007793) q).imp fun K h => ⟨h.1, h.2.1, fun x m => ?_⟩⟩
    simpa only [pow_one, hl x m.1] using h.2.2 x m
  · obtain ⟨r, θ, 𝒯, b'⟩ := w925231 D M p d
    obtain ⟨k', -, w338389⟩ := b'.full
    have := w484330.1 (w244205 D _ _ 0 k f g φ w233073 (w641148 w144888.w996675.2.1 w910061) (w441847 lv p) (w182496 ((zero_add k).symm ▸ a)) (w182496 b)
      (by simpa using n) o q)
    obtain ⟨P, p1, p2⟩ := (w338389 0 φ).1 ⟨this.1, fun γ i => this.2 γ ⟨i, w234091.w912113 d i⟩⟩
    have e : ∀ y ∈ D.X, φ y = eval 0 P := fun y m => by
      rw [p2 y m, ← zero_smul ℂ (θ y), w406886.w145791 p1, pow_zero, one_mul]
    exact fun y m => (e y m).trans (e _ w350410).symm
end w581521.w926680.J

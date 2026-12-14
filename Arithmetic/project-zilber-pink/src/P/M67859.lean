import P.M27608
import P.M15701
import P.M58716
import P.M15482

set_option autoImplicit false
noncomputable section
namespace w056784.C.w216203
open w810138 w299695 w299695.P w299695.w061498 Matrix Complex Filter Topology Finset
open w810138.w468798 (w541248 w612121 sym w074208 w624951)
open w228282 (w982834 v918804 w476996 w247873)
open w920401 (w523590 w943200 w451596)
variable {g r : ℕ}

def w093127 (o : Option (w612121 r)) (j : Fin r) : ℝ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def w973183 (k : Option (w612121 r) × Bool) (T : w300491 (g + r)) : w217210 g := cond k.2 (w476996 T *ᵥ v481252 k.1) 0
def w788783 (k : Option (w612121 r) × Bool) (T : w300491 (g + r)) : ℂ := cond k.2 0 (v481252 k.1 ⬝ᵥ w821038 T *ᵥ v481252 k.1)

theorem w422388 (o : Option (w612121 r)) (j : Fin r) : v481252 o j = w093127 o j := by
  cases o
  · rfl
  · simp only [v481252, w093127, Option.elim]; split_ifs <;> rfl

theorem v224196 (o : Option (w612121 r)) {a : Fin r → ℝ} {C : ℝ} (h0 : 0 ≤ C) (h : ∀ j, |a j| ≤ C) : |∑ j, a j * w093127 o j| ≤ 2 * C := by
  rcases o with _ | p
  · simpa [w093127] using h0
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun j => (if j = p.1.1 then C else 0) + if j = p.1.2 then C else 0)
    fun j _ => ?_).trans (by simp [sum_add_distrib, two_mul]))
  have := h j
  show |a j * (if j = p.1.1 ∨ j = p.1.2 then 1 else 0)| ≤ (if j = p.1.1 then C else 0) + if j = p.1.2 then C else 0
  split_ifs <;> first | (rw [mul_one]; linarith) | (rw [mul_zero, abs_zero]; linarith) | tauto

theorem box {T : w300491 (g + r)} (h : w720778 T) (k : Option (w612121 r) × Bool) : ∃ α : Fin g → ℝ, (∀ j, |α j| ≤ 3) ∧
    (fun i => (w973183 k T i).im) = (v918804 T).map im *ᵥ α ∧ (∀ i, |(w973183 k T i).re| ≤ 2 * (g + 2) ^ 2) ∧
    |(w788783 k T).re| ≤ 2 * (2 * (g + 2) ^ 2) := by
  obtain ⟨-, -, h1, α, h2, h3⟩ := h
  obtain ⟨o, _ | _⟩ := k
  · refine ⟨0, by simp, by simp [w973183, funext_iff], fun i => by simp [w973183, sq_nonneg], ?_⟩
    have := v224196 o (a := fun i => ∑ j, (w821038 T i j).re * w093127 o j) (by positivity) fun i => v224196 o (by positivity) fun j => h1 _ _
    simpa [w788783, dotProduct, mulVec, w422388, mul_comm (w093127 o _)] using this
  · refine ⟨α *ᵥ w093127 o, fun j => (v224196 o (by norm_num) (h2 j)).trans (by norm_num), funext fun i => ?_, fun i => ?_,
      by simp [w788783, sq_nonneg]⟩
    · rw [mulVec_mulVec, ← h3]
      simp [w973183, dotProduct, mulVec, w422388]
    · simpa [w973183, dotProduct, mulVec, w422388] using v224196 o (a := fun j => (w476996 T i j).re) (by positivity) fun j => h1 _ _

theorem w560522 (w620623 : w496632) {T : w300491 (g + r)} (h : w720778 T) (k : Option (w612121 r) × Bool) {K l : ℝ} (hK : K = 6 * (g + 2) ^ 2)
    (hl : 2 * ∑ i, ∑ j, |(v918804 T i j).im| + 1 - (w788783 k T).im / K ^ 2 ≤ l) :
    w537918 (sym (w384715 (w074208 (v918804 T)) ((K : ℂ)⁻¹ • w973183 k T) (w788783 k T / K ^ 2 + l * I))) := by
  obtain ⟨α, a1, a2, a3, w560602⟩ := box h k
  have w419095 : sym (w074208 (v918804 T)) = v918804 T := w809892 h.2.1.1
  have w586492 : (0 : ℝ) ≤ g := g.cast_nonneg
  have K0 : 0 < K := by rw [hK]; positivity
  refine (w620623 g _ _ _ (K⁻¹ • α)).2 (w419095.symm ▸ h.2.1) (fun i => ?_) ?_ (fun i => ?_) (funext fun i => ?_) ?_
  · rw [Pi.smul_apply, smul_eq_mul, ← ofReal_inv, re_ofReal_mul, abs_mul, abs_of_pos (inv_pos.2 K0), inv_mul_le_iff₀ K0]
    nlinarith [a3 i]
  · rw [← ofReal_pow, add_re, div_ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, abs_div, abs_of_pos (pow_pos K0 2),
      div_le_iff₀ (pow_pos K0 2)]
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ K by nlinarith) K0.le]
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 K0), mul_left_comm, inv_mul_le_iff₀ K0]
    nlinarith [mul_le_mul_of_nonneg_left (a1 i) (show (0 : ℝ) ≤ g + 1 by positivity)]
  · rw [w419095, mulVec_smul, ← a2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← ofReal_inv, im_ofReal_mul, smul_eq_mul]
  · rw [← ofReal_pow, add_im, div_ofReal_im, mul_I_im, ofReal_re]
    simp only [w580876, w419095]
    linarith

theorem w468899 (w620623 : w496632) {X : Type} {P : (X → ℂ) → Prop} {τ : X → w541248 g} {z : X → w217210 g} {w : X → ℂ}
    (h1 : ∀ p, P fun x => τ x p) (h2 : ∀ i, P fun x => z x i) (h3 : P w) (p : w612121 (g + 1)) :
    P fun x => w384715 (τ x) (z x) (w x) p := by
  obtain ⟨⟨i, j⟩, h⟩ := p
  simp only [← w576719 _ h]
  have k := fun x => (w620623 g (τ x) (z x) (w x) 0).1
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp only [(k _).1]; exact h3
  · simp only [((k _).2 _).2.1]; exact h2 _
  · simp only [((k _).2 _).1]; exact h2 _
  · rename_i i j
    obtain ⟨p, hp⟩ := w148531 (g := g) i j
    simp only [((k _).2 _).2.2, hp]; exact h1 p

variable {I : Type} [Fintype I] [DecidableEq I] {L L' : List (w523590 I)} {c b : ℕ}

theorem w461929 {b' : ℕ} (h : w548221 L c b) (hb : b ≤ b') : w548221 L c b' := fun κ _ _ n e S H P h1 => h κ n e S H P (hb.trans h1)

theorem w612906 (adj : w243231) (hb : 16 ≤ b) (h : w548221 L c b) (hL : ∀ f ∈ L, w943200 f) {ν : Type} [Fintype ν] (hν : Fintype.card ν ≤ b)
    {ψ : ν → w929030 I} (hψ : ∀ a, w818587 (ψ a)) (hq : ∀ a, ∃ q q', w476770 L b q ∧ w476770 L b q' ∧ ∀ x, q' x ≠ 0 ∧ q' x * ψ a x = q x)
    (hE : Ext L ψ L') : w548221 L' (c + 1) b := by
  choose q q' w087246 w105579 w358612 using hq
  refine adj I L L' c b ν ψ (fun a k x => (if k = 1 then 1 else 0) * q' a x + (if k = 0 then -1 else 0) * q a x) hb h hL hν hψ
    (fun a k => w250940 (w936598 _ (w105579 a)) (w936598 _ (w087246 a))) (fun a x => ?_) (fun a => dense_univ.mono fun x _ => ?_) hE
  · simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul, sum_ite_eq', mem_range, if_pos (show 1 < b + 1 by omega),
      if_pos (show 0 < b + 1 by omega), pow_one, pow_zero, mul_one, (w358612 a x).2, neg_mul, add_neg_cancel]
  · rw [Set.mem_setOf_eq, sum_eq_single 0 (fun k _ hk => by simp [hk]) fun hk => absurd (mem_range.2 (by omega)) hk]
    simpa using (w358612 a x).1

theorem w866799 {τ : (I → ℝ) → w541248 g} {s : (I → ℝ) → w217210 g} (h1 : ∀ p, w818587 fun x => τ x p) (h2 : ∀ k, w818587 fun x => s x k)
    {f : w541248 g × w217210 g → ℂ} (hf : ∀ x, AnalyticAt ℂ f (τ x, s x)) : (w818587 fun x => f (τ x, s x)) ∧ ∀ j,
      (w485600 j fun x => f (τ x, s x)) = fun x => ∑ p, w485600 j (fun x => τ x p) x * fderiv ℂ f (τ x, s x) (Pi.single p 1, 0) +
        ∑ k, w485600 j (fun x => s x k) x * fderiv ℂ f (τ x, s x) (0, Pi.single k 1) := by
  have d1 := fun (k : ℕ) => contDiff_pi.2 fun p => h1 p k
  have d2 := fun (k : ℕ) => contDiff_pi.2 fun p => h2 p k
  refine ⟨fun k => contDiff_iff_contDiffAt.2 fun x => (((hf x).contDiffAt (n := k)).restrict_scalars ℝ).comp x
    ((d1 k).prodMk (d2 k)).contDiffAt, fun j => funext fun x => ?_⟩
  have e1 := (d1 1).differentiable (by simp) x
  have e2 := (d2 1).differentiable (by simp) x
  rw [w485600, (w247764 (T := fun x => (τ x, s x)) (hf x).differentiableAt (e1.prodMk e2) _).2, e1.fderiv_prodMk e2,
    fderiv_pi (differentiableAt_pi.1 e1), fderiv_pi (differentiableAt_pi.1 e2)]
  simp only [← smul_eq_mul, ← map_smul, ← map_sum, ← map_add]
  refine congrArg _ (Prod.ext (funext fun p => ?_) (funext fun p => ?_)) <;>
    simp [w485600, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

theorem w174718 {w : w929030 I} (h : w818587 w) : (w818587 fun x => ex (w x / 2)) ∧ ∀ j,
    (w485600 j fun x => ex (w x / 2)) = fun x => Real.pi * Complex.I * (ex (w x / 2) * w485600 j w x) := by
  refine ⟨fun k => (contDiff_const.mul ((h k).div_const 2)).cexp, fun j => funext fun x => ?_⟩
  have d := (((hasDerivAt_id' (w x)).div_const 2).const_mul (2 * Real.pi * Complex.I)).cexp
  rw [w485600, (w247764 (f := fun u => ex (u / 2)) d.differentiableAt ((h 1).differentiable (by simp) x) _).2,
    HasFDerivAt.fderiv (f := fun u => ex (u / 2)) d.hasFDerivAt]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, w485600, ex]
  ring

theorem w992543 {M R : ℕ} (w113447 : w299695.w767388 (g + 1) M b) (hb : b ≤ R) (hr : g + r ≤ R) {n o : ℕ}
    (hn : n ≤ (g + 1) ^ 2 * M ^ (2 * g) + 2) (ho : o ≤ r * r) : 2 * (6 * (g + 2) ^ 2) < M ∧ 9 * (R * R) ≤ E 4 R ∧
      (o + 1) * (M ^ (g + g) * ((g + 1) * (g + 1)) + M ^ (g + g) * ((g + 1) * (g + 1)) + n) + (o + 1) ≤ E 4 R := by
  have hR : w524132 R := w113447.w641148.mono hb
  have h1 : g + 2 < 2 ^ (g + 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (4 + (g + 2) * 2) ≤ w731930 2 (g + 1 + 8) := Nat.pow_le_pow_right two_pos (by
    show _ ≤ 2 ^ (g + 2 + 7); rw [pow_add 2 (g + 2)]; omega)
  have h3 := (w249048 (show 2 ≤ 3 by norm_num) (g + 1 + 8)).trans w113447.low
  have h4 := Nat.pow_lt_pow_left h1 two_ne_zero
  rw [pow_add, pow_mul] at h2
  have m : M ^ (2 * g) ≤ R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (w113447.le.2.trans hb)
  have a : ∀ j, Le j R R := fun _ => Le.v570375 le_rfl
  have g1 : Le 0 R (g + 1) := Le.v570375 (w113447.w131021.trans hb)
  have r1 : Le 0 R r := Le.v570375 (by omega)
  have w802905 : Le 2 R (o + 1) := Le.add ((r1.mul r1).v558824 ho) Le.v952775
  have m1 : Le 2 R (M ^ (g + g) * ((g + 1) * (g + 1))) := (Le.v570375 (two_mul g ▸ m)).mul (g1.mul g1)
  have n1 : Le 4 R n := (Le.add (Le.mul (Le.pow g1 Le.v952775) (Le.v570375 m)) Le.v952775 : Le 4 R ((g + 1) ^ 2 * M ^ (2 * g) + 2)).v558824 hn
  exact ⟨by omega, up (w938564 hR (Le.mul Le.v952775 ((a 0).mul (a 0)) : Le 2 R (9 * (R * R))).mono),
    up (w938564 hR (((w802905.mono (k := 5)).mul (((m1.add m1).mono (k := 4)).add n1)).add (w802905.mono (k := 6))).mono)⟩

theorem w439554 (w664351 : w878967) (w410163 : w914625) {M : ℕ} (hM : w435135 g M) (d : w463224 g M) {v : w541248 g} (w573381 : v ∈ w583508 g) :
    DifferentiableAt ℝ (fun v => w097175 M d (v, 0)) v := by
  have t : ∀ i : Option (Fin g), w043594 (w544947 i) := fun i => by cases i; exacts [w660314 w664351, w057905 w664351 _]
  exact (((w289422 w664351 M d.1).w464246 _ (w689460 w664351 (w689460 w664351 (t d.2.1) (t d.2.2)) (w587922 w664351 0)) _ (w555021 w664351 w573381)).fun_div
    ((w560035 w664351 hM 0 0).w464246 1 (w660314 w664351) _ (w555021 w664351 w573381)) (w273378 w410163 hM w573381 0)).differentiableAt.restrictScalars ℝ

theorem w815950 (w664351 : w878967) (w075181 : w230998) (w410163 : w914625) (adj : w243231) (cls : w447711) (w055909 : w844193) : w076554 := by
  intro w104990 ch w620623 nz coe w077239 w628094 lim g r M b R w113447 hb hr
  classical
  have hM1 : w435135 (g + 1) M := ⟨w113447.low, dvd_trans ⟨16, rfl⟩ w113447.dvd⟩
  have hM : w435135 g M := ⟨(w566885 3 (by omega)).trans w113447.low, hM1.2⟩
  obtain ⟨Λ, _, _, L, T, t1, t2, w823203, w748634, w874698, w673434, w105799⟩ := w104990.2 _ M b w113447
  obtain ⟨I, _, _, Y, w223984, y2, w501625, w822701, w372155, w556408⟩ := ch g r
  obtain ⟨ν, _, den, w630743, w367541, w030712⟩ := w077239 g M hM
  have cs : ∀ n, Fintype.card (w612121 n) ≤ n * n := fun n => by
    simpa using Fintype.card_subtype_le fun p : Fin n × Fin n => p.1 ≤ p.2
  obtain ⟨n1, w570428, w074350⟩ := w992543 w113447 hb hr w630743 (cs r)
  have w669257 : 65536 ≤ R := w113447.w641148.mono hb
  have w011638 : g + 1 ≤ R := w113447.w131021.trans hb
  have w202300 : M ≤ R := w113447.le.1.trans hb
  have w492462 : 65536 * R ≤ R * R := Nat.mul_le_mul_right R w669257
  have w694113 : E 3 b ≤ E 4 R := up (w689939 3 hb)
  have w033666 : E 4 b ≤ E 4 R := w689939 4 hb
  have w734877 : E 4 R ≤ E 8 R := w848451 (by norm_num) R
  have w151872 : Fintype.card I ≤ 2 * (R * R) := w223984.trans (Nat.mul_le_mul_left 2 (sq R ▸ Nat.pow_le_pow_left hr 2))
  generalize E 8 R = B' at w734877 ⊢
  generalize E 4 R = B at w570428 w074350 w694113 w033666 w734877
  choose Φ cf hΦ using w628094 g M _ hM1 n1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 6 * (g + 2) ^ 2 := ⟨_, rfl⟩
  have K1 : ((6 * (g + 2) ^ 2 : ℕ) : ℝ) = K := by rw [hK]; push_cast; rfl
  have K0 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by rw [hK]; positivity)
  rw [← ofReal_natCast, K1] at hΦ
  have w419095 : ∀ x, sym (w074208 (v918804 (Y x))) = v918804 (Y x) := fun x => w809892 (w372155 x).2.1.1
  have w293067 : ∀ x, w074208 (v918804 (Y x)) ∈ w583508 g := fun x => w104990.1 _ _ ((w419095 x).symm ▸ (w372155 x).2.1)
  have w083718 : ∀ k x, (w074208 (v918804 (Y x)), (2 * Real.pi * Complex.I) • w973183 k (Y x)) ∈ w504786 g M := fun k x =>
    let ⟨α, a1, a2, _⟩ := box (w372155 x) k; ⟨w293067 x, nz g M hM _ (w293067 x) _ α a1 ((w419095 x).symm ▸ a2)⟩
  have w247127 : ∀ p, w476770 (w176816 I) (3 * g + 9) fun x => w074208 (v918804 (Y x)) p := fun p => w822701 _ _
  have w187560 : ∀ (z : ℂ) k i, w476770 (w176816 I) (3 * g + 9) fun x => (z • w973183 k (Y x)) i := fun z k i => w936598 z (by
    obtain ⟨o, _ | _⟩ := k
    exacts [w729416 _ 0, w128497 univ fun j => w954601 (w822701 _ _) (w729416 0 (v481252 o j))])
  have w850106 : ∀ k, w476770 (w176816 I) (3 * g + 9) fun x => w788783 k (Y x) := fun k => by
    obtain ⟨o, _ | _⟩ := k
    exacts [w128497 univ fun i => w936598 (v481252 o i) (w128497 univ fun j => w954601 (w822701 _ _) (w729416 0 (v481252 o j))), w729416 _ 0]
  have w392929 : ∀ k, w476770 (w176816 I) (3 * g + 9) fun x => w788783 k (Y x) / K ^ 2 := fun k => by
    simpa only [div_eq_inv_mul] using w936598 ((K : ℂ) ^ 2)⁻¹ (w850106 k)
  have pc := fun k a => w866799 (fun p => (w347708 w055909 (w247127 p) y2).1) (fun i => (w347708 w055909 (w187560 _ k i) y2).1)
    fun x => (w030712 a).1 _ (w083718 k x)
  have w855738 := fun k => w174718 (w347708 w055909 (w850106 k) y2).1
  have hs := fun x k l h => w555021 w664351 (w104990.1 _ _ (w560522 w620623 (w372155 x) k (l := l) hK h))
  obtain ⟨L₁, a1, a2, a3, -⟩ := (w055909 I (w176816 I) 0 0 0 0).2.2.2.2 _ fun (a : (Option (w612121 r) × Bool) × w463224 g M) x =>
    ex (w788783 a.1 (Y x) / 2) * w097175 M a.2 (w074208 (v918804 (Y x)), (2 * Real.pi * Complex.I) • w973183 a.1 (Y x))
  have s1 : ∀ a : (Option (w612121 r) × Bool) × w463224 g M, w818587 fun x =>
      ex (w788783 a.1 (Y x) / 2) * w097175 M a.2 (w074208 (v918804 (Y x)), (2 * Real.pi * Complex.I) • w973183 a.1 (Y x)) :=
    fun a k => ((w855738 a.1).1 k).mul ((pc a.1 (.inl (.inr a.2))).1 k)
  have w456038 := lim I Λ _ _ _ L L₁ 10 B T
    (fun q k x => w384715 (w074208 (v918804 (Y x))) ((K : ℂ)⁻¹ • w973183 k (Y x)) (w788783 k (Y x) / K ^ 2 + (-Real.log q / Real.pi : ℝ) * Complex.I))
    (fun q a v => Real.exp (Real.pi * (-Real.log q / Real.pi) * K ^ 2) * ∑ d, cf a d * w097175 M d (v, 0)) _
    (fun a p => Φ a.2 (w384715 (w074208 (v918804 (Y p.1))) ((K : ℂ)⁻¹ • w973183 a.1 (Y p.1)) (w788783 a.1 (Y p.1) / K ^ 2), p.2))
    (by omega) (w461929 t2 w694113) w823203 (by omega) (by
      have := (cs r).trans (Nat.mul_le_mul (show r ≤ R by omega) (show r ≤ R by omega))
      simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_bool]; omega)
    (by have := (cs (g + 1)).trans (Nat.mul_le_mul w011638 w011638); omega) t1 (fun p => w927711 (w673434 p) w694113) (fun t => (w748634 t).2)
    (fun q k p => w927711 (w468899 w620623 w247127 (w187560 _ k) (w250940 (w392929 k) (w729416 _ _)) p) (by omega))
    (fun q a => ⟨w936598 _ (w128497 _ fun d => w936598 _ (w927711 (w105799 d) w033666)), fun t =>
      .const_mul (.fun_sum fun d _ => .const_mul (w439554 w664351 w410163 hM1 d (w748634 t).1) _) _⟩) s1
    (fun a x => by
      obtain ⟨u1, w780697⟩ := (hΦ a.2 _ _ _).1 (w293067 x) ⟨_, hs x a.1 _ le_rfl⟩
      refine ⟨u1.comp (x, 0) (((contDiff_pi.2 fun p => (w347708 w055909 (w468899 w620623 w247127 (w187560 _ a.1) (w392929 a.1) p) y2).1 1).comp
        contDiff_fst).prodMk contDiff_snd).contDiffAt, w780697.trans ?_⟩
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 K0), smul_smul, mul_inv_cancel_right₀ K0])
    (fun x₀ => by
      refine (eventually_congr (.of_forall fun p => imp_forall_iff)).2 (eventually_all.2 fun k => ?_)
      obtain ⟨h, hh⟩ : ∃ h : (I → ℝ) → ℝ, h = fun x => 2 * ∑ i, ∑ j, |(v918804 (Y x) i j).im| + 1 - (w788783 k (Y x)).im / K ^ 2 :=
        ⟨_, rfl⟩
      have ch : Continuous h := hh ▸ ((continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (continuous_im.comp ((w347708 w055909 (w822701 _ _) y2).1 0).continuous).abs)).add continuous_const).sub
          ((continuous_im.comp ((w347708 w055909 (w850106 k) y2).1 0).continuous).div_const _)
      filter_upwards [(ch.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (lt_add_one (h x₀)),
        continuous_snd.continuousAt.eventually_lt continuousAt_const (Real.exp_pos (-((h x₀ + 1) * Real.pi)))] with p p1 p2 p0
      have hl : h p.1 ≤ -Real.log p.2 / Real.pi := p1.le.trans ((le_div_iff₀ Real.pi_pos).2
        (le_neg.1 ((Real.log_le_iff_le_exp p0).2 p2.le)))
      rw [hh] at hl
      refine ⟨w874698 _ (w560522 w620623 (w372155 _) k hK hl), fun a => Eq.trans ?_ ((hΦ a _ _ _).2 _ (hs _ k _ hl))⟩
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, neg_neg, Real.exp_log p0]) a1
  obtain ⟨L₂, c1, c2, w915672, w905775⟩ := (w055909 I (w176816 I) B 0 0 0).2.2.2.2 (Option (w612121 r) × ((w463224 g M ⊕ w463224 g M) ⊕ ν) ⊕ Option (w612121 r))
    (Sum.elim (fun a x => Sum.elim (w066881 M) (fun a p => (den a p)⁻¹) a.2
      (w074208 (v918804 (Y x)), (2 * Real.pi * Complex.I) • w973183 (a.1, true) (Y x))) fun o x => ex (w788783 (o, false) (Y x) / 2))
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have m1 : ∀ o a, w476770 L₁ 1 fun x => w066881 M a (w074208 (v918804 (Y x)), (2 * Real.pi * Complex.I) • w973183 (o, true) (Y x)) := by
    rintro o (a | a)
    · simpa only [w973183, w788783, cond, smul_zero, show v481252 (r := r) none = 0 from rfl, zero_dotProduct, x0, one_mul, w066881,
        Sum.elim_inl] using a3 ((none, false), a)
    · simpa only [w788783, cond, x0, one_mul, w066881, Sum.elim_inr] using a3 ((o, true), a)
  have w475049 := w612906 adj (by omega) w456038 (fun f hf k => by
      rcases a1 f hf with u | ⟨a, rfl | rfl⟩
      exacts [(y2 f u).1 k, reCLM.contDiff.comp (s1 a k), imCLM.contDiff.comp (s1 a k)])
    (by simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin] using w074350)
    (by
      rintro (a | o)
      exacts [(pc _ _).1, (w855738 _).1])
    (by
      rintro (⟨o, a | a⟩ | o)
      · exact ⟨_, _, w927711 (m1 o a) (by omega), w729416 _ 1, fun x => ⟨one_ne_zero, one_mul _⟩⟩
      · obtain ⟨⟨P, p1, p2⟩, w042049⟩ := w367541 a
        exact ⟨_, _, w729416 _ 1, w927711 ((w055909 I L₁ 1 _ 0 0).2.2.2.1 _ _ P (m1 o) p1) (by omega), fun x => by
          rw [← p2 _ (w083718 _ x)]; exact ⟨w042049 _ (w083718 _ x), mul_inv_cancel₀ (w042049 _ (w083718 _ x))⟩⟩
      · obtain ⟨z, -, hz⟩ := w075181 g M 0 0 hM.v585129 hM.v224196
        refine ⟨_, _, w927711 (w128497 univ fun d => w936598 (z d) (a3 ((o, false), d, none, none))) (by omega), w729416 _ 1,
          fun x => ⟨one_ne_zero, ?_⟩⟩
        have e : (fun u : w217210 g => w544947 none u * w544947 none u * w337609 0 u) = 1 := funext fun u => by simp [w544947, w337609]
        simp only [w973183, cond, smul_zero, w097175, e, mul_left_comm (z _), ← mul_sum, ← mul_div_assoc (z _), ← sum_div,
          ← hz 1 (w660314 w664351) _ (w555021 w664351 (w293067 x)), Sum.elim_inr]
        rw [mul_comm, P.w744651, div_self (w273378 w410163 hM (w293067 x) 0)])
    fun f hf => (c1 f hf).imp_left (a2 f)
  obtain ⟨w176945, hKc⟩ := cls I L₂ 14 B' (by omega) (by omega) (w080211 (w905775 (w080211 y2 (by omega)) (by
    rintro (a | o)
    · refine ⟨(pc _ _).1, fun j => ?_⟩
      have d := fun ξ => show w476770 L₂ (M * 1) fun x => fderiv ℂ (Sum.elim (w066881 M) (fun a p => (den a p)⁻¹) a.2)
          (w074208 (v918804 (Y x)), (2 * Real.pi * Complex.I) • w973183 (a.1, true) (Y x)) ξ by
        obtain ⟨P, p1, p2⟩ := (w030712 a.2).2 ξ
        rw [funext fun x => p2 _ (w083718 (a.1, true) x)]
        exact (w055909 I L₂ 1 M 0 0).2.2.2.1 _ _ P (fun b => w915672 (.inl (a.1, b))) p1
      rw [Sum.elim_inl, (pc (a.1, true) a.2).2 j]
      exact w927711 (w250940 (w128497 _ fun p => w954601 (w789916 c2 ((w347708 w055909 (w247127 p) y2).2 j)) (d _))
        (w128497 _ fun i => w954601 (w789916 c2 ((w347708 w055909 (w187560 _ _ i) y2).2 j)) (d _))) (by omega)
    · refine ⟨(w855738 _).1, fun j => ?_⟩
      rw [Sum.elim_inr, (w855738 (o, false)).2 j]
      exact w927711 (w936598 _ (w954601 (w915672 (.inr o)) (w789916 c2 ((w347708 w055909 (w850106 _) y2).2 j)))) (by omega))) w734877) (w461929 w475049 w734877)
  refine ⟨I, inferInstance, inferInstance, L₂, w176945, Y, fun x => (P.w744651 M (w074208 (v918804 (Y x))))⁻¹, by omega, hKc,
    continuous_matrix fun i j => ((w347708 w055909 (w822701 i j) y2).1 0).continuous, w501625,
    fun x => ⟨⟨(w372155 x).1, show v918804 (Y x) ∈ w499241 g from w419095 x ▸ w555021 w664351 (w293067 x)⟩, inv_ne_zero (w273378 w410163 hM (w293067 x) 0)⟩,
    w556408 R (hM.1.trans w202300), fun i j => w927711 (w789916 c2 (w822701 i j)) (by omega), fun k => ?_⟩
  refine Eq.mp (congrArg _ (funext fun x => ?_))
    (w927711 (w954601 (w915672 (.inr k.1)) (w915672 (.inl (k.1, .inl (.inr (k.2, none, none)))))) (show 1 + 1 ≤ B' by omega))
  simp only [coe g r M _ k (w372155 x).1, Sum.elim_inl, Sum.elim_inr, w066881, w097175, w544947, Option.elim, one_mul, w973183, w788783, cond]
  ring

end w056784.C.w216203

import P.M67859

set_option autoImplicit false
noncomputable section
namespace w837530.w695462
open w056784 w056784.C w810138 w299695 w299695.P w299695.w061498 Matrix Complex Filter Topology Finset
open w056784.C.w216203 hiding w560522 w992543
open w810138.w468798 (w541248 w612121 sym w074208 w624951)
open w920401 (w523590 w943200 w451596)
variable {g : ℕ}

def Box (τ : w300491 g) (z : w217210 g) (w : ℂ) : Prop := ∃ α : Fin g → ℝ, (∀ j, |α j| ≤ 3) ∧
  (fun i => (z i).im) = τ.map im *ᵥ α ∧ (∀ i, |(z i).re| ≤ 2 * (g + 2) ^ 2) ∧ |w.re| ≤ 2 * (2 * (g + 2) ^ 2)

theorem w560522 (w620623 : w496632) {τ : w300491 g} (h : w537918 τ) {z : w217210 g} {w : ℂ} (w279451 : Box τ z w) {K l : ℝ} (hK : K = 6 * (g + 2) ^ 2)
    (hl : 2 * ∑ i, ∑ j, |(τ i j).im| + 1 - w.im / K ^ 2 ≤ l) : w537918 (sym (w384715 (w074208 τ) ((K : ℂ)⁻¹ • z) (w / K ^ 2 + l * I))) := by
  obtain ⟨α, a1, a2, a3, w560602⟩ := w279451
  have w419095 : sym (w074208 τ) = τ := w809892 h.1
  have w586492 : (0 : ℝ) ≤ g := g.cast_nonneg
  have K0 : 0 < K := by rw [hK]; positivity
  refine (w620623 g _ _ _ (K⁻¹ • α)).2 (w419095.symm ▸ h) (fun i => ?_) ?_ (fun i => ?_) (funext fun i => ?_) ?_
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

theorem w992543 {M R b : ℕ} (w113447 : w299695.w767388 (g + 1) M b) (hb : b ≤ R) {n o : ℕ}
    (hn : n ≤ (g + 1) ^ 2 * M ^ (2 * g) + 2) (ho : o ≤ R * R + 1) : 2 * (6 * (g + 2) ^ 2) < M ∧ 9 * (R * R) ≤ E 4 R ∧
      o * (M ^ (g + g) * ((g + 1) * (g + 1)) + M ^ (g + g) * ((g + 1) * (g + 1)) + n) + o ≤ E 4 R := by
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
  have w802905 : Le 2 R o := (Le.add ((a 0).mul (a 0)) Le.v952775 : Le 2 R (R * R + 1)).v558824 ho
  have m1 : Le 2 R (M ^ (g + g) * ((g + 1) * (g + 1))) := (Le.v570375 (two_mul g ▸ m)).mul (g1.mul g1)
  have n1 : Le 4 R n := (Le.add (Le.mul (Le.pow g1 Le.v952775) (Le.v570375 m)) Le.v952775 : Le 4 R ((g + 1) ^ 2 * M ^ (2 * g) + 2)).v558824 hn
  exact ⟨by omega, up (w938564 hR (Le.mul Le.v952775 ((a 0).mul (a 0)) : Le 2 R (9 * (R * R))).mono),
    up (w938564 hR (((w802905.mono (k := 5)).mul (((m1.add m1).mono (k := 4)).add n1)).add (w802905.mono (k := 6))).mono)⟩

theorem gen (w664351 : w878967) (w075181 : w230998) (w410163 : w914625) (adj : w243231) (w055909 : w844193) (w104990 : v208488) (w620623 : w496632) (nz : w070671) (w077239 : w875138) (w628094 : w394847)
    (lim : w719631) {M b R : ℕ} (w113447 : w299695.w767388 (g + 1) M b) (hb : b ≤ R) {I N : Type} [Fintype I] [DecidableEq I] [Fintype N]
    (w151872 : Fintype.card I ≤ 9 * (R * R)) (cN : Fintype.card N ≤ R * R + 1) (y2 : w451596 4 (w176816 I)) {τ : (I → ℝ) → w300491 g}
    {Z : N × Bool → (I → ℝ) → w217210 g} {U : N × Bool → w929030 I} (w822701 : ∀ i j, w476770 (w176816 I) (3 * g + 9) fun x => τ x i j)
    (w574720 : ∀ k i, w476770 (w176816 I) (3 * g + 9) fun x => Z k x i) (w850106 : ∀ k, w476770 (w176816 I) (3 * g + 9) fun x => U k x) (w372155 : ∀ x, w537918 (τ x))
    (w279451 : ∀ k x, Box (τ x) (Z k x) (U k x)) (z0 : ∀ o x, Z (o, false) x = 0) (w179229 : ∀ o x, U (o, true) x = 0) (p0 : N)
    (u0 : ∀ x, U (p0, false) x = 0) : ∃ L₂, (∀ u ∈ w176816 I, u ∈ L₂) ∧ w451596 (E 4 R) L₂ ∧ w548221 L₂ 14 (E 4 R) ∧ (∀ x, w074208 (τ x) ∈ w583508 g) ∧
      (∀ o a, w476770 L₂ 1 fun x => w097175 M a (w074208 (τ x), (2 * Real.pi * Complex.I) • Z (o, true) x)) ∧
        ∀ o, w476770 L₂ 1 fun x => ex (U (o, false) x / 2) := by
  classical
  have hM1 : w435135 (g + 1) M := ⟨w113447.low, dvd_trans ⟨16, rfl⟩ w113447.dvd⟩
  have hM : w435135 g M := ⟨(w566885 3 (by omega)).trans w113447.low, hM1.2⟩
  obtain ⟨Λ, _, _, L, T, t1, t2, w823203, w748634, w874698, w673434, w105799⟩ := w104990.2 _ M b w113447
  obtain ⟨ν, _, den, w630743, w367541, w030712⟩ := w077239 g M hM
  have cs : ∀ n, Fintype.card (w612121 n) ≤ n * n := fun n => by
    simpa using Fintype.card_subtype_le fun p : Fin n × Fin n => p.1 ≤ p.2
  obtain ⟨n1, w570428, w074350⟩ := w992543 w113447 hb w630743 cN
  have w669257 : 65536 ≤ R := w113447.w641148.mono hb
  have w011638 : g + 1 ≤ R := w113447.w131021.trans hb
  have w202300 : M ≤ R := w113447.le.1.trans hb
  have w492462 : 65536 * R ≤ R * R := Nat.mul_le_mul_right R w669257
  have w694113 : E 3 b ≤ E 4 R := up (w689939 3 hb)
  have w033666 : E 4 b ≤ E 4 R := w689939 4 hb
  generalize E 4 R = B at w570428 w074350 w694113 w033666 ⊢
  choose Φ cf hΦ using w628094 g M _ hM1 n1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 6 * (g + 2) ^ 2 := ⟨_, rfl⟩
  have K1 : ((6 * (g + 2) ^ 2 : ℕ) : ℝ) = K := by rw [hK]; push_cast; rfl
  have K0 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by rw [hK]; positivity)
  rw [← ofReal_natCast, K1] at hΦ
  have w419095 : ∀ x, sym (w074208 (τ x)) = τ x := fun x => w809892 (w372155 x).1
  have w293067 : ∀ x, w074208 (τ x) ∈ w583508 g := fun x => w104990.1 _ _ ((w419095 x).symm ▸ w372155 x)
  have w083718 : ∀ k x, (w074208 (τ x), (2 * Real.pi * Complex.I) • Z k x) ∈ w504786 g M := fun k x =>
    let ⟨α, a1, a2, _⟩ := w279451 k x; ⟨w293067 x, nz g M hM _ (w293067 x) _ α a1 ((w419095 x).symm ▸ a2)⟩
  have w247127 : ∀ p, w476770 (w176816 I) (3 * g + 9) fun x => w074208 (τ x) p := fun p => w822701 _ _
  have w187560 : ∀ (z : ℂ) k i, w476770 (w176816 I) (3 * g + 9) fun x => (z • Z k x) i := fun z k i => w936598 z (w574720 k i)
  have w392929 : ∀ k, w476770 (w176816 I) (3 * g + 9) fun x => U k x / K ^ 2 := fun k => by
    simpa only [div_eq_inv_mul] using w936598 ((K : ℂ) ^ 2)⁻¹ (w850106 k)
  have pc := fun k a => w866799 (fun p => (w347708 w055909 (w247127 p) y2).1) (fun i => (w347708 w055909 (w187560 _ k i) y2).1)
    fun x => (w030712 a).1 _ (w083718 k x)
  have w855738 := fun k => w174718 (w347708 w055909 (w850106 k) y2).1
  have hs := fun x k l h => w555021 w664351 (w104990.1 _ _ (w560522 w620623 (w372155 x) (w279451 k x) (l := l) hK h))
  obtain ⟨L₁, a1, a2, a3, -⟩ := (w055909 I (w176816 I) 0 0 0 0).2.2.2.2 _ fun (a : (N × Bool) × w463224 g M) x =>
    ex (U a.1 x / 2) * w097175 M a.2 (w074208 (τ x), (2 * Real.pi * Complex.I) • Z a.1 x)
  have s1 : ∀ a : (N × Bool) × w463224 g M, w818587 fun x =>
      ex (U a.1 x / 2) * w097175 M a.2 (w074208 (τ x), (2 * Real.pi * Complex.I) • Z a.1 x) :=
    fun a k => ((w855738 a.1).1 k).mul ((pc a.1 (.inl (.inr a.2))).1 k)
  have w456038 := lim I Λ _ _ _ L L₁ 10 B T
    (fun q k x => w384715 (w074208 (τ x)) ((K : ℂ)⁻¹ • Z k x) (U k x / K ^ 2 + (-Real.log q / Real.pi : ℝ) * Complex.I))
    (fun q a v => Real.exp (Real.pi * (-Real.log q / Real.pi) * K ^ 2) * ∑ d, cf a d * w097175 M d (v, 0)) _
    (fun a p => Φ a.2 (w384715 (w074208 (τ p.1)) ((K : ℂ)⁻¹ • Z a.1 p.1) (U a.1 p.1 / K ^ 2), p.2))
    (by omega) (w461929 t2 w694113) w823203 (by omega) (by
      simp only [Fintype.card_prod, Fintype.card_bool]; omega)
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
      obtain ⟨h, hh⟩ : ∃ h : (I → ℝ) → ℝ, h = fun x => 2 * ∑ i, ∑ j, |(τ x i j).im| + 1 - (U k x).im / K ^ 2 :=
        ⟨_, rfl⟩
      have ch : Continuous h := hh ▸ ((continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (continuous_im.comp ((w347708 w055909 (w822701 _ _) y2).1 0).continuous).abs)).add continuous_const).sub
          ((continuous_im.comp ((w347708 w055909 (w850106 k) y2).1 0).continuous).div_const _)
      filter_upwards [(ch.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (lt_add_one (h x₀)),
        continuous_snd.continuousAt.eventually_lt continuousAt_const (Real.exp_pos (-((h x₀ + 1) * Real.pi)))] with p p1 p2 p0
      have hl : h p.1 ≤ -Real.log p.2 / Real.pi := p1.le.trans ((le_div_iff₀ Real.pi_pos).2
        (le_neg.1 ((Real.log_le_iff_le_exp p0).2 p2.le)))
      rw [hh] at hl
      refine ⟨w874698 _ (w560522 w620623 (w372155 _) (w279451 k _) hK hl), fun a => Eq.trans ?_ ((hΦ a _ _ _).2 _ (hs _ k _ hl))⟩
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, neg_neg, Real.exp_log p0]) a1
  obtain ⟨L₂, c1, c2, w915672, w905775⟩ := (w055909 I (w176816 I) B 0 0 0).2.2.2.2 (N × ((w463224 g M ⊕ w463224 g M) ⊕ ν) ⊕ N)
    (Sum.elim (fun a x => Sum.elim (w066881 M) (fun a p => (den a p)⁻¹) a.2
      (w074208 (τ x), (2 * Real.pi * Complex.I) • Z (a.1, true) x)) fun o x => ex (U (o, false) x / 2))
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have m1 : ∀ o a, w476770 L₁ 1 fun x => w066881 M a (w074208 (τ x), (2 * Real.pi * Complex.I) • Z (o, true) x) := by
    rintro o (a | a)
    · simpa only [z0, u0, smul_zero, x0, one_mul, w066881,
        Sum.elim_inl] using a3 ((p0, false), a)
    · simpa only [w179229, x0, one_mul, w066881, Sum.elim_inr] using a3 ((o, true), a)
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
        simp only [z0, smul_zero, w097175, e, mul_left_comm (z _), ← mul_sum, ← mul_div_assoc (z _), ← sum_div,
          ← hz 1 (w660314 w664351) _ (w555021 w664351 (w293067 x)), Sum.elim_inr]
        rw [mul_comm, P.w744651, div_self (w273378 w410163 hM (w293067 x) 0)])
    fun f hf => (c1 f hf).imp_left (a2 f)
  exact ⟨L₂, c2, (w905775 (w080211 y2 (by omega)) (by
    rintro (a | o)
    · refine ⟨(pc _ _).1, fun j => ?_⟩
      have d := fun ξ => show w476770 L₂ (M * 1) fun x => fderiv ℂ (Sum.elim (w066881 M) (fun a p => (den a p)⁻¹) a.2)
          (w074208 (τ x), (2 * Real.pi * Complex.I) • Z (a.1, true) x) ξ by
        obtain ⟨P, p1, p2⟩ := (w030712 a.2).2 ξ
        rw [funext fun x => p2 _ (w083718 (a.1, true) x)]
        exact (w055909 I L₂ 1 M 0 0).2.2.2.1 _ _ P (fun b => w915672 (.inl (a.1, b))) p1
      rw [Sum.elim_inl, (pc (a.1, true) a.2).2 j]
      exact w927711 (w250940 (w128497 _ fun p => w954601 (w789916 c2 ((w347708 w055909 (w247127 p) y2).2 j)) (d _))
        (w128497 _ fun i => w954601 (w789916 c2 ((w347708 w055909 (w187560 _ _ i) y2).2 j)) (d _))) (by omega)
    · refine ⟨(w855738 _).1, fun j => ?_⟩
      rw [Sum.elim_inr, (w855738 (o, false)).2 j]
      exact w927711 (w936598 _ (w954601 (w915672 (.inr o)) (w789916 c2 ((w347708 w055909 (w850106 _) y2).2 j)))) (by omega))), w475049, w293067,
    fun o a => w915672 (.inl (o, .inl (.inr a))), fun o => w915672 (.inr o)⟩

end w837530.w695462

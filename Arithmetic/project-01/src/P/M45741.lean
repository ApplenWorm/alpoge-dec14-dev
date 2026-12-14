import P.M87861
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.K
open MvPolynomial Module
open E291425 (w687479)
open w955610 (w001567 Over w874281)
open w955610.D w955610.w803503 Set
variable {N L W c₀ p₀ : ℕ}
theorem w232604 {W G U H u x : ℝ} (w : 2 ≤ W) (g : 1 ≤ G) (w383021 : 1 ≤ U) (h : U ≤ H) (x0 : 0 ≤ x) (w838305 : x ≤ 2) (hu : u ≤ W * H) :
    x * U + G * (U + u) ≤ G * W ^ 3 * H := by
  have a : H ≤ W * H := le_mul_of_one_le_left (by linarith) (by linarith)
  have b : W * H ≤ G * (W * H) := le_mul_of_one_le_left (by linarith) g
  have c : G * (U + u) ≤ G * (W * H + W * H) := by gcongr; linarith
  have d : 4 * (G * (W * H)) ≤ W ^ 2 * (G * (W * H)) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  nlinarith
theorem w006725 {R n : ℕ} (r : 2 ≤ R) (h : n ≤ R + 1) : (1 + 1 / (R : ℝ)) ^ n * (n + 1) ≤ 16 * R := by
  have r' : (2 : ℝ) ≤ R := by exact_mod_cast r
  have h' : (n : ℝ) ≤ R + 1 := by exact_mod_cast h
  have a : (1 + 1 / (R : ℝ)) ^ n ≤ Real.exp 1 ^ 2 := by
    refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) n).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp, mul_one_div, div_le_iff₀ (by linarith)]
    push_cast; linarith
  have b : Real.exp 1 ^ 2 ≤ 8 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  exact (mul_le_mul (a.trans b) (show (n : ℝ) + 1 ≤ 2 * R by linarith) (by positivity) (by norm_num)).trans_eq (by ring)
theorem w045119 (w845117 : w473181) {E D θ} (μ : w693077 E p₀ D θ) (c ψ) (a b a' b' : Fin N → w687479) :
    μ.v641011 c ψ a b' ≤ μ.v641011 c ψ a b + μ.v641011 c ψ a' b + μ.v641011 c ψ a' b' := by
  obtain ⟨d1, d2, -⟩ := w845117 E p₀ D θ μ
  exact (d2 _ _ _).trans (add_le_add ((d2 _ _ _).trans (add_le_add le_rfl (d1 _ _).le)) le_rfl)
def w588463 {Ω : Type} [Field Ω] [Algebra w687479 Ω] (P : w287700 N) (k : ℕ) (ξ η : Fin N → Ω) : Prop :=
  v658437 ξ ∧ v658437 η ∧ w662836 (w929671 P k) (Sum.elim ξ η)
def w062698 {Ω : Type} [Field Ω] [Algebra w687479 Ω] (P : w287700 N) (k : ℕ) (η η' : Fin N → Ω) : Prop := ∃ ξ, w588463 P k ξ η ∧ w588463 P k ξ η'
theorem v872073 (int : w397049) (hq : w686478) (w845117 : w473181) (w336717 : w818606) (w750059 : w933428) (N n₀ ρ σ : ℕ) (w288486 : 1 ≤ ρ) : ∃ L k₁ k₂ : ℕ, n₀ ≤ L ∧
    ∀ W c₀ p₀ (w : w875043 N L W c₀ p₀) (J : Type) [Fintype J] (w175595 : J → w.μ.X → w687479) (ψ : J → _) (P₀ : w287700 N) (T k : ℕ)
    (Ω : Type) [Field Ω] [Algebra w687479 Ω] [IsAlgClosed Ω], N ≤ W → w224615 w.f L W w.U → w224615 w.f' L W w.U → c₀ ≤ σ → T ≤ W ^ ρ →
    w035300 (w929671 P₀ T) N → Fintype.card J ≤ W ^ σ → (∀ j, ∃ B, w043594 w.E (W ^ σ) (ψ j) B ∧ B ≠ 0) →
    (∀ a b, w.Dg a b → ∀ j, w.μ.v641011 (w175595 j) (ψ j) a b ≤ 0) → (∀ a b, (∃ b₀, w.Dg a b₀) → v364617 w.f' 0 n₀ b →
      v679732 (w059429 w.f' 0 b n₀) ≤ w.U + w.U → (∀ j, w.μ.v641011 (w175595 j) (ψ j) a b ≤ 1 / (W ^ σ : ℕ)) → P₀ a b) →
    (∀ q : w047994 N, q ≠ 0 → q.totalDegree ≤ W ^ k₂ → ∃ a, (∃ b, w.Dg a b) ∧ eval a q ≠ 0) →
    (∀ ξ η : Fin N → Ω, w588463 w.Dg k ξ η → w582796 ξ η (W ^ k₁) w.Dg) → ∀ n ≤ W ^ ρ, ∀ ξ w009972 η : Fin N → Ω, w588463 w.Dg k ξ w009972 →
      w283858 (w062698 w.Dg k) n w009972 η → v658437 η ∧ w662836 (w929671 P₀ T) (Sum.elim ξ η) ∧ w380327 ξ η (W ^ k₁) fun a b => (∃ b₀, w.Dg a b₀) →
        v679732 b ≤ w.U + w.U ∧ ∀ j, w.μ.v641011 (w175595 j) (ψ j) a b ≤ 1 / (W ^ σ : ℕ) := by
  obtain ⟨c₃, w336717⟩ := w289716 w336717 N
  obtain ⟨w319233, w750059⟩ := w600242 w750059 N
  obtain ⟨c₆, path⟩ := v899362 int N
  obtain ⟨n', en⟩ : ∃ a, a = (σ + ρ + 2) * c₃ + n₀ := ⟨_, rfl⟩
  obtain ⟨c', w382967⟩ : ∃ a, a = ρ + 4 + (ρ * w319233 + 3) * 3 := ⟨_, rfl⟩
  obtain ⟨L, eL⟩ : ∃ a, a = n' + (c' + 1) := ⟨_, rfl⟩
  obtain ⟨k₁, w568829⟩ : ∃ a, a = 2 * L * w319233 + 3 * L + 2 * n' * c₃ + σ + 3 := ⟨_, rfl⟩
  refine ⟨L, k₁, (k₁ + 3) * c₆, by omega, fun W c₀ p₀ w J _ w175595 ψ P₀ T k Ω _ _ _ hN s s' hσ hT w573381 cd w737277 w796129 bas gen r1 => ?_⟩
  haveI := w.fin
  have h := s.two
  have w383021 := s.one
  have w187560 : (2 : ℝ) ≤ W := by exact_mod_cast h
  have w750049 : ∀ {t}, ρ ≤ t → w943908 (w929671 P₀ T) (W ^ t) := fun l _ p => p.1.trans (hT.trans (w181628 h l))
  have hx : ∀ (a : Fin N → w687479) (H : ℝ), w.U ≤ H → (∀ l, v154339 (a l) ≤ H) → v679732 a ≤ W * H := fun a H u l =>
    ((hq.2.1 N a).2.2 H l).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hN) (by linarith))
  have w807418 : ∀ {f : ℕ → E291425.v838904 w687479 N}, w224615 f L W w.U → ∀ a, v364617 f 0 L a → v679732 (w059429 f 0 a L) ≤ W * (W ^ c' * w.U) →
      v679732 (w059429 f 0 a n') ≤ w.U + w.U := fun s a o e => s.w807418 (c' + 1) (by omega) (o.le eL.ge) (by
        rw [← eL, pow_succ', mul_assoc]; linarith)
  have l' : 0 + n' ≤ L := by omega
  have w942729 : ∀ {f : ℕ → E291425.v838904 w687479 N}, w224615 f L W w.U → ∀ a, v364617 f 0 L a → v679732 (w059429 f 0 a L) ≤ W * (W ^ c' * w.U) →
      w943200 (v858917 f 0 n') (w.U + w.U) a := fun s a o e => s.w942729 l' (o.le (by omega)) (w807418 s a o e)
  have dl : ∀ a, (∃ b, w.Dg a b) → v364617 w.f 0 L a ∧ v679732 (w059429 w.f 0 a L) ≤ w.U := fun a ⟨b, d⟩ =>
    ⟨(w.dg a b d).1, ((w.dg a b d).2.2 L le_rfl).1⟩
  obtain ⟨x, ex⟩ : ∃ x : ℝ, x = 1 + 1 / (W ^ ρ : ℕ) := ⟨_, rfl⟩
  obtain ⟨δ, w333905⟩ : ∃ x : ℝ, x = 1 / (W ^ (σ + ρ + 2) : ℕ) := ⟨_, rfl⟩
  obtain ⟨G, w659517⟩ : ∃ x : ℝ, x = W ^ (ρ * w319233) := ⟨_, rfl⟩
  have w979360 : 1 ≤ G := w659517 ▸ one_le_pow₀ (by linarith)
  have w678882 : (2 : ℝ) ≤ (W ^ ρ : ℕ) := by exact_mod_cast w616653 h w288486
  have x1 : 1 ≤ x := ex ▸ le_add_of_nonneg_right (by positivity)
  have w838305 : x ≤ 2 := by have := (div_le_one (by linarith)).2 (one_le_two.trans w678882); linarith
  have δ0 : 0 ≤ δ := by rw [w333905]; positivity
  have w930011 : ∀ n ≤ W ^ ρ, 3 * n * δ + δ ≤ 1 / (W ^ σ : ℕ) := fun n hn => by
    have : 3 * n + 1 ≤ W ^ (ρ + 2) := by have := w616653 h w288486; rw [pow_add]; nlinarith [Nat.mul_le_mul h h]
    rw [← add_one_mul, w333905, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast w019502 h this le_rfl (by omega)
  have n1 := fun H u => w232604 (H := H) (u := u) w187560 w979360 w383021 (x := x)
  have w413276 : 1 ≤ G * W ^ 3 := one_le_mul_of_one_le_of_one_le w979360 (one_le_pow₀ (by linarith))
  have w570428 : ∀ n ≤ W ^ ρ + 1, x ^ n * (n + 1) * (G * W ^ 3 * (G * W ^ 3 * (G * W ^ 3 * w.U))) ≤ W ^ c' * w.U := fun n hn => by
    have : (2 : ℝ) ^ 4 ≤ W ^ 4 := pow_le_pow_left₀ (by norm_num) w187560 4
    refine (mul_le_mul_of_nonneg_right ((ex ▸ w006725 (w616653 h w288486) hn).trans (mul_le_mul_of_nonneg_right
      (show (16 : ℝ) ≤ W ^ 4 by linarith) (by positivity))) (by positivity)).trans_eq ?_
    rw [w382967, w659517]; push_cast; ring
  generalize G * W ^ 3 = Q at n1 w413276 w570428
  have u1 : w.U ≤ Q * w.U := le_mul_of_one_le_left (by linarith) w413276
  have w780697 : Q * w.U ≤ Q * (Q * w.U) := le_mul_of_one_le_left (by linarith) w413276
  have w991243 : Q * (Q * w.U) ≤ Q * (Q * (Q * w.U)) := le_mul_of_one_le_left (by linarith) w413276
  have u4 : w.U ≤ W * w.U := le_mul_of_one_le_left (by linarith) (by linarith)
  have w766109 : 0 ≤ x * w.U := by positivity
  have w074350 := n1 _ _ (u1.trans w780697) (by linarith) w838305 le_rfl
  obtain ⟨H, H0, H1, H2⟩ : ∃ H : ℕ → ℝ, (∀ n, Q * (Q * (Q * w.U)) ≤ H n) ∧ (∀ n ≤ W ^ ρ + 1, H n ≤ W ^ c' * w.U) ∧
      ∀ n, x * H n + Q * (Q * (Q * w.U)) ≤ H (n + 1) := ⟨_, fun n => le_mul_of_one_le_left (by linarith)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ x1) (by simp)), w570428, fun n => by
      have := le_mul_of_one_le_left (show 0 ≤ Q * (Q * (Q * w.U)) by linarith) (one_le_pow₀ x1 (n := n + 1))
      push_cast; rw [pow_succ] at this ⊢; linarith⟩
  have w801816 := (H0 0).trans (H1 0 (by omega))
  clear w570428
  generalize (W : ℝ) ^ c' * w.U = M at w807418 w942729 H1 w801816
  have w287050 : W * (Q * (Q * w.U)) ≤ W * M := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have w886201 : W * w.U ≤ W * (Q * (Q * w.U)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have w478572 : ∀ n u, u ≤ W * (Q * (Q * w.U)) → x * H n + G * (w.U + u) ≤ H (n + 1) := fun n u hu => by
    linarith [H2 n, mul_le_mul_of_nonneg_left (add_le_add (le_refl w.U) hu) (zero_le_one.trans w979360)]
  let w300491 : ℝ → ℝ → w287700 N := fun t β a b => (∃ b₀, w.Dg a b₀) ∧ v364617 w.f' 0 L b ∧ (∀ l, v154339 (w059429 w.f' 0 b L l) ≤ t) ∧
    ∀ j, w.μ.v641011 (w175595 j) (ψ j) a b ≤ β
  have d := s.w624794 l'
  have d' := w943659 h d.2 (b := c₃) le_rfl
  have exs : ∀ (ξ η : Fin N → Ω) (t β : ℝ), w.U ≤ t → t ≤ M → β ≤ 1 / (W ^ σ : ℕ) → v658437 ξ → v658437 η → w582796 ξ η (W ^ k₁) (w300491 t β) →
      w662836 (w929671 P₀ T) (Sum.elim ξ η) ∧ w380327 ξ η (W ^ k₁) fun a b => v364617 w.f' 0 L b ∧
        (∀ l, v154339 (w059429 w.f' 0 b L l) ≤ x * t + G * (w.U + v679732 (w059429 w.f 0 a L))) ∧ (v679732 (w059429 w.f 0 a L) ≤ W * M →
          (∀ l, v154339 (w059429 w.f' 0 b L l) ≤ M) → ∀ j, w.μ.v641011 (w175595 j) (ψ j) a b ≤ β + δ) := fun ξ η t β t1 t2 w747348 i i' g => by
    have w582664 : ∀ a b, w300491 t β a b → v679732 (w059429 w.f' 0 b L) ≤ W * M := fun a b p => hx _ M (t1.trans t2) fun l => (p.2.2.1 l).trans t2
    have o := (g.mono (fun a b p => bas a b p.1 (p.2.1.le (by omega)) (s'.w426179 (by linarith) l' (p.2.1.le (by omega))
      (w807418 s' b p.2.1 (w582664 a b p)) (by omega)) fun j => (p.2.2.2 j).trans w747348) (hT.trans (w181628 h (by omega)))).on
    refine ⟨o, ((w750059 _ _ _ L W L ρ w.U t Ω ξ η s s' (w.w796497 (by omega)) le_rfl w288486 (by omega) (by linarith) (w750049 le_rfl)
      (w573381.w109963 i o) i (w573381.eq i i' o ▸ w509514 _) (g.mono (fun a b p => ⟨(dl a p.1).1, p.2.1, (dl a p.1).2, p.2.2.1⟩)
        (w181628 h (by omega)))).v873474 (w336717 _ _ _ _ w.μ _ _ Ω ξ η (W ^ (σ + ρ + 2)) _ β J w175595 ψ (w616653 h (by omega))
      ((w943659 h le_rfl (by omega)).trans d.1) (w.w796497 l') (w.w799940.1.trans (Nat.le_self_pow (by omega) W)) (by linarith)
      (w.w315701 h (by omega)) i (fun j => (w737277 j).imp fun B ⟨⟨A, a1, a2, a3, w560602, w531508⟩, n⟩ => ⟨⟨A, a1, a2,
        a3.trans (w181628 h (by omega)), w560602.trans (w181628 h (by omega)), w531508⟩, mt (algebraicIndependent_iff.1 i' B) n⟩)
      (g.mono (fun a b p => ⟨w942729 s a (dl a p.1).1 (by linarith [(dl a p.1).2]), w942729 s' b p.2.1 (w582664 a b p), p.2.2.2⟩)
        (d'.trans (w181628 h (by omega)))))).mono (fun a b ⟨p, q⟩ => ⟨p.2.1, by rw [ex, w659517]; exact p.2.2, fun y z =>
          w333905 ▸ q (w942729 s a p.1 y) (w942729 s' b p.2.1 (hx _ M (t1.trans t2) z))⟩) (w571527 h le_rfl (w019502 h cd d' le_rfl) (by omega))⟩
  have w586492 : ∀ (ξ η : Fin N → Ω) t β, w.U ≤ t → 0 ≤ β → w588463 w.Dg k ξ η → w582796 ξ η (W ^ k₁) (w300491 t β) := fun ξ η t β a b r =>
    (r1 ξ η r).mono (fun x y p => ⟨⟨y, p⟩, (w.dg _ _ p).2.1, fun l => ((hq.2.1 N _).2.1 l).trans
      (((w.dg _ _ p).2.2 L le_rfl).2.1.trans a), fun j => (w796129 _ _ p j).trans b⟩) le_rfl
  have e0 := fun (ξ η : Fin N → Ω) (r : w588463 w.Dg k ξ η) => exs ξ η w.U 0 le_rfl (by linarith) (by positivity) r.1 r.2.1
    (w586492 ξ η _ _ le_rfl le_rfl r)
  have main : ∀ n ≤ W ^ ρ, ∀ ξ w009972 η : Fin N → Ω, w588463 w.Dg k ξ w009972 → w283858 (w062698 w.Dg k) n w009972 η →
      v658437 η ∧ w582796 ξ η (W ^ k₁) (w300491 (H n) (3 * n * δ)) := fun n => by
    have base : ∀ n (ξ η : Fin N → Ω), w588463 w.Dg k ξ η → v658437 η ∧ w582796 ξ η (W ^ k₁) (w300491 (H n) (3 * n * δ)) := fun n ξ η r =>
      ⟨r.2.1, w586492 ξ η _ _ (by linarith [H0 n]) (by positivity) r⟩
    induction n with
    | zero => rintro - ξ η _ r rfl; exact base 0 ξ η r
    | succ n ih =>
      rintro hn ξ w009972 η r (rfl | ⟨η₁, ⟨w005195, r', r''⟩, p⟩)
      · exact base _ ξ w009972 r
      obtain ⟨i, g⟩ := ih (by omega) w005195 η₁ η r'' p
      obtain ⟨w802905, s1⟩ := e0 ξ w009972 r
      obtain ⟨w538570, s2⟩ := e0 w005195 w009972 r'
      obtain ⟨w179563, w624511⟩ := exs w005195 η _ _ (by linarith [H0 n]) (H1 n (by omega)) (by linarith [w930011 n (by omega)]) r'.1 i g
      have w886459 := (w750059 _ _ _ L W L ρ w.U w.U Ω w009972 w005195 s' s (w.w796497 (by omega)).symm le_rfl w288486 (by omega) (by linarith)
        (by rintro _ ⟨q, hq, rfl⟩; exact (totalDegree_rename_le _ _).trans (w750049 le_rfl q hq)) (w573381.w109963 r'.1 w538570).swap r.2.1
        (w573381.eq r'.1 r.2.1 w538570 ▸ w509514 _) ((r1 _ _ r').swap.mono (fun b a p => ⟨(w.dg _ _ p).2.1, (w.dg _ _ p).1,
          ((w.dg _ _ p).2.2 L le_rfl).2.1, fun l => ((hq.2.1 N _).2.1 l).trans (dl a ⟨b, p⟩).2⟩) (w181628 h (by omega)))).swap
      rw [← ex, ← w659517] at w886459
      have w219224 : W ^ k₁ ≤ W ^ (k₁ + 1) := w181628 h (by omega)
      refine ⟨i, (path (W ^ (k₁ + 3)) (W ^ (k₁ + 1)) _ _ Ω ξ w009972 w005195 η _ _ _ _ (w616653 h (by omega)) (w750049 (by omega))
        ((add_assoc _ _ _).trans_le (w571527 h (w571527 h le_rfl le_rfl (c := k₁ + 2) (by omega))
          (w571527 h le_rfl le_rfl (c := k₁ + 2) (by omega)) (by omega))) w573381 r.1 r.2.1 r'.1 i w802905 w538570 w179563
        (s1.mono (fun _ _ p => p) w219224) ((s2.v873474 w886459).mono (fun _ _ p => p) (w571527 h le_rfl le_rfl (by omega)))
        (w624511.mono (fun _ _ p => p) w219224) fun q a b => gen q a (b.trans_eq (pow_mul _ _ _).symm)).mono
        (fun a b' ⟨D, b, a', p1, ⟨p2, w182631⟩, w042049⟩ => ?_) le_rfl⟩
      have w253539 := (dl a D).2
      have w223984 := fun l => (p1.2.1 l).trans (n1 _ _ le_rfl (by linarith) w838305 (w253539.trans u4))
      have y2 := hx _ _ (u1.trans w780697) fun l => (w182631.2.2 l).trans (n1 _ _ u1 (by linarith) w838305 (hx _ _ u1 w223984))
      have w501625 := fun l => (w042049.2.1 l).trans (w478572 n _ y2)
      have w822701 := fun l => (w223984 l).trans (show _ ≤ M by linarith)
      refine ⟨D, w042049.1, w501625, fun j => (w045119 w845117 _ _ _ a b a' b').trans ?_⟩
      have := p1.2.2 (by linarith) w822701 j
      have := p2.2.2 (by linarith) w822701 j
      have := w042049.2.2 (by linarith) (fun l => (w501625 l).trans (H1 _ (by omega))) j
      push_cast; linarith
  intro n hn ξ w009972 η r p
  obtain ⟨i, g⟩ := main n hn ξ w009972 η r p
  obtain ⟨o, t⟩ := exs ξ η _ _ (by linarith [H0 n]) (H1 n (by omega)) (by linarith [w930011 n hn]) r.1 i g
  refine ⟨i, o, t.mono (fun a b p D => ?_) le_rfl⟩
  have w253539 := (dl a D).2
  have w501625 := fun l => (p.2.1 l).trans ((w478572 n _ (by linarith)).trans (H1 _ (by omega)))
  exact ⟨(w942729 s' b p.1 (hx _ M (by linarith) w501625)).2.1, fun j => (p.2.2 (by linarith) w501625 j).trans (w930011 n hn)⟩

end w901613.K

import P.M66530
import P.M79764
import P.M76325
import P.M60430
import P.M99017
import P.M77839
import P.M92669

set_option autoImplicit false
noncomputable section
namespace w399838.w651187
open w581521 Matrix MvPolynomial w399838.B w693945
open w810138 (w300491 w006465 w217070 w478944 w814753 w529675)
open w299695 (E)
open w569026.w725121 (w484330)
attribute [local irreducible] w399838.A w299695.E
theorem w676590 (j : ℕ) : Monotone (A j) := by unfold A; exact (ack_mono_right 6).iterate j
theorem w062442 {R a j k x : ℕ} (w774495 : w524132 R) (h : a ≤ E j x) (u : x ≤ A k R) (l : j ≤ 999 := by decide) : a ≤ A (3 + k) R :=
  (v663444 (w641148 w774495) (h.trans (w299695.w689939 j u)) l).trans_eq w400815
theorem w402753 {D : w063846} {Λ s} (l : Λ ≤ D.w499190 3) (h : v185394 D.L D.y₀ Λ s) : w926680.w816164 D Λ s := by
  obtain ⟨-, T, t1, t2⟩ := h
  choose f f1 f2 using fun q : D.w499190 3 ⧸ Λ.subgroupOf (D.w499190 3) => t2 _ (w569026.w725121.v905798 q.out.2)
  have i : Function.Injective fun q => (⟨f q, f1 q⟩ : T) := fun q q' e => by
    have := mul_mem (inv_mem (f2 q)) (f2 q')
    rw [show f q = f q' from congrArg Subtype.val e, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    exact q.out_eq.symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 this)).trans q'.out_eq)
  have := Finite.of_injective _ i
  exact ⟨l, Nat.card_pos, (Nat.card_le_card_of_injective _ i).trans (by simpa using t1)⟩
theorem w825111 {κ : Type} {n : ℕ} (n0 : 0 < n) {a a' : κ → ℂ} {t : ℂ} (t0 : t ≠ 0) (h : a ≠ 0)
    (e : ∀ I : Fin n → κ, ∏ l, a' (I l) = t * ∏ l, a (I l)) : w478944 a a' := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 n0
  obtain ⟨o, (u : a o ≠ 0)⟩ := Function.ne_iff.1 h
  have k := fun i => e (Fin.cons i fun _ => o)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_fin] at k
  have v : a' o ^ n ≠ 0 := right_ne_zero_of_mul ((k o).trans_ne (mul_ne_zero t0 (mul_ne_zero u (pow_ne_zero _ u))))
  exact ⟨t * a o ^ n / a' o ^ n, div_ne_zero (mul_ne_zero t0 (pow_ne_zero _ u)) v, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v, k]; ring⟩
theorem w768869 {g p : ℕ} {D : w063846} {τ : _ → w300491 g} {𝒥} (h : w926680.w385834 D 1 τ p 1 𝒥) (b : ℕ) : w926680.w385834 D 1 τ (p * b) b (𝒥 ^ b) :=
  ⟨⟨(v568754.w499379 D).pow_mem h.w499379.1 b, h.w499379.2⟩, let ⟨C, c, e⟩ := h.w225675; ⟨C ^ b, pow_pos c b, fun y u => by
    rw [← mul_pow, ← pow_one (Matrix.det _), ← e y u, Pi.pow_apply, norm_pow]; ring⟩, fun γ a δ c d e y u => by
      have := congrArg (· ^ b) (h.eqv γ a δ c d e y u)
      simpa only [mul_pow, pow_one, ← pow_mul, Pi.pow_apply] using this⟩

theorem w703304 (on : w174642.w242089) : w440744 := by
  rintro w481204 bal w026007 w001567 w671916 mul w111155 w538541 w911302 w065570 sep val F w983202 D R₀ s w942729 ⟨g₀, a1, m₀, a2, c₀, h1, h2, -⟩ B l M w234606
  replace s := w899648 s l
  have b₀ := s.1
  have ht : ∀ {q : ℚ}, w123946 R₀ q → w384056 (A 1 B) q := fun h =>
    ⟨v381367 ((Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (w718058 h).2)).trans l), v381367 ((w718058 h).1.trans l)⟩
  have n0 : w623087 D (A 1 B) := ⟨w641148 b₀, (w899648 s (v381367 le_rfl)).2.1, _, w964983.P.w350410, fun i => by
    have := (K.v783589.w085240 B _ (K.w891315.w174985 Complex.ofRealHom (s.2.2 (i, ())))).1
    exact ((Complex.norm_real _).ge.trans this).trans (by exact_mod_cast w693945.ad b₀ (j := 0) (v381367 le_rfl) (w220534 b₀ (a := 1) (by decide)))⟩
  obtain ⟨g, m, c, q, q0, w087246, cs, w283160⟩ := bal D g₀ m₀ c₀ _ n0 ⟨v381367 (a1.trans l), v381367 (a2.trans l), fun _ _ _ => ht (h1 _ _ _),
    fun _ _ _ => ht (h2 _ _ _)⟩
  obtain ⟨y, u, tr, -⟩ := w481204 D _ n0
  choose! τ w384715 using on g _ m _ _ c D.mem
  have r1 : E 8 (A 1 B) ≤ A 4 B := w062442 b₀ le_rfl le_rfl
  have w553964 : w299695.w499190 g ≤ A 7 B := w249014 b₀ ((ack_le_ack (Nat.le_succ 5) (w693945.ad b₀ (cs.1.trans r1) (w220534 b₀ (by decide)))).trans_eq w160126.symm)
  have w586492 := (w111155 g _ (Nat.factorial_pos _) dvd_rfl).1
  have w460362 : (0 : ℝ) < 1 / w810138.N.v040221 g := one_div_pos.2 (by exact_mod_cast w810138.N.w546157 g)
  have w293067 : ∀ k, w434890 g (A k (A 10 B)) := fun k => ⟨_, w460362, by rw [one_div, inv_inv]; exact_mod_cast v381367 (w062442 b₀ w586492.red.2.2 w553964),
    fun σ h => (w586492.red.1 σ h).imp fun _ => w586492.red.2.1 _⟩
  have n1 := n0.mono (up le_rfl : _ ≤ A 10 B)
  have c1 := w224898 cs (up r1 : _ ≤ A 10 B)
  replace w087246 : q ≤ A 10 B := up (w087246.trans r1)
  replace w553964 : w299695.w499190 g ≤ A 10 B := up w553964
  have w566685 : M ≤ A 10 B := v381367 w234606.2.2
  have ex : ∀ {a B'}, B ≤ B' → a ≤ A 99 (A 10 B') → a ≤ w733626 F B' := fun _ h => v651521 w983202 (i := 0) (h.trans_eq w400815)
  have w097175 : ∀ {B'}, B ≤ B' → A 10 B ≤ A 10 B' := fun h => w676590 10 h
  replace ex := And.intro (fun a => ex (a := a) le_rfl) fun B' (h : B ≤ B') => And.intro (w097175 h) fun a => ex (a := a) h
  clear w097175 r1 cs n0
  generalize A 10 B = R at *
  have w774495 : w524132 R := n1.1
  obtain ⟨B', w747348, w321856⟩ := w026007 D g m c R n1 c1 q τ q0 w283160 w384715
  obtain ⟨N, w314287, w966260, sp⟩ := sep D g m c _ (n1.mono (v381367 le_rfl)) (w224898 c1 (v381367 le_rfl)) (w293067 0) τ w384715
  replace w966260 := w062442 w774495 w966260 le_rfl
  replace w747348 := v663444 w774495 w747348
  obtain ⟨M', hM⟩ : ∃ M', M' = N * M * w299695.w499190 g := ⟨_, rfl⟩
  have M0 : 0 < M' := (Nat.mul_pos (Nat.mul_pos w314287 w234606.1) (Nat.factorial_pos _)).trans_eq hM.symm
  have w064955 : M' ≤ A 5 R := hM.trans_le (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  have w269440 : ((N * M : ℕ) : ℤ) ∣ (2 * M' : ℕ) := Int.natCast_dvd_natCast.2 (by rw [hM]; exact (dvd_mul_right _ _).mul_left 2)
  have w823203 : 3 ∣ M' := by rw [hM]; exact (w234606.2.1.mul_left N).mul_right _
  obtain ⟨w113447, hT⟩ := w111155 g M' M0 (by rw [hM]; exact dvd_mul_left _ _)
  clear hM
  obtain ⟨e, e1, w554041⟩ := w538541 g M' _ w113447 hT
  replace e1 : e ≤ A 38 R := e1.trans ((w676590 30 (w062442 w774495 le_rfl w064955)).trans_eq w400815)
  obtain ⟨w841755, cg⟩ := mul g M' _ w113447.w441847
  obtain ⟨𝒥, w456816⟩ := w671916 D g _ τ B' q y u w321856 tr
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (w473129 D.n), ∀ γ, γ ∈ Λ ↔ ∃ δ ∈ w006465 g M', w594461 τ γ δ :=
    ⟨(w926680.R.w682678 w321856 1 ⊓ (w006465 g M').comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _), fun γ =>
      ⟨by rintro ⟨a, ⟨m, m'⟩, rfl⟩; exact ⟨a.2, m', m.1, fun x hx => m.2.2.2 x (w035235 hx)⟩, fun ⟨δ, m', m⟩ =>
        ⟨(γ, δ), ⟨⟨m.1, fun _ _ => one_dvd _, (mul_one _).trans (one_mul _).symm, fun x hx => m.2 x hx.1⟩, m'⟩, rfl⟩⟩⟩
  have w011638 := c1.1
  have nR := n1.2.1.1
  have w674330 := w926680.U.w767663 (w402753 (fun γ h => ((hΛ γ).1 h).elim fun _ k => k.2.1) (v498322 (w001567 D g _ τ B' q (2 * M' ^ 2) (A 7 R) Λ
    (n1.mono (v381367 le_rfl)) w321856 (w293067 7) (v381367 w011638) (up w747348) (v381367 w087246) (by positivity) (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
    (fun γ h => ((hΛ γ).1 h).elim fun _ k => w926680.R.v905798 k.2.1) fun γ δ k t => (hΛ γ).2 ⟨δ, cg δ k, t⟩) (w062442 w774495 le_rfl le_rfl)))
    (w569026.w725121.w441847 w234606.1 w234606.2.1)
  have cd : Fintype.card (w529675 g M') ≤ A 6 R := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
  have w277002 : 0 < 8 * M' ^ 2 * (Fintype.card (w529675 g M')).factorial := by positivity
  have w583709 : 8 * M' ^ 2 * (Fintype.card (w529675 g M')).factorial ≤ A 9 R := by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
  have ev : Even (8 * M' ^ 2 * (Fintype.card (w529675 g M')).factorial) := ((show Even 8 by decide).mul_right _).mul_right _
  generalize 8 * M' ^ 2 * (Fintype.card (w529675 g M')).factorial = β at w841755 w277002 w583709 ev
  have sg := fun y u => (w384715 y u).1.1
  obtain ⟨_, -, w271445⟩ := w713648 w456816 sg
  replace w271445 := fun y u => pow_ne_zero β (w271445 y u).1
  obtain ⟨st, -, -, nz, -⟩ := w810138.w146316 g M' _ w113447.w441847
  obtain ⟨r, r1, ⟨ε⟩⟩ : ∃ r ≤ A 12 R, Nonempty (Fin r ≃ (Fin (2 * β) → w529675 g M')) := ⟨_, by
    rw [Fintype.card_fun, Fintype.card_fin]; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, ⟨(Fintype.equivFin _).symm⟩⟩
  have cn : ∀ y i, 𝒥 y ^ β * ∏ l, w814753 M' (τ y) (ε (ε.symm fun _ => i) l) = w926680.w514042 D τ M' β (𝒥 ^ β) y i := fun y i => by
    rw [ε.apply_symm_apply, Finset.prod_const, Finset.card_fin]; rfl
  have : A (3 + 7) R ≤ A 10 R := le_rfl
  refine ⟨Λ ⊓ D.w499190 M, inf_le_right, 2 * q * β, r, fun y i => 𝒥 y ^ β * ∏ l, w814753 M' (τ y) (ε i l), ⟨⟨w674330.1, w674330.2.1, ex.1 _ (w674330.2.2.trans
    (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495))⟩, ex.1 _ (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495), fun B₁ l₁ y cm => ?_⟩, ⟨fun i => w484330.2 ⟨?_, fun γ v y u => ?_⟩, by positivity, fun j f h => ?_⟩,
    fun x hx x' hx' ⟨t, t0, p⟩ => ?_⟩
  · obtain ⟨l₂, ex⟩ := ex.2 B₁ l₁
    replace cm : w561525.w145145 D (A 10 B₁) y := ⟨cm.1, w763140 cm.2 (v381367 le_rfl)⟩
    generalize A 10 B₁ = R' at l₂ ex cm
    replace w774495 : w524132 R' := w774495.trans l₂
    obtain ⟨k, w456038, w475049, -, t, t0, w303567⟩ := w554041 _ _ (val D g m c _ (n1.mono l₂) (w224898 c1 l₂) τ w384715 y cm)
    replace e1 := e1.trans (w676590 _ l₂)
    replace w583709 := w583709.trans (w676590 _ l₂)
    have : A 30 R' ≤ A 30 R' := le_rfl
    have w : (A 30 R' + 2) ^ e ≤ A 40 R' := by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
    obtain ⟨o, (v : _ ≠ (0 : ℂ))⟩ := Function.ne_iff.1 (nz _ (sg y cm.1.1))
    refine ⟨Function.ne_iff.2 ⟨ε.symm fun _ => o, (cn y o).trans_ne (mul_ne_zero (w271445 y cm.1.1) (pow_ne_zero _ v))⟩, t ^ (2 * β) / 𝒥 y ^ β,
      div_ne_zero (pow_ne_zero _ t0) (w271445 y cm.1.1), fun i => ?_⟩
    have := w060607.w924825 (s := .univ) (R := A 43 R') ((Finset.card_fin (2 * β)).trans_le (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)) fun l _ =>
      w400815 (j := 3) (k := 40) ▸ w911302 _ k _ (w641148 w774495) w456038.2.1 (w475049.trans w) (w303567 (ε i l)).1 (W.w249835.mono (w303567 _).2 (by exact_mod_cast w))
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] at this
    rw [← mul_assoc, div_mul_cancel₀ _ (w271445 y cm.1.1)]
    exact w060607.w758391 this (ex _ (up ((w060607.w461592 (w641148 w774495)).trans_eq w400815)))
  · have := w926680.U.w115154 w321856 (w768869 w456816 β) w113447.w441847 (P := ∏ l, X (ε i l)) (by
      simpa using IsHomogeneous.prod .univ _ (fun _ => 1) fun l _ => isHomogeneous_X ℂ (ε i l))
    simp only [map_prod, eval_X] at this
    exact this
  · obtain ⟨δ, w, t⟩ := (hΛ γ).1 v.1
    obtain ⟨s, -, e⟩ := (st δ).1 w _ (sg y u)
    have e2 := w498757 w456816 sg w113447.w441847 w823203 ev w841755 w t u e
    simp only [t.2 y u, e, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    linear_combination (∏ l, w814753 M' (τ y) (ε i l)) * e2
  · obtain ⟨C, k⟩ := w065570 g M' _ w113447.w441847 D _ τ B' q _ β _ w942729 w321856 (w768869 w456816 β) (D.w499190 3) 1 j f ⟨le_rfl, by simp⟩ (w484330.2 h)
    exact ⟨|C|, fun y u => (k y u).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg
      (norm_nonneg _)).2 fun i => (congrArg _ (cn y i)).ge.trans (norm_le_pi_norm (fun i => 𝒥 y ^ β * ∏ l, w814753 M' (τ y) (ε i l)) _)) j)
      (by positivity) (abs_nonneg C))⟩
  obtain ⟨δ, d, e⟩ := w113447.base.sep _ (sg x hx) _ (sg x' hx') (w825111 (n := 2 * β) (by positivity) (div_ne_zero (mul_ne_zero t0 (w271445 x hx))
    (w271445 x' hx')) (nz _ (sg x hx)) (ε.surjective.forall.2 fun i => by
      rw [div_mul_eq_mul_div, eq_div_iff (w271445 x' hx'), mul_comm, mul_assoc]; exact congrFun p i))
  obtain ⟨γ, v, t⟩ : ∃ γ ∈ D.w499190 M, w594461 τ γ δ := by
    obtain k | k := w113447.base.w602365 δ d
    · exact sp M w234606.1 w234606.2.1 δ (fun i j => w269440.trans (k i j)) x hx x' hx' e
    have w571971 := fun x hx => v805736.Top.w573010 w810138.w465531 δ (sg x hx)
    obtain ⟨γ, v, t⟩ := sp M w234606.1 w234606.2.1 ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => w269440.trans (by
      rw [← dvd_neg, ← Matrix.neg_apply, neg_sub', neg_neg]; exact k i j)) x hx x' hx' (e.trans (w571971 x hx).symm)
    exact ⟨γ, v, t.1, fun x hx => (t.2 x hx).trans (w571971 x hx)⟩
  exact ⟨γ, ⟨(hΛ γ).2 ⟨δ, d, t⟩, v⟩, w174642.B.w785766 c ((w384715 x' hx').2.symm.trans ((congrArg _ (e.trans (t.2 x hx).symm)).trans
    (w384715 _ ((w569026.w725121.v905798 t.1).2.le ⟨x, hx, rfl⟩)).2))⟩
end w399838.w651187

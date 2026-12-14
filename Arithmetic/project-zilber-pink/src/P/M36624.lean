import P.M36181
import P.M44305
import P.M77392
import P.M18742
import P.M18682
import P.M65558

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace w837530.H.w450451
open MvPolynomial w399838.K w399838.K.P w399838.w060607
open w399838 (w524132 A w671894 w123946 v071449 v405338 v811181 w864701)
open w810138 (w478944)
open w810138.w250134 (w418758)
open Fintype (card)
attribute [local irreducible] w299695.E
variable {R : ℕ}
theorem w617383 (i j R : ℕ) : A i (A j R) = A (i + j) R := (Function.iterate_add_apply _ i j R).symm
theorem w056814 (i : ℕ) : Monotone (A i) := (ack_mono_right 6).iterate i
attribute [local irreducible] w399838.A
theorem w211349 {n : ℕ} (h : 0 < n) : w123946 n (w810138.ex (1 / n)) := by
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  refine ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero h 1, Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp <;> omega
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, w810138.ex, ← Complex.exp_nat_mul, sub_eq_zero]
    exact (congrArg Complex.exp (by field_simp)).trans Complex.exp_two_pi_mul_I
theorem w221321 (al : w399838.w651187.w821544) (b : w524132 R) {ι : Type} [Fintype ι] {x : ι → ℂ} (h : w056784.w574571 x R R) (i : ι) : w123946 (A 5 R) (x i) := by
  obtain ⟨k, _, y, d, e, t⟩ := h
  have p : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have t2 : Height.mulHeight₁ (y i) ≤ Real.exp (R * R : ℕ) := (Real.log_le_iff_le_exp (Height.mulHeight₁_pos _)).1
    ((Finset.single_le_sum (f := fun j => Height.logHeight₁ (y j)) (fun j _ => Height.zero_le_logHeight₁ (y j)) (Finset.mem_univ i)).trans
      (((div_le_iff₀ p).1 t).trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.2 d) R.cast_nonneg).trans (Nat.cast_mul R R).ge)))
  obtain ⟨s, s0, s1, s2⟩ := NumberField.exists_nat_le_mulHeight₁ (y i)
  have w624511 : s ≤ 3 ^ (R * R) := by
    have : Real.exp (R * R : ℕ) ≤ 3 ^ (R * R) := by
      rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    exact_mod_cast s1.trans (t2.trans this)
  have l1 : R * R + R * R ≤ A 1 R := w294069 b _
  have w079641 : 3 ^ (R * R) ≤ A 1 R := w294069 b _
  have a := al (A 1 R) k (s * x i) (b.trans (w214441 1 R)) inferInstance (d.trans (w214441 1 R)) (e i ▸ mul_mem (natCast_mem k s) (y i).2)
    ⟨by
      have := map_isIntegral_int (algebraMap k ℂ) s2
      rw [map_mul, map_natCast] at this
      exact e i ▸ this, fun σ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, ← e i]
      refine (mul_le_mul (s1.trans t2) ((w581521.w209888.w119390.w914569 (σ.toRingHom.comp (algebraMap k ℂ)) (y i)).trans t2) (norm_nonneg _)
        (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Nat.cast_add]
      exact Real.exp_le_exp.2 (Nat.cast_le.2 l1)⟩
  have b' : w524132 (A 3 (A 1 R)) := b.trans ((w214441 1 R).trans (w214441 3 _))
  have c : w123946 (A 3 (A 1 R)) ((s : ℤ) : ℂ) := w511838 (by rw [Nat.abs_cast]; exact Int.ofNat_le.2 (w624511.trans (w079641.trans (w214441 3 _)))) (v224196 b')
  have := w758391 (w722621 (w128281 c) a (v224196 b')) (w461592 b')
  rwa [Int.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 s0), w617383, w617383] at this
theorem w681340 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {D : ℕ} (h : w418758 P D (2 ^ D)) : v071449 (2 ^ D) (map (Int.castRingHom ℂ) P) :=
  ⟨le_trans (Finset.sup_mono (support_map_subset _ _)) ((w810138.w250134.w172155.v527400 σ P D _ h).1.trans Nat.lt_two_pow_self.le), fun m => by
    rw [coeff_map]
    exact w511838 (c := P.coeff m) (by exact_mod_cast (w810138.w250134.w172155.v527400 σ P D _ h).2 m) Nat.one_le_two_pow⟩
theorem w846178 {s : w399838.K.Sc} {α σ : Type} [v405338 ℂ α] [Fintype σ] (f : α → σ → ℂ) {i j k D : ℕ} [h : w299855 ℂ s f i] [w219439 s (card σ) k] [w219439 s D j]
    {𝒢 : Set (MvPolynomial σ ℤ)} (g : ∀ P ∈ 𝒢, w418758 P D (2 ^ D)) :
    w673381 w864701 s (fun _ a => ∀ P ∈ 𝒢, aeval (f a) P = 0) (max i (max j k) + 20) := by
  classical
  have : w219439 s (v811181 ℂ α) i := ⟨h.p.c⟩
  refine ⟨o097893 s _ _, fun _ a _ a' e u P m => ?_⟩
  have q : w673381 w864701 s _ (max i (max j k) + 20) := (w673381.rel (T := w864701) (h := v921748.w130823 (s := s) (w681340 (g P m)) α f i) (g := fun _ => 0)).up
  exact (w056784.P.w817769 _ _).symm.trans (q.h _ _ _ _ e ((w056784.P.w817769 _ _).trans (u P m)))
theorem w685942 {κ μ : Type} [Fintype κ] [Fintype μ] (b : w524132 R) (n : card κ ≤ R) (m : card μ ≤ R) {ζ : ℂ} (a : w123946 R ζ) {ρ : μ → ℂ}
    (a' : ∀ i, w123946 R (ρ i)) {D D' : ℕ} (d : D ≤ R) (d' : D' ≤ R) {𝓔 : Set (MvPolynomial (Option κ) ℤ)} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)}
    (e : ∀ f ∈ 𝓔, w418758 f D (2 ^ D)) (g : ∀ f ∈ 𝒢, w418758 f D' (2 ^ D')) (N : Set κ) : w671894 (A 1 R) fun z : κ → ℂ => ∃ t : ℂ,
      (∀ f ∈ 𝓔, aeval (fun o : Option κ => o.elim ζ (t • z)) f = 0) ∧ (∀ f ∈ 𝒢, aeval (Sum.elim ρ z) f = 0) ∧ ∀ k ∈ N, t * z k ≠ 0 := by
  have : w219439 (w407511 b) (card κ) 0 := ⟨n⟩
  have : w219439 (w407511 b) (card μ) 0 := ⟨m⟩
  have : w219439 (w407511 b) D 0 := ⟨d⟩
  have : w219439 (w407511 b) D' 0 := ⟨d'⟩
  have : w779472 ℂ (w407511 b) ζ 0 := ⟨fun _ => a⟩
  have : w779472 ℂ (w407511 b) ρ 0 := ⟨fun x => a' x.1⟩
  have p : ∀ o : Option κ, w299855 ℂ (w407511 b) (fun p : (κ → ℂ) × ℂ => (o.elim ζ (p.2 • p.1) : ℂ)) 9 := fun o => by
    rcases o with _ | k
    exacts [⟨⟨o097893 _ _ _, v132842 _ _ (f := fun _ : (κ → ℂ) × ℂ => ζ)⟩⟩, ⟨⟨o097893 _ _ _, v132842 _ _ (f := fun p : (κ → ℂ) × ℂ => p.2 * p.1 k)⟩⟩]
  have h1 := w846178 (s := w407511 b) (fun (p : (κ → ℂ) × ℂ) (o : Option κ) => o.elim ζ (p.2 • p.1)) (h := w299855.v361912 (h := p)) e
  have h2 := w846178 (s := w407511 b) (fun p : (κ → ℂ) × ℂ => Sum.elim ρ p.1) g
  have h3 : w673381 w864701 (w407511 b) (fun _ (p : (κ → ℂ) × ℂ) => ∀ k ∈ N, p.2 * p.1 k ≠ 0) 20 := ⟨o097893 _ _ _, w946645 _ _⟩
  exact w078961 b (h := w673381.ex (h := w673381.v873474 (h := h1) (h' := w673381.v873474 (h := h2) (h' := h3))))
theorem w753947 {g r M : ℕ} {𝒯} {x y : w228282.w247873 g r M → ℂ} (h : ∀ k, x k ≠ 0 → y k ≠ 0) (o : w228282.w932892 𝒯 x) : w228282.w932892 𝒯 y :=
  ⟨o.1.imp fun _ u => ⟨u.1, Finset.prod_ne_zero_iff.2 fun c m => h _ (Finset.prod_ne_zero_iff.1 u.2 c m)⟩, fun i => (o.2 i).imp fun _ => h _⟩
theorem v748064 (w841755 : w228282.w701186) (w656176 : w056784.w638137) (eq : w056784.w344132) (ht : w056784.w686870) (al : w399838.w651187.w821544) : w538605 := fun g M lv r R w785716 𝔥 T ad sz => by
  have w568345 : w056784.v080436 6 g M := lv.mono (by norm_num) le_rfl
  have m1 : M ≤ R := (w299695.w633640 95 M).trans w785716.1
  have b : w524132 R := ((w056784.v080436.w641148 g).E 8).mono (lv.le.trans m1)
  have w277002 : 65536 ≤ R := b
  have e1 : ∀ k ≤ 999, w299695.E k R ≤ A 1 R := fun k l => (w978724 (by omega) (by omega)).trans_eq (by unfold w399838.A; rfl)
  have l1 : A 1 R ≤ A 6 R := w599283 (by norm_num) R
  obtain ⟨μ, μ1, ρ, 𝒢, pr, ar, fb⟩ := ht g M lv r R w785716 𝔥 T ad sz
  rw [fb]
  rintro _ _ _ z' e ⟨T', ⟨t1, t2⟩, s, s0, rfl⟩
  have o := (w841755 g r M _ _ (w656176 g M w568345).good).off T' t1
  obtain ⟨c, c0⟩ := o.2 none
  obtain ⟨𝓔, w087246, w105579⟩ := eq g M w568345 r R w785716 (none, c)
  have : w219439 (w407511 b) M 0 := ⟨m1⟩
  have : w219439 (w407511 b) g 0 := ⟨le_of_add_le_left w785716.2⟩
  have : w219439 (w407511 b) r 0 := ⟨le_of_add_le_right w785716.2⟩
  have n1 : card (w228282.w247873 g r M) ≤ A 1 R := w294069 b _
  have w570428 : 8 * M ^ 2 ≤ A 1 R := w294069 b _
  have a : w123946 (A 6 R) (w228282.w642562.w882505 M) := by
    have := w758391 (w211349 (n := 8 * M ^ 2) (by have := lv.1; positivity)) (w570428.trans l1)
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have w : (s * w228282.co M T' (none, c))⁻¹ • s • w228282.co M T' = w810138.F.v343061 (w228282.co M) (none, c) T' := funext fun k => by
    simp only [w810138.F.v343061, Pi.smul_apply, smul_eq_mul]; field_simp
  obtain ⟨t, u1, w780697, w991243⟩ := w685942 (b.trans (w214441 6 R)) (n1.trans l1) ((Fintype.card_fin μ).trans_le (μ1.trans ((e1 _ (by norm_num)).trans l1))) a
    (fun i => w758391 (w221321 al (b.trans (w299695.w633640 180 R)) ar i) ((w056814 5 (e1 _ (by norm_num))).trans_eq (w617383 5 1 R)))
    ((e1 9 (by norm_num)).trans l1) ((e1 180 (by norm_num)).trans l1) (𝓔 := 𝓔) (fun f m => (w087246 f m).1) (fun f m => (pr f m).1)
    {k | w228282.co M T' k ≠ 0} _ _ _ _ (w318824 e ((w617383 1 6 R).trans_le (w599283 (by norm_num) R)))
    ⟨(s * w228282.co M T' (none, c))⁻¹, fun f m => w ▸ (w087246 f m).2 T' t1 c0,
      fun f m => (pr f m).2.elim fun _ h => (w056784.P.w269512 ρ h ⟨s, s0, rfl⟩).2 (t2 f m),
      fun k u => mul_ne_zero (inv_ne_zero (mul_ne_zero s0 c0)) (mul_ne_zero s0 u)⟩
  obtain ⟨T'', v1, v2, v3⟩ := w105579 (t • z') u1 (w753947 w991243 o)
  have t0 := left_ne_zero_of_mul (w991243 _ c0)
  have pa : w478944 (w228282.co M T'') z' := ⟨t⁻¹ * (w228282.co M T'' (none, c))⁻¹, mul_ne_zero (inv_ne_zero t0) (inv_ne_zero v2), funext fun k => by
    have : _ / _ = t * z' k := congrFun v3 k
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← div_eq_inv_mul (w228282.co M T'' k), this, inv_mul_cancel_left₀ t0]⟩
  exact ⟨T'', ⟨v1, fun f m => (pr f m).2.elim fun _ h => (w056784.P.w269512 ρ h pa).1 (w780697 f m)⟩, pa⟩
end w837530.H.w450451

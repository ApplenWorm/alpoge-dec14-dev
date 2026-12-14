import P.M13224
import P.M75278

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w209888.w543396
open Matrix w581521.L Filter Topology
open MvPolynomial hiding funext
open w692049 (w962158)
open W (w039537 w134706 v413262)
open w240050.w769822 (w930330)
theorem w003531 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (hz : W.w577144) (e r w w' : ℕ) (w344057 : w399838.v683949.w188519 e (e.factorial + 3 * e + 4)) (_ : r ≤ w399838.A 1 w608293)
    (_ : w ≤ w399838.A 1 w608293) (_ : w' ≤ w608293) : ∃ c : ℕ, (e ≤ w608293 → c ≤ w399838.A 30 w608293) ∧ ∀ (A κ : Type) [Fintype κ] (𝓕 : ℕ → Set (A → ℂ)) (Z Ξ : Set A)
    (π : A → Fin (e + 1) → ℂ) (s : A → ℂ) (z u : A → κ → ℂ) (q : Fin (e + 1) → MvPolynomial κ ℤ) (T b : ℕ), Fintype.card κ = r → w265480 𝓕 →
    w669487 𝓕 Z → v593690 𝓕 Z e T → 0 < w' → (∀ i, (π · i) ∈ 𝓕 w') → s ∈ 𝓕 w → (∀ i, (z · i) ∈ 𝓕 w) → (∀ y, s y ≠ 0 → ∀ i, z y i = s y * u y i) →
    (∀ i, (q i).totalDegree ≤ T ∧ ∀ m, |(q i).coeff m| ≤ T) → w151012 Z π → Ξ ⊆ Z → (∀ j ≤ (T + 2) ^ c, ∀ Φ : MvPolynomial _ ℂ,
      Φ.IsHomogeneous j → (∀ y ∈ Ξ, eval (π y) Φ = 0) → Φ = 0) →
    (∀ y ∈ Ξ, s y ≠ 0 → ∃ t : ℂ, t ≠ 0 ∧ w134706 b t ∧ ∀ i, w134706 b (t * u y i)) → ∃ P : MvPolynomial (Fin (e + 1)) ℂ, P ≠ 0 ∧
      P.totalDegree ≤ (T + 2) ^ c ∧ (∀ m, w134706 ((T + b + 2) ^ c : ℕ) (P.coeff m)) ∧ ∀ y ∈ Z, s y ≠ 0 → eval (fun i => aeval (u y) (q i)) P = 0 := by
  obtain ⟨c1, l1, w344057⟩ : ∃ c, (e ≤ w608293 → c ≤ w399838.A 3 w608293) ∧ w399838.v683949.w188519 e c := ⟨_, fun _ => by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, w344057⟩
  obtain ⟨K, hK, w490573⟩ : ∃ K : ℕ → ℕ, (∀ T, K T = T * (w + (e + 1) * (w * T) + 1) ^ e) ∧ v505362 K := ⟨_, fun _ => rfl, by
    repeat' first | exact .v011996 | exact .w220534 _ | apply v505362.add | apply v505362.mul | apply v505362.pow⟩
  obtain ⟨c, cl, hc⟩ := w399838.w693945.w205280 (f := fun T => (w' + (w + (e + 1) * (w * T * K T)) + T + 2) ^ c1 + (e + 1) * K T +
    (K T + 1) ^ (e + 1) * ((e + 1) * (K T * ((T + 1) ^ r * T + T * T)) + (K T + 1) ^ (e + 1)))
    (by repeat' first | exact w490573 | exact .v011996 | exact .w220534 _ | apply v505362.add | apply v505362.mul | apply v505362.pow)
  replace hc := fun T : ℕ => Nat.cast_le.1 ((hc T T T.cast_nonneg (le_add_of_nonneg_right zero_le_one)).trans_eq
    (by norm_cast : _ = (((T + 2) ^ c : ℕ) : ℝ)))
  refine ⟨c, fun l => cl.trans (by
    have := l1 l
    have : K 2 ≤ w399838.A 9 w608293 := by rw [hK]; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
    beta_reduce; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495), fun A κ _ 𝓕 Z Ξ π s z u q T b cr G ir dg w744651 p1 p2 w042049 w182631 w682313 ind sub w917848 w942729 => ?_⟩
  clear cl l1
  subst cr
  have hk := hK T
  have km : K T ≤ K (T + b) := by rw [hK, hK]; have := Nat.le_add_right T b; gcongr
  have h1 := hc T
  have h2 := le_add_self.trans (hc (T + b))
  generalize K T = k at hk km h1
  let R := fun (μ : Fin (e + 1) → Fin (k + 1)) (s : ℂ) (z : κ → ℂ) => ∏ i, v362421 T (q i) s z ^ (μ i : ℕ) * (s ^ T) ^ (k - μ i)
  have r1 : ∀ (v : _ → ℂ) s (z u : κ → ℂ), s ≠ 0 → (∀ i, z i = s * u i) →
      (∑ μ, v μ * R μ s z = 0 ↔ ∑ μ, v μ * ∏ i, aeval u (q i) ^ (μ i : ℕ) = 0) := fun v s z u s0 a => by
    have : ∀ μ, R μ s z = (∏ _ : Fin (e + 1), (s ^ T) ^ k) * ∏ i, aeval u (q i) ^ (μ i : ℕ) := fun μ => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [w082456 (w682313 i).1 s a, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (μ i).is_le]
    simp only [this, mul_left_comm (v _), ← Finset.mul_sum]
    exact mul_eq_zero_iff_left (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (pow_ne_zero _ s0))
  have r2 : ∀ μ, (fun y => s y * R μ (s y) (z y)) ∈ 𝓕 (w + (e + 1) * (w * T * k)) := fun μ =>
    w771673.mul G p2 (w771673.v227210 G Finset.univ (w := fun _ => w * T * k) fun i _ => w771673.mul G (w771673.w857491 G (w698162 (w682313 i).1 G p2 w042049) _)
      (w771673.w857491 G (w771673.w857491 G p2 T) _) (by rw [← mul_add, Nat.add_sub_cancel' (μ i).is_le])) (by simp)
  have w080042 : ∀ (v : _ → ℂ) y, ∑ μ, v μ * (s y * R μ (s y) (z y)) = 0 ↔ (s y ≠ 0 → ∑ μ, v μ * ∏ i, aeval (u y) (q i) ^ (μ i : ℕ) = 0) :=
    fun v y => by
      simp only [mul_left_comm (v _), ← Finset.mul_sum, mul_eq_zero, or_iff_not_imp_left]
      exact forall_congr' fun n => r1 v _ _ _ n (w182631 y n)
  obtain ⟨a, a0, a1⟩ := w771673.w444589 (dg _) (fun (_ : Unit) μ => _) (fun _ => r2) (by
    rw [Fintype.card_unit, one_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ']
    refine ((Nat.mul_le_mul_left T (Nat.pow_le_pow_left (m := (w + (e + 1) * (w * T) + 1) * (k + 1)) (by
      nlinarith [Nat.zero_le (w * k), Nat.zero_le ((e + 1) * (w * T))]) e)).trans_eq (by rw [mul_pow, ← mul_assoc, ← hk])).trans_lt
        (Nat.mul_lt_mul_of_pos_right k.lt_succ_self (by positivity)))
  choose t t0 t1 t2 using fun y : {y ∈ Ξ | s y ≠ 0} => w942729 y y.2.1 y.2.2
  obtain ⟨μ, n⟩ := Function.ne_iff.1 a0
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := W.w249835.v918387 (hz _ _ (fun y μ => R μ (t y) fun i => t y * u y i) ((e + 1) * (k * ((T + 1) ^ Fintype.card κ *
    T + T * b)) : ℕ) ((k + 1) ^ (e + 1)) (Nat.cast_nonneg _) (fun y μ => W.w249835.mono (W.w249835.v227210 _ _ _ fun i _ => W.w249835.mul
      (W.w249835.pow (w763030 (w682313 i).1 (w682313 i).2 (t1 y) (t2 y)) _) (W.w249835.pow (W.w249835.mono (W.w249835.pow (t1 y) T) (le_add_of_nonneg_left
        (Nat.cast_nonneg ((T + 1) ^ Fintype.card κ * T)))) _)) (by
      simp only [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' (μ _).is_le]
      simp)) ((Submodule.finrank_le _).trans_eq (by simp)) a fun y => (dotProduct_comm _ _).trans
        ((r1 a _ _ _ (t0 y) fun _ => rfl).2 ((w080042 a y).1 (a1 () y (sub y.2.1)) y.2.2))) n
  obtain ⟨P, w747348, w583709, w462446, w810668⟩ := mk (Function.ne_iff.2 ⟨μ, v0⟩)
  refine ⟨P, w747348, w583709.trans (le_trans (by omega) h1), fun m => (w462446 m).elim (fun e => e ▸ W.w249835.v665726) fun ⟨ν, e⟩ => e ▸ W.w249835.mono (v2 ν)
    (by
      refine le_trans ?_ (Nat.cast_le.2 h2)
      have := Nat.le_add_right T b
      have := Nat.le_add_left b T
      norm_cast
      gcongr), fun y m => (w810668 _).symm ▸ (w080042 v y).1 (by_contra fun n => ?_)⟩
  obtain ⟨j, Φ, c1, c2, w915672, w905775⟩ := w344057 A 𝓕 Z π _ w' _ T G ir dg w744651 p1 ind (w771673.v248192 G Finset.univ v fun μ _ => r2 μ) ⟨y, m, n⟩
  exact c2 (w917848 j (c1.trans (le_trans (by omega) h1)) Φ w915672 fun x o => w905775 x (sub o) ((w080042 v x).2 fun n =>
    (r1 v _ _ _ (t0 ⟨x, o, n⟩) fun _ => rfl).1 ((dotProduct_comm _ _).trans (v1 ⟨x, o, n⟩))))
theorem w108554 (cn : w964983.w731612) (lv : F.w249175) (w924829 : F.w311857) (hz : W.w577144) (w357546 : w399240) (S : w911996) : w399838.v683949.w933428 S := by
  rintro fr D w608293 w774495 w110838 ⟨_, w, wl, wt⟩ ⟨c2, _, w408590⟩ ⟨w915672, _, hk⟩
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨G, -, w207706⟩ := w357546 D
  have w579066 : 0 < w := wt.1
  have w089370 : ∀ i, ((S.C D).θ 3 · i) ∈ v208596 D (D.w499190 3) w := fun i => by
    have := (wt.2 1 ((S.C D).θ 3 · i)).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X i).symm⟩
    rwa [mul_one] at this
  choose cc cl hc using fun e => w003531 w774495 hz e (Fintype.card (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3))) (w + w) w (fr e).1
    (by rw [Fintype.card_sum, Fintype.card_fin]; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495) (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495) wl
  obtain ⟨C, _, hC⟩ := w399838.v683949.B.v479243 fun e l => cl e (le_trans l w110838)
  obtain ⟨c, w702372, he⟩ := w399838.w693945.w205280 (f := fun T => (T + 2 * (T + (T + (T + (T + 2) ^ C + 2) ^ c2) + 2) ^ w915672 + 2) ^ C)
    (by repeat' first | exact .v011996 | exact .w220534 _ | apply v505362.add | apply v505362.mul | apply v505362.pow)
  refine ⟨c, w702372.trans (by beta_reduce; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495), fun y k η V δ B B' N d i₀ i₁ q w919495 ho o de hm w807418 dl le hq => ?_⟩
  obtain ⟨I, w408590⟩ := w408590 y k η V B' w919495 ho o de
  replace hk := fun α N => hk y o.1 η α N ho.1 ⟨b.model.ne y o.1, ho.2.imp fun s a => ⟨a.1, fun i => (a.2 i).2⟩⟩
  have w512593 := ho.1
  obtain ⟨T, t1, t2, w823203⟩ := v284890 (Module.finrank ℚ k) B w512593
  replace he := he T _ (by positivity) t2
  replace hC := hC _ (w914503 (U := V) (x := y))
  have iso := w366866 hm w807418
  have w425014 := w930330.1 iso
  have g1 : ∀ i, ((S.C D).θ 3 · i) ∈ v208596 D (D.w499190 (3 * N ^ 2)) w := fun i =>
    ⟨(w089370 i).1, fun γ a => (w089370 i).2 γ (lo (dvd_mul_right _ _) a)⟩
  have g2 := fun i => w207706 δ _ _ w _ iso (lo (one_dvd _)) (lo (one_dvd _)) (fun γ => w358394 cn lv iso w807418) (w089370 i)
  generalize (S.C D).θ 3 = θ at w408590 hk g1 g2 ⊢
  obtain ⟨P, p1, p2, w042049, w182631⟩ := hc _ _ _ (v208596 D (D.w499190 (3 * N ^ 2))) (D.v460018 V y) {x ∈ D.v460018 V y | ∃ α N', D.Hom D α ∧ w962158 N' α ∧
      Real.log N' ≤ ((T + (T + 2) ^ C + 2) ^ c2 : ℕ) ∧ x = w039537 α y} (fun x => θ x ∘ I) _
    (fun x => Sum.elim (fun i => θ x i * (θ (w039537 δ x) i₁ / D.w825404 (w926680.w871141 δ) x ^ w)) fun i => θ x i₀ * (θ (w039537 δ x) i / D.w825404 (w926680.w871141 δ) x ^ w))
    (fun x => Sum.elim (w810138.F.v343061 θ i₀ x) (w810138.F.v343061 θ i₁ (w039537 δ x))) q T (2 * (T + (T + (T + (T + 2) ^ C + 2) ^ c2) + 2) ^ w915672) rfl (G _)
    ⟨⟨y, o.1, (sub_self y).symm ▸ zero_mem _⟩, fun _ _ f a g a' => (w924829 D V y o).2.2.2.2.2.2.2.1 f g a.1.1 a'.1.1⟩
    (w280441 dl dvd_rfl (by omega)) w579066 (fun i => g1 _) (w771673.mul (G _) (g1 i₀) (g2 i₁) rfl)
    (Sum.forall.2 ⟨fun i => w771673.mul (G _) (g1 i) (g2 i₁) rfl, fun i => w771673.mul (G _) (g1 i₀) (g2 i) rfl⟩) (fun x n => by
      have n1 := left_ne_zero_of_mul n
      have w570428 := (div_ne_zero_iff.1 (right_ne_zero_of_mul n)).1
      rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, w810138.F.v343061] <;> field_simp)
    (fun i => ⟨(hq i).1.trans (by omega), fun m => ((hq i).2 m).trans (by omega)⟩)
    (fun j Φ a z => w408590 j Φ a fun α _ _ _ _ m => z _ m) (Set.sep_subset _ _) (fun j l Φ a z => w408590 j Φ a fun α N' u v s m =>
      z _ ⟨m, α, N', u, v, s.trans (by
        have : (B' : ℝ) ≤ B := Nat.cast_le.2 (by omega)
        have : (j : ℝ) ≤ _ := Nat.cast_le.2 (l.trans (hC T))
        rw [Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _), rfl⟩) (by
      rintro _ ⟨m, α, N', u, v, s, rfl⟩ n
      have n1 := left_ne_zero_of_mul n
      have w570428 := (div_ne_zero_iff.1 (right_ne_zero_of_mul n)).1
      obtain ⟨-, s1, a0, a1⟩ := hk α N' u v
      obtain ⟨-, s2, w277002, w747348⟩ := hk (δ * α) (N * N') (w930330.2 (w932100 δ α ▸ w964983.G.w379299.mul w425014 (w930330.1 (w366866 u v)))).2.2 (by
        obtain ⟨x0, x1, A, B, a, b⟩ := w807418
        obtain ⟨w253539, w223984, A', B', a', b'⟩ := v
        have z : ∀ A B : w427199 D.n ℤ, w692049.w277309 (A * B) = w692049.w277309 A * w692049.w277309 B := fun _ _ => Matrix.map_mul (f := Int.castRingHom ℚ)
        exact ⟨Nat.mul_pos x0 w253539, det_mul δ α ▸ mul_ne_zero x1 w223984, A * A', B' * B,
          by rw [z, a, a', smul_mul_smul_comm, Nat.cast_mul],
          by rw [z, b, b', smul_mul_smul_comm, Matrix.mul_inv_rev, Nat.cast_mul, mul_comm]⟩)
      rw [show w039537 (δ * α) y = w039537 δ (w039537 α y) from (congrArg (· *ᵥ y) (w932100 δ α)).trans (mulVec_mulVec _ _ _).symm, Nat.cast_mul,
        Real.log_mul (Nat.cast_ne_zero.2 w807418.1.ne') (Nat.cast_ne_zero.2 v.1.ne')] at w747348
      have k := fun i j => W.w249835.mono (B' := (2 * (T + (T + (T + (T + 2) ^ C + 2) ^ c2) + 2) ^ w915672 : ℕ)) (W.w249835.mul (a1 i) (w747348 j)) (by
        have := Real.log_natCast_nonneg N
        have := Real.log_natCast_nonneg N'
        have := (Real.log_le_self N.cast_nonneg).trans (Nat.cast_le.2 (by omega : N ≤ T))
        have : η ≤ T := le_trans (by linarith [(Module.finrank ℚ k).cast_nonneg (α := ℝ), B.cast_nonneg (α := ℝ)]) t1
        generalize (T + (T + 2) ^ C + 2) ^ c2 = Λ at s
        push_cast
        rw [two_mul]
        exact add_le_add (pow_le_pow_left₀ (by positivity) (by linarith) _) (pow_le_pow_left₀ (by positivity) (by linarith) _))
      refine ⟨_, mul_ne_zero (mul_ne_zero a0 n1) (mul_ne_zero w277002 w570428), k i₀ i₁, Sum.forall.2 ⟨fun i => ?_, fun i => ?_⟩⟩
      · convert k i i₁ using 1
        simp only [Sum.elim_inl, w810138.F.v343061]; field_simp
      · convert k i₀ i using 1
        simp only [Sum.elim_inr, w810138.F.v343061]; field_simp)
  exact ⟨P, p1, (Nat.cast_le.2 (p2.trans ((hC T).trans (Nat.pow_le_pow_left (by omega) C)))).trans he,
    fun m => W.w249835.mono (w042049 m) ((Nat.cast_le.2 (hC _)).trans he), fun x m n n' => w182631 x m (mul_ne_zero n (div_ne_zero n'
      (pow_ne_zero _ (w078532 δ ▸ (w240050.K.w692588 cn w425014 m.1).1))))⟩
theorem w009540 {w608293 : ℕ} (lv : F.w249175) (w924829 : F.w311857) (w599009 : F.w997614) {D : w063846} (w833574 : w399838.v683949.w094225 D w608293) : ∃ f, v505362 f ∧ f 2 ≤ w399838.A 9 w608293 ∧
    ∀ U y (B T : ℕ), D.w496948 U y → D.v699124 U B → B ≤ T → ∃ N ≤ f T, D.v699124 (D.w481399 U) N := by
  have w774495 := w833574.w641148
  have : w608293 ≤ w608293 := le_rfl
  obtain ⟨c, PP, re, -, w222901, -⟩ := w399838.v683949.B.v040221 w833574.red
  obtain ⟨a, _, ha⟩ := w833574.w942729
  refine ⟨fun T => ((w608293 * T ^ 2 + 2) ^ a + 2) ^ a, by
    repeat' first | exact .v011996 | exact .w220534 _ | apply v505362.add | apply v505362.mul | apply v505362.pow, by beta_reduce; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun U y B T o de le => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := v783488.w851393.w206181 hγ
  have o' := (v286093.v159054 lv w599009 g o).1
  refine ((ha (D.w481399 _) _ ((ha _ _ (w234091.w475849.mono (w222901 P hP _ _ B hr o' (v286093.w497516 g de)).1 (Nat.mul_le_mul le_rfl
    (Nat.pow_le_pow_left le 2)))).2 ⊥ (show (⊥ : w508236 D.n) ≤ _ from bot_le)).2).1 _ (w924829 D _ _ o').2.2.2.1).imp fun N h => ⟨h.1, ?_⟩
  have := v286093.w497516 (v783488.w851393.w206181 (inv_mem hγ)) h.2
  rwa [← w543918 g, ← Submodule.map_comp, ← mulVecLin_mul, show w430843 γ⁻¹ * w430843 γ = 1 from (w619373 γ).2, mulVecLin_one,
    Submodule.map_id] at this
theorem w457206 (lv : F.w249175) (w924829 : F.w311857) (w497427 : F.w973823) (w599009 : F.w997614) (ho : v568754.w444342) (w368920 : w557007) (S : w911996) : w399838.v683949.w209483 S := by
  classical
  rintro fr D w608293 w833574 ⟨_, -⟩ ⟨c1, _, dg⟩ ⟨w905775, _, sl⟩ ⟨w550517, _, w627172⟩
  have w774495 := w833574.w641148
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨f, pf, _, w685942⟩ := w009540 lv w924829 w599009 w833574
  obtain ⟨c2, _, el⟩ := w833574.w777923
  obtain ⟨cc, cl, lo⟩ : ∃ cc : ℕ → ℕ, (∀ e ≤ w608293, cc e ≤ w399838.A 1 w608293) ∧ ∀ e, w399838.v683949.w254755 e (cc e) :=
    ⟨fun e => e + 4, fun e _ => by beta_reduce; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun e => (fr e).2.2.1⟩
  obtain ⟨w383179, _, hC⟩ := w399838.v683949.B.v479243 fun e l => cl e (le_trans l w833574.sz.1)
  obtain ⟨w548892, _, hs⟩ : ∃ c ≤ w399838.A 1 w608293, w399838.v683949.w373791 ((S.C D).r 3) c := ⟨_, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, (fr _).2.2.2.1⟩
  obtain ⟨β, hβ, pβ⟩ : ∃ β : ℕ → ℕ, (∀ T, β T = f T + (T + 2) ^ c2 + (T + 3 * ((T + 2) ^ c2) ^ 2 + 2) ^ c1 + 2) ∧ v505362 β :=
    ⟨_, fun _ => rfl, by repeat' first | exact pf | exact .v011996 | exact .w220534 _ | apply v505362.add | apply v505362.mul | apply v505362.pow⟩
  have : β 2 ≤ w399838.A 15 w608293 := by rw [hβ]; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
  obtain ⟨c, w702372, he⟩ := w399838.w693945.w205280 (f := fun T => (T + 2) ^ w550517 + 2 * ((T + 2) ^ w550517 + ((T + β T + 2) ^ w905775 + ((T + β T + 2) ^ w905775 + 2) ^ w383179) + 2) ^ w548892)
    (by repeat' first | exact pβ | exact .v011996 | exact .w220534 _ | apply v505362.add | apply v505362.mul | apply v505362.pow)
  refine ⟨c, w702372.trans (by beta_reduce; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495), fun y k η U t x B w919495 hh w109547 de w093127 m p hB => ?_⟩
  have w512593 := hh.1
  obtain ⟨T, t1, t2, w823203⟩ := v284890 (Module.finrank ℚ k) B w512593
  replace he := he T _ (by positivity) t2
  have w320200 : B ≤ T := by omega
  obtain ⟨k', w456038, w475049, w303567, w824431⟩ := w627172 y k U t x B w919495 w109547 de m p hB
  replace w475049 := w475049.trans (Nat.pow_le_pow_left (Nat.add_le_add_right w823203 2) w550517)
  obtain ⟨B', w747348, w583709⟩ := w685942 U y B T w109547.1 de w320200
  obtain ⟨δ, N, n1, w570428, w074350, w809400, w888237⟩ := (el x m.1 t B (w234091.w006108.v505063 p)).2 hB
  replace n1 := n1.trans (Nat.pow_le_pow_left (Nat.add_le_add_right w320200 2) c2)
  have w138154 := (w924829 D U y w109547.1).2.2.2.1
  obtain ⟨w148394, e⟩ := (w497427 D _ y w138154).1 x m
  have iso := w366866 w570428 w074350
  have fx := w126926 (fun b => (w888237 b).2) (w234091.w006108.v505063 p)
  obtain ⟨i₀, n : _ ≠ (0 : ℂ)⟩ := Function.ne_iff.1 (b.model.ne x m.1)
  have := w368920 D 3 _ _ _ three_pos dvd_rfl b _ x δ i₀ w148394 iso fx (Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 (by
      refine Algebra.adjoin_induction (p := fun a _ => ∀ v ∈ D.w481399 U, a *ᵥ v ∈ D.w481399 U) (by rintro _ rfl; exact w138154.2.1 _ p.1)
        (fun r v a => ?_) (fun _ _ _ _ a a' v s => by rw [add_mulVec]; exact add_mem (a v s) (a' v s))
        (fun _ _ _ _ a a' v s => by rw [← mulVec_mulVec]; exact a _ (a' v s)) w809400
      rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
      exact Submodule.smul_mem _ _ a)) (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2
        ((isUnit_iff_isUnit_det _).2 w074350.2.1.isUnit)) _).finrank_eq.le)
    (fun a s z => p.2 a s (by rw [w605519, (w888237 a).1 z, neg_zero])) n
  rw [e, w898133 m] at this
  obtain ⟨I, hI⟩ := this
  have w130284 : ∀ i, Tendsto ((S.C D).θ 3 · i) (𝓝[D.X] x) _ := fun i => ((ho D).2.1 _ (b.w499379 i).1).1 x m.1
  have le : 𝓝[D.v460018 (D.w481399 U) y] x ≤ 𝓝[D.X] x := nhdsWithin_mono _ (Set.sep_subset _ _)
  have w696760 : Tendsto (w039537 δ) (𝓝[D.X] x) (𝓝[D.X] (w039537 δ x)) :=
    (continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin w570428.2
  rw [fx] at w696760
  have x1 : ∀ i μ, |(X i : MvPolynomial (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3)) ℤ).coeff μ| ≤ 1 := fun i μ => by
    rw [X, coeff_monomial]; split_ifs <;> simp
  have w113818 : 2 ≤ β T := hβ T ▸ le_add_self
  obtain ⟨s, s0, s1, s2⟩ := hs k' (w810138.F.v343061 ((S.C D).θ 3) i₀ x) ((T + β T + 2) ^ w905775 + ((T + β T + 2) ^ w905775 + 2) ^ w383179 : ℕ) w303567.2.1
    (Nat.cast_nonneg _) fun j => ⟨w303567.2.2.2 j i₀, by
      obtain ⟨P, p1, p2, w042049, w182631⟩ := sl y k η _ δ (β T) B' N _ i₀ i₀ (fun i => (_root_.finSuccEquiv _ i).elim (X (.inl j)) fun l =>
        X (.inl (I l)) - X (.inr (I l))) w919495 hh w138154 w583709 w570428 w074350 (dg y U B _ w109547.1 de w093127 (by have := w074350.1; positivity) (dvd_mul_right _ _))
        (by rw [hβ]; refine le_add_right ?_; gcongr) fun i => by
          cases _root_.finSuccEquiv _ i with
          | none => exact ⟨(totalDegree_X _).trans_le (by omega), fun μ => (x1 _ μ).trans (by omega)⟩
          | some l => exact ⟨(totalDegree_sub _ _).trans (by simp only [totalDegree_X]; omega), fun μ => by
              rw [Option.elim, coeff_sub]; exact (abs_sub _ _).trans ((add_le_add (x1 _ μ) (x1 _ μ)).trans (by omega))⟩
      have ξ : (Module.finrank ℚ k + η + β T + 2) ^ w905775 ≤ ((T + β T + 2) ^ w905775 : ℕ) := by
        push_cast
        exact pow_le_pow_left₀ (by positivity) (by linarith [B.cast_nonneg (α := ℝ)]) _
      refine (lo _ _ _ (fun z => w810138.F.v343061 ((S.C D).θ 3) i₀ z j) _ _ _ _ (rename (_root_.finSuccEquiv _) P) (((w130284 j).div (w130284 i₀) n).mono_left le)
        hI ((map_ne_zero_iff _ (rename_injective _ (_root_.finSuccEquiv _).injective)).2 p1) ((totalDegree_rename_le _ _).trans
          (Nat.cast_le.1 (p2.trans ξ))) (Nat.cast_nonneg _) (fun μ => ?_) ?_).imp fun d a => ⟨a.1, fun v u => W.w249835.mono (a.2 v u) (by
            exact_mod_cast Nat.add_le_add_left (hC _ w914503 _) _)⟩
      · obtain ⟨μ, rfl⟩ := Finsupp.mapDomain_surjective (_root_.finSuccEquiv _).surjective μ
        exact (coeff_rename_mapDomain _ (_root_.finSuccEquiv _).injective P μ).symm ▸ W.w249835.mono (w042049 μ) ξ
      · filter_upwards [self_mem_nhdsWithin, le ((w130284 i₀).eventually_ne n), le (((w130284 i₀).comp w696760).eventually_ne n)] with z u v w
        rw [eval_rename, ← w182631 z u v w]
        exact congrArg (eval · P) (funext fun i => by rw [Function.comp_apply]; cases _root_.finSuccEquiv _ i <;> simp)⟩
  refine ⟨k', w456038, (Nat.cast_le.2 (w475049.trans le_self_add)).trans he, w303567, ⟨by positivity, s / (S.C D).θ 3 x i₀,
    div_ne_zero (Nat.cast_ne_zero.2 s0.ne') n, fun i => ?_⟩, w824431⟩
  rw [div_mul_comm, mul_comm]
  refine ⟨mul_mem (natCast_mem _ s) (w303567.2.2.2 i i₀), (s2 i).1, fun σ => ?_⟩
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul ((Real.log_le_iff_le_exp (Nat.cast_pos.2 s0)).1 s1) ((s2 i).2 σ) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← two_mul]
  refine Real.exp_le_exp.2 (le_trans ?_ ((Nat.cast_le.2 le_add_self).trans he))
  norm_cast
  gcongr
end w581521.w209888.w543396

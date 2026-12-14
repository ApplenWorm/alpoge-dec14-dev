import P.M64320
import P.M29533
import P.M45754
import P.M77392

set_option autoImplicit false
noncomputable section
namespace w399838.w891328.w209066
open w581521 K
open MvPolynomial hiding funext
open w909238 (w915899)

section
variable {κ μ : Type} {𝒯 : Finset (Finset κ)} {j : ℕ} (s : ℂ) (x : κ → ℂ) (v : μ → ℂ) (p : {p : κ // {p} ∈ 𝒯})
theorem w846178 : w011396 𝒯 j (s • x) (s ^ j • v) = s ^ (j + 1) • w011396 𝒯 j x v := by
  funext ⟨p, c⟩
  rcases c with i | i <;> simp only [w011396, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] <;> ring
theorem w594299 : (fun i => (s • w011396 𝒯 j x v) (p, .inl i)) = (s * x p ^ j) • x := funext fun _ => (mul_assoc _ _ _).symm
theorem w174216 : (fun a => (s • w011396 𝒯 (j + 1) x v) (p, .inr a) * (s • w011396 𝒯 (j + 1) x v) (p, .inl p.1) ^ j) =
    (s * x p ^ (j + 1)) ^ (j + 1) • v := funext fun a => by
  simp only [w011396, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  ring
end
theorem v510590 {B ι : Type} {Y : Set B} {Z : B → ι → ℂ} {z : ι → ℂ}
    (h : ∀ i (P : MvPolynomial ι ℂ), P.IsHomogeneous i → (∀ y ∈ Y, eval (Z y) P = 0) → eval z P = 0) (G : MvPolynomial ι ℂ)
    (g : ∀ y ∈ Y, ∀ s : ℂ, s ≠ 0 → eval (s • Z y) G = 0) : eval z G = 0 := by
  simpa only [one_smul] using (w558391.v532100 G z).2
    (fun n l => h n _ (homogeneousComponent_isHomogeneous n G) fun y u => (w558391.v532100 G _).1 (g y u) n l) 1 one_ne_zero

section
variable {r m b : ℕ} (𝒯 : Finset (Finset (Fin r))) (j : ℕ) (Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ) (Y : Set (Fin r → ℂ))
def w022185 (z : {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m) → ℂ) : Prop :=
  ∃ (c : ℂ) (x : Fin r → ℂ) (v : Fin m → ℂ), c ≠ 0 ∧ x ∈ Y ∧ (∀ t, ev Φ x (t ⬝ᵥ v) t = 0) ∧ z = c • w011396 𝒯 j x v
variable {j Φ Y}
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w885303 (B : w524132 b) (l : r + j + m ≤ b) (d : w671894 b (· ∈ Y)) (p : v071449 b Φ) :
    w671894 (A 1 b) fun z : {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m) → ℂ => ∃ (c : ℂ) (x : Fin r → ℂ) (v : Fin m → ℂ), c ≠ 0 ∧ x ∈ Y ∧
      (∀ w : Fin r ⊕ Option (Fin m) → ℂ, (∀ i, w (.inl i) = x i) → w (.inr none) = ∑ a, w (.inr (some a)) * v a → eval w Φ = 0) ∧
        ∀ q, (∀ i, z (q, .inl i) = c * (x q.1 ^ j * x i)) ∧ ∀ a, z (q, .inr a) = c * (x q.1 * v a) := by
  have : w219439 (w407511 B) r 0 := ⟨show r ≤ b by omega⟩
  have : w219439 (w407511 B) j 0 := ⟨show j ≤ b by omega⟩
  have : w219439 (w407511 B) m 0 := ⟨show m ≤ b by omega⟩
  have := (w673381.v376620 (s := w407511 B) d).comp
  have := v921748.w130823 (s := w407511 B) p
  exact w078961 B
theorem w685942 (B : w524132 b) (l : r + j + m ≤ b) (d : w671894 b (· ∈ Y)) (p : v071449 b Φ) : w671894 (A 1 b) (w022185 𝒯 j Φ Y) := by
  rintro _ _ _ z e ⟨c, x, v, c0, y, h, rfl⟩
  obtain ⟨c, x, v, c0, y, h, k⟩ := w885303 𝒯 B l d p _ _ _ _ e ⟨c, x, v, c0, y, fun w a a' => by
    refine .trans ?_ (h fun a => w (.inr (some a)))
    refine congrArg (eval · Φ) (funext fun c => ?_)
    rcases c with i | _ | i
    exacts [a i, a', rfl], fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  refine ⟨c, x, v, c0, y, fun t => h (Sum.elim x fun o => o.elim (t ⬝ᵥ v) t) (fun _ => rfl) rfl, funext fun ⟨q, i⟩ => ?_⟩
  rcases i with i | i
  exacts [(k q).1 i, (k q).2 i]
variable {𝒯} in
theorem w373349 {D : w063846} {n : ℕ} {θ : w295602 D.n ℝ → Fin r → ℂ} {u : w295602 D.n ℝ → Fin m → ℂ} (w097175 : w810138.F.v827334 D.X θ 𝒯)
    (w022064 : ∀ y ∈ D.X, ∀ s : ℂ, s ≠ 0 → ∀ t, ev Φ (s • θ y) (t ⬝ᵥ (s ^ (n + 1) • u y)) t = 0)
    {z : {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m) → ℂ} (p : {p : Fin r // {p} ∈ 𝒯}) (z0 : z (p, .inl p.1) ≠ 0)
    (h : ∀ i (P : MvPolynomial _ ℂ), P.IsHomogeneous i → (∀ y ∈ D.X, eval (w011396 𝒯 (n + 1) (θ y) (u y)) P = 0) → eval z P = 0) :
    w022185 𝒯 (n + 1) Φ (w915899 D.X θ) z := by
  have w617143 := pow_ne_zero (n + 1) z0
  refine ⟨_, fun i => z (p, .inl i), fun a => z (p, .inr a) * z (p, .inl p.1) ^ n, inv_ne_zero w617143, ?_, fun t => ?_, ?_⟩
  · refine w097175.image _ (fun e => z0 (congrFun e p)) ⟨_, p.2, by simpa using z0⟩ fun i P hP v => ?_
    have := h i (rename (fun i : Fin r => (p, Sum.inl i)) P) hP.rename_isHomogeneous fun y hy => by
      rw [eval_rename, show w011396 𝒯 (n + 1) (θ y) (u y) ∘ (fun i : Fin r => (p, Sum.inl i)) = θ y p ^ (n + 1) • θ y from rfl,
        w228282.w145791 hP, v y hy, mul_zero]
    rw [eval_rename] at this
    exact this
  · obtain ⟨G, hG⟩ : ∃ G : MvPolynomial ({p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m)) ℂ, ∀ w, eval w G = w (p, .inl p.1) *
        ev Φ (fun i => w (p, .inl i)) (t ⬝ᵥ fun a => w (p, .inr a) * w (p, .inl p.1) ^ n) t :=
      ⟨X (p, .inl p.1) * bind₁ (Sum.elim (fun i => X (p, .inl i)) fun o => o.elim
        (∑ a, MvPolynomial.C (t a) * (X (p, .inr a) * X (p, .inl p.1) ^ n)) fun a => MvPolynomial.C (t a)) Φ, fun w => by
          rw [map_mul, eval_X, w228282.w979088]
          refine congrArg _ (congrArg (eval · Φ) (funext fun c => ?_))
          rcases c with i | _ | a <;> simp [dotProduct]⟩
    refine (mul_eq_zero.1 ((hG z).symm.trans (v510590 h G fun y v s s0 => (hG _).trans ?_))).resolve_left z0
    by_cases n0 : θ y p = 0
    · exact mul_eq_zero_of_left (by simp [w011396, n0]) _
    rw [w594299, w174216]
    exact mul_eq_zero_of_right _ (w022064 y v _ (mul_ne_zero s0 (pow_ne_zero _ n0)) t)
  rw [eq_inv_smul_iff₀ w617143]
  funext ⟨q, c⟩
  have := v510590 h (X (p, .inl p.1) ^ (n + 1) * X (q, c) - c.elim (fun i => X (p, .inl q.1) ^ (n + 1) * X (p, .inl i))
    fun a => X (p, .inl q.1) * (X (p, .inr a) * X (p, .inl p.1) ^ n)) fun y _ s _ => by
      rcases c with i | a <;>
        simp only [map_sub, map_mul, map_pow, eval_X, w011396, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr] <;> ring
  rcases c with i | a <;> simp only [map_sub, map_mul, map_pow, eval_X, Sum.elim_inl, Sum.elim_inr] at this <;>
    exact sub_eq_zero.1 this
end

theorem w510753 (lv : w581521.F.w249175) (ch : v568754.w832119) (nu : v568754.w181703) (de : w951829) : w780759 := by
  rintro D M k r θ 𝒯 M0 - bs wt one j N m u Γ o Φ b w271445 B l d w603763 ⟨⟨w204465, w855738⟩, inj, le, st, tr⟩ ⟨w353116, E, hE⟩
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have lw : ∀ γ ∈ D.w499190 M, ∀ y ∈ D.X, θ (v089970 γ y) = D.w825404 (w964983.v930430 D γ) y ^ k • θ y := fun γ g y v => funext fun i => by
    have := ((wt.2 1 (θ · i)).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => by simp⟩).2 γ g y v
    rw [Nat.mul_one] at this
    exact this
  have w646542 : ∀ γ ∈ D.w499190 M, ∀ q, w737117 D (k * (n + 1)) u γ o q → ∀ y ∈ D.X, w011396 𝒯 (n + 1) (θ (v089970 γ y)) (u (v089970 γ y) o) =
      (D.w825404 (w964983.v930430 D γ) y ^ k) ^ (n + 1 + 1) • w011396 𝒯 (n + 1) (θ y) (u y q) := fun γ g q h y v => by
    rw [lw γ g y v, h y v, pow_mul, w846178]
  have w382937 : ∀ y ∈ D.X, ∃ p : {p : Fin r // {p} ∈ 𝒯}, θ y p ≠ 0 := fun y v => by
    obtain ⟨T, a, z⟩ := bs.model.w344779 y v
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T a)
    exact ⟨⟨t, a⟩, by simpa using z⟩
  have w022064 : ∀ y ∈ D.X, ∀ s : ℂ, s ≠ 0 → ∀ v, (∀ t, ev Φ (s • θ y) (t ⬝ᵥ v) t = 0) ↔ ∃ q, v = s ^ (n + 1) • u y q :=
    fun y v s s0 => (de _ _ N Φ _ _ (w353116 y v s s0)).1
  have cn : ∀ z, z ∈ w915899 D.X (fun y => w011396 𝒯 (n + 1) (θ y) (u y o)) ↔ w022185 𝒯 (n + 1) Φ (w915899 D.X θ) z := fun z => by
    constructor
    · rintro ⟨y, v, s, s0, rfl⟩
      exact ⟨s, _, _, s0, ⟨y, v, 1, one_ne_zero, rfl⟩, (w022064 y v 1 one_ne_zero _).2 ⟨o, rfl⟩, by rw [one_pow, one_smul, one_smul]⟩
    rintro ⟨c, _, v, c0, ⟨y, hy, s, s0, rfl⟩, h, rfl⟩
    obtain ⟨q, rfl⟩ := (w022064 y hy s s0 v).1 h
    obtain ⟨γ, g, e⟩ := tr q
    have w : (D.w825404 (w964983.v930430 D γ) y ^ k) ^ (n + 1 + 1) ≠ 0 := pow_ne_zero _ fun z =>
      bs.model.ne _ (v568754.w893910 lv g hy) (by rw [lw γ g y hy, z, zero_smul])
    refine ⟨v089970 γ y, v568754.w893910 lv g hy, _, mul_ne_zero (mul_ne_zero c0 (pow_ne_zero (n + 1 + 1) s0)) (inv_ne_zero w), ?_⟩
    beta_reduce
    rw [w646542 γ g q e y hy, w846178, smul_smul, smul_smul, inv_mul_cancel_right₀ w]
  have w236842 : ∀ (p : {p : Fin r // {p} ∈ 𝒯}) (f : _ → ℂ) (E : ℝ), (∀ y ∈ D.X, ‖f y‖ ≤ ‖θ y p‖ * (E * ‖θ y‖ ^ (n + 1))) →
      w964983.w488775 D (k * (n + 1 + 1)) f := fun p f E h => by
    have : ∀ i, w964983.w488775 D (k * (n + 1 + 1)) fun y => θ y p * θ y i ^ (n + 1) := fun i =>
      v568754.w558391.w013419 lv ch nu M0 bs p.2 (v568754.w271985 bs.w499379 (X i ^ (n + 1))).2
        (fun γ g y v => by simp only [lw γ g y v, Pi.smul_apply, smul_eq_mul]; ring) fun y => by simp
    choose c hc using fun i => v568754.w507898.1 (this i)
    refine v568754.w507898.2 ⟨|E| * ∑ i, |c i|, fun y v => ?_⟩
    have : Nonempty (Fin r) := ⟨p⟩
    obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖θ y i‖
    refine (mul_le_mul_of_nonneg_right ((h y v).trans (mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self E) (pow_le_pow_left₀ (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) _) (by positivity) (abs_nonneg E)) (norm_nonneg _))) (by positivity)).trans
      (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left ((hc i y v).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))) (abs_nonneg E)))
    rw [norm_mul, norm_pow]
    ring
  have w456816 : ∀ i, (θ · i) ∈ v568754.w499379 D := fun i => (bs.w499379 i).1
  have w347106 : ∀ a, (u · o a) ∈ v568754.w499379 D := fun a => (w204465 o a).1
  refine ⟨fun c => ⟨?_, fun γ g y v => ?_, ?_⟩, ?_, ⟨Set.range fun p : {p : Fin r // {p} ∈ 𝒯} => (p, .inl p.1),
    fun y v => (w382937 y v).elim fun p n0 => ⟨_, ⟨p, rfl⟩, mul_ne_zero (pow_ne_zero _ n0) n0⟩, ?_⟩,
    fun _ _ _ _ e h => (cn _).2 (w685942 𝒯 B l d w603763 _ _ _ _ e ((cn _).1 h))⟩
  · obtain ⟨p, i | a⟩ := c
    exacts [(mul_mem (pow_mem (w456816 p) (n + 1)) (w456816 i) :), (mul_mem (w456816 p) (w347106 a) :)]
  · rw [pow_mul]
    exact congrFun (w646542 γ (le g) o ((st γ (le g)).1 g) y v) c
  · obtain ⟨p, i | a⟩ := c
    · refine w236842 p _ 1 fun y v => show ‖θ y p ^ (n + 1) * θ y i‖ ≤ _ from ?_
      rw [norm_mul, norm_pow, pow_succ', mul_assoc, one_mul, pow_succ ‖θ y‖]
      gcongr <;> exact norm_le_pi_norm _ _
    exact w236842 p _ E fun y v => (norm_mul (θ y p) (u y o a)).trans_le (mul_le_mul_of_nonneg_left
      (((norm_le_pi_norm _ a).trans (norm_le_pi_norm (u y) o)).trans (hE y v)) (norm_nonneg _))
  · rintro x hx y hy ⟨s, s0, e⟩
    obtain ⟨p, n0⟩ := w382937 x hx
    have n1 := pow_ne_zero (n + 1) n0
    have e1 : ∀ i, θ y p ^ (n + 1) * θ y i = s * (θ x p ^ (n + 1) * θ x i) := fun i => congrFun e (p, .inl i)
    have w253539 := left_ne_zero_of_mul ((e1 p).trans_ne (mul_ne_zero s0 (mul_ne_zero n1 n0)))
    obtain ⟨β, g, rfl⟩ := (bs.sep x hx y hy).1 ⟨_, mul_ne_zero (inv_ne_zero w253539) (mul_ne_zero s0 n1), funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_assoc, ← e1, inv_mul_cancel_left₀ w253539]⟩
    obtain ⟨σ, hσ⟩ := w855738 β g
    have e2 := (w646542 β g _ (hσ o) x hx).symm.trans e
    have w694113 : (D.w825404 (w964983.v930430 D β) x ^ k) ^ (n + 1 + 1) = s := mul_right_cancel₀ (mul_ne_zero n1 n0) (congrFun e2 (p, .inl p))
    rw [w694113] at e2
    have w033666 : σ o = o := inj x hx (funext fun a => mul_left_cancel₀ n0 (mul_left_cancel₀ s0 (congrFun e2 (p, .inr a))))
    have := hσ o
    rw [w033666] at this
    exact ⟨β, (st β g).2 this, rfl⟩
  rintro z ⟨_, ⟨p, rfl⟩, z0⟩ h
  exact (cn z).2 (w373349 (u := (u · o)) bs.model (fun y v s s0 => (w022064 y v s s0 _).2 ⟨o, rfl⟩) p z0 h)

end w399838.w891328.w209066

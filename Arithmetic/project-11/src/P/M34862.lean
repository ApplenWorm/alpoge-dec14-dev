import P.M46214
import P.M42316
import P.M67784

noncomputable section
namespace w403962.w233010.w854193
open w439130
open MvPolynomial w357961.w560388.w846893
open w357961.w080701 (w702044)

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem w413573 {S : Submodule K (v129527 K dep)} {γ γ' : ℝ} {x y : v129527 K dep}
    (hx : x ∈ S * w271546 p dep K 1 γ) (hy : y ∈ w271546 p dep K 1 γ') :
    x * y ∈ S * w271546 p dep K 1 (γ + γ') := by
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x₁ x₂ h₁ h₂ => ?_)
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul ha (w294710 hb hy)
  · rw [add_mul]
    exact add_mem h₁ h₂

private theorem w539898 {γ γ' : ℝ} (h : γ ≤ γ') : w271546 p dep K 1 γ ≤ w271546 p dep K 1 γ' :=
  fun _ hx => w360855.w333856 (fun _ => le_rfl) h hx

private theorem w293543 {M N P Q : Submodule K (v129527 K dep)} (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

end Lemmas

theorem w483675 : w257367 := by
  intro hU hF p _ r m D N κ k τ hC hm hDN hk hkp hτ
  have hk' : r + 4 * κ + 2 ≤ k := by
    have h1 : r + 2 ≤ (r + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold w391297 at hk
    omega
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hC p (by omega) (by omega)
  have w578199 : ∀ l : w937576 r, 1 ≤ (fun _ : w937576 r => m + 1) l := fun _ => Nat.le_add_left 1 m
  set T : v129527 (w702044 p) (fun _ : w937576 r => m + 1) :=
    w199037 p _ (w702044 p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) with hT
  have w857782 : T ∈ w271546 p _ (w702044 p) 1 ((2 * (2 * κ + 1) : ℕ) : ℝ) := by
    have hl : (X (.inl 1) * (X (.inl 0) + X (.inl 1)) : MvPolynomial (w937576 r)
        (w702044 p)).IsHomogeneous 2 :=
      (isHomogeneous_X _ _).mul ((isHomogeneous_X _ _).add (isHomogeneous_X _ _))
    exact w360855.w123060 (w952297 (p := p) (K := w702044 p) w578199 (hl.pow (2 * κ + 1)))
  have w630199 : T ∈ w271546 p _ (w702044 p) 1 k :=
    w360855.w333856 (fun _ => le_rfl) (by exact_mod_cast
                                                    (by omega : 2 * (2 * κ + 1) ≤ k)) w857782
  have w737205 : T ∈ w271546 p _ (w702044 p) τ ((2 * κ + 1) / 2) := by
    refine w606670.2 fun a ha => ?_
    have h1 := w946431 (p := p) (ω' := fun _ => (1 / 4 : ℝ)) (fun l => (hτ l).2) a
    rw [w360855.w840648] at h1
    have h2 := w606670.1 w857782 a ha
    push_cast at h2
    linarith
  have key : ∀ (ℓ : MvPolynomial (Fin 2) (w702044 p)) (q₁ q₂ : MvPolynomial (Fin 2) (w702044 p)),
      ℓ.IsHomogeneous 1 → q₁.IsHomogeneous (2 * (2 * κ + 1) - δ) → q₂.IsHomogeneous
          (2 * (2 * κ + 1) - (3 * κ + 2)) →
      (X 1 * (X 0 + X 1)) ^ (2 * κ + 1) = h * q₁ + ℓ ^ (3 * κ + 2) * q₂ →
      ∀ V, V = w199037 p _ (w702044 p) (rename Sum.inl ℓ) ^ (3 * κ + 2) →
      T ∈ (Submodule.span (w702044 p) {V} ⊔ w783971 p (w702044 p) (m + 1) k (w601466 p (w702044 p) r m) ⊔
        w174628 p (w702044 p) r m D N κ k τ 1) * w271546 p _ (w702044 p) 1 k := by
    intro ℓ q₁ q₂ hℓ hq₁ hq₂ e V hV
    have w706548 : T = w392405 p (w702044 p) r m (w199037 p _ (w702044 p) h) * w199037 p _ (w702044 p) (rename Sum.inl q₁) +
        V * w199037 p _ (w702044 p) (rename Sum.inl q₂) := by
      have e' := congrArg (fun f => w199037 p (fun _ : w937576 r => m + 1) (w702044 p) (rename Sum.inl f)) e
      rw [hV, (hU p (w702044 p) r m).2, hT]
      simp only [map_add, map_mul, map_pow, rename_X] at e' ⊢
      linear_combination e'
    have hA : w392405 p (w702044 p) r m (w199037 p _ (w702044 p) h) ∈
        w174628 p (w702044 p) r m D N κ k τ 1 * w271546 p _ (w702044 p) 1 (δ : ℝ) := by
      have := Submodule.mem_map_of_mem (f := (w392405 p (w702044 p) r m).toLinearMap) hmem
      rw [Submodule.map_mul] at this
      refine w293543 ?_ ?_ this
      · rintro _ ⟨P, hP, rfl⟩
        exact hF p (w702044 p) r m D N κ k τ hm hDN hk hτ P hP
      · rintro _ ⟨P, hP, rfl⟩
        exact (hU p (w702044 p) r m).1 1 δ P hP
    have w434895 : w199037 p _ (w702044 p) (rename Sum.inl q₁) ∈ w271546 p _ (w702044 p) 1
        ((2 * (2 * κ + 1) - δ : ℕ) : ℝ) :=
      w360855.w123060 (w952297 w578199 (hq₁.rename_isHomogeneous))
    have w271792 : w199037 p _ (w702044 p) (rename Sum.inl q₂) ∈ w271546 p _ (w702044 p) 1 k :=
      w360855.w333856 (fun _ => le_rfl) (by exact_mod_cast
                                                      (by omega : 2 * (2 * κ + 1) -
                                                            (3 * κ + 2) ≤ k))
        (w360855.w123060 (w952297 w578199 (hq₂.rename_isHomogeneous)))
    rw [w706548]
    refine add_mem ?_ ?_
    · refine w293543 le_sup_right (w539898 ?_) (w413573 hA w434895)
      have : δ + (2 * (2 * κ + 1) - δ) ≤ k := by omega
      exact_mod_cast this.trans' (by omega)
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_span_singleton_self V))) w271792
  refine Submodule.mem_sup_right ?_
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨w630199, w737205⟩, Submodule.mem_iInf _ |>.2 fun f => ?_⟩
  rcases f with x | i
  · simpa [v495401] using Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self (1 : v129527 (w702044 p) fun _ : w937576 r => m + 1)))) w630199
  · have w037486 : δ ≤ 2 * κ + 1 := by omega
    have w283137 : δ + (3 * κ + 2) ≤ 2  * (2 * κ + 1) := by omega
    fin_cases i
    · obtain ⟨q₁, q₂, hq₁, hq₂, e⟩ :=   w360855.w088942 h0 hh w037486 w283137
      exact key (X 1) q₁ q₂ (isHomogeneous_X _ _) hq₁ hq₂ e _ (by simp [v485645, v495401, v489398])
    · obtain ⟨q₁, q₂, hq₁, hq₂, e⟩ :=   w360855.w542028 h0 hh w037486 w283137
      exact key (X 0 + X 1) q₁ q₂ ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)) hq₁ hq₂ e _
        (by simp [v485645, v495401, v489398])

end w403962.w233010.w854193

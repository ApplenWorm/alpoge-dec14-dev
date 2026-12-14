import P.M75506
import P.M28137
import P.M58801
import P.M81211

section

noncomputable section
namespace w403962.w926509
open w439130 w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

private theorem w936160 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {dep : ι → ℕ}
    {n : ℕ} {f g : WittVector p (v129527 K dep)} (h : ∀ j < n, f.coeff j = g.coeff j) (t : ℝ) :
    w295227 p K dep n f t = w295227 p K dep n g t := by
  have he : ev K (fun _ : Unit => n) (fun _ => f) = ev K (fun _ : Unit => n) (fun _ => g) :=
    MvPolynomial.algHom_ext fun v => by
      simp only [ev, aeval_X]
      exact h v.1.2 v.2
  rw [w295227, w295227, he]

private theorem w282860 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : v129527 K dep}
        (hQ : Q ∈ w271546 p dep K ω γ) : Q ∈ w271546 p dep K ω γ' :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

private theorem w867012 {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : w300491 p κ (v129527 K fun _ : ι => n)) (h : k ≤ k') : w783971 p K n k r ≤ w783971 p K n k' r := by
  have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
  exact Submodule.map_mono (inf_le_inf_left _ fun x hx => w282860 hk hx)

private theorem w364179 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ}
    {M N M' N' : Submodule K (v129527 K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

private theorem w028182 {p : ℕ} [Fact p.Prime] {n : ℕ} (K : ℕ) :
    w124469 p n (w199037 p (w635352 n) (w080701.w702044 p) (X 1) ^ K) =
      w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p) (X 1) ^ K := by
  have hu : w124469 p n ((w317477 p (w635352 n) (w080701.w702044 p) 1).coeff 0) =
      (w317477 p (fun _ : Fin 3 => n) (w080701.w702044 p) 1).coeff 0 := by
    have := congrArg (fun w => WittVector.coeff w 0)
      (w270500.w023259 (p := p) (K := w080701.w702044 p) (φ := Fin.castSucc)
        (dep := fun _ : Fin 3 => n) (w103486 := w635352 n) (fun _ => rfl) 1)
    simp only [WittVector.map_coeff] at this
    exact this
  rw [map_pow, w199037, w199037, aeval_X, aeval_X, map_pow, hu]

theorem w311627 (hS : w799280) (w911673 : w466948)
    (h5 : w159281) {p : ℕ} [Fact p.Prime]
    {n d k K g e t₀ ν : ℕ} {κ lam s γ₁ : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    {α β : Fin d → WittVector p (w080701.w702044 p)} {Q : v129527 (w080701.w702044 p) (w635352 n)} {τ : Fin 3 → ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hF : F.IsHomogeneous d)
    (w948087 : ∀ j < n, (w419294 p n F).coeff j = (∏ i, w545600 p n (α i) (β i)).coeff j)
    (hprim : ∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0)
    (hind : ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0)
    (hQ : Q ∈ w548977 p (w635352 n) (w080701.w702044 p) 1 e)
    (w129428 : ∀ i, Q ∈ w295227 p (w080701.w702044 p) (w635352 n) n (w545600 p n (α i) (β i)) ν)
    (hK : (d - 1) * (n + 2) * (t₀ + 1) ≤ K) (hk : K + e ≤ k) (hκ : 0 ≤ κ) (w605702 : 0 ≤ lam)
        (hs : 0 ≤ s)
    (w551961 : 0 ≤ τ 0) (w532044 : τ 0 ≤ (1 + s) * lam) (hτ1 : 0 ≤ τ 1) (w703474 : τ 1 ≤ (1 + s) * lam)
    (hτ2 : 0 ≤ τ 2) (w378263 : τ 2 ≤ (d * (1 + s) - κ) * lam)
    (I : v174850 (w635352 n)) (hI : (t₀ : ℝ) + v957260 p 1 I ≤ ν) :
    ∃ P ∈ null p (w080701.w702044 p) n k (w597723 p n F) τ
        (w209927 (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) γ₁)
            (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (w793855 j f)) ^ w540466 K
            g j f) 1,
      w124469 p n
          (w199037 p (w635352 n) (w080701.w702044 p) (X 1) ^ K * D p (w080701.w702044 p) I Q) - P ∈
        w783971 p (w080701.w702044 p) n (K + e) (w597723 p n F) * w271546 p (fun _ : Fin 3 => n)
            (w080701.w702044 p) 1 (K + e) := by
  have h0 : ∀ l, 1 ≤ w635352 n l := fun _ => hn
  have w842001 : 0 ≤ v957260 p 1 I := w073840 (fun _ => zero_le_one) I
  have hk' : (K : ℝ) + e ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have w785565 : ∀ i, D p (w080701.w702044 p) I Q ∈
      w295227 p (w080701.w702044 p) (w635352 n) n (w545600 p n (α i) (β i)) (t₀ : ℝ) := by
    intro i
    have := h5 p n (α i) (β i) Q ν ((ν : ℝ) - t₀) I (w129428 i) (by linarith)
    rwa [sub_sub_cancel] at this
  have w739702 : D p (w080701.w702044 p) I Q ∈ w548977 p (w635352 n) (w080701.w702044 p) 1 ((e : ℝ) - v957260 p 1 I) :=
    w168005 I hQ
  have hA : w199037 p (w635352 n) (w080701.w702044 p) (X 1) ^ K * D p (w080701.w702044 p) I Q ∈
      w295227 p (w080701.w702044 p) (w635352 n) n (w419294 p n F) (t₀ : ℝ) := by
    rw [w936160 w948087]
    have w458281 := w911673 p n d t₀ α β (D p (w080701.w702044 p) I Q)
        ((e : ℝ) - v957260 p 1 I) hn hd hprim hind w739702 w785565
    rw [← Nat.sub_add_cancel hK, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ w458281
  have w275887 : w199037 p (w635352 n) (w080701.w702044 p) (X 1) ^ K ∈ w548977 p (w635352 n) (w080701.w702044 p) 1
      (K : ℝ) := by
    rw [← map_pow]
    exact w952297 h0 (isHomogeneous_X_pow _ _)
  have w190548 := w256183 w275887 w739702
  obtain ⟨P, hP, hR⟩ := hS p n d (K + e) t₀ F _ _ κ lam s τ hn hF w190548
      (by push_cast; linarith) hA hκ w605702 hs
    w551961 w532044 hτ1 w703474 hτ2 w378263
  rw [Nat.cast_add] at hP
  have w525367 : (K : ℝ) + ((e : ℝ) - v957260 p 1 I) ≤ (K : ℝ) + e := by linarith
  refine ⟨P, ?_, w364179 le_rfl (fun x hx => w282860 w525367 hx) hR⟩
  have w248363 : P ∈ w271546 p (fun _ : Fin 3 => n) (w080701.w702044 p) 1 (k : ℝ) :=
    w282860 hk' (Submodule.mem_inf.1 hP).1
  have hE : (1 + s) * ((K : ℝ) + ((e : ℝ) - v957260 p 1 I)) ≤ (1 + s) * ((K : ℝ) + e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have w261715 : P ∈ w271546 p (fun _ : Fin 3 => n) (w080701.w702044 p) τ
      (lam * ((1 + s) * ((K : ℝ) + e) - κ * ((t₀ : ℝ) - 1))) :=
    w282860 (mul_le_mul_of_nonneg_left (by linarith) w605702) (Submodule.mem_inf.1 hP).2
  have w453659 : w124469 p n (D p (w080701.w702044 p) I Q) ∈ w271546 p (fun _ : Fin 3 => n)
      (w080701.w702044 p) 1 (k : ℝ) :=
    w270500.w682818 (φ := Fin.castSucc) (fun _ => rfl)
      (w282860 (by linarith) (w606670.2 fun a ha => (w423200.1 w739702 a ha).le))
  have hcases : ∀ (M : Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : Fin 3 => n))
      (u : v129527 (w080701.w702044 p) fun _ : Fin 3 => n),
      (u = w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p) (X 1) ^ K ∨ u = 1) →
      P ∈ (Submodule.span (w080701.w702044 p) {u} ⊔ w783971 p (w080701.w702044 p) n k
          (w597723 p n F) ⊔ M) *
        w271546 p (fun _ : Fin 3 => n) (w080701.w702044 p) 1 (k : ℝ) := by
    intro M u hu
    rcases hu with rfl | rfl
    · have h1 : w124469 p n
        (w199037 p (w635352 n) (w080701.w702044 p) (X 1) ^ K * D p (w080701.w702044 p) I Q) ∈
          (Submodule.span (w080701.w702044 p) {w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p) (X 1) ^ K} ⊔
            w783971 p (w080701.w702044 p) n k (w597723 p n F) ⊔ M) * w271546 p (fun _ : Fin 3 => n)
                (w080701.w702044 p) 1 (k : ℝ) := by
        rw [map_mul, w028182]
        exact w364179 (le_sup_left.trans le_sup_left) le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) w453659)
      have h2 : w124469 p n
          (w199037 p (w635352 n) (w080701.w702044 p) (X 1) ^ K * D p (w080701.w702044 p) I Q) - P ∈
          (Submodule.span (w080701.w702044 p) {w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p) (X 1) ^ K} ⊔
            w783971 p (w080701.w702044 p) n k (w597723 p n F) ⊔ M) * w271546 p (fun _ : Fin 3 => n)
                (w080701.w702044 p) 1 (k : ℝ) :=
        w364179
            ((w867012 (w597723 p n F) hk).trans (le_sup_right.trans le_sup_left))
          (fun x hx => w282860 (w525367.trans hk') hx) hR
      have h3 := sub_mem h1 h2
      rwa [sub_sub_cancel] at h3
    · have := Submodule.mul_mem_mul
        (Submodule.mem_span_singleton_self (1 : v129527 (w080701.w702044 p) fun _ : Fin 3 => n)) w248363
      rw [one_mul] at this
      exact w364179 (le_sup_left.trans le_sup_left) le_rfl this
  first | simp only [null] | skip
  refine Submodule.mem_sup_right
      (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨w248363, w261715⟩, (Submodule.mem_iInf _).2 fun f => ?_⟩)
  refine hcases _ _ ?_
  fin_cases f <;> simp [w793855, w540466]

end w403962.w926509

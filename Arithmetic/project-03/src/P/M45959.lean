module
public import P.M04309
public import P.M39652
import P.M08473

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

private theorem w364179 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {M N M' N' : Submodule K (v129527 K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

theorem w792763 {p : ℕ} [Fact p.Prime] {n R : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (B : v129527 (w080701.w702044 p) (w635352 n)) :
    w859392 p n R (w199037 p (w635352 n) (w080701.w702044 p) (X 1) ^ K * B) =
      w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1) : MvPolynomial (w502142 R) ℤ)) ^ K *
        w859392 p n R B := by
  have w143865 : 0 < n := hn
  have hu : w859392 p n R (w199037 p (w635352 n) (w080701.w702044 p) (X 1)) =
      w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (X (Sum.inl 1)) := by
    rw [w199037, w199037, aeval_X, aeval_X, w846084.w995281 (p := p) (dep := w635352 n) ⟨((1 : Fin 2), 0), w143865⟩,
      w846084.w995281 (p := p) (dep := fun _ : w502142 R => n) ⟨((Sum.inl 1 : w502142 R), 0), w143865⟩]
    simp only [map_pow, w859392]
    exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
  rw [map_mul, map_pow, hu, map_X]

theorem w065444 (hS : w732225) (hY : w416914) (hE : w257447) (w911673 : w965966) (h5 : w661995)
    {p : ℕ} [Fact p.Prime] {n d k R K g e t₀ ν : ℕ} {lam s M γ₁ : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    {α β : Fin d → WittVector p (w080701.w702044 p)} {Q : v129527 (w080701.w702044 p) (w635352 n)} {τ : w502142 R → ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hF : F.IsHomogeneous d)
    (w948087 : ∀ j < n, (w419294 p n F).coeff j = (∏ i, w545600 p n (α i) (β i)).coeff j)
    (hprim : ∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0)
    (hind : ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0)
    (hQ : Q ∈ w548977 p (w635352 n) (w080701.w702044 p) 1 e)
    (w129428 : ∀ i, Q ∈ w295227 p (w080701.w702044 p) (w635352 n) n (w545600 p n (α i) (β i)) ν)
    (hK : (d - 1) * (n + 2) * (t₀ + 1) ≤ K) (hk : K + e ≤ k) (w937202 : R * (K + e) ≤ k) (ht₀ : 3 ≤ t₀) (w605702 : 0 ≤ lam) (hs : 0 ≤ s)
    (hM : 0 ≤ M) (w588167 : M ≤ d * (1 + s)) (hτ : ∀ l, 0 ≤ τ l) (w551961 : τ (Sum.inl 0) ≤ (1 + s) * lam)
    (hτ1 : τ (Sum.inl 1) ≤ (1 + s) * lam) (hτ2 : τ (Sum.inl 2) ≤ M * lam)
    (I : v174850 (w635352 n)) (hI : (t₀ : ℝ) + v957260 p 1 I ≤ ν) :
    ∃ P ∈ null p (w080701.w702044 p) n k (w881762 p n R F) τ
        (w209927 (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) γ₁)
        (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (w326793 R j f)) ^
          w068731 R (n - 1) K g t₀ j f) 1,
      w859392 p n R (w199037 p (w635352 n) (w080701.w702044 p) (X 1) ^ K * D p (w080701.w702044 p) I Q) - P ∈
        w783971 p (w080701.w702044 p) n (K + e) (w881762 p n R F) *
          w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 (K + e) := by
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
    rw [w704063 w948087]
    have w458281 := w911673 p n d t₀ α β (D p (w080701.w702044 p) I Q) ((e : ℝ) - v957260 p 1 I) hn hd hprim hind w739702 w785565
    rw [← Nat.sub_add_cancel hK, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ w458281
  have w275887 : w199037 p (w635352 n) (w080701.w702044 p) (X 1) ^ K ∈ w548977 p (w635352 n) (w080701.w702044 p) 1 (K : ℝ) := by
    rw [← map_pow]
    exact w952297 h0 (isHomogeneous_X_pow _ _)
  have w190548 := w256183 w275887 w739702
  obtain ⟨P, hP, hR⟩ := hS p n d (K + e) t₀ R F _ _ lam s M τ hn hd hF w190548 (by push_cast; linarith) hA w605702 hs hM
    w588167 hτ w551961 hτ1 hτ2
  rw [Nat.cast_add] at hP hR
  obtain ⟨hP', w022361⟩ := Submodule.mem_inf.1 hP
  obtain ⟨hP1, w587222⟩ := Submodule.mem_inf.1 hP'
  refine ⟨P, ?_, hR⟩
  have w248363 : P ∈ w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 (k : ℝ) :=
    w606670.2 fun a ha => (w606670.1 hP1 a ha).trans hk'
  have w525367 : (K : ℝ) + ((e : ℝ) - v957260 p 1 I) ≤ (K : ℝ) + e := by linarith
  have w261715 : P ∈ w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) τ
      (lam * ((1 + s) * ((K : ℝ) + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) :=
    w606670.2 fun a ha => (w606670.1 w587222 a ha).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left w525367 (by linarith)) _) w605702)
  have w686054 : w859392 p n R (w199037 p (w635352 n) (w080701.w702044 p) (X 1) ^ K * D p (w080701.w702044 p) I Q) - P ∈
      w783971 p (w080701.w702044 p) n k (w881762 p n R F) * w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 k :=
    w364179 (w304678 _ hk) (fun x hx => w606670.2 fun a ha => (w606670.1 hx a ha).trans hk') hR
  have hB : w859392 p n R (D p (w080701.w702044 p) I Q) ∈
      w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 ((k - K : ℕ) : ℝ) := by
    have hle : (e : ℝ) - v957260 p 1 I ≤ ((k - K : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      linarith
    exact w270500.w682818 (φ := w173391 R) (fun _ => rfl)
      (w606670.2 fun a ha => (w423200.1 w739702 a ha).le.trans hle)
  have w407711 : P ∈ (Submodule.span (w080701.w702044 p)
      {w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 3) : MvPolynomial (w502142 R) ℤ)) ^ K} ⊔
        w783971 p (w080701.w702044 p) n k (w881762 p n R F)) * w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 k := by
    have h1 := hY p n k R K F _ hn (by omega) hB
    rw [← w792763 hn] at h1
    have h2 := sub_mem h1 (w364179 le_sup_right le_rfl w686054)
    rwa [sub_sub_cancel] at h2
  have hg : ((t₀ - 2 : ℕ) : ℝ) + 1 = (t₀ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have w676923 : P ∈ w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 ((K : ℝ) + e) ⊓
      w360719 p (fun _ : w502142 R => n) (w080701.w702044 p) (w369643 R) (((t₀ - 2 : ℕ) : ℝ) + 1) := by
    rw [hg]
    exact Submodule.mem_inf.2 ⟨hP1, w022361⟩
  have w348608 : ∀ e' : Fin R, ((e' : ℕ) + 1 : ℝ) * ((K : ℝ) + e) ≤ k := fun e' => by
    have h1 : ((e' : ℕ) + 1) * (K + e) ≤ k := (Nat.mul_le_mul_right _ e'.isLt).trans w937202
    exact_mod_cast h1
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨w248363, w261715⟩,
    (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun e' => ?_⟩)⟩)
  · exact w364179 le_sup_left le_rfl w407711
  · have hU : w199037 p (fun _ : w502142 R => n) (w080701.w702044 p)
        (MvPolynomial.map (Int.castRingHom _) (w326793 R 0 (Sum.inl 1))) ^
          w068731 R (n - 1) K g t₀ 0 (Sum.inl 1) = 1 := pow_zero _
    have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
      (1 : v129527 (w080701.w702044 p) fun _ : w502142 R => n)) w248363
    rw [one_mul] at h1
    simp only [hU]
    exact w364179 (le_sup_left.trans le_sup_left) le_rfl h1
  · exact w364179 le_sup_left le_rfl (hE p n k R F (t₀ - 2) e' _ P hn (w348608 e') w676923)

end w439130.v447140

module
public import P.M04309
public import P.M39652
public import P.M58801
import P.M08473

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

private theorem w364179 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {M N M' N' : Submodule K (v129527 K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

theorem w791656 (hB : w912642) {p : ℕ} [Fact p.Prime] {n k R K e H δ t₀ : ℕ}
    {c lam s γ₀ : ℝ} {F : MvPolynomial (Fin 2) ℤ} {Q : v129527 (w080701.w702044 p) (w635352 n)}
    {f : MvPolynomial (Fin 2) (w080701.w702044 p)} {τ : w502142 R → ℝ} (hn : 1 ≤ n) (w029106 : f ≠ 0)
    (hf : f.IsHomogeneous δ) (hδ : δ + K ≤ H) (hk : 5 * H + e ≤ k) (hQ : Q ∈ w548977 p (w635352 n) (w080701.w702044 p) 1 e)
    (w468990 : w199037 p (w635352 n) (w080701.w702044 p) f ∈ w652669 p c Q)
    (h0 : ∀ I : v174850 (w635352 n), v957260 p 1 I ≤ c →
      ∃ P ∈ null p (w080701.w702044 p) n k (w881762 p n R F) τ (w209927 γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (w326793 R j f)) ^
            w068731 R (n - 1) K (3 * H) t₀ j f) 1,
        w859392 p n R (w199037 p (w635352 n) (w080701.w702044 p) (X 1) ^ K * D p (w080701.w702044 p) I Q) - P ∈
          w783971 p (w080701.w702044 p) n (K + e) (w881762 p n R F) *
            w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 (K + e))
    (w551961 : τ (Sum.inl 0) ≤ (1 + s) * lam) (hτ1 : τ (Sum.inl 1) ≤ (1 + s) * lam) :
    w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
      null p (w080701.w702044 p) n k (w881762 p n R F) τ (w209927 γ₀ (lam * (4 * H * (1 + s))))
        (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (w326793 R j f)) ^
          w068731 R (n - 1) K (3 * H) t₀ j f) 2 := by
  have w942730 : (5 * H + e : ℝ) ≤ k := by exact_mod_cast hk
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have w143865 : 0 < n := hn
  have w429662 : ∀ l : w502142 R, w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (X l) =
      X (⟨(l, 0), w143865⟩ : v973332 fun _ : w502142 R => n) ^ p ^ (n - 1) := fun l => by
    rw [w199037, aeval_X, w846084.w995281 (p := p) (dep := fun _ : w502142 R => n) ⟨(l, 0), w143865⟩]
    rfl
  have w214820 : ∀ ω : w502142 R → ℝ,
      w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
        w548977 p (fun _ : w502142 R => n) (w080701.w702044 p) ω (((2 * H : ℕ) : ℝ) * (ω (Sum.inl 0) + ω (Sum.inl 1))) :=
    fun ω => by
      rw [map_mul]
      exact w595802 (w256183 (w548597 ω (l := Sum.inl 0) hn) (w548597 ω (l := Sum.inl 1) hn)) _
  have w246726 : ∀ g : MvPolynomial (Fin 2) (w080701.w702044 p), w859392 p n R (w199037 p (w635352 n) (w080701.w702044 p) g) =
      w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (rename (w173391 R) g) := fun g => by
    have h : (w859392 p n R).comp (w199037 p (w635352 n) (w080701.w702044 p)) =
        (w199037 p (fun _ : w502142 R => n) (w080701.w702044 p)).comp (rename (w173391 R)) := by
      refine algHom_ext fun i => ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, w429662,
        w199037, aeval_X, w846084.w995281 (p := p) (dep := w635352 n) ⟨(i, 0), w143865⟩, map_pow, w859392]
      exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
    exact DFunLike.congr_fun h g
  have w536564 : ∀ {γ : ℝ} {P : v129527 (w080701.w702044 p) (w635352 n)}, P ∈ w271546 p (w635352 n) (w080701.w702044 p) 1 γ →
      w859392 p n R P ∈ w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 γ := fun hP =>
    w270500.w682818 (φ := w173391 R) (fun _ => rfl) hP
  have hmono : ∀ {γ γ' : ℝ} {P : v129527 (w080701.w702044 p) fun _ : w502142 R => n}, γ ≤ γ' →
      P ∈ w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 γ →
      P ∈ w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 γ' := fun h hP =>
    w606670.2 fun a ha => (w606670.1 hP a ha).trans h
  have core : ∀ a : MvPolynomial (Fin 2) (w080701.w702044 p), a.totalDegree ≤ 4 * H →
      w859392 p n R (w199037 p (w635352 n) (w080701.w702044 p) (a * (X 1 ^ (H - δ) * f))) ∈
        (w783971 p (w080701.w702044 p) n k (w881762 p n R F) ⊔
          null p (w080701.w702044 p) n k (w881762 p n R F) τ (w209927 γ₀ (lam * (4 * H * (1 + s))))
            (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (w326793 R j f)) ^
              w068731 R (n - 1) K (3 * H) t₀ j f) 1) *
          w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 k := by
    intro a ha
    have hfe : w199037 p (w635352 n) (w080701.w702044 p) f ∈ w548977 p (w635352 n) (w080701.w702044 p) 1 δ :=
      w952297 (fun _ => hn) hf
    have w477261 := w202732 hQ hfe w468990
    set c₀ := w199037 p (w635352 n) (w080701.w702044 p) (X 1 ^ (H - δ) * a) with hc₀
    have heq : w199037 p (w635352 n) (w080701.w702044 p) (a * (X 1 ^ (H - δ) * f)) =
        c₀ * w199037 p (w635352 n) (w080701.w702044 p) f := by
      rw [hc₀, ← map_mul]
      congr 1
      ring
    rw [heq]
    generalize w199037 p (w635352 n) (w080701.w702044 p) f = B at w477261 ⊢
    induction w477261 using Submodule.span_induction with
    | zero => rw [mul_zero, map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add c₀, map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm, map_smul]; exact Submodule.smul_mem _ r hx
    | mem x hx =>
      obtain ⟨I, hI, A, hA, rfl⟩ := hx
      obtain ⟨P, hP, hR⟩ := h0 I hI
      set C := w859392 p n R (w199037 p (w635352 n) (w080701.w702044 p) (X 1 ^ (H - δ - K) * a) * A) with hC
      have w462571 : (X 1 : MvPolynomial (Fin 2) (w080701.w702044 p)) ^ (H - δ) = X 1 ^ K * X 1 ^ (H - δ - K) := by
        rw [← pow_add]
        congr 1
        omega
      have hsplit : w859392 p n R (c₀ * (D p (w080701.w702044 p) I Q * A)) =
          w859392 p n R (w199037 p (w635352 n) (w080701.w702044 p) (X 1) ^ K * D p (w080701.w702044 p) I Q) * C := by
        rw [hC, ← map_mul (w859392 p n R), hc₀, w462571]
        congr 1
        simp only [map_mul, map_pow]
        ring
      have w713593 : C ∈ w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 ((5 * H - K : ℕ) : ℝ) := by
        refine w536564 (w606670.2 fun b hb => (w606670.1 (w294710 (w059951 (fun _ => hn)
          (m := H - δ - K + 4 * H) ?_) hA) b hb).trans ?_)
        · exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_X_pow _ _).le ha)
        · rw [← Nat.cast_add]
          exact Nat.cast_le.2 (by omega)
      rw [hsplit, ← sub_add_cancel (w859392 p n R (w199037 p (w635352 n) (w080701.w702044 p) (X 1) ^ K *
        D p (w080701.w702044 p) I Q)) P, add_mul]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 := w413573 hR w713593
        have h2 : w783971 p (w080701.w702044 p) n (K + e) (w881762 p n R F) *
            w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 ((K : ℝ) + e + ((5 * H - K : ℕ) : ℝ)) ≤
            w783971 p (w080701.w702044 p) n k (w881762 p n R F) *
              w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 k :=
          w364179 (w304678 _ (by omega)) fun x hx => hmono (by
            have : K + e + (5 * H - K) ≤ k := by omega
            exact_mod_cast this) hx
        exact w364179 le_sup_left le_rfl (h2 h1)
      · refine Submodule.mul_mem_mul (Submodule.mem_sup_right hP) (hmono ?_ w713593)
        have : 5 * H - K ≤ k := by omega
        exact_mod_cast this
  obtain ⟨⟨a, b, ha, hb, hab⟩, ⟨a', b', ha', hb', hab'⟩⟩ := hB (w080701.w702044 p) f δ H w029106 hf (by omega)
  have place : ∀ (w : Fin 2) (a b : MvPolynomial (Fin 2) (w080701.w702044 p)), a.totalDegree ≤ 4 * H →
      b.totalDegree ≤ 4 * H → (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * f) + b * X w ^ (3 * H) →
      w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
        (Submodule.span (w080701.w702044 p)
            {w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (X (w173391 R w)) ^ (3 * H)} ⊔
          w783971 p (w080701.w702044 p) n k (w881762 p n R F) ⊔
          null p (w080701.w702044 p) n k (w881762 p n R F) τ (w209927 γ₀ (lam * (4 * H * (1 + s))))
            (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (w326793 R j f)) ^
              w068731 R (n - 1) K (3 * H) t₀ j f) 1) *
          w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 k := by
    intro w a b ha hb hw
    have hE : w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) =
        w859392 p n R (w199037 p (w635352 n) (w080701.w702044 p) (a * (X 1 ^ (H - δ) * f))) +
          w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (X (w173391 R w)) ^ (3 * H) *
            w859392 p n R (w199037 p (w635352 n) (w080701.w702044 p) b) := by
      have e1 : w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) =
          w859392 p n R (w199037 p (w635352 n) (w080701.w702044 p) ((X 0 * X 1) ^ (2 * H))) := by
        rw [w246726]
        simp only [map_pow, map_mul, rename_X]
        rfl
      have e2 : w859392 p n R (w199037 p (w635352 n) (w080701.w702044 p) (X w ^ (3 * H))) =
          w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (X (w173391 R w)) ^ (3 * H) := by
        rw [w246726]
        simp only [map_pow, rename_X]
      rw [e1, hw, map_add, map_add, map_mul (w199037 p (w635352 n) (w080701.w702044 p)) b, map_mul (w859392 p n R), e2]
      ring
    rw [hE]
    refine Submodule.add_mem _ (w364179 (sup_le_sup_right le_sup_right _) le_rfl (core a ha)) ?_
    refine Submodule.mul_mem_mul
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (hmono ?_ (w536564 (w059951 (fun _ => hn) hb)))
    have : 4 * H ≤ k := by omega
    exact_mod_cast this
  have w123109 : w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
      w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 k :=
    w606670.2 fun a ha => (w423200.1 (w214820 1) a ha).le.trans (by
      simp only [Pi.one_apply]
      push_cast
      nlinarith)
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨w123109, ?_⟩, ?_⟩)
  · refine w606670.2 fun a ha => (w423200.1 (w214820 τ) a ha).le.trans ?_
    show ((2 * H : ℕ) : ℝ) * (τ (Sum.inl 0) + τ (Sum.inl 1)) ≤ lam * (4 * H * (1 + s))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add w551961 hτ1) (by positivity : (0 : ℝ) ≤ 2 * H)]
  · refine (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun e' => ?_⟩)
    · have h := place 0 a' b' ha' hb' hab'
      have hU : w199037 p (fun _ : w502142 R => n) (w080701.w702044 p)
          (MvPolynomial.map (Int.castRingHom _) (w326793 R 1 (Sum.inl 0))) ^
            w068731 R (n - 1) K (3 * H) t₀ 1 (Sum.inl 0) =
          w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (X (w173391 R 0)) ^ (3 * H) := by
        show w199037 p (fun _ : w502142 R => n) (w080701.w702044 p)
          (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 0))) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have h := place 1 a b ha hb hab
      have hU : w199037 p (fun _ : w502142 R => n) (w080701.w702044 p)
          (MvPolynomial.map (Int.castRingHom _) (w326793 R 1 (Sum.inl 1))) ^
            w068731 R (n - 1) K (3 * H) t₀ 1 (Sum.inl 1) =
          w199037 p (fun _ : w502142 R => n) (w080701.w702044 p) (X (w173391 R 1)) ^ (3 * H) := by
        show w199037 p (fun _ : w502142 R => n) (w080701.w702044 p)
          (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1))) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have hU : w199037 p (fun _ : w502142 R => n) (w080701.w702044 p)
          (MvPolynomial.map (Int.castRingHom _) (w326793 R 1 (Sum.inr e'))) ^
            w068731 R (n - 1) K (3 * H) t₀ 1 (Sum.inr e') = 1 := pow_zero _
      have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
        (1 : v129527 (w080701.w702044 p) fun _ : w502142 R => n)) w123109
      rw [one_mul] at h1
      simp only [hU]
      exact w364179 (le_sup_left.trans le_sup_left) le_rfl h1

end w439130.v447140

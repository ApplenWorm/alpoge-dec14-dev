import P.M75506
import P.M58801
import P.M08473

section

noncomputable section
namespace w403962.w926509
open w439130 w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

private theorem w744031 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {dep : ι → ℕ} {ω : ι → ℝ}
    {γ γ' : ℝ} {P : v129527 K dep} (hP : P ∈ w548977 p dep K ω γ) (h : γ ≤ γ') : P ∈ w271546 p dep K ω γ' :=
  w606670.2 fun a ha => (w423200.1 hP a ha).le.trans h

private theorem w076270 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {ω : ι → ℝ}
    {γ γ' : ℝ} {P : v129527 K dep} (hP : P ∈ w271546 p dep K ω γ) (h : γ ≤ γ') : P ∈ w271546 p dep K ω γ' :=
  w606670.2 fun a ha => (w606670.1 hP a ha).trans h

private def w133968 (n : ℕ) (v : v973332 (w635352 n)) : v973332 (fun _ : Fin 3 => n) :=
    ⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩

private theorem w076707 (n : ℕ) : Function.Injective (w133968 n) := by
  rintro ⟨⟨i, j⟩, w573381⟩ ⟨⟨i', j'⟩, hw⟩ h
  have h1 : (Fin.castSucc i, j) = (Fin.castSucc i', j') := congrArg Subtype.val h
  have hi : i = i' := Fin.castSucc_injective _ (congrArg Prod.fst h1)
  have hj : j = j' := congrArg Prod.snd h1
  subst hi hj
  rfl

private theorem w688800 {p : ℕ} [Fact p.Prime] {n : ℕ} {γ : ℝ}
    {P : v129527 (w080701.w702044 p) (w635352 n)}
    (hP : P ∈ w271546 p (w635352 n) (w080701.w702044 p) 1 γ) :
    w124469 p n P ∈ w271546 p (fun _ : Fin 3 => n) (w080701.w702044 p) 1 γ := by
  refine w606670.2 fun a ha => ?_
  have hs : (w124469 p n P).support = Finset.image
      (Finsupp.mapDomain (w133968 n)) P.support :=
    support_rename_of_injective (w076707 n)
  rw [hs] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  have w795580 : v957260 p (1 : Fin 3 → ℝ) (Finsupp.mapDomain (w133968 n) b) = v957260 p (1 : Fin 2 → ℝ) b := by
    simp only [v957260, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index
        (h := fun (i : v973332 (fun _ : Fin 3 => n)) (c : ℕ) => c • ((1 : Fin 3 → ℝ) i.1.1 * w269440 p i))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    rfl
  rw [w795580]
  exact w606670.1 hP b hb

private theorem w744804 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    (l : ι)
    (hl : 0 < dep l) : w199037 p dep K (X l) = X (⟨(l, 0), hl⟩ : v973332 dep) ^ p ^ (dep l - 1) := by
  rw [w199037, aeval_X]
  exact congrArg (· ^ p ^ (dep l - 1))
      (w846084.w995281 (p := p) (A := K) (⟨(l, 0), hl⟩ : v973332 dep))

private theorem w683329 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    (g : MvPolynomial (Fin 2) (w080701.w702044 p)) :
    w124469 p n (w199037 p (w635352 n) (w080701.w702044 p) g) =
      w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p) (rename Fin.castSucc g) := by
  have w143865 : 0 < n := hn
  have h : (w124469 p n).comp (w199037 p (w635352 n) (w080701.w702044 p)) =
      (w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p)).comp (rename Fin.castSucc) := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, w744804 i w143865, w744804
        (Fin.castSucc i) w143865]
    exact (map_pow (w124469 p n) _ _).trans
        (congrArg (· ^ p ^ (n - 1)) (rename_X (w133968 n) _))
  exact DFunLike.congr_fun h g

private theorem w221478 {ι : Type} {p : ℕ} {dep : ι → ℕ} (ω : ι → ℝ) (v : v973332 dep) (m : ℕ) :
    v957260 p ω (Finsupp.single v m) = m * (ω v.1.1 * w269440 p v) := by
  rw [v957260, Finsupp.weight_apply,
    Finsupp.sum_single_index (h := fun (i : v973332 dep) (c : ℕ) => c • (ω i.1.1 * w269440 p i))
        (zero_smul _ _), nsmul_eq_mul]

private theorem w800136 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (ω : Fin 3 → ℝ)
    (l : Fin 3) :
    w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p) (X l) ∈ w548977 p (fun _ : Fin 3 => n)
            (w080701.w702044 p) ω (ω l) := by
  have w143865 : 0 < n := hn
  have hb : w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p) (X l) =
      monomial (Finsupp.single (⟨(l, 0), w143865⟩ : v973332 (fun _ : Fin 3 => n)) (p ^ (n - 1))) 1 := by
    rw [w744804 l w143865]
    exact X_pow_eq_monomial
  refine w423200.2 fun a ha => ?_
  rw [hb] at ha
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  refine (w221478 ω _ _).trans ?_
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]
    congr 1
    omega
  show ((p ^ (n - 1) : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) = ω l
  rw [Nat.cast_pow, zero_add, pow_one, hpn]
  field_simp

private theorem w898195 {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) {g : MvPolynomial (Fin 2) (w080701.w702044 p)}
    {m : ℕ} (hg : g.totalDegree ≤ m) : w199037 p (w635352 n) (w080701.w702044 p) g ∈ w271546 p (w635352 n)
        (w080701.w702044 p) 1 m := by
  rw [← sum_homogeneousComponent g, map_sum]
  refine Submodule.sum_mem _ fun i hi => w744031
    (w952297 (fun _ => hn) (homogeneousComponent_isHomogeneous i g)) ?_
  have := Finset.mem_range.1 hi
  exact_mod_cast (by omega : i ≤ m)

private theorem w601173 {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    {M N P Q : Submodule R A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul (h₁ hm) (h₂ hn)

private theorem w169049 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    {M : Submodule K (v129527 K fun _ : Fin 3 => n)} {a b : ℝ} {N c : v129527 K fun _ : Fin 3 => n}
    (hN : N ∈ M * w271546 p (fun _ : Fin 3 => n) K 1 a) (hc : c ∈ w271546 p (fun _ : Fin 3 => n) K 1 b) :
    N * c ∈ M * w271546 p (fun _ : Fin 3 => n) K 1 (a + b) := by
  have h : M * w271546 p (fun _ : Fin 3 => n) K 1 a * w271546 p (fun _ : Fin 3 => n) K 1 b ≤
      M * w271546 p (fun _ : Fin 3 => n) K 1 (a + b) := by
    rw [mul_assoc]
    exact w601173 le_rfl (Submodule.mul_le.2 fun x hx y hy => w294710 hx hy)
  exact h (Submodule.mul_mem_mul hN hc)

private theorem w867012 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : w300491 p Unit (v129527 K fun _ : Fin 3 => n)) (h : k ≤ k') : w783971 p K n k r ≤ w783971 p K n k' r := by
  refine Submodule.map_mono (inf_le_inf_left _ fun x hx => w076270 hx ?_)
  exact_mod_cast h

theorem w023000 (hB : w633102) {p : ℕ} [Fact p.Prime] {n k K e H δ : ℕ}
    {c lam s γ₀ : ℝ}
    {F : MvPolynomial (Fin 2) ℤ} {Q : v129527 (w080701.w702044 p) (w635352 n)}
        {f : MvPolynomial (Fin 2) (w080701.w702044 p)}
    {τ : Fin 3 → ℝ} (hn : 1 ≤ n) (w029106 : f ≠ 0) (hf : f.IsHomogeneous δ) (hδ : δ + K ≤ H)
        (hk : 5 * H + e ≤ k)
    (hQ : Q ∈ w548977 p (w635352 n) (w080701.w702044 p) 1 e)
        (w468990 : w199037 p (w635352 n) (w080701.w702044 p) f ∈ w652669 p c Q)
    (h0 : ∀ I : v174850 (w635352 n), v957260 p 1 I ≤ c →
      ∃ P ∈ null p (w080701.w702044 p) n k (w597723 p n F) τ (w209927 γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (w793855 j f)) ^ w540466 K
          (3 * H) j f) 1,
        w124469 p n
            (w199037 p (w635352 n) (w080701.w702044 p) (X 1) ^ K * D p (w080701.w702044 p) I Q) - P ∈
          w783971 p (w080701.w702044 p) n (K + e) (w597723 p n F) * w271546 p (fun _ : Fin 3 => n)
              (w080701.w702044 p) 1 (K + e))
    (w551961 : τ 0 ≤ (1 + s) * lam) (hτ1 : τ 1 ≤ (1 + s) * lam) :
    w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p) (X 0 * X 1) ^ (2 * H) ∈
      null p (w080701.w702044 p) n k (w597723 p n F) τ (w209927 γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (w793855 j f)) ^ w540466 K
          (3 * H) j f) 2 := by
  have w942730 : (5 * H + e : ℝ) ≤ k := by exact_mod_cast hk
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have w214820 : ∀ ω : Fin 3 → ℝ, w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p) (X 0 * X 1) ^ (2 * H) ∈
      w548977 p (fun _ : Fin 3 => n) (w080701.w702044 p) ω (((2 * H : ℕ) : ℝ) * (ω 0 + ω 1)) := fun ω => by
    rw [map_mul]
    exact w595802 (w256183 (w800136 hn ω 0) (w800136 hn ω 1)) _
  have core : ∀ a : MvPolynomial (Fin 2) (w080701.w702044 p), a.totalDegree ≤ 4 * H →
      w124469 p n (w199037 p (w635352 n) (w080701.w702044 p) (a * (X 1 ^ (H - δ) * f))) ∈
        (w783971 p (w080701.w702044 p) n k (w597723 p n F) ⊔
          null p (w080701.w702044 p) n k (w597723 p n F) τ (w209927 γ₀ (lam * (4 * H * (1 + s))))
              (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (w793855 j f)) ^ w540466
              K (3 * H) j f) 1) *
          w271546 p (fun _ : Fin 3 => n) (w080701.w702044 p) 1 k := by
    intro a ha
    have hfe : w199037 p (w635352 n) (w080701.w702044 p) f ∈ w548977 p (w635352 n) (w080701.w702044 p) 1 δ :=
      w952297 (fun _ => hn) hf
    have w477261 := w202732 hQ hfe w468990
    set c₀ := w199037 p (w635352 n) (w080701.w702044 p) (X 1 ^ (H - δ) * a) with hc₀
    have heq : w199037 p (w635352 n) (w080701.w702044 p) (a * (X 1 ^ (H - δ) * f)) = c₀ * w199037 p (w635352 n)
        (w080701.w702044 p) f := by
      rw [hc₀, ← map_mul]
      congr 1
      ring
    rw [heq]
    generalize w199037 p (w635352 n) (w080701.w702044 p) f = B at w477261 ⊢
    induction w477261 using Submodule.span_induction with
    | zero => rw [mul_zero c₀, map_zero (w124469 p n)]; exact Submodule.zero_mem _
    | add x y _ _ hx hy
        => rw [mul_add c₀ x y, map_add (w124469 p n)]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx
        => rw [mul_smul_comm r c₀ x, map_smul
        (w124469 p n)]; exact Submodule.smul_mem _ r hx
    | mem x hx =>
      obtain ⟨I, hI, A, hA, rfl⟩ := hx
      obtain ⟨P, hP, hR⟩ := h0 I hI
      set C := w124469 p n (w199037 p (w635352 n) (w080701.w702044 p) (X 1 ^ (H - δ - K) * a) * A)
          with hC
      have w462571 : (X 1 : MvPolynomial (Fin 2) (w080701.w702044 p)) ^ (H - δ) = X 1 ^ K * X 1 ^
          (H - δ - K) := by
        rw [← pow_add]
        congr 1
        omega
      have hsplit : w124469 p n (c₀ * (D p (w080701.w702044 p) I Q * A)) =
          w124469 p n (w199037 p (w635352 n) (w080701.w702044 p) (X 1) ^ K * D p (w080701.w702044 p) I Q)
              * C := by
        rw [hC, ← map_mul (w124469 p n), hc₀, w462571]
        refine congrArg (w124469 p n) ?_
        simp only [map_mul, map_pow]
        ring
      have w713593 : C ∈ w271546 p (fun _ : Fin 3 => n) (w080701.w702044 p) 1 ((5 * H - K : ℕ) : ℝ) := by
        refine w688800
            (w076270 (w294710 (w898195 hn (m := H - δ - K + 4 * H) ?_) hA) ?_)
        · exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_X_pow _ _).le ha)
        · rw [← Nat.cast_add]
          exact Nat.cast_le.2 (by omega)
      rw [hsplit, ← sub_add_cancel
          (w124469 p n
          (w199037 p (w635352 n) (w080701.w702044 p) (X 1) ^ K * D p (w080701.w702044 p) I Q)) P,
        add_mul _ P C]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 := w169049 hR w713593
        have h2 : w783971 p (w080701.w702044 p) n (K + e) (w597723 p n F) * w271546 p
            (fun _ : Fin 3 => n) (w080701.w702044 p) 1
            ((K : ℝ) + e + ((5 * H - K : ℕ) : ℝ)) ≤
            w783971 p (w080701.w702044 p) n k (w597723 p n F) * w271546 p (fun _ : Fin 3 => n)
                (w080701.w702044 p) 1 k :=
          w601173 (w867012 _ (by omega)) fun x hx => w076270 hx (by
            have : K + e + (5 * H - K) ≤ k := by omega
            exact_mod_cast this)
        exact w601173 le_sup_left le_rfl (h2 h1)
      · refine Submodule.mul_mem_mul (Submodule.mem_sup_right hP) (w076270 w713593 ?_)
        have : 5 * H - K ≤ k := by omega
        exact_mod_cast this
  obtain ⟨⟨a, b, ha, hb, hab⟩, ⟨a', b', ha', hb', hab'⟩⟩ := hB (w080701.w702044 p) f δ H w029106 hf
      (by omega)
  have place : ∀ (w : Fin 2) (a b : MvPolynomial (Fin 2) (w080701.w702044 p)), a.totalDegree ≤ 4 * H →
      b.totalDegree ≤ 4 * H → (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * f) + b * X w ^ (3 * H) →
      w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p) (X 0 * X 1) ^ (2 * H) ∈
        (Submodule.span
            (w080701.w702044 p)
            {w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p) (X (Fin.castSucc w)) ^ (3 * H)} ⊔
          w783971 p (w080701.w702044 p) n k (w597723 p n F) ⊔
          null p (w080701.w702044 p) n k (w597723 p n F) τ (w209927 γ₀ (lam * (4 * H * (1 + s))))
              (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (w793855 j f)) ^ w540466
              K (3 * H) j f) 1) *
          w271546 p (fun _ : Fin 3 => n) (w080701.w702044 p) 1 k := by
    intro w a b ha hb hw
    have hE : w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p) (X 0 * X 1) ^ (2 * H) =
        w124469 p n (w199037 p (w635352 n) (w080701.w702044 p) (a * (X 1 ^ (H - δ) * f))) +
          w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p) (X (Fin.castSucc w)) ^ (3 * H) *
            w124469 p n (w199037 p (w635352 n) (w080701.w702044 p) b) := by
      have e1 : w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p) (X 0 * X 1) ^ (2 * H) =
          w124469 p n (w199037 p (w635352 n) (w080701.w702044 p) ((X 0 * X 1) ^ (2 * H))) := by
        rw [w683329 hn]
        simp
      have e2 : w124469 p n (w199037 p (w635352 n) (w080701.w702044 p) (X w ^ (3 * H))) =
          w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p) (X (Fin.castSucc w)) ^ (3 * H) := by
        rw [w683329 hn]
        simp
      rw [e1, hw, map_add, map_add, map_mul (w199037 p (w635352 n) (w080701.w702044 p)) b, map_mul
          (w124469 p n), e2]
      ring
    rw [hE]
    refine Submodule.add_mem _
        (w601173 (sup_le_sup_right le_sup_right _) le_rfl (core a ha)) ?_
    refine Submodule.mul_mem_mul
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (w688800 (w076270 (w898195 hn hb) ?_))
    have : 4 * H ≤ k := by omega
    exact_mod_cast this
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩)
  · refine w744031 (w214820 1) ?_
    simp only [Pi.one_apply]
    push_cast
    nlinarith
  · refine w744031 (w214820 τ) ?_
    show ((2 * H : ℕ) : ℝ) * (τ 0 + τ 1) ≤ lam * (4 * H * (1 + s))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add w551961 hτ1) (by positivity : (0 : ℝ) ≤ 2 * H)]
  · refine (Submodule.mem_iInf _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · have h := place 0 a' b' ha' hb' hab'
      have hU : w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p)
          (MvPolynomial.map (Int.castRingHom _) (w793855 1 0)) ^
          w540466 K (3 * H) 1 0 = w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p) (X (Fin.castSucc 0)) ^
              (3 * H) := by
        show w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p)
            (MvPolynomial.map (Int.castRingHom _) (X 0)) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have h := place 1 a b ha hb hab
      have hU : w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p)
          (MvPolynomial.map (Int.castRingHom _) (w793855 1 1)) ^
          w540466 K (3 * H) 1 1 = w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p) (X (Fin.castSucc 1)) ^
              (3 * H) := by
        show w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p)
            (MvPolynomial.map (Int.castRingHom _) (X 1)) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h

end w403962.w926509

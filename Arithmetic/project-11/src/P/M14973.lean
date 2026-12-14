import P.M06896
import P.M63012
import P.M00642

open MvPolynomial
noncomputable section
namespace w403962.w820376.w057328
open w439130 w357961.w560388.w846893
open w439130.w846084 (w858573)

private theorem w202707 (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((x : ℤ) - y)]

private theorem w093337 {a s m k : ℕ} (h : s + (m + 1) ≤ a) :
    w858573 (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1) ≤ w522146 a k := by
  obtain ⟨A, hA⟩ : ∃ A, A = a + k + 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (s + 1) * m := ⟨_, rfl⟩
  have hA2 : 2 ≤ A := by omega
  have hr : s + 1 ≤ a := by omega
  have hm : m + 1 ≤ a := by omega
  have hsq : a * a + 2 ≤ A ^ 2 := by
    have : a * a + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have hak : a * k + 2 ≤ A ^ 2 := by
    have : a * k + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have h1 : (s + 1) * (m + 1) + 2 ≤ A ^ 2 :=
    (Nat.add_le_add_right (Nat.mul_le_mul hr hm) 2).trans hsq
  have w062960 : (m + 1) * k ≤ a * k := Nat.mul_le_mul_right k hm
  have h2 : (m + 1) * k + 1 ≤ A ^ 2 := by omega
  have h4 : (m + 1) * k + 1 + 1 ≤ A ^ 2 := by omega
  have htA : t ≤ A ^ 2 := by
    have : t ≤ a * a := ht ▸ Nat.mul_le_mul hr (by omega)
    omega
  have h3 : t.factorial ≤ (A ^ 2) ^ t := (Nat.factorial_le_pow t).trans (Nat.pow_le_pow_left htA t)
  have h5 : ((m + 1) * k + 1 + 1) ^ t ≤ (A ^ 2) ^ t := Nat.pow_le_pow_left h4 t
  have w728137 : w858573 (s + 1) m ((m + 1) * k + 1) ≤ A ^ (4 + 4 * t) := by
    unfold w858573
    rw [← ht]
    calc ((s + 1) * (m + 1) + 2) * ((m + 1) * k + 1) * t.factorial * ((m + 1) * k + 1 + 1) ^ t
        ≤ A ^ 2 * A ^ 2 * (A ^ 2) ^ t * (A ^ 2) ^ t :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h5
      _ = A ^ (4 + 4 * t) := by ring
  have w081924 : 2 * (s + 1) * (m + 1) ≤ A ^ (4 + 4 * t) := by
    have w911673 : A ^ 4 ≤ A ^ (4 + 4 * t) := Nat.pow_le_pow_right (by omega) (by omega)
    have h7 : 2 * A ^ 2 ≤ A ^ 2 * A ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have w376869 : 2 * (s + 1) * (m + 1) ≤ 2 * A ^ 2 := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 (by omega)
    calc 2 * (s + 1) * (m + 1) ≤ A ^ 2 * A ^ 2 := w376869.trans h7
      _ = A ^ 4 := by ring
      _ ≤ A ^ (4 + 4 * t) := w911673
  have w354342 : 5 + 4 * t ≤ (a + 10) ^ 2 := by
    have w004267 := w202707 (s + 1) m
    have w754179 : (s + 1 + m) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have w206190 : a ^ 2 + 5 ≤ (a + 10) ^ 2 := by nlinarith
    rw [ht]
    omega
  calc w858573 (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1)
      ≤ 2 * A ^ (4 + 4 * t) := by omega
    _ ≤ A * A ^ (4 + 4 * t) := Nat.mul_le_mul_right _ hA2
    _ = A ^ (5 + 4 * t) := by ring
    _ ≤ A ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) w354342
    _ = w522146 a k := by rw [hA]; rfl

private theorem w456711 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : G b ≤ G^[9] b := by
  have w759487 : id ≤ G := fun x => by
    have h1 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    have h2 : w522146 a x ≤ G x := hG.2 x
    unfold w522146 at h2
    change x ≤ G x
    omega
  rw [Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le w759487 8 (G b)

private theorem w959188 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {γ : ℝ} {A : w759676.w330045 K n σ} (hA : A ∈ w548977
        p _ K 1 γ) :
    rename (w785832.w347241 n e) A ∈ w548977 p _ K 1 γ := by
  refine w423200.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := w785832.w164061 he hb
  rw [w785832.w705017, Pi.one_comp]
  exact w423200.1 hA a ha

private theorem w901338 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {c : ℝ} {A R : w759676.w330045 K n σ} (hR : R ∈
        w652669 p c A) :
    w759676.v576004 p K n e R ∈ w652669 p c (w759676.v576004 p K n e A) := by
  have hle : w652669 p c A ≤ (w652669 p c (w759676.v576004 p K n e A)).comap (w759676.v576004 p K n
      e).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      w785832.w635461 p K he]
    refine Ideal.subset_span ⟨_, ?_, rfl⟩
    rw [w785832.w705017, Pi.one_comp]
    exact hI
  exact hle hR

theorem w084572 : w516184 := by
  intro clear elim a G G' w424931 s n k hsn hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set κ := w858573 (s + 1) m ((m + 1) * k + 1) with w493070
  refine ⟨κ + 2 * (s + 1) * (m + 1),
    (w093337 hsn).trans
      ((w424931.1.2 k).trans ((w456711 w424931.1 k).trans (w424931.2 k))),
    fun p _ hp K _ _ _ Q w307765 w305288 => ?_⟩
  classical
  obtain ⟨Qs, w442760, w005232⟩ := clear p K (Fin s) (m + 1) k Q hn w305288
  have w901466 : ev K _ (w957938.w226800 p K s (m + 1)) Qs = Q := by
    have h1 := w005232 (w759676.w330045 K (m + 1) (Fin s)) 1 (w317477 p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, w323136] at h1
    exact h1
  have w601673 : Qs ≠ 0 := fun h => w307765 (by rw [← w901466, h, map_zero])
  have he : Function.Injective (finSuccEquiv s).symm := (finSuccEquiv s).symm.injective
  have w681963 : Function.Injective (finSuccEquiv s) := (finSuccEquiv s).injective
  have w266882 :
      w759676.v576004 p K (m + 1) (finSuccEquiv s) (w759676.v576004 p K (m + 1) (finSuccEquiv
          s).symm Qs) = Qs := by
    rw [w785832.w626043, w785832.w626043, rename_rename]
    convert rename_id_apply Qs
    funext v
    exact Subtype.ext (Prod.ext (by simp [w785832.w347241]) rfl)
  have w970897 : w759676.v576004 p K (m + 1) (finSuccEquiv s).symm Qs ≠ 0 := fun h0 =>
    w601673 (by rw [← w266882, h0, map_zero])
  have w387546 : w759676.v576004 p K (m + 1) (finSuccEquiv s).symm Qs ∈ w548977 p _ K 1 (((m + 1) * k :
      ℕ) : ℝ) := by
    rw [w785832.w626043]
    exact w959188 he w442760
  obtain ⟨h', δ, w064842, w291552, w407098, w750505⟩ := elim p K (s + 1) m ((m + 1) * k + 1)
    (w759676.v576004 p K (m + 1) (finSuccEquiv s).symm Qs) (((m + 1) * k : ℕ) : ℝ) (by omega)
    (lt_of_le_of_lt (Nat.le_add_right _ _) hp) w970897 w387546 (by push_cast; linarith)
  set h := rename (finSuccEquiv s) h' with w730680
  have w767044 : h ≠ 0 := fun h0 =>
    w064842 ((rename_injective _ w681963).eq_iff.1 (h0.trans (map_zero _).symm))
  have hhom : h.IsHomogeneous δ := w291552.rename_isHomogeneous
  have w468990 : w199037 p (fun _ : Option (Fin s) => m + 1) K h ∈
      w652669 p (((2 * ((s + 1) * m) + 1 + (s + 1) : ℕ) : ℝ)) Qs := by
    have h1 := w901338 (p := p) (K := K) (n := m + 1) w681963 w750505
    rw [w266882, w785832.w312490] at h1
    convert h1 using 2
    push_cast
    ring
  have w477261 := w202732 w442760 (w952297 (fun _ => hn) hhom) w468990
  obtain ⟨w413139, hG⟩ : ∃ w413139 : Set (w759676.w330045 K (m + 1) (Fin s)), w413139 = {x | ∃ J : v174850
      fun _ : Fin s => m + 1,
      v957260 p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ w271546 p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        x = A * D p K J Q} :=
    ⟨_, rfl⟩
  set c := 2 * ((s + 1) * m) + 1 + (s + 1) with hc
  have hc0 : c ≤ 2 * (s + 1) * (m + 1) := by rw [hc]; nlinarith
  have key : ∀ I : v174850 fun _ : Option (Fin s) => m + 1, v957260 p 1 I ≤ ((c : ℕ) : ℝ) →
      ∀ A ∈ w271546 p (fun _ : Option (Fin s) => m + 1) K 1 (δ : ℝ),
      ev K _ (w957938.w226800 p K s (m + 1)) (D p K I Qs * A) ∈ Submodule.span K
          w413139 := by
    intro I hI A hA
    have hw := w957938.w463160 (p := p) hn hI
    obtain ⟨t, cf, w354342, hcf⟩ := w957938.w420143 (k := k) w005232 I
    rw [map_mul, w354342, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases w277847 : cf J = 0
    · rw [w277847, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hcf J w277847
    have hA' : A ∈ w271546 p _ K 1 (κ : ℝ) :=
      w606670.2 fun a ha => (w606670.1 hA a ha).trans (by exact_mod_cast w407098)
    have h1 : cf J ∈ w271546 p _ K 1 ((c : ℕ) : ℝ) := w957938.w420796 hn hcF
        (hJI.trans hw)
    have h2 := w294710 h1 (w957938.w589488 hn hA')
    refine Submodule.subset_span ?_
    rw [hG]
    refine ⟨J, (w957938.w601685 hn (hJI.trans hw)).trans
        (by exact_mod_cast hc0),
      cf J * ev K _ (w957938.w226800 p K s (m + 1)) A,
      w606670.2 fun a ha => (w606670.1 h2 a ha).trans ?_, by ring⟩
    have : c + κ ≤ κ + 2 * (s + 1) * (m + 1) := by omega
    exact_mod_cast this
  have hσ : ev K _ (w957938.w226800 p K s (m + 1)) (w199037 p
      (fun _ : Option (Fin s) => m + 1) K h) ∈
      Submodule.span K w413139 := by
    refine (Submodule.span_le
      (p := (Submodule.span K w413139).comap (ev K _ (w957938.w226800 p K s (m +
          1))).toLinearMap)).2 ?_ w477261
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [w957938.w780180 hn] at hσ
  subst hG
  obtain ⟨r, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : v174850 fun _ : Fin s => m + 1, v957260 p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ w271546 p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        (g i : w759676.w330045 K (m + 1) (Fin s)) = A * D p K J Q := fun i => (g i).2
  choose J w513829 A hA hgA using hg
  refine ⟨r, J,
      fun i => f i • A i, w957938.w295700 K s h,
          w957938.w419686 hhom w767044,
    (w957938.w298575 hhom).trans (w407098.trans (Nat.le_add_right _ _)),
        ?_,
    fun i => ⟨w513829 i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end w403962.w820376.w057328

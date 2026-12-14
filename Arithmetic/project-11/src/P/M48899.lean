import P.M49390
import P.M06143

section

noncomputable section
namespace w403962.w926509
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w128402 {K : Type} [Field K] {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)

def w981838 (n : ℕ) (u : v973332 (fun _ : Unit => n)) : v973332 (w635352 n) := ⟨(0, u.1.2), u.2⟩

theorem w915837 (n : ℕ) : Function.Injective (w981838 n) := by
  rintro ⟨⟨⟨⟩, j⟩, hj⟩ ⟨⟨⟨⟩, j'⟩, hj'⟩ h
  have : j = j' := congrArg (fun v : v973332 (w635352 n) => v.1.2) h
  subst this
  rfl

theorem w864973 {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K]
    (u : v973332 (fun _ : Unit => n)) :
    (w317477 p (w635352 n) K 0).coeff u.1.2 = X (w981838 n u) := by
  show (if h : u.1.2 < n then (X ⟨(0, u.1.2), h⟩ : v129527 K (w635352 n)) else 0) = _
  exact dif_pos u.2

theorem w692619 {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] {t : ℝ}
    (a : v174850 (w635352 n)) (ha : t ≤ v957260 p w330731 a) :
    monomial a (1 : K) ∈ w295227 p K (w635352 n) n (w317477 p (w635352 n) K 0) t := by
  classical
  set b : v174850 (fun _ : Unit => n) :=
    Finsupp.comapDomain (w981838 n) a (fun _ _ _ _ h => w915837 n h) with w860044
  set m : v174850 (w635352 n) := Finsupp.mapDomain (w981838 n) b with w358442
  have hm : ∀ u, m (w981838 n u) = a (w981838 n u) := fun u => by
    rw [w358442]
    have h1 : Finsupp.mapDomain (w981838 n) b (w981838 n u) = b u :=
        Finsupp.mapDomain_apply_of_injective (w915837 n) b u
    rw [h1, w860044]
    rfl
  have hrange : ∀ v : v973332 (w635352 n), v.1.1 = 0 → ∃ u, w981838 n u = v := fun v w573381 =>
    ⟨⟨((), v.1.2), v.2⟩, Subtype.ext (Prod.ext w573381.symm rfl)⟩
  have hle : m ≤ a := by
    intro v
    by_cases w573381 : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v w573381
      exact (hm u).le
    · have h0 : Finsupp.mapDomain (w981838 n) b v = 0 := Finsupp.mapDomain_notin_range b v (by
        rintro ⟨u, rfl⟩
        exact w573381 rfl)
      rw [w358442, h0]
      exact Nat.zero_le _
  have w983089 : v957260 p w330731 m = v957260 p 1 b := by
    rw [w358442]
    simp only [v957260, Finsupp.weight_apply]
    exact (Finsupp.sum_mapDomain_index
        (h := fun (i : v973332 (w635352 n)) (c : ℕ) => c • (w330731 i.1.1 * w269440 p i))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans
      (Finsupp.sum_congr fun u _ => by simp [w330731, w981838, w269440, w635352])
  have w220990 : v957260 p w330731 (a - m) = 0 := by
    simp only [v957260, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases w573381 : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v w573381
      simp [hm u]
    · simp [w330731, w573381]
  have hb : t ≤ v957260 p 1 b := by
    have w081924 : v957260 p w330731 ((a - m) + m) = v957260 p w330731 (a - m) + v957260 p w330731 m := by
      simp only [v957260, map_add]
    rw [tsub_add_cancel_of_le hle] at w081924
    linarith
  have hgen : monomial m (1 : K) ∈ w295227 p K (w635352 n) n (w317477 p (w635352 n) K 0) t := by
    apply Ideal.subset_span
    rw [SetLike.mem_coe, Submodule.mem_map]
    refine ⟨monomial b 1, ?_, ?_⟩
    · rw [w360719, mem_restrictSupport_iff, support_monomial, if_neg one_ne_zero]
      simpa using hb
    · rw [AlgHom.toLinearMap_apply, ev, aeval_monomial, map_one, one_mul, w358442, monomial_eq, C_1,
        one_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      exact Finsupp.prod_congr fun u _ => congrArg (· ^ b u) (w864973 u)
  have h := Ideal.mul_mem_left _ (monomial (a - m) (1 : K)) hgen
  rwa [monomial_mul, mul_one, tsub_add_cancel_of_le hle] at h

theorem w316697 {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] {t : ℝ}
    (Q : v129527 K (w635352 n)) (hQ : ∀ a ∈ Q.support, t ≤ v957260 p w330731 a) :
    Q ∈ w295227 p K (w635352 n) n (w317477 p (w635352 n) K 0) t := by
  rw [Q.as_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  have h := Ideal.mul_mem_left _ (C (Q.coeff a))
      (w692619 (K := K) a (hQ a ha))
  rwa [C_mul_monomial, mul_one] at h

theorem w929316 {p : ℕ} [Fact p.Prime] {n d e ν : ℕ} {K : Type} [Field K]
    (σ : Fin d → v129527 K (w635352 n) →ₐ[K] v129527 K (w635352 n)) (l : Fin d → WittVector p (v129527 K (w635352 n)))
    (hinj : ∀ i, Function.Injective (σ i))
    (w795580 : ∀ i (Q : v129527 K (w635352 n)), Q ∈ w548977 p (w635352 n) K 1 e → σ i Q ∈ w548977 p (w635352 n) K 1 e)
    (w462571 : ∀ i (Q : v129527 K (w635352 n)), Q ∈ w295227 p K (w635352 n) n (w317477 p (w635352 n) K 0) ν →
      σ i Q ∈ w295227 p K (w635352 n) n (l i) ν)
    (h : d * (w614481 p n e ν).ncard < (w855480 p n e).ncard) :
    ∃ Q : v129527 K (w635352 n), Q ≠ 0 ∧ Q ∈ w548977 p (w635352 n) K 1 e ∧ ∀ i, Q ∈ w295227 p K (w635352 n) n
        (l i) ν := by
  classical
  have hfin : (w855480 p n e).Finite := Set.finite_of_ncard_pos (by omega)
  haveI : Finite ↥(w855480 p n e) := hfin.to_subtype
  haveI : FiniteDimensional K ↥(w548977 p (w635352 n) K 1 e) :=
    Module.Finite.of_basis (basisRestrictSupport K (w855480 p n e))
  have hWr : Module.finrank K ↥(w548977 p (w635352 n) K 1 e) = (w855480 p n e).ncard :=
    w128402 (w855480 p n e)
  have hcard : (w855480 p n e \ w614481 p n e ν).ncard + (w614481 p n e ν).ncard =
      (w855480 p n e).ncard :=
    Set.ncard_diff_add_ncard_of_subset (fun a ha => ha.1) hfin
  have w226245 : restrictSupport K (w855480 p n e \ w614481 p n e ν) ≤ w548977 p (w635352 n) K 1 e := by
    intro Q hQ
    have hs : (↑Q.support : Set (v174850 (w635352 n))) ⊆ w855480 p n e \ w614481 p n e ν := hQ
    exact (show (↑Q.support : Set (v174850 (w635352 n))) ⊆ w855480 p n e from hs.trans fun a ha => ha.1)
  let U : Fin d → Submodule K (v129527 K (w635352 n)) := fun i =>
    (restrictSupport K (w855480 p n e \ w614481 p n e ν)).map (σ i).toLinearMap
  have hUW : ∀ i, U i ≤ w548977 p (w635352 n) K 1 e := by
    rintro i _ ⟨Q, hQ, rfl⟩
    exact w795580 i Q (w226245 hQ)
  have w126757 : ∀ i, Module.finrank K ↥(U i) = (w855480 p n e \ w614481 p n e ν).ncard := fun i =>
    (Submodule.equivMapOfInjective _ (hinj i) _).finrank_eq.symm.trans (w128402 _)
  have w545187 : ∀ i, ∀ Q ∈ U i, Q ∈ w295227 p K (w635352 n) n (l i) ν := by
    rintro i _ ⟨Q, hQ, rfl⟩
    refine w462571 i Q (w316697 Q fun a ha => ?_)
    have hs : (↑Q.support : Set (v174850 (w635352 n))) ⊆ w855480 p n e \ w614481 p n e ν := hQ
    have ha' := hs (Finset.mem_coe.mpr ha)
    exact not_lt.mp fun hlt => ha'.2 ⟨ha'.1, hlt⟩
  have key : ∀ s : Finset (Fin d), Module.finrank K ↥(w548977 p (w635352 n) K 1 e) ≤
      Module.finrank K ↥(w548977 p (w635352 n) K 1 e ⊓ ⨅ i ∈ s, U i) + s.card *
          (w614481 p n e ν).ncard := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · have h0 : w548977 p (w635352 n) K 1 e ⊓ ⨅ i ∈ (∅ : Finset (Fin d)), U i = w548977 p (w635352 n) K 1 e :=
        by simp
      rw [h0, Finset.card_empty, zero_mul, add_zero]
    intro i s hi ih
    rw [Finset.iInf_insert, Finset.card_insert_of_notMem hi, add_one_mul]
    have hA : w548977 p (w635352 n) K 1 e ⊓ (U i ⊓ ⨅ j ∈ s, U j) =
        (w548977 p (w635352 n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊓ U i := by
      rw [inf_comm (U i), inf_assoc]
    rw [hA]
    haveI : FiniteDimensional K ↥(w548977 p (w635352 n) K 1 e ⊓ ⨅ j ∈ s, U j) :=
      Submodule.finiteDimensional_of_le inf_le_left
    haveI : FiniteDimensional K ↥(U i) := Submodule.finiteDimensional_of_le (hUW i)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (w548977 p (w635352 n) K 1 e ⊓ ⨅ j ∈ s, U j) (U i)
    have h2 : Module.finrank K ↥((w548977 p (w635352 n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊔ U i) ≤
        Module.finrank K ↥(w548977 p (w635352 n) K 1 e) :=
      Submodule.finrank_mono (sup_le inf_le_left (hUW i))
    have h3 := w126757 i
    generalize s.card * (w614481 p n e ν).ncard = k at *
    omega
  have hk := key Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hk
  have w713276 : (w548977 p (w635352 n) K 1 e ⊓ ⨅ i ∈ (Finset.univ : Finset (Fin d)), U i) ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hk
    generalize d * (w614481 p n e ν).ncard = k at *
    omega
  obtain ⟨Q, hQ, w307765⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w713276
  simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_univ, forall_const] at hQ
  exact ⟨Q, w307765, hQ.1, fun i => w545187 i Q (hQ.2 i)⟩

theorem w795614 (n d e ν : ℕ)
    (h : ∀ (p : ℕ) [Fact p.Prime], d * (w614481 p n e ν).ncard < (w855480 p n e).ncard) :
        w154830 n d e ν := by
  intro p _ α β hprim
  choose σ hinj w795580 w462571 using fun i => w329666 p n (α i) (β i) (hprim i)
  exact w929316 σ (fun i => w545600 p n (α i) (β i)) hinj
      (fun i Q hQ => w795580 i e Q hQ)
    (fun i Q hQ => w462571 i ν Q hQ) (h p)

end w403962.w926509

module
public import P.M38282
public import P.M49292
public import P.M60066
public import P.M34278
public import P.M23781
public import P.M83310
public import P.M31752
public import P.M34739
public import P.M06403
public import P.M17648

@[expose] public section

noncomputable section
namespace w387988.w897473
open Polynomial IntermediateField w439130.w843312 w439130.w843312.w754425

namespace w861408

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w627431 {ι κ : Type} [Fintype ι] [Fintype κ] {t : K} {ω : ι → K} {d : ι → ℤ} {l₀ : ι}
    (h : w678223 k K t ω d l₀) (e : κ ≃ ι) : w678223 k K t (ω ∘ e) (d ∘ e) (e.symm l₀) where
  indep := h.indep.comp e e.injective
  span := by rw [Set.range_comp, e.range_eq_univ, Set.image_univ, h.span]
  fin x := by
    rw [h.fin]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p ∘ e, (e.sum_comp fun l => aeval t (p l) * ω l).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p ∘ e.symm, by rw [← e.sum_comp]; simp⟩
  inf x := by
    rw [h.inf]
    constructor
    · rintro ⟨a, b, hb, hab, rfl⟩
      exact ⟨a ∘ e, b ∘ e, fun l => hb _, fun l => hab _,
        (e.sum_comp fun l => aeval t (a l) / aeval t (b l) * (ω l * t ^ (-d l))).symm⟩
    · rintro ⟨a, b, hb, hab, rfl⟩
      exact ⟨a ∘ e.symm, b ∘ e.symm, fun l => hb _, fun l => hab _, by rw [← e.sum_comp]; simp⟩
  one := by simp [h.one]
  zero := by simp [h.zero]
  pos l hl := h.pos _ fun h' => hl (by rw [← h', e.symm_apply_apply])
  trace_zero l hl := h.trace_zero _ fun h' => hl (by rw [← h', e.symm_apply_apply])

theorem w649057 {t : K} (ht : t ≠ 0) {a : K} (ha : a ∈ Algebra.adjoin k ({t⁻¹} : Set K)) :
    ∃ M : ℕ, ∀ n, M ≤ n → t ^ n * a ∈ Algebra.adjoin k ({t} : Set K) := by
  have htm : t ∈ Algebra.adjoin k ({t} : Set K) := Algebra.subset_adjoin rfl
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ ht, mul_one]
    exact pow_mem htm _
  | algebraMap c => exact ⟨0, fun n _ => mul_mem (pow_mem htm _) (Subalgebra.algebraMap_mem _ c)⟩
  | add x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    exact ⟨max M N, fun n hn => by
      rw [mul_add]; exact add_mem (hM n (le_of_max_le_left hn)) (hN n (le_of_max_le_right hn))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    refine ⟨M + N, fun n hn => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    have e : t ^ (M + N + j) * (x * y) = t ^ M * x * (t ^ (N + j) * y) := by ring
    rw [e]
    exact mul_mem (hM M le_rfl) (hN _ (by omega))

theorem w378483 {t : K} (ht : t ≠ 0) {f : K}
    (hf : IsIntegral (Algebra.adjoin k ({t⁻¹} : Set K)) f) :
    ∃ N : ℕ, IsIntegral (Algebra.adjoin k ({t} : Set K)) (t ^ N * f) := by
  obtain ⟨p, hp, hpf⟩ := hf
  choose M hM using fun i => w649057 (k := k) ht (p.coeff i).2
  have hMN : ∀ i ≤ p.natDegree, M i ≤ ∑ j ∈ Finset.range (p.natDegree + 1), M j := fun i hi =>
    Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  set N := ∑ j ∈ Finset.range (p.natDegree + 1), M j
  have w795580 : (p.map (algebraMap (Algebra.adjoin k ({t⁻¹} : Set K)) K)).natDegree = p.natDegree :=
    hp.natDegree_map _
  have hlift : (p.map (algebraMap (Algebra.adjoin k ({t⁻¹} : Set K)) K)).scaleRoots (t ^ N) ∈
      lifts (algebraMap (Algebra.adjoin k ({t} : Set K)) K) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots, w795580, coeff_map]
    have hmem : algebraMap (Algebra.adjoin k ({t⁻¹} : Set K)) K (p.coeff i) * (t ^ N) ^ (p.natDegree - i) ∈
        Algebra.adjoin k ({t} : Set K) := by
      rcases lt_trichotomy i p.natDegree with hi | rfl | hi
      · rw [mul_comm, ← pow_mul]
        exact hM i _ (le_trans (hMN i hi.le) (Nat.le_mul_of_pos_right _ (by omega)))
      · simp [hp.coeff_natDegree]
      · simp [coeff_eq_zero_of_natDegree_lt hi]
    exact ⟨⟨_, hmem⟩, rfl⟩
  obtain ⟨q, w157193, -, hqm⟩ := lifts_and_degree_eq_and_monic hlift ((monic_scaleRoots_iff _).2 (hp.map _))
  refine ⟨N, q, hqm, ?_⟩
  have key := scaleRoots_eval₂_mul (p := p.map (algebraMap (Algebra.adjoin k ({t⁻¹} : Set K)) K))
    (RingHom.id K) f (t ^ N)
  simp only [RingHom.id_apply, eval₂_id, eval_map, hpf, mul_zero] at key
  rw [eval₂_eq_eval_map, w157193]
  exact key

theorem w518671 {t x : K} (hx : x ∈ w848205 k K t⁻¹) : x ∈ w780280 k K t :=
  fun O hO ht => hx O hO ((O.mem_or_inv_mem t).resolve_left ht)

theorem w389281 {ι : Type} [Fintype ι] {t : K} (ht : Transcendental k t) {ω : ι → K} {d : ι → ℤ}
    (h : w707386 k K t ω d) {l l' a : ι} {p : ι → k[X]} (hp : ω l * ω l' = ∑ j, aeval t (p j) * ω j)
    (hpa : p a ≠ 0) : ((p a).natDegree : ℤ) ≤ d l + d l' - d a := by
  classical
  have w846707 : t ≠ 0 := w950542 ht
  obtain ⟨r, hr, hrx⟩ := (w920920 h _).1 (w891135 (w418984 h l) (w418984 h l'))
  have hx : ω l * t ^ (-d l) * (ω l' * t ^ (-d l')) = ∑ j, aeval t (p j) * t ^ (-(d l + d l')) * ω j := by
    rw [show ω l * t ^ (-d l) * (ω l' * t ^ (-d l')) = ω l * ω l' * t ^ (-(d l + d l')) by
      rw [neg_add, zpow_add₀ w846707]; ring, hp, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hc := v821012 h.indep (fun j => r j * t ^ (-d j) - aeval t (p j) * t ^ (-(d l + d l')))
    (fun j => sub_mem (mul_mem (hr j).v509008 (w570696 (k := k) t _))
      (mul_mem (w295069 t _) (w570696 (k := k) t _))) (by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← hx, sub_eq_zero, hrx]
      exact Finset.sum_congr rfl fun j _ => by ring) a
  rw [sub_eq_zero] at hc
  have key : aeval t (p a) * t ^ (-(d l + d l' - d a)) = r a := by
    rw [show -(d l + d l' - d a) = -(d l + d l') + d a by ring, zpow_add₀ w846707, ← mul_assoc, ← hc, mul_assoc,
      ← zpow_add₀ w846707, neg_add_cancel, zpow_zero, mul_one]
  exact w873982 ht hpa (by rw [key]; exact hr a)

theorem w456319 {ι : Type} [Fintype ι] {t : K} (ht : Transcendental k t) {ω : ι → K} {d : ι → ℤ}
    (h : w707386 k K t ω d) (hd : ∀ l, 0 ≤ d l) {f : K}
    (hf : IsIntegral (Algebra.adjoin k ({t⁻¹} : Set K)) f) :
    ∃ c : ι → k[X], f = ∑ l, aeval t⁻¹ (c l) * (ω l / t ^ (d l).toNat) := by
  classical
  have w846707 : t ≠ 0 := w950542 ht
  obtain ⟨N, hN⟩ := w378483 w846707 hf
  obtain ⟨p, hp⟩ := (h.fin _).1 ((w362862 k K t _).2 hN)
  obtain ⟨r, hr, hrf⟩ := (w920920 h f).1 (w518671 ((w362862 k K t⁻¹ f).2 hf))
  have hfp : f = ∑ l, aeval t (p l) * t ^ (-(N : ℤ)) * ω l := by
    apply mul_left_cancel₀ (pow_ne_zero N w846707)
    rw [hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [zpow_neg, zpow_natCast]
    field_simp
  have w795580 : ∀ l, p l ≠ 0 → (p l).natDegree + (d l).toNat ≤ N := fun l hl => by
    have hc := v821012 h.indep (fun j => r j * t ^ (-d j) - aeval t (p j) * t ^ (-(N : ℤ)))
      (fun j => sub_mem (mul_mem (hr j).v509008 (w570696 (k := k) t _))
        (mul_mem (w295069 t _) (w570696 (k := k) t _))) (by
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← hfp, sub_eq_zero]
        conv_rhs => rw [hrf]
        exact Finset.sum_congr rfl fun j _ => by ring) l
    rw [sub_eq_zero] at hc
    have key : aeval t (p l) * t ^ (-((N : ℤ) - d l)) = r l := by
      rw [show -((N : ℤ) - d l) = -(N : ℤ) + d l by ring, zpow_add₀ w846707, ← mul_assoc, ← hc, mul_assoc,
        ← zpow_add₀ w846707, neg_add_cancel, zpow_zero, mul_one]
    have := w873982 ht hl (by rw [key]; exact hr l)
    have := hd l
    omega
  refine ⟨fun l => reflect (N - (d l).toNat) (p l), ?_⟩
  rw [hfp]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : p l = 0
  · simp [hl]
  dsimp only
  have hle := w795580 l hl
  obtain ⟨M, hM⟩ : ∃ M, N = M + (d l).toNat := ⟨N - (d l).toNat, by omega⟩
  rw [show N - (d l).toNat = M by omega, zpow_neg, zpow_natCast, hM, pow_add,
    ← w397707.w367642 w846707 (by omega : (p l).natDegree ≤ M)]
  have := pow_ne_zero M w846707
  have := pow_ne_zero (d l).toNat w846707
  field_simp

theorem w326537 [CharZero k] {ι : Type} [Fintype ι] [DecidableEq ι] {t : K}
    (B : Module.Basis ι k⟮t⟯ K) :
    ∃ δ : ι → K, ∀ l l', Algebra.trace k⟮t⟯ K (B l * δ l') = if l = l' then 1 else 0 := by
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have : FiniteDimensional k⟮t⟯ K := Module.Finite.of_basis B
  have : Algebra.IsSeparable k⟮t⟯ K := Algebra.IsSeparable.of_integral _ _
  refine ⟨fun l => (Algebra.traceForm k⟮t⟯ K).dualBasis (traceForm_nondegenerate _ _) B l, fun l l' => ?_⟩
  have := LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate k⟮t⟯ K) B l' l
  rw [Algebra.traceForm_apply, mul_comm] at this
  exact this

theorem w635454 [CharZero k] (hK : w106222 k K) {t : K} (ht : Transcendental k t) :
    ∃ D : Derivation k K K, D t = 1 := by
  have h0 := (w206335 k K hK t ht).1
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K Ω[K⁄k], φ (KaehlerDifferential.D k K t) ≠ 0 := by
    by_contra hc
    exact h0 ((Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => not_not.1 fun h => hc ⟨φ, h⟩)
  refine ⟨((φ (KaehlerDifferential.D k K t))⁻¹ • φ).compDer (KaehlerDifferential.D k K), ?_⟩
  simp [hφ]

theorem w393510 [CharZero k] (hK : w106222 k K) {t : K} (ht : Transcendental k t) {m : ℕ}
    {ω : Fin (m + 1) → K} {d : Fin (m + 1) → ℤ} (h : w678223 k K t ω d 0) :
    ∃ 𝓑 : w387988.w897473.v354052 k K, 𝓑.t = t ∧
      (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f →
        ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t (c l) * 𝓑.ω l) ∧
      ∀ f : K, IsIntegral (Algebra.adjoin k {t⁻¹}) f →
        ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t⁻¹ (c l) * (𝓑.ω l / t ^ 𝓑.d l) := by
  have hd : ∀ l, 0 ≤ d l := fun l => by
    by_cases hl : l = 0
    · rw [hl, h.zero]
    · exact (h.pos l hl).le
  let B : Module.Basis (Fin (m + 1)) k⟮t⟯ K := .mk h.indep h.span.ge
  have hB : ∀ l, B l = ω l := fun l => Module.Basis.mk_apply _ _ _
  choose table htable using fun l l' => (h.fin (ω l * ω l')).1
    (w900899 (w196309 h.tow707386 l) (w196309 h.tow707386 l'))
  obtain ⟨δ, hδ⟩ := w326537 B
  obtain ⟨D, hD⟩ := w635454 hK ht
  refine ⟨{
      t := t
      transcendental := ht
      m := m
      ω := B
      d := fun l => (d l).toNat
      w692732 := by rw [hB, h.one]
      d_zero := by simp [h.zero]
      d_pos := fun l hl => by have := h.pos l hl; omega
      w412264 := fun l hl => by rw [hB]; exact h.trace_zero l hl
      table := table
      mul_eq := fun l l' => by simp only [hB]; exact htable l l'
      w495396 := fun l l' a ha => by
        have := w389281 ht h.tow707386 (htable l l') ha
        have := hd l
        have := hd l'
        have := hd a
        omega
      dual := δ
      w075722 := hδ
      D := D
      w308399 := hD }, rfl, ?_, ?_⟩
  · intro f hf
    simp only [hB]
    exact (h.fin f).1 ((w362862 k K t f).2 hf)
  · intro f hf
    simp only [hB]
    exact w456319 ht h.tow707386 hd hf

end w861408

theorem w165410 : w387988.w897473.w861408 := by
  intro k K _ _ _ _ hK t ht
  have w345919 : w106222 k K := w078113 k K hK
  obtain ⟨n, e, he, w162504, hef⟩ := w656368 k K w345919 t ht
  obtain ⟨n', f, hf, w596599, hfi⟩ := w283501 k K w345919 t ht
  obtain rfl : n' = n := by
    have h1 := Module.finrank_eq_card_basis (Module.Basis.mk he w162504.ge)
    have h2 := Module.finrank_eq_card_basis (Module.Basis.mk hf w596599.ge)
    simp only [Fintype.card_fin] at h1 h2
    omega
  obtain ⟨ω, d, hω⟩ := w310928 w874571 k K w345919 t ht n' e f he w162504 hef hf w596599 hfi
  obtain ⟨ω', d', l₀, hN⟩ := w476036 w084294 k K w345919 t ht n' ω d hω
  obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by have := l₀.pos; omega⟩
  have h0 := w861408.w627431 hN (Equiv.swap 0 l₀)
  rw [Equiv.symm_swap, Equiv.swap_apply_right] at h0
  exact w861408.w393510 w345919 ht h0

end w387988.w897473
